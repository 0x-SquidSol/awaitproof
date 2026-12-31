import Percolator.Core.Proofs.TakeoverCalls
import PercolatorTs.AffordProof
import PercolatorTs.TakerClaim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash)

/-! ### What each can carry -/

theorem carries_some {m : Rec.Market} (rate : m.imBps ≠ 0) (x : At) : ∃ n : Nat, Carries m x n := by
  unfold Carries
  rw [spare_matches]
  by_cases price : m.markPrice = 0
  · exact ⟨0, nothing_without _ m (.inl price)⟩
  · exact ⟨_, amount_of _ price rate⟩

theorem Carries.same {m : Rec.Market} {x : At} {a b : Nat} (h : Carries m x a) (i : Carries m x b) : a = b := by
  have := Option.some.inj (h.symm.trans i)
  omega

/-! ### Who can take it -/

theorem same_of_once {α β : Type} {f : α → β} : ∀ {xs : List α}, (xs.map f).Nodup → ∀ {x y : α}, x ∈ xs → y ∈ xs → f x = f y → x = y
  | a :: xs, once, x, y, hx, hy, e => by
    have ⟨new, once⟩ := List.nodup_cons.mp once
    cases hx with
    | head => cases hy with
      | head => rfl
      | tail _ hy => exact absurd (List.mem_map.mpr ⟨y, hy, e.symm⟩) new
    | tail _ hx => cases hy with
      | head => exact absurd (List.mem_map.mpr ⟨x, hx, e⟩) new
      | tail _ hy => exact same_of_once once hx hy e

/-- The test of the keeper, for a portfolio that was read right: `yes` is what it asks of a place in this market, and `free` what it asks when there
    is none. -/
theorem suits_iff {c : Chain} {pid dex : Pubkey} {x : At} (sane : Sane c pid dex) (own : PortfolioOf c pid dex x.key)
    (legs : x.value.legs = positions c x.key) (l : Rec.Leg) {yes : Rec.Leg → Bool} {free : Bool}
    (yes_is : ∀ y : Rec.Leg, yes y ↔ y.side.toNat = 0 ∨ y.side.toNat = l.side.toNat) (free_is : free ↔ x.value.legs.length < 8) :
    (match x.value.legs.find? fun y => decide (y.market = l.market) with
      | some y => yes y
      | none => free) = true ↔ Suits c x.key l := by
  have side : ∀ y : Rec.Leg, yes y ↔ (y.side = SIDE_FLAT ∨ y.side = l.side) := by
    intro y
    rw [yes_is, ← UInt8.toNat_inj, ← UInt8.toNat_inj]; rfl
  rw [legs] at free_is ⊢
  unfold Suits
  cases found : (positions c x.key).find? fun y => decide (y.market = l.market) with
  | some y =>
    have mem := List.mem_of_find?_eq_some found
    have here : y.market = l.market := by simpa using List.find?_some found
    simp only [side]
    constructor
    · intro h; exact .inl ⟨y, mem, here, h⟩
    · rintro (⟨z, hz, i, h⟩ | ⟨none_, _⟩)
      · -- each market once, so it is the same place
        have e : z = y := same_of_once (one_each sane own) hz mem (i.trans here.symm)
        exact e ▸ h
      · exact absurd here (none_ y mem)
  | none =>
    have away : ∀ y ∈ positions c x.key, y.market ≠ l.market := by simpa using List.find?_eq_none.mp found
    simp only [free_is]
    constructor
    · intro h; exact .inr ⟨away, h⟩
    · rintro (⟨z, hz, i, _⟩ | ⟨_, h⟩)
      · exact absurd i (away z hz)
      · exact h

/-! ### Who is picked -/

/-- The most contracts first, in whichever way `cmp` is written. -/
theorem most_first (engine : Awaitproof.Js.Engine) {cmp : Int × At → Int × At → Int}
    (is : ∀ a b, cmp a b = if b.1 < a.1 then -1 else if a.1 < b.1 then 1 else 0) (all : List (Int × At)) :
    (engine.sort cmp all).Perm all ∧ (engine.sort cmp all).Pairwise fun a b => b.1 ≤ a.1 := by
  have ⟨perm, sorted⟩ := engine.sorts cmp all
    ⟨fun a _ => by rw [is]; repeat' split
                   all_goals omega,
     fun a _ b _ => by rw [is, is]; repeat' split
                       all_goals omega,
     fun a _ b _ d _ => by rw [is, is, is]; repeat' split
                           all_goals omega⟩
  refine ⟨perm, sorted.imp fun {a b} h => ?_⟩
  rw [is] at h; revert h; repeat' split
  all_goals omega

open Classical in
/-- What comes before the choice: everybody who can take it and carry something, with how many contracts. -/
theorem picks {engine : Awaitproof.Js.Engine} {c : Chain} {pid dex : Pubkey} {takers : List At} {l : Rec.Leg} {m : Rec.Market}
    (sane : Sane c pid dex) (read : OwnRead c pid dex takers) (rate : m.imBps ≠ 0) :
    ∃ sorted : List (Int × At), Keeper.takerFor engine takers l m = some sorted[0]? ∧
      (∀ n t, (n, t) ∈ sorted ↔ t ∈ takers ∧ Suits c t.key l ∧ ∃ a : Nat, n = a ∧ 0 < a ∧ Carries m t a) ∧
      sorted.Pairwise fun a b => b.1 ≤ a.1 := by
  have carry := carries_some rate
  let much (x : At) : Nat := (carry x).choose
  have much_is : ∀ x, Carries m x (much x) := fun x => (carry x).choose_spec
  unfold Keeper.takerFor
  rw [Awaitproof.Js.filter_eq (P := fun x : At => Suits c x.key l) fun x hx => ?first]
  case first =>
    have ⟨own, _, legs⟩ := read x hx
    dsimp only
    rw [Awaitproof.Js.find_eq (P := fun y : Rec.Leg => y.market = l.market) fun y _ => ⟨_, rfl, decide_eq_true_iff.trans (by first | exact Iff.rfl | exact eq_comm)⟩]
    refine ⟨_, rfl, suits_iff sane own legs l ?_ ?_⟩
    · intro y; refine decide_eq_true_iff.trans ?_; try unfold Keeper.FLAT
      omega
    · refine decide_eq_true_iff.trans ?_; omega
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Awaitproof.Js.map_eq (g := fun x => ((much x : Int), x)) fun x _ => by rw [much_is x]; rfl]
  simp only [Option.bind_some]
  rw [Awaitproof.Js.filter_eq (P := fun t : Int × At => 0 < t.1) fun t _ => ⟨_, rfl, by simp⟩]
  simp only [Option.bind_some]
  generalize hs : List.filter (fun t : Int × At => decide (0 < t.1)) _ = all
  have done : ∀ sorted : List (Int × At), (sorted.Perm all ∧ sorted.Pairwise fun a b => b.1 ≤ a.1) →
      (∀ n t, (n, t) ∈ sorted ↔ t ∈ takers ∧ Suits c t.key l ∧ ∃ a : Nat, n = a ∧ 0 < a ∧ Carries m t a) ∧
      sorted.Pairwise fun a b => b.1 ≤ a.1 := by
    intro sorted ⟨perm, order⟩
    refine ⟨?_, order⟩
    intro n t
    rw [perm.mem_iff, ← hs]
    simp only [List.mem_filter, List.mem_map, decide_eq_true_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨x, ⟨hx, suits⟩, e, rfl⟩, pos⟩
      exact ⟨hx, suits, much x, e.symm, by omega, much_is x⟩
    · rintro ⟨hx, suits, a, rfl, pos, is⟩
      exact ⟨⟨t, ⟨hx, suits⟩, by rw [(much_is t).same is], rfl⟩, by omega⟩
  refine ⟨engine.sort ?how all, ?same, ?_⟩
  case same => rfl
  refine done _ (most_first engine (fun a b => ?_) all)
  try dsimp only
  repeat' split
  all_goals omega

theorem taker_matches : TakerMatches := by
  intro engine c pid dex takers l m sane read rate
  have ⟨sorted, e, is, order⟩ := picks (engine := engine) (l := l) sane read rate
  refine ⟨_, e, ?_, fun n t h => ?_⟩
  · cases sorted with
    | nil =>
      refine ⟨fun _ x hx suits => ?_, fun _ => rfl⟩
      have ⟨a, h⟩ := carries_some rate x
      by_cases z : a = 0
      · exact z ▸ h
      · cases (is a x).mpr ⟨hx, suits, a, rfl, by omega, h⟩
    | cons s rest =>
      refine ⟨fun h => by simp at h, fun none_ => ?_⟩
      have ⟨hx, suits, a, _, pos, h⟩ := (is s.1 s.2).mp List.mem_cons_self
      have := h.same (none_ s.2 hx suits); omega
  · cases sorted with
    | nil => simp at h
    | cons s rest =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
      have ⟨hx, suits, most, e, pos, h⟩ := (is n t).mp List.mem_cons_self
      refine ⟨hx, suits, most, e, pos, h, fun x hx suits => ?_⟩
      have ⟨a, i⟩ := carries_some rate x
      refine ⟨a, i, ?_⟩
      by_cases z : a = 0
      · omega
      · have mem := (is a x).mpr ⟨hx, suits, a, rfl, by omega, i⟩
        cases mem with
        | head => omega
        | tail _ mem => have := (List.pairwise_cons.mp order).1 _ mem; simp only at this; omega

/-- One of the list can pay for the whole position, so whoever is picked can carry all its contracts. -/
theorem carries_all {c : Chain} {takers : List At} {l : Rec.Leg} {m : Rec.Market} (rate : HasRate m) {most : Nat}
    (largest : ∀ x ∈ takers, Suits c x.key l → ∃ a, Carries m x a ∧ a ≤ most)
    (rich : ∃ x ∈ takers, Suits c x.key l ∧ (m.minMm.toNat : Int) < Keeper.spare x.value ∧ (im l m : Int) ≤ Keeper.spare x.value) :
    contractsUp l m ≤ most := by
  have ⟨x, hx, suits, more, covers⟩ := rich
  have ⟨a, h, le⟩ := largest x hx suits
  rw [spare_matches] at more covers
  have ⟨b, i, enough⟩ := never_too_few _ m l rate (Int.ofNat_lt.mp more) (Int.ofNat_le.mp covers)
  have : a = b := h.same (by unfold Carries; rw [spare_matches]; exact i)
  omega

theorem somebody_is_picked : SomebodyIsPicked := by
  intro engine c pid dex takers l m sane read rate some_ rich
  have ⟨answer, e, none_, picked⟩ := taker_matches engine c pid dex takers l m sane read rate.2.1
  cases answer with
  | none =>
    have := carries_all (most := 0) rate (fun x hx suits => ⟨0, none_.mp rfl x hx suits, Nat.le_refl _⟩) rich
    omega
  | some p =>
    have ⟨_, _, most, i, _, _, largest⟩ := picked p.1 p.2 rfl
    exact ⟨most, p.2, by rw [e, ← i], carries_all rate largest rich⟩

/-! ### What the program asks -/

theorem place_is {c : Chain} {p k : Pubkey} (some_ : (TakeoverText.positionAt c p k).side ≠ SIDE_FLAT) :
    TakeoverText.positionAt c p k ∈ positions c p ∧ (TakeoverText.positionAt c p k).market = k := by
  have e : TakeoverText.positionAt c p k = ((positions c p).filter (·.market = k)).headD noPosition := rfl
  rw [e] at some_ ⊢
  cases h : (positions c p).filter (·.market = k) with
  | nil => rw [h] at some_; exact absurd rfl some_
  | cons l rest =>
    have := List.mem_filter.mp (h ▸ List.mem_cons_self : l ∈ (positions c p).filter (·.market = k))
    exact ⟨this.1, by simpa using this.2⟩

theorem place_of {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) {l : Rec.Leg} (hl : l ∈ positions c p) :
    TakeoverText.positionAt c p l.market = l := by
  show ((positions c p).filter (·.market = l.market)).headD noPosition = l
  cases h : (positions c p).filter (·.market = l.market) with
  | nil => exact absurd (List.mem_filter.mpr ⟨hl, by simp⟩) (h ▸ List.not_mem_nil)
  | cons y rest =>
    have := List.mem_filter.mp (h ▸ List.mem_cons_self : y ∈ (positions c p).filter (·.market = l.market))
    exact same_of_once (one_each sane own) this.1 hl (by simpa using this.2)

/-- The place of the taker in the market of the call. -/
theorem taker_place (r : Call) (sane : Sane r.c r.pid r.dex.key) (own : PortfolioOf r.c r.pid r.dex.key r.taker.key) {l : Rec.Leg}
    (hl : l ∈ positions r.c r.taker.key) (e : l.market = r.hit.market) : r.hit.y = l := by
  have := place_of sane own hl
  rw [e] at this
  exact this

theorem at_most_eight (c : Chain) (p : Pubkey) : (positions c p).length ≤ 8 := by
  unfold positions
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem program_agrees_on_taker : ProgramAgreesOnTaker := by
  constructor
  · intro r happened
    have allowed := Percolator.Core.Proofs.TakeoverCalls.onlyIf r happened
    have ⟨accounts, _, _, _, _, _, _, _, _, _, can, _, same, _⟩ := allowed
    have own : PortfolioOf r.c r.pid r.dex.key r.taker.key := accounts.2.2.2.2.2.2.2.2.1
    have ⟨side, _, _, _, _, _, others, _⟩ := Percolator.Core.Proofs.TakeoverCalls.onlyThisPositionMoves r happened
    have market : r.hit.x.market = r.hit.market := (hit_is r can.1).2
    by_cases has : ∃ l ∈ positions r.c r.taker.key, l.market = r.hit.market
    · have ⟨l, hl, e⟩ := has
      have y : r.hit.y = l := taker_place r happened.2 own hl e
      rw [y] at same
      exact .inl ⟨l, hl, e.trans market.symm, same⟩
    · -- after the call it has all it had, and one more
      refine .inr ⟨fun l hl e => has ⟨l, hl, e.trans market⟩, ?_⟩
      have ⟨new, there⟩ := place_is (c := r.after) (p := r.taker.key) (k := r.hit.market) (by show r.hit.y'.side ≠ _; rw [side]; exact can.1)
      have away : ∀ l ∈ positions r.c r.taker.key, l.market ≠ r.hit.market := fun l hl e => has ⟨l, hl, e⟩
      have once : (TakeoverText.positionAt r.after r.taker.key r.hit.market :: positions r.c r.taker.key).Nodup :=
        List.nodup_cons.mpr ⟨fun h => away _ h there, List.Pairwise.of_map _ (fun a b ne e => ne (by rw [e])) (one_each happened.2 own)⟩
      have fewer := once.length_le_of_subset (l₂ := positions r.after r.taker.key) fun l hl => by
        rcases List.mem_cons.mp hl with h | hl
        · rw [h]; exact new
        · exact (others r.taker.key (by simp) l (away l hl)).mp hl
      have := at_most_eight r.after r.taker.key
      simp only [List.length_cons] at fewer
      omega
  · intro r sane own some_ suits
    have market := (hit_is r some_).2
    rcases suits with ⟨l, hl, e, side⟩ | ⟨none_, _⟩
    · have y : r.hit.y = l := taker_place r sane own hl (e.trans market)
      rw [y]; exact side
    · by_cases flat : r.hit.y.side = SIDE_FLAT
      · exact .inl flat
      · have ⟨mem, e⟩ := place_is flat
        exact absurd (e.trans market.symm) (none_ _ mem)

/-! ### Locks -/

theorem sum_le {α : Type} {f g : α → Nat} : ∀ {xs : List α}, (∀ x ∈ xs, f x ≤ g x) → (xs.map f).sum ≤ (xs.map g).sum
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (sum_le fun y hy => h y (by simp [hy]))

theorem mm_le_im (l : Rec.Leg) {m : Rec.Market} (h : m.mmBps ≤ m.imBps) : mm l m ≤ im l m := by
  have h := UInt64.le_iff_toNat_le.mp h
  unfold mm im marginNeeded
  simp only [coin, full]
  have : divUp (divUp (contractsUp l m * m.markPrice.toNat) 1000000 * m.mmBps.toNat) 10000 ≤
      divUp (divUp (contractsUp l m * m.markPrice.toNat) 1000000 * m.imBps.toNat) 10000 :=
    (divUp_le (by omega)).mpr (Nat.le_trans (Nat.mul_le_mul_left _ h) (le_divUp_mul _ (by omega)))
  split
  · exact Nat.le_refl _
  · split <;> omega

/-- Who is up to date and has money to spare has all locks full: without free money, the locks hold no more than the initial margins. -/
theorem locks_full {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) (current : UpToDate c p)
    (more : (portfolioAt c p).totalIm.toNat < cash (portfolioAt c p)) : (portfolioAt c p).totalLockedMm = (portfolioAt c p).totalMm := by
  have ⟨settled, locks, full_⟩ := current
  have ⟨⟨locked, mms, ims, empty⟩, _, _, each⟩ := sane.2.1 p own
  have at_ : ∀ j < 8, (positionIn (c.acctOrEmpty p).data j).active ≠ 0 → positionIn (c.acctOrEmpty p).data j ∈ positions c p := fun j hj a =>
    List.mem_filter.mpr ⟨List.mem_map_of_mem (List.mem_range.mpr hj), by simpa using a⟩
  rcases full_ with none_ | all
  · exfalso
    have : (portfolioAt c p).totalLockedMm.toNat ≤ (portfolioAt c p).totalIm.toNat := by
      refine Nat.le_trans (Nat.le_of_eq locked) (Nat.le_trans (sum_le fun j hj => ?_) (Nat.le_of_eq ims.symm))
      have hj : j < 8 := List.mem_range.mp hj
      dsimp only
      split
      · exact Nat.le_refl _
      · rename_i a
        have mem := at_ j hj a
        by_cases flat : (positionIn (c.acctOrEmpty p).data j).side = SIDE_FLAT
        · have ⟨h, _, i⟩ := empty j hj (.inr flat); rw [h, i]; exact Nat.le_refl _
        · have ⟨_, h, i⟩ := settled _ mem flat
          have limits := (sane.2.2.1 _ (each _ mem).1).1
          have le := UInt64.le_iff_toNat_le.mp (locks _ mem).2
          have := mm_le_im (positionIn (c.acctOrEmpty p).data j) limits.2.2.2.2.2.2.2.2.1.2
          omega
    unfold cash at more
    rw [none_] at more
    have : (0 : UInt64).toNat = 0 := rfl
    omega
  · refine UInt64.toNat_inj.mp (locked.trans (Eq.trans ?_ mms.symm))
    unfold sumOf
    refine congrArg List.sum (List.map_congr_left fun j hj => ?_)
    dsimp only
    split
    · rfl
    · rename_i a; rw [all _ (at_ j (List.mem_range.mp hj) a)]

/-! ### The call -/

theorem picked_succeeds : PickedSucceeds := by
  intro engine r vault takers n t sane covers distinct own current some_ allowed few rate uncut divides read rich picked key none_ asks
  have ⟨_, e, _, is⟩ := taker_matches engine r.c r.pid r.dex.key takers r.hit.x r.hit.m sane read rate.2.1
  have ⟨ht, suits, most, n_is, pos, carries, largest⟩ := is n t (Option.some.inj (e.symm.trans picked))
  have enough := carries_all rate largest rich
  have ⟨mem, same⟩ := hit_is r some_
  have m : r.hit.m = marketAt r.c r.hit.x.market := by rw [same]; rfl
  have held : r.hit.held ≤ contractsUp r.hit.x r.hit.m := contracts_le_up (by rw [m]; exact side_has sane own mem)
  have all : r.hit.qty = r.hit.needed := by
    have := needed_le r
    unfold TakeoverText.Hit.qty; omega
  have yes := allowed all
  have ⟨_, _, _, _, _, _, ready, _, _, _, _, some_held, _⟩ := yes
  have ⟨ours, header, _⟩ := read t ht
  rw [key] at ours header suits
  -- the money that it has to spare is enough for the initial margin
  unfold Carries at carries
  rw [spare_matches, header] at carries
  have some_money : r.hit.m.minMm.toNat < cash (portfolioAt r.c r.taker.key) - (portfolioAt r.c r.taker.key).totalIm.toNat := by
    apply Decidable.byContradiction; intro no
    rw [nothing_without _ _ (.inr (by omega))] at carries
    have := Option.some.inj carries; omega
  have ⟨a, i, margin⟩ := hardly_too_many (cash (portfolioAt r.c r.taker.key) - (portfolioAt r.c r.taker.key).totalIm.toNat) r.hit.m rate
  have : a = most := by have := Option.some.inj (i.symm.trans carries); omega
  have pays := (margin r.hit.x (by omega) (by omega)).2 divides
  have needs := (current.1 _ mem some_).2.2
  rw [← m] at needs
  have pays : (portfolioAt r.c r.taker.key).totalIm.toNat + r.hit.x.cachedIm.toNat ≤ cash (portfolioAt r.c r.taker.key) := by omega
  refine ⟨Percolator.Core.Proofs.TakeoverCalls.works r vault sane covers distinct yes ⟨none_, ?_, ?_, pays⟩ few, all⟩
  · rcases suits with ⟨l, hl, e, _⟩ | ⟨_, free⟩
    · -- a place in this market isn't nothing
      have y : r.hit.y = l := taker_place r sane ours hl (e.trans same)
      have : l.active ≠ 0 := by simpa using (List.mem_filter.mp hl).2
      rw [← y, none_] at this
      exact absurd rfl this
    · exact free
  · exact locks_full (p := r.taker.key) sane ours ready (by omega)

end PercolatorTs
