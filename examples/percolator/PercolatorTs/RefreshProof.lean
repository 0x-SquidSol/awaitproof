import PercolatorTs.TakeoverProof
import PercolatorTs.RefreshClaim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### Who -/

theorem behind_is {toBase58 : Pubkey → String} {c : Chain} {pid dex p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market}
    (ours : Option (String → Bool)) (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) (read : HasRead toBase58 c p P markets) :
    ∃ b, Keeper.isUpToDate toBase58 P markets ours = some b ∧ (b = true ↔ ¬ Behind toBase58 c ours p) := by
  cases ours with
  | none =>
    have ⟨b, e, i⟩ := up_to_date_matches toBase58 c pid dex p P markets sane own read
    exact ⟨b, e, i.trans Classical.not_not.symm⟩
  | some ours =>
    have ⟨b, e, i⟩ := ours_matches toBase58 c pid dex p P markets ours sane own read
    refine ⟨b, e, i.trans ?_⟩
    unfold Behind
    constructor
    · intro all ⟨l, hl, mine, late⟩; exact late (all l hl mine)
    · intro nobody l hl mine; exact Classical.byContradiction fun late => nobody ⟨l, hl, mine, late⟩

/-! ### How much -/

/-- The estimate for one position: rounded toward 0. -/
def about (m : Rec.Market) (l : Rec.Leg) : Int := if l.side = SIDE_FLAT then 0 else
  ((l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat)).tdiv 10000000000

def estimate (c : Chain) (p : Pubkey) : Int := ((positions c p).map fun l => about (marketAt c l.market) l).sum

theorem about_near (m : Rec.Market) (l : Rec.Leg) : Exit.rawResult m l ≤ about m l ∧ about m l ≤ Exit.rawResult m l + 1 := by
  unfold about Exit.rawResult
  split
  · omega
  · have : ((POS_SCALE.toNat : Int) * K_SCALE.toNat) = 10000000000 := rfl
    simp only [this]
    generalize (l.rawBasis.toNat : Int) * ((index m l.side).toNat - l.entryK.toNat) = x
    have one : Int.sign 10000000000 = 1 := rfl
    rw [Int.tdiv_eq_ediv, one]
    split <;> omega

theorem sum_near {α : Type} {f g : α → Int} (h : ∀ a, f a ≤ g a ∧ g a ≤ f a + 1) : ∀ l : List α,
    (l.map f).sum ≤ (l.map g).sum ∧ (l.map g).sum ≤ (l.map f).sum + l.length
  | [] => by simp
  | a :: rest => by have := h a; have := sum_near h rest; simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem at_most_8 (c : Chain) (p : Pubkey) : (positions c p).length ≤ 8 := by
  unfold positions
  refine Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq ?_)
  rw [List.length_map, List.length_range]

theorem estimate_near (c : Chain) (p : Pubkey) : results c p ≤ estimate c p ∧ estimate c p ≤ results c p + 8 := by
  have := sum_near (f := fun l => Exit.rawResult (marketAt c l.market) l) (g := fun l => about (marketAt c l.market) l)
    (by intro l; exact about_near (marketAt c l.market) l) (positions c p)
  have := at_most_8 c p
  unfold results estimate; omega

theorem index_is (l : Rec.Leg) (m : Rec.Market) : Keeper.indexOf l m = ((index m l.side).toNat : Int) := by
  unfold Keeper.indexOf index
  by_cases s : l.side = SIDE_LONG
  · rw [ite_eq_left ((side_long l).mpr (by simp [s])), ite_eq_left s]
  · rw [ite_eq_right (fun x => s (by simpa using (side_long l).mp x)), ite_eq_right s]

theorem unsettled_is {toBase58 : Pubkey → String} {c : Chain} {p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market}
    (read : HasRead toBase58 c p P markets) : Keeper.unsettled toBase58 P markets = some (estimate c p) := by
  unfold Keeper.unsettled estimate
  rw [read.legs, Awaitproof.Js.reduce_sum_int (g := fun l => about (marketAt c l.market) l)]
  · simp
  · intro l hl sum
    have scale : Keeper.COIN * Keeper.BPS = 10000000000 := rfl
    simp only [counted read hl, side_flat, index_is, scale, Option.bind_eq_bind, Option.bind_some]
    unfold about Awaitproof.Big.div
    by_cases h : l.side = SIDE_FLAT <;> simp [h]

/-! ### The order -/

def least (a b : At × Int) : Int := if a.2 < b.2 then -1 else if a.2 > b.2 then 1 else 0

theorem least_le (a b : At × Int) : least a b ≤ 0 ↔ a.2 ≤ b.2 := by unfold least; split <;> (try split) <;> omega

theorem least_consistent (l : List (At × Int)) : Awaitproof.Js.Consistent least l where
  self a _ := by unfold least; simp
  turned a _ b _ := by unfold least; split <;> split <;> (try split) <;> omega
  trans a _ b _ d _ ab bd := by rw [least_le] at *; omega

open Classical in
theorem refresh_matches : RefreshMatches := by
  intro toBase58 engine c pid dex portfolios markets ours sane read
  unfold Keeper.toRefresh
  rw [Awaitproof.Js.filter_eq (P := fun x => Behind toBase58 c ours x.key)]
  rotate_left
  · intro x hx
    have ⟨b, e, i⟩ := behind_is ours sane (read x hx).1 (read x hx).2
    refine ⟨decide (¬ (b = true)), by rw [e]; rfl, ?_⟩
    rw [decide_eq_true_iff, i, Classical.not_not]
  simp only [Option.bind_eq_bind, Option.bind_some]
  rw [Awaitproof.Js.map_eq (g := fun x => (x, estimate c x.key))]
  rotate_left
  · intro x hx; rw [unsettled_is (read x (List.mem_filter.mp hx).1).2]; rfl
  simp only [Option.bind_some]
  have same : ∀ cmp : At × Int → At × Int → Int, (∀ a b, cmp a b = least a b) → engine.sort cmp = engine.sort least := fun cmp h => by
    rw [show cmp = least from funext fun a => funext (h a)]
  rw [same _ fun a b => by unfold least; repeat' split <;> try omega]
  rw [Awaitproof.Js.map_eq (f := fun x : At × Int => some x.1) (g := fun x => x.1) fun _ _ => rfl]
  simp only [Option.bind_some]
  have ⟨perm, sorted⟩ := engine.sorts least _ (least_consistent ((portfolios.filter fun x => decide (Behind toBase58 c ours x.key)).map fun x => (x, estimate c x.key)))
  have back : ((engine.sort least ((portfolios.filter fun x => decide (Behind toBase58 c ours x.key)).map fun x => (x, estimate c x.key))).map (·.1)).Perm
      (portfolios.filter fun x => decide (Behind toBase58 c ours x.key)) := by
    have := perm.map (·.1); rw [List.map_map] at this; simpa [Function.comp_def] using this
  refine ⟨_, rfl, fun x => ?_, fun once => ?_, ?_⟩
  · exact back.mem_iff.trans (by simp)
  · exact (back.map _).nodup_iff.mpr ((List.filter_sublist.map _).nodup once)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem (fun {a b} ha hb le => ?_) sorted
    have ⟨x, _, ex⟩ := List.mem_map.mp (perm.mem_iff.mp ha)
    have ⟨y, _, ey⟩ := List.mem_map.mp (perm.mem_iff.mp hb)
    rw [least_le] at le; subst ex ey
    have := estimate_near c x.key; have := estimate_near c y.key
    dsimp only at le ⊢; omega

theorem empty_when_done : EmptyWhenDone := by
  intro toBase58 engine c pid dex portfolios markets ours sane read
  have ⟨answer, e, who, _⟩ := refresh_matches toBase58 engine c pid dex portfolios markets ours sane read
  rw [e]
  constructor
  · intro none_ x hx late
    have : answer = [] := by simpa using none_
    have := (who x).mpr ⟨hx, late⟩; simp_all
  · intro nobody
    rw [Option.some.injEq]
    exact List.eq_nil_iff_forall_not_mem.mpr fun x hx => nobody x ((who x).mp hx).1 ((who x).mp hx).2

end PercolatorTs
