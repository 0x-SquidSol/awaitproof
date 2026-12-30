import PercolatorTs.Claim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-! ### The small functions -/

theorem divUp_same {a d : Nat} (h : d ≠ 0) : Keeper.divUp a d = some ↑(divUp a d) := by
  unfold Keeper.divUp divUp
  have e : (a : Int) + d - 1 = ((a + d - 1 : Nat) : Int) := by omega
  rw [e, Awaitproof.Big.div_pos h]
  by_cases z : a = 0
  · subst z
    have : (0 + d - 1) / d = 0 := Nat.div_eq_of_lt (by omega)
    rw [this, ite_eq_left (Or.inl rfl)]; rfl
  · rw [ite_eq_right (by simp [z, h])]; rfl

theorem max_same (a b : Nat) : Keeper.max a b = ↑(max a b) := by unfold Keeper.max; split <;> omega
theorem min_same (a b : Nat) : Keeper.min a b = ↑(min a b) := by unfold Keeper.min; split <;> omega

theorem side_long (l : Rec.Leg) : ((l.side.toNat : Int) = Keeper.LONG) ↔ (l.side == SIDE_LONG) = true := by
  have : SIDE_LONG.toNat = 1 := rfl
  rw [beq_iff_eq, ← UInt8.toNat_inj, this]; unfold Keeper.LONG; omega
theorem active (m : Rec.Market) : ((m.status.toNat : Int) ≠ Keeper.ACTIVE) ↔ m.status ≠ STATUS_ACTIVE := by
  have : STATUS_ACTIVE.toNat = 0 := rfl
  rw [Ne, Ne, ← UInt8.toNat_inj, this]; unfold Keeper.ACTIVE; omega

theorem coin : POS_SCALE.toNat = 1000000 := rfl
theorem full : BPS_DEN.toNat = 10000 := rfl
theorem d1 (a : Nat) : Keeper.divUp a Keeper.COIN = some ↑(divUp a 1000000) := divUp_same (d := 1000000) (by omega)
theorem d2 (a : Nat) : Keeper.divUp a Keeper.BPS = some ↑(divUp a 10000) := divUp_same (d := 10000) (by omega)
theorem lend (a : Nat) : Awaitproof.Big.div a Keeper.BPS = some ↑(a / 10000) := Awaitproof.Big.div_pos (b := 10000) (by omega)

/-! ### One position -/

theorem margin (l : Rec.Leg) (m : Rec.Market) (bps : UInt64) (h : l.rawBasis.toNat ≤ (sideUnits l m).toNat) :
    Keeper.marginNeeded l m bps.toNat = some ↑(marginNeeded l m bps) := by
  have pair : (if ((l.side.toNat : Int) = Keeper.LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int))
      else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int))) = (((sideContracts l m).toNat : Int), ((sideUnits l m).toNat : Int)) := by
    unfold sideContracts sideUnits; by_cases s : (l.side == SIDE_LONG) = true
    · rw [ite_eq_left ((side_long l).mpr s), ite_eq_left s, ite_eq_left s]
    · rw [ite_eq_right (fun x => s ((side_long l).mp x)), ite_eq_right s, ite_eq_right s]
  have zero : l.rawBasis = 0 ↔ l.rawBasis.toNat = 0 := by rw [← UInt64.toNat_inj]; rfl
  have le : sideUnits l m ≤ sideContracts l m ↔ (sideUnits l m).toNat ≤ (sideContracts l m).toNat := UInt64.le_iff_toNat_le
  unfold Keeper.marginNeeded marginNeeded contractsUp
  -- the size of the cushion's step as a name: written out, Lean counts to it
  obtain ⟨step, hs⟩ : ∃ t : Nat, t = 2000000 := ⟨_, rfl⟩
  have step' : (2000000 : Int) = step := by omega
  have s0 : step ≠ 0 := by omega
  simp only [pair, zero, le, coin, full, step', ← hs]
  clear hs step'
  generalize (sideUnits l m).toNat = units at *
  generalize (sideContracts l m).toNat = all at *
  by_cases r : l.rawBasis.toNat = 0
  · simp [r]
  · have u : units ≠ 0 := by omega
    have r' : ¬ (l.rawBasis.toNat : Int) = 0 := by omega
    by_cases k : units ≤ all
    · have k' : ¬ (units : Int) > all := by omega
      simp only [r, r', u, k, k', ite_false, ite_true, decide_false, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, ← Int.natCast_mul, d1, d2, max_same, Int.add_zero, Nat.add_zero]
    · have k' : (units : Int) > all := by omega
      simp only [r, r', u, k, k', ite_false, ite_true, decide_true, Option.bind_eq_bind, Option.bind_some, ← Int.natCast_mul, divUp_same u, divUp_same s0, d1, d2, ← Int.natCast_add, max_same]

theorem pays_rest {owed pool ins lent may gain : Nat} (h : gain ≤ owed) :
    (if (owed : Int) ≤ pool + Keeper.min ins (Keeper.max (may - lent) 0) then (gain : Int) else Keeper.max (pool - (owed - gain)) 0) =
      ↑(if owed ≤ pool + min ins (may - lent) then gain else pool - (owed - gain)) := by
  have lends : Keeper.max ((may : Int) - lent) 0 = ↑(may - lent) := by unfold Keeper.max; split <;> omega
  have left : Keeper.max ((pool : Int) - (owed - gain)) 0 = ↑(pool - (owed - gain)) := by unfold Keeper.max; split <;> omega
  rw [lends, left, min_same]
  by_cases c : owed ≤ pool + min ins (may - lent)
  · rw [ite_eq_left (by omega), ite_eq_left c]
  · rw [ite_eq_right (by omega), ite_eq_right c]

theorem pays (m : Rec.Market) (gain : Nat) (h : gain ≤ m.totalPosPnl.toNat) :
    Keeper.payable m gain = some ↑(payable m m.totalPosPnl.toNat gain) := by
  have top : Keeper.U64_MAX = ((most : Nat) : Int) := by decide
  unfold Keeper.payable payable funds
  simp only [active, full, top, ← Int.natCast_add, min_same, ← Int.natCast_mul, lend, Option.bind_eq_bind, Option.bind_some]
  by_cases s : m.status = STATUS_ACTIVE
  · simp only [s, ne_eq, not_true_eq_false, ite_false, Option.some.injEq]
    exact pays_rest h
  · simp [s]

/-! ### Every position, from `Sane` -/

theorem le_sum {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih => simp only [List.sum_cons]; cases h with | head => omega | tail _ h => have := ih h; omega

theorem held {c : Chain} {p : Pubkey} {l : Rec.Leg} (h : l ∈ positions c p) (f : Rec.Leg → Nat) : f l ≤ heldIn c [p] l.market f := by
  unfold heldIn
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  exact le_sum (List.mem_map_of_mem (List.mem_filter.mpr ⟨h, by simp⟩))

theorem margin_matches : MarginMatches := by
  intro c pid dex p sane own l hl bps
  have ⟨sums, places, _⟩ := sane
  have ⟨_, _, _, each⟩ := places p own
  have ⟨mkt, _, _, side, flat, _⟩ := each l hl
  have ⟨long, short, _⟩ := sums [p] (by simp) (by simpa using own) l.market mkt
  apply margin
  rcases side with s | s | s
  · have : l.rawBasis = 0 := flat.mp s
    simp [this]
  · have := held hl (units SIDE_LONG)
    simp only [units, s, ite_true] at this
    simp only [sideUnits, s, beq_self_eq_true, ite_true]; exact Nat.le_trans this long
  · have := held hl (units SIDE_SHORT)
    simp only [units, s, ite_true] at this
    have n : (SIDE_SHORT == SIDE_LONG) = false := by decide
    simp only [sideUnits, s, n, Bool.false_eq_true, ite_false]; exact Nat.le_trans this short

theorem payable_matches : PayableMatches := by
  intro c pid dex p sane own l hl
  have ⟨sums, places, _⟩ := sane
  have ⟨_, _, _, each⟩ := places p own
  have ⟨_, _, gains, _⟩ := sums [p] (by simp) (by simpa using own) l.market (each l hl).1
  exact pays _ _ (Nat.le_trans (held hl (·.posPnl.toNat)) gains)

/-! ### The decision -/

theorem side_flat (l : Rec.Leg) : ((l.side.toNat : Int) = Keeper.FLAT) ↔ l.side = SIDE_FLAT := by
  have : SIDE_FLAT.toNat = 0 := rfl
  rw [← UInt8.toNat_inj, this]; unfold Keeper.FLAT; omega

theorem index_same (l : Rec.Leg) (m : Rec.Market) : Keeper.indexOf l m = ↑(index m l.side).toNat := by
  unfold Keeper.indexOf index
  by_cases s : l.side = SIDE_LONG
  · rw [ite_eq_left ((side_long l).mpr (by simp [s])), ite_eq_left s]
  · rw [ite_eq_right (fun x => s (by simpa using (side_long l).mp x)), ite_eq_right s]

theorem eq64 (a b : UInt64) : ((a.toNat : Int) = b.toNat) ↔ a = b := by rw [← UInt64.toNat_inj]; omega
theorem le64 (a b : UInt64) : ((a.toNat : Int) ≤ b.toNat) ↔ a ≤ b := by rw [UInt64.le_iff_toNat_le]; omega
theorem zero64 (a : UInt64) : ((a.toNat : Int) = 0) ↔ a = 0 := by rw [← UInt64.toNat_inj]; simp

theorem gives_back {α : Type} (x : Option α) : (x >>= fun v => some v) = x := by cases x <;> rfl

theorem ours_match {toBase58 : Pubkey → String} {c : Chain} {pid dex p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market} (ours : Option (String → Bool))
    (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) (read : HasRead toBase58 c p P markets) :
    ∃ answer, Keeper.isUpToDate toBase58 P markets ours = some answer ∧
      (answer = true ↔ ∀ l ∈ positions c p, (∀ o, ours = some o → o (toBase58 l.market) = true) → Current c p l) := by
  have capital : P.capital = (portfolioAt c p).capital := congrArg Rec.Portfolio.capital read.header
  unfold Keeper.isUpToDate
  rw [read.legs]
  rw [gives_back]
  refine Awaitproof.Js.every_iff fun l hl => ?_
  have market : Keeper.marketOf toBase58 markets l = some (marketAt c l.market) := by unfold Keeper.marketOf; rw [read.markets l hl]
  have needed := margin_matches c pid dex p sane own l hl
  have paid := payable_matches c pid dex p sane own l hl
  simp only [market, needed, paid, index_same, side_flat, eq64, le64, capital, zero64, Option.bind_eq_bind, Option.bind_some, gives_back]
  unfold Current mm im
  simp only [Int.natCast_inj, Int.natCast_eq_zero]
  generalize payable (marketAt c l.market) (marketAt c l.market).totalPosPnl.toNat l.posPnl.toNat = pays
  generalize marginNeeded l (marketAt c l.market) (marketAt c l.market).mmBps = keeps
  generalize marginNeeded l (marketAt c l.market) (marketAt c l.market).imBps = opens
  cases ours with
  | none => by_cases f : l.side = SIDE_FLAT <;> by_cases e : l.entryK = index (marketAt c l.market) l.side <;> by_cases h1 : l.cachedMm.toNat = keeps <;> by_cases h2 : l.cachedIm.toNat = opens <;> by_cases h3 : pays = 0 <;> simp [f, e, h1, h2, h3] <;>
      -- only where the code asks in another order
      by_cases h4 : l.lockedMm ≤ l.cachedMm <;> simp [h4] <;> by_cases h5 : (portfolioAt c p).capital = 0 <;> simp [h5] <;> by_cases h6 : l.lockedMm = l.cachedMm <;> simp [h6]
  | some o =>
    cases mine : o (toBase58 l.market) with
    | false => exact ⟨true, by simp [mine], by simp [mine]⟩
    | true => by_cases f : l.side = SIDE_FLAT <;> by_cases e : l.entryK = index (marketAt c l.market) l.side <;> by_cases h1 : l.cachedMm.toNat = keeps <;> by_cases h2 : l.cachedIm.toNat = opens <;> by_cases h3 : pays = 0 <;> simp [f, e, h1, h2, h3, mine] <;>
      by_cases h4 : l.lockedMm ≤ l.cachedMm <;> simp [h4] <;> by_cases h5 : (portfolioAt c p).capital = 0 <;> simp [h5] <;> by_cases h6 : l.lockedMm = l.cachedMm <;> simp [h6]

/-- `UpToDate` is `Current` for every position: it asks about the capital once, and `isUpToDate` at each position. -/
theorem up_to_date_iff {c : Chain} {p : Pubkey} : UpToDate c p ↔ ∀ l ∈ positions c p, Current c p l := by
  constructor
  · intro ⟨settled, pays, full⟩ l hl
    exact ⟨settled l hl, (pays l hl).1, (pays l hl).2, full.imp id fun f => f l hl⟩
  · intro all
    refine ⟨fun l hl => (all l hl).1, fun l hl => ⟨(all l hl).2.1, (all l hl).2.2.1⟩, ?_⟩
    by_cases z : (portfolioAt c p).capital = 0
    · exact .inl z
    · exact .inr fun l hl => (all l hl).2.2.2.resolve_left z

theorem up_to_date_matches : UpToDateMatches := by
  intro toBase58 c pid dex p P markets sane own read
  have ⟨answer, e, i⟩ := ours_match none sane own read
  exact ⟨answer, e, by rw [i, up_to_date_iff]; exact ⟨fun h l hl => h l hl (by simp), fun h l hl _ => h l hl⟩⟩

theorem ours_matches : OursMatches := by
  intro toBase58 c pid dex p P markets ours sane own read
  have ⟨answer, e, i⟩ := ours_match (some ours) sane own read
  exact ⟨answer, e, by rw [i]; exact ⟨fun h l hl o => h l hl (by simpa using o), fun h l hl o => h l hl (o ours rfl)⟩⟩

end PercolatorTs
