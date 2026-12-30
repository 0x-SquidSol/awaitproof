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

end PercolatorTs
