import PercolatorTs.PortionsClaim
import PercolatorTs.PieceWorks
import PercolatorTs.AffordProof

/-! # The proof of `PortionsClaim.lean`: the careful amount works. The example where all are refused is in `PortionsGap.lean`. -/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash)

/-! ### The careful amount -/

theorem divUp_is (a : Nat) {d : Nat} (pos : 0 < d) : Keeper.divUp a d = some ↑(divUp a d) := by
  unfold Keeper.divUp
  rw [show ((a : Int) + d - 1) = ((a + d - 1 : Nat) : Int) by omega, Awaitproof.Big.div_pos (by omega)]
  unfold divUp
  by_cases z : a = 0
  · simp [z, Nat.div_eq_of_lt (show d - 1 < d by omega)]
  · rw [ite_eq_right (by omega)]; rfl

theorem divUp_to {a d : Int} {x y : Nat} (ha : a = x) (hd : d = y) (pos : 0 < y) : Keeper.divUp a d = some ↑(divUp x y) := by
  subst ha hd; exact divUp_is x pos

theorem divUp_pos {a d : Nat} (pos : 0 < d) (some_ : 0 < a) : 0 < divUp a d := Nat.pos_of_ne_zero fun e => by
  have := le_divUp_mul a pos
  rw [e] at this; omega

theorem ceil_is (a d : Nat) : Impl.ceilDiv a d = divUp a d := rfl
theorem margin_is (m : Rec.Market) (q : Nat) : Piece.marginOf (Percolator.Core.Proofs.TradeDone.termsOf m) q =
    max m.minMm.toNat (divUp (divUp (q * m.markPrice.toNat) 1000000 * m.imBps.toNat) 10000) := rfl

theorem divUp_mono {a b d : Nat} (pos : 0 < d) (h : a ≤ b) : divUp a d ≤ divUp b d :=
  (divUp_le pos).mpr (Nat.le_trans h (le_divUp_mul b pos))

-- Otherwise Lean works them out where it only has to compare.
attribute [local irreducible] divUp marketAt portfolioAt TakeoverText.positionAt

/-- The smallest piece on a side that wasn't cut, as the keeper has it. -/
def small (m : Rec.Market) : Nat :=
  max (divUp (divUp (m.minMm.toNat * 10000) m.mmBps.toNat * 1000000) m.markPrice.toNat)
    (divUp (divUp (6 * 10000) (m.mmBps.toNat - m.liqFeeBps.toNat) * 1000000) m.markPrice.toNat)

theorem smallest_is {m : Rec.Market} (price : 0 < m.markPrice.toNat) : Keeper.smallestPiece m false =
    some (if m.mmBps.toNat ≤ m.liqFeeBps.toNat then none else some ↑(small m)) := by
  unfold Keeper.smallestPiece Keeper.BPS Keeper.COIN Keeper.max
  by_cases c : m.mmBps.toNat ≤ m.liqFeeBps.toNat
  · rw [ite_eq_left (by omega), ite_eq_left c]
  · rw [ite_eq_right (by omega), ite_eq_right c]
    have e1 := divUp_to (a := m.minMm.toNat * 10000) (d := m.mmBps.toNat) (x := m.minMm.toNat * 10000) (by omega) rfl (by omega)
    have e2 := divUp_to (a := 6 * 10000) (d := m.mmBps.toNat - m.liqFeeBps.toNat) (x := 6 * 10000) (y := m.mmBps.toNat - m.liqFeeBps.toNat)
      (by omega) (by omega) (by omega)
    have e3 (n : Nat) := divUp_to (a := n * 1000000) (d := m.markPrice.toNat) (x := n * 1000000) (by omega) rfl price
    simp only [Bool.false_eq_true, ↓reduceIte, Option.bind_eq_bind, Option.bind_some, e1, e2, e3, small]
    congr 2
    split <;> omega

section
open Percolator.Core.Proofs.TakeoverWorks Percolator.Core.Proofs.Settle LeanSVM.Verify.Query

/-- The program's smallest piece is at most what the keeper works out, or 1. -/
theorem piece_le {t : Impl.TradeStep.Terms} {fee : UInt64} {s : Impl.Settle.Side} (price : 0 < t.mark.toNat)
    (more : ¬ t.mmBps.toNat ≤ fee.toNat) (uncut : s.units ≤ s.contracts) :
    ∃ n, (Impl.Takeover.smallestPiece t fee s).eval = .ok n ∧
      n.toNat ≤ max 1 (max (divUp (divUp (t.minMargin.toNat * 10000) t.mmBps.toNat * 1000000) t.mark.toNat)
        (divUp (divUp (6 * 10000) (t.mmBps.toNat - fee.toNat) * 1000000) t.mark.toNat)) := by
  obtain ⟨v1, h1⟩ := shareUp_always t.minMargin BPS_DEN t.mmBps
  obtain ⟨n1, h2⟩ := shareUp_always v1 POS_SCALE t.mark
  obtain ⟨v2, h3⟩ := shareUp_always 6 BPS_DEN (Impl.Settle.excess t.mmBps fee)
  obtain ⟨n2, h4⟩ := shareUp_always v2 POS_SCALE t.mark
  have x := excess_toNat t.mmBps fee
  have six : Impl.Takeover.rounding t.mark s = 6 := by unfold Impl.Takeover.rounding; rw [ite_eq_left uncut]
  refine ⟨Impl.Settle.greatest 1 (Impl.Settle.greatest n1 n2), ?_, ?_⟩
  · simp only [Impl.Takeover.smallestPiece, Impl.Takeover.enoughFor, Impl.Takeover.contractsFor, Scalar.eval_ok_bind, Scalar.eval_ok_pure, six]
    have add := Percolator.Core.Proofs.TradeWorks.add_works (a := 0) (b := 6) (by decide)
    rw [UInt64.zero_add] at add
    exact ⟨v1, h1, n1, h2, n2, ⟨6, add _, v2, h3, h4⟩, by rw [ite_eq_right fun le => more (UInt64.le_iff_toNat_le.mp le)]⟩
  · have b1 := shareUp_ok (by omega) h1
    have b2 := shareUp_ok price h2
    have b3 := shareUp_ok (by omega) h3
    have b4 := shareUp_ok price h4
    have ten : BPS_DEN.toNat = 10000 := rfl
    have million : POS_SCALE.toNat = 1000000 := rfl
    have six : (6 : UInt64).toNat = 6 := rfl
    have one : (1 : UInt64).toNat = 1 := rfl
    rw [ceil_is, ten] at b1 b3
    rw [ceil_is, million] at b2 b4
    rw [x, six] at b3
    have b1 := Nat.le_trans (Nat.le_of_eq b1) (Nat.min_le_right _ _)
    have b2 := Nat.le_trans (Nat.le_of_eq b2) (Nat.min_le_right _ _)
    have b3 := Nat.le_trans (Nat.le_of_eq b3) (Nat.min_le_right _ _)
    have b4 := Nat.le_trans (Nat.le_of_eq b4) (Nat.min_le_right _ _)
    have c1 := Nat.le_trans b2 (divUp_mono price (Nat.mul_le_mul_right 1000000 b1))
    have c2 := Nat.le_trans b4 (divUp_mono price (Nat.mul_le_mul_right 1000000 b3))
    rw [greatest_toNat, greatest_toNat, one]
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨Nat.le_trans c1 (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
      Nat.le_trans c2 (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩
end

/-- The same for a takeover. -/
theorem smallest_le {h : TakeoverText.Hit} (price : 0 < h.m.markPrice.toNat) (more : ¬ h.m.mmBps.toNat ≤ h.m.liqFeeBps.toNat)
    (uncut : sideUnits h.x h.m ≤ sideContracts h.x h.m) : h.smallest ≤ small h.m ∧ 0 < small h.m := by
  have pos : 0 < small h.m := by
    have a := divUp_pos (a := 6 * 10000) (d := h.m.mmBps.toNat - h.m.liqFeeBps.toNat) (by omega) (by omega)
    have := divUp_pos (a := divUp (6 * 10000) (h.m.mmBps.toNat - h.m.liqFeeBps.toNat) * 1000000) price (by omega)
    exact Nat.lt_of_lt_of_le this (Nat.le_max_right _ _)
  obtain ⟨n, runs, le⟩ := piece_le (t := h.terms) (fee := h.m.liqFeeBps) (s := h.side) price more uncut
  have e : h.smallest = n.toNat := Percolator.Core.Proofs.TakeoverDone.number_ok runs
  have le : n.toNat ≤ max 1 (small h.m) := le
  refine ⟨?_, pos⟩
  rw [e]; exact Nat.le_trans le (Nat.max_le.mpr ⟨pos, Nat.le_refl _⟩)

/-- With 6 of the smallest units left over, the margin of these contracts is there. -/
theorem margin_fits {money least q k price rate : Nat} (i : 0 < rate) (most : rate ≤ 10000) (more : least < money)
    (spare_ : 6 * 10000 * 1000000 ≤ k * (rate * price)) (le : q + k ≤ money * 10000 * 1000000 / (rate * price)) :
    max least (divUp (divUp (q * price) 1000000 * rate) 10000) ≤ money := by
  have all := Nat.le_trans (Nat.mul_le_mul_right (rate * price) le) (Nat.div_mul_le_self _ _)
  rw [Nat.add_mul] at all
  have value := divUp_mul_lt (q * price) (d := 1000000) (by omega)
  generalize divUp (q * price) 1000000 = v at *
  have value := Nat.mul_le_mul_right rate (Nat.le_of_lt value)
  have e1 : v * 1000000 * rate = v * rate * 1000000 := Nat.mul_right_comm ..
  have e2 : (q * price + 1000000) * rate = q * (rate * price) + 1000000 * rate := by rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm price]
  rw [e1, e2] at value
  have : divUp (v * rate) 10000 ≤ money := (divUp_le (by omega)).mpr (by omega)
  omega

/-- What `portions` gives on a side that wasn't cut. -/
theorem portions_uncut {n : Int} {l : Rec.Leg} {m : Rec.Market} {amounts : List Int} (rate : HasRate m)
    (uncut : sideUnits l m ≤ sideContracts l m) (is : Keeper.portions n l m = some amounts) {a : Int} (mem : a ∈ amounts) (less : a < n)
    (part : a ≠ Keeper.U64_MAX) : ¬ m.mmBps.toNat ≤ m.liqFeeBps.toNat ∧ (small m : Int) ≤ a ∧
      a ≤ n - ↑(divUp (6 * 10000 * 1000000) (m.imBps.toNat * m.markPrice.toNat)) ∧ a ≤ ↑(contracts l m) - 2 * ↑(small m) := by
  have ⟨price, i, _⟩ := rate
  have p : 0 < m.markPrice.toNat := Nat.pos_of_ne_zero fun h => price (UInt64.toNat_inj.mp h)
  have i : 0 < m.imBps.toNat := Nat.pos_of_ne_zero fun h => i (UInt64.toNat_inj.mp h)
  have uncut := UInt64.le_iff_toNat_le.mp uncut
  unfold Keeper.portions at is
  simp only [sides, contracts_match l m, Option.bind_eq_bind, Option.bind_some,
    show decide (((sideUnits l m).toNat : Int) > (sideContracts l m).toNat) = false from decide_eq_false (by omega), smallest_is p] at is
  by_cases c : m.mmBps.toNat ≤ m.liqFeeBps.toNat
  · simp only [c, ↓reduceIte, Option.some.injEq] at is
    subst is; exact absurd (List.mem_singleton.mp mem) part
  · have e := divUp_to (a := 6 * 10000 * 1000000) (d := m.imBps.toNat * m.markPrice.toNat) (x := 6 * 10000 * 1000000) (by omega)
      (Int.natCast_mul ..).symm (Nat.mul_pos i p)
    have least (x y : Int) : Keeper.min x y ≤ x ∧ Keeper.min x y ≤ y := by unfold Keeper.min; split <;> omega
    have least := least (n - ↑(divUp (6 * 10000 * 1000000) (m.imBps.toNat * m.markPrice.toNat))) (↑(contracts l m) - 2 * ↑(small m))
    simp only [c, Bool.false_eq_true, ↓reduceIte, Option.bind_some, Keeper.BPS, Keeper.COIN, Int.add_zero, e, Option.some.injEq] at is
    subst is
    generalize Keeper.min _ _ = careful at *
    simp only [List.mem_append, List.mem_singleton] at mem
    rcases mem with (rfl | mem) | mem
    · exact absurd rfl part
    · split at mem <;> simp only [List.mem_singleton, List.not_mem_nil] at mem
      exact absurd mem (Int.ne_of_lt less)
    · split at mem <;> simp only [List.mem_singleton, List.not_mem_nil] at mem
      rename_i enough
      exact ⟨c, mem ▸ enough, mem ▸ least⟩

theorem last_amount_works : LastAmountWorks := by
  intro r vault P n amounts sane covers distinct allowed uncut empty few full legs reads rate can is a mem less part
  have ⟨price, i, most⟩ := rate
  have p : 0 < r.hit.m.markPrice.toNat := Nat.pos_of_ne_zero fun h => price (UInt64.toNat_inj.mp h)
  have i : 0 < r.hit.m.imBps.toNat := Nat.pos_of_ne_zero fun h => i (UInt64.toNat_inj.mp h)
  have most : r.hit.m.imBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp most
  obtain ⟨more, s, m, h⟩ := portions_uncut rate uncut is mem less part
  obtain ⟨le, pos⟩ := smallest_le (h := r.hit) p more uncut
  have held : r.hit.held < 2 ^ 64 := by
    show contracts r.hit.x r.hit.m < _
    unfold contracts
    rw [ite_eq_left uncut]; exact UInt64.toNat_lt _
  have spare := spare_matches P
  rw [reads] at spare
  rw [spare, amount _ rate] at can
  have can := (Option.some.inj can).symm
  have h : a ≤ ↑r.hit.held - 2 * ↑(small r.hit.m) := h
  refine ⟨by omega, by omega, fun asks => ?_⟩
  have sizes : KeepsSizes r := by
    unfold KeepsSizes TakeoverText.Hit.qty
    by_cases c : r.hit.needed ≤ r.hit.asks.toNat
    · exact .inl (Nat.min_eq_right c)
    · right; rw [Nat.min_eq_left (by omega)]; omega
  refine Piece.works r vault sane covers distinct (allowed sizes) uncut ⟨empty, few, full, fun q hq => ?_⟩ legs
  by_cases c : cash r.taker.before - r.taker.before.totalIm.toNat ≤ r.hit.m.minMm.toNat
  · rw [ite_eq_left c] at can; omega
  rw [ite_eq_right c] at can
  have := margin_fits (q := q) (k := divUp (6 * 10000 * 1000000) (r.hit.m.imBps.toNat * r.hit.m.markPrice.toNat)) i most (Nat.lt_of_not_le c)
    (le_divUp_mul _ (Nat.mul_pos i p)) (by omega)
  rw [margin_is]; omega

end PercolatorTs
