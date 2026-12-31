import Percolator.Core.Proofs.TakeoverCallWorks
import PercolatorTs.TakeoverProof
import PercolatorTs.AffordClaim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash)

theorem spare_matches : SpareMatches := by
  intro P
  unfold Keeper.spare Keeper.max cash
  split <;> omega

/-! ### Rounding up -/

theorem divUp_le {x d y : Nat} (pos : 0 < d) : divUp x d ≤ y ↔ x ≤ y * d := by
  unfold divUp
  by_cases z : x = 0
  · simp [z]
  · rw [ite_eq_right (by omega), ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pos, Nat.succ_mul]; omega

theorem le_divUp_mul (x : Nat) {d : Nat} (pos : 0 < d) : x ≤ divUp x d * d := (divUp_le pos).mp (Nat.le_refl _)

theorem divUp_mul_lt (x : Nat) {d : Nat} (pos : 0 < d) : divUp x d * d < x + d := by
  unfold divUp
  by_cases z : x = 0
  · simp [z, pos]
  · rw [ite_eq_right (by omega)]; have := Nat.div_mul_le_self (x + d - 1) d; omega

/-! ### The amount -/

/-- What the answer is, in numbers without a sign. -/
theorem amount_of (money : Nat) {m : Rec.Market} (price : m.markPrice ≠ 0) (im : m.imBps ≠ 0) : Keeper.affordable money m =
    some ↑(if money ≤ m.minMm.toNat then 0 else money * 10000 * 1000000 / (m.imBps.toNat * m.markPrice.toNat)) := by
  have p : m.markPrice.toNat ≠ 0 := fun h => price (UInt64.toNat_inj.mp h)
  have i : m.imBps.toNat ≠ 0 := fun h => im (UInt64.toNat_inj.mp h)
  unfold Keeper.affordable Keeper.BPS Keeper.COIN
  by_cases c : money ≤ m.minMm.toNat
  · rw [ite_eq_left (by omega), ite_eq_left c]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right c]
    have e : (money : Int) * 10000 * 1000000 = ((money * 10000 * 1000000 : Nat) : Int) := by omega
    -- in whichever order the two are multiplied
    have turn : (m.markPrice.toNat : Int) * m.imBps.toNat = m.imBps.toNat * m.markPrice.toNat := Int.mul_comm ..
    try rw [turn]
    rw [e, ← Int.natCast_mul, Awaitproof.Big.div_pos (Nat.mul_ne_zero i p)]; rfl
theorem amount (money : Nat) {m : Rec.Market} (rate : HasRate m) : Keeper.affordable money m =
    some ↑(if money ≤ m.minMm.toNat then 0 else money * 10000 * 1000000 / (m.imBps.toNat * m.markPrice.toNat)) := amount_of money rate.1 rate.2.1

theorem nothing_without : NothingWithout := by
  intro money m none_
  unfold Keeper.affordable
  rw [ite_eq_left]
  rcases none_ with h | h
  · simp [h]
  · simp [h]

theorem at_most {money n bps price : Nat} (i : 0 < bps) (p : 0 < price) :
    n ≤ money * 10000 * 1000000 / (bps * price) ↔ n * price * bps ≤ money * 10000 * 1000000 := by
  rw [Nat.le_div_iff_mul_le (Nat.mul_pos i p), Nat.mul_comm bps, ← Nat.mul_assoc]

theorem never_too_few : NeverTooFew := by
  intro money m l rate more covers
  have ⟨price, i, _⟩ := rate
  have p : 0 < m.markPrice.toNat := Nat.pos_of_ne_zero fun h => price (UInt64.toNat_inj.mp h)
  have i : 0 < m.imBps.toNat := Nat.pos_of_ne_zero fun h => i (UInt64.toNat_inj.mp h)
  refine ⟨_, amount money rate, ?_⟩
  rw [ite_eq_right (by omega), at_most i p]
  by_cases z : l.rawBasis = 0
  · have : contractsUp l m = 0 := by unfold contractsUp divUp; simp [z]
    simp [this]
  · unfold im marginNeeded at covers
    simp only [z, ite_false, coin, full] at covers
    generalize contractsUp l m = n at *
    have value := le_divUp_mul (n * m.markPrice.toNat) (d := 1000000) (by omega)
    generalize divUp (n * m.markPrice.toNat) 1000000 = v at *
    have share : v * m.imBps.toNat ≤ money * 10000 := (divUp_le (by omega)).mp (by omega)
    exact Nat.le_trans (Nat.mul_le_mul_right m.imBps.toNat value)
      (Nat.le_trans (Nat.le_of_eq (Nat.mul_right_comm ..)) (Nat.mul_le_mul_right 1000000 share))

theorem hardly_too_many : HardlyTooMany := by
  intro money m rate
  have ⟨price, i, most⟩ := rate
  have p : 0 < m.markPrice.toNat := Nat.pos_of_ne_zero fun h => price (UInt64.toNat_inj.mp h)
  have i : 0 < m.imBps.toNat := Nat.pos_of_ne_zero fun h => i (UInt64.toNat_inj.mp h)
  have most : m.imBps.toNat ≤ 10000 := UInt64.le_iff_toNat_le.mp most
  refine ⟨_, amount money rate, fun l some_ le => ?_⟩
  by_cases c : money ≤ m.minMm.toNat
  · rw [ite_eq_left c] at le; omega
  rw [ite_eq_right c, at_most i p] at le
  have im_is : im l m ≤ max (divUp (divUp (contractsUp l m * m.markPrice.toNat) 1000000 * m.imBps.toNat) 10000 + cushion l m) m.minMm.toNat := by
    unfold im marginNeeded cushion
    simp only [coin, full]
    split <;> omega
  generalize cushion l m = extra at *
  generalize contractsUp l m = n at *
  have value := divUp_mul_lt (n * m.markPrice.toNat) (d := 1000000) (by omega)
  generalize divUp (n * m.markPrice.toNat) 1000000 = v at *
  have less : v * m.imBps.toNat < money * 10000 + m.imBps.toNat := by
    have := Nat.mul_lt_mul_of_pos_right value i
    rw [Nat.mul_right_comm, Nat.add_mul] at this
    omega
  have one : divUp (v * m.imBps.toNat) 10000 ≤ money + 1 := (divUp_le (by omega)).mpr (by omega)
  refine ⟨by omega, fun divides => ?_⟩
  rw [full] at divides
  -- both sides are multiples of the rate, so less than one more is no more
  have ⟨k, e⟩ := Nat.dvd_of_mod_eq_zero divides
  have e : money * 10000 = money * k * m.imBps.toNat := by rw [e, Nat.mul_assoc, Nat.mul_comm k]
  have : v * m.imBps.toNat ≤ money * 10000 := by
    rw [e] at less ⊢
    rw [← Nat.succ_mul] at less
    exact Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp (Nat.lt_of_mul_lt_mul_right less))
  have := (divUp_le (x := v * m.imBps.toNat) (d := 10000) (by omega)).mpr this
  omega

theorem fits : Fits := by
  refine ⟨fun money m rate more => ⟨_, amount money rate, ?_⟩, fun m price rate low => ?_, by decide⟩
  · have ⟨price, i, _⟩ := rate
    have p : 0 < m.markPrice.toNat := Nat.pos_of_ne_zero fun h => price (UInt64.toNat_inj.mp h)
    have i : 0 < m.imBps.toNat := Nat.pos_of_ne_zero fun h => i (UInt64.toNat_inj.mp h)
    rw [ite_eq_right (by omega), Nat.div_lt_iff_lt_mul (Nat.mul_pos i p)]
    omega
  · have e := amount (10 ^ 12) (m := m) ⟨by rw [price]; decide, by rw [rate]; decide, by rw [rate]; decide⟩
    rw [ite_eq_right (by omega), price, rate] at e
    exact e

/-! ### The call -/

/-- A position of a portfolio has units only if its side has at least as many. -/
theorem side_has {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) {l : Rec.Leg} (hl : l ∈ positions c p) :
    l.rawBasis.toNat ≤ (sideUnits l (marketAt c l.market)).toNat := by
  have ⟨sums, places, _⟩ := sane
  have ⟨_, _, _, each⟩ := places p own
  have ⟨mkt, _, _, side, flat, _⟩ := each l hl
  have ⟨long, short, _⟩ := sums [p] (by simp) (by simpa using own) l.market mkt
  rcases side with s | s | s
  · simp [flat.mp s]
  · have := held hl (units SIDE_LONG)
    simp only [units, s, ite_true] at this
    simp only [sideUnits, s, beq_self_eq_true, ite_true]; exact Nat.le_trans this long
  · have := held hl (units SIDE_SHORT)
    simp only [units, s, ite_true] at this
    have n : (SIDE_SHORT == SIDE_LONG) = false := by decide
    simp only [sideUnits, s, n, Bool.false_eq_true, ite_false]; exact Nat.le_trans this short

theorem contracts_le_up {l : Rec.Leg} {m : Rec.Market} (h : l.rawBasis.toNat ≤ (sideUnits l m).toNat) : contracts l m ≤ contractsUp l m := by
  unfold contracts contractsUp
  simp only [UInt64.le_iff_toNat_le]
  generalize (sideUnits l m).toNat = units at *
  generalize (sideContracts l m).toNat = all at *
  by_cases z : units = 0
  · simp only [z, Nat.zero_le, ite_true]; omega
  · simp only [z, ite_false]
    split
    · exact Nat.le_refl _
    · have up := le_divUp_mul (l.rawBasis.toNat * all) (d := units) (by omega)
      rw [Nat.mul_comm _ units] at up
      exact Nat.div_le_of_le_mul up

/-- A flat place has no contracts. -/
theorem flat_has_none (r : Call) (sane : Sane r.c r.pid r.dex.key) (own : PortfolioOf r.c r.pid r.dex.key r.loser.key)
    (flat : r.hit.x.side = SIDE_FLAT) : r.hit.held = 0 := by
  have none_ : r.hit.x.rawBasis = 0 := by
    have e : r.hit.x = ((positions r.c r.loser.key).filter (·.market = r.hit.market)).headD noPosition := rfl
    rw [e] at flat ⊢
    cases h : (positions r.c r.loser.key).filter (·.market = r.hit.market) with
    | nil => rfl
    | cons l rest =>
      rw [h] at flat
      have := (List.mem_filter.mp (h ▸ List.mem_cons_self : l ∈ (positions r.c r.loser.key).filter (·.market = r.hit.market))).1
      have ⟨_, places, _⟩ := sane
      have ⟨_, _, _, each⟩ := places _ own
      exact (each l this).2.2.2.2.1.mp flat
  show contracts r.hit.x r.hit.m = 0
  unfold contracts; simp [none_]

/-- Money for the initial margin of the position that is asked for is money for all its contracts. -/
theorem held_le (r : Call) (sane : Sane r.c r.pid r.dex.key) (own : PortfolioOf r.c r.pid r.dex.key r.loser.key) (current : UpToDate r.c r.loser.key)
    {money : Nat} (rate : HasRate r.hit.m) (more : r.hit.m.minMm.toNat < money) (covers : r.hit.x.cachedIm.toNat ≤ money) :
    ∃ a : Nat, Keeper.affordable money r.hit.m = some ↑a ∧ r.hit.held ≤ a := by
  by_cases flat : r.hit.x.side = SIDE_FLAT
  · exact ⟨_, amount money rate, by rw [flat_has_none r sane own flat]; exact Nat.zero_le _⟩
  · have ⟨mem, same⟩ := hit_is r flat
    have m : r.hit.m = marketAt r.c r.hit.x.market := by rw [same]; rfl
    have needs := (current.1 _ mem flat).2.2
    rw [← m] at needs
    have ⟨a, e, le⟩ := never_too_few money r.hit.m r.hit.x rate more (by rw [← needs]; exact covers)
    exact ⟨a, e, Nat.le_trans (contracts_le_up (by rw [m]; exact side_has sane own mem)) le⟩

theorem needed_le (r : Call) : r.hit.needed ≤ r.hit.held := by
  unfold TakeoverText.Hit.needed; dsimp only; split <;> omega

theorem ready_taker_succeeds : ReadyTakerSucceeds := by
  intro r vault P sane covers distinct own current allowed ready few reads rate more
  have ⟨_, _, _, money⟩ := ready
  have spare := spare_matches P
  rw [reads] at spare
  rw [spare] at more ⊢
  have ⟨a, e, le⟩ := held_le r sane own current (money := cash r.taker.before - r.taker.before.totalIm.toNat) rate (by omega) (by omega)
  refine ⟨a, e, fun asks => ?_⟩
  have all : r.hit.qty = r.hit.needed := by
    have := needed_le r
    unfold TakeoverText.Hit.qty; omega
  exact ⟨Percolator.Core.Proofs.TakeoverCalls.works r vault sane covers distinct (allowed all) ready few, all⟩

/-- A long side with `n` contracts, not cut, all of them one position. -/
def onlyOne (n price rate least : UInt64) : Rec.Market × Rec.Leg :=
  ({ (default : Rec.Market) with markPrice := price, imBps := rate, minMm := least, oiLong := n, rawBasisLong := n },
   { noPosition with side := SIDE_LONG, rawBasis := n })

theorem edges : Edges := by
  constructor
  · -- the smallest part of a coin at 100 dollars, where the least margin is a dollar
    let x := onlyOne 1 100_000_000 500 1_000_000
    exact ⟨x.1, x.2, 1_000_000, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩
  · -- a dollar carries 333 coins at 10 cents with a margin of 3%, and their margin is a dollar and one millionth
    let x := onlyOne 333_333_333 100_000 300 500_000
    exact ⟨x.1, x.2, 1_000_000, ⟨by decide, by decide, by decide⟩, by decide, by decide, by decide⟩

end PercolatorTs
