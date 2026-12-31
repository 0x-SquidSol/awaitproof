import Percolator.Core.Proofs.TakeoverCallWorks
import Percolator.Core.Proofs.TakeoverHand

/-!
# A part of a position can be taken over by whoever has the money for that part

`percolator-lean` proves that a takeover succeeds if the taker has the money for the *whole* position (`Takeover.Works`). Here the
same is proved for a part, on a side that wasn't cut: the money for the margin of the contracts that are asked for is enough. The
three proofs follow `nobody_is_blocked`, `neverRefused` and `works` there (Apache-2.0), with that one thing changed.
-/
set_option autoImplicit false

namespace PercolatorTs.Piece
section
open LeanSVM.Verify.Query LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128 Percolator
open Percolator.Core.Impl.Settle (Side)
open Percolator.Core.Impl.TradeStep (Terms)
open Percolator.Core.Impl.TradeMoney (Split split)
open Percolator.Core.Impl.TradeFill (Book Position Purse Tally Order fill fillTaker pick topUp)
open Percolator.Core.Impl.TradeSides Percolator.Core.Impl.TradeBook Percolator.Core.Impl.Takeover
open Percolator.Core.Proofs.Settle Percolator.Core.Proofs.TradeWorks Percolator.Core.Proofs.TradeFill
open Percolator.Core.Proofs.Takeover Percolator.Core.Proofs.TakeoverPiece Percolator.Core.Proofs.TakeoverWorks
open Percolator.Core.Proofs.TakeoverFill
open Percolator.Core.Proofs.TradeReduces (InLimits asTrader Contains bookBoth_works worth_works)

open Percolator.Core Percolator.Core.Proofs Percolator.Core.Proofs.TakeoverRuns

/-- The initial margin of `n` contracts on a side that wasn't cut. -/
def marginOf (t : Terms) (n : Nat) : Nat :=
  max t.minMargin.toNat (ceilDiv (ceilDiv (n * t.mark.toNat) POS_SCALE.toNat * t.imBps.toNat) BPS_DEN.toNat)

theorem margin_uncut {t : Terms} {qty held took added : UInt64} {m m' : Book} {x y' x' : Position} {k : UInt64} {tx ty : Tally} {s' : Side}
    (le1 : (sideAt m x).contracts.toNat ≤ (sideAt m x).units.toNat) (uncut : (sideAt m x).units ≤ (sideAt m x).contracts)
    (w : held.toNat = TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat (x.long + x.short).toNat)
    (part : (x.long + x.short).toNat ≤ (sideAt m x).units.toNat) (some : 0 < qty) (le : qty ≤ held)
    (H : TakeoverHand.Handed t m m' x ⟨0, 0, k, 0, 0, 0, 0⟩ x' y' tx ty qty held s' took added) :
    y'.im.toNat ≤ marginOf t qty.toNat := by
  have same : (sideAt m x).units = (sideAt m x).contracts := UInt64.toNat_inj.mp (Nat.le_antisymm (UInt64.le_iff_toNat_le.mp uncut) le1)
  have all : held = x.long + x.short := UInt64.toNat_inj.mp (by
    rw [w, same]; unfold TradeSides.worth; simp)
  have le' := UInt64.le_iff_toNat_le.mp le
  have some' := UInt64.lt_iff_toNat_lt.mp some
  -- as many units go as contracts, and as many come
  have moved := H.moved
  simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at moved
  obtain ⟨added, h1, took, h2, c, h3, u, h4, _, -, rfl, rfl, rfl⟩ := moved
  rw [Scalar.eval_ite] at h1 h2
  simp only [same, or_true, decide_true, ↓reduceIte] at h1
  obtain rfl := Except.ok.inj h1
  have pos : (sideAt m x).contracts.toNat ≠ 0 := by
    rw [all] at le'; rw [same] at part; rw [show (0 : UInt64).toNat = 0 from rfl] at some'; omega
  have off : took = qty := by
    by_cases e : qty = held
    · simp only [e, decide_true, ↓reduceIte] at h2
      rw [e, all]; exact (Except.ok.inj h2).symm
    · simp only [e, decide_false, Bool.false_eq_true, ↓reduceIte, same] at h2
      refine UInt64.toNat_inj.mp ((mulDivCeil_exact h2).2.2.1.trans ?_)
      have := Nat.div_eq_of_lt_le (m := qty.toNat * (sideAt m x).contracts.toNat + (sideAt m x).contracts.toNat - 1)
        (n := (sideAt m x).contracts.toNat) (k := qty.toNat) (by omega) (by rw [Nat.succ_mul]; omega)
      first | exact this | (rw [← ceilDiv_eq] at this; exact this) | simpa using this
  subst off
  have e3 := (checkedAdd_exact h3).2.1
  have e4 := (checkedAdd_exact h4).2.1
  have flat : took ≠ 0 := TakeoverHand.nonzero some
  -- so the side is uncut afterwards
  have after (z : Side) (e : z.contracts = c ∧ z.units = u) : marginNat t.toTerms z took t.imBps ≤ marginOf t took.toNat := by
    unfold marginNat contractsNat marginOf
    rw [e.1, e.2, e3, e4, same]
    simp only [flat, UInt64.le_refl, ↓reduceIte, Nat.add_zero]
    exact Nat.le_refl _
  have im := (H.placed y' (by simp)).2.2
  have sides := H.sides
  rw [im]
  split at sides
  · obtain ⟨a, -, -, -, b, d⟩ := sides
    rw [b, d, UInt64.zero_add, UInt64.add_zero]
    refine after _ ?_
    simp only [sideOf, pick_eq, flat, ↓reduceIte, a, and_self]
  · obtain ⟨a, -, -, -, b, d⟩ := sides
    rw [b, d]
    simp only [UInt64.zero_add]
    refine after _ ?_
    simp only [sideOf, pick_eq, ↓reduceIte, a, and_self]

/-- **A part is not refused**, if the taker has the money for the margin of what is asked for. -/
theorem piece_is_taken {t : Terms} {feeBps asks gains other k : UInt64} {m : Book} {x : Position} {p q : Purse}
    (limits : InLimits t m) (uncut : (sideAt m x).units ≤ (sideAt m x).contracts) (mark : 0 < t.mark) (rate : feeBps.toNat ≤ 10 ^ 4)
    (one : (x.long = 0) ≠ (x.short = 0)) (part : x.long + x.short ≤ (sideAt m x).units) (hx : UpToDate t m x)
    (px : Contains p x)
    (contract : 0 < TradeSides.worth (sideAt m x).units.toNat (sideAt m x).contracts.toNat (x.long + x.short).toNat)
    (can : (Impl.Takeover.allowed p x gains).eval = .ok true)
    (fair : let s : Side := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩
      ∀ held smallest need, (Impl.TradeFill.worth s (x.long + x.short)).eval = .ok held →
        (smallestPiece t feeBps s).eval = .ok smallest →
        (needed t feeBps s held (x.mm - x.lock) smallest).eval = .ok need →
        ∃ qty, (taken held asks need smallest).eval = .ok qty)
    (fresh : q.sum = ⟨0, 0, 0, 0, false⟩) (full : q.locked = q.allMm)
    (sums : q.allMm.toNat ≤ q.allIm.toNat ∧ q.allIm.toNat ≤ 2 ^ 62)
    (afford : ∀ qty : UInt64, qty.toNat ≤ asks.toNat →
      q.allIm.toNat + marginOf t qty.toNat ≤ q.free.toNat + q.locked.toNat)
    (money : m.pool.insurance.toNat + m.pool.cash.toNat + p.free.toNat + p.locked.toNat + q.free.toNat +
      q.locked.toNat < 2 ^ 64) (legs : 1 ≤ m.openLegs.toNat ∧ m.openLegs.toNat < 2 ^ 63) :
    ∃ r, (takeOver t feeBps asks gains true other m x ⟨0, 0, k, 0, 0, 0, 0⟩ p q).eval = .ok r := by
  have z : (0 : UInt64).toNat = 0 := rfl
  have sides : InLimits t m → (sideAt m x).contracts.toNat ≤ (sideAt m x).units.toNat ∧
      (sideAt m x).units ≤ MAX_RAW ∧ (sideAt m x).contracts.toNat ≤ 10 ^ 13 ∧
      (sideAt m x).contracts.toNat * t.mark.toNat ≤ 10 ^ 23 := fun l => by
    unfold sideAt
    split
    · exact l.long
    · exact l.short
  have sides := sides limits
  have side : (⟨0, pick x.long m.long.contracts m.short.contracts, pick x.long m.long.units m.short.units⟩ : Side) =
      ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ := by
    unfold sideAt
    simp only [pick_eq]
    by_cases c : x.long = 0 <;> simp [c]
  have part' := UInt64.le_iff_toNat_le.mp part
  obtain ⟨held, h2⟩ := worth_works (s := sideAt m x) part'
  have w := worth_ok h2
  have few := move_few sides.1 part' w
  have h2' : (Impl.TradeFill.worth ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ (x.long + x.short)).eval =
      .ok held := h2
  -- his margin is a small number
  have mmSmall : x.mm.toNat ≤ 2 ^ 57 := by
    obtain ⟨y, g, b, -⟩ := setMargins_works (t := t.toTerms) (s := sideAt m x) (x := ⟨0, x.long + x.short, 0, 0, 0, 0⟩)
      ⟨limits.bps.1, limits.bps.2.1⟩ limits.minimum sides.2.2.1 sides.2.2.2 part'
    rw [hx.mm, ← (setMargins_ok g).2.1]
    exact b
  have short : x.lock.toNat < x.mm.toNat := by
    simp only [Impl.Takeover.allowed, Scalar.eval_ok_bind, Scalar.eval_ok_pure] at can
    obtain ⟨_, -, _, -, _, -, can⟩ := can
    rw [Bool.and_eq_true, decide_eq_true_eq, UInt64.lt_iff_toNat_lt] at can
    exact can.1
  have lack := sub_toNat (Nat.le_of_lt short)
  obtain ⟨smallest, h3⟩ := smallestPiece_works (t := t) (feeBps := feeBps)
    (s := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩) limits.mark
  obtain ⟨need, h4⟩ := needed_works (t := t) (feeBps := feeBps) (held := held) (short := x.mm - x.lock)
    (smallest := smallest) (s := ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩) limits.mark (by omega)
  obtain ⟨qty, h5⟩ := fair held smallest need h2' h3 h4
  have heldPos : 0 < held := UInt64.lt_iff_toNat_lt.mpr (by rw [z, w]; exact contract)
  have le : need ≤ held := by
    rw [UInt64.le_iff_toNat_le]
    rcases needed_ok h4 with rfl | ⟨_, -, -, -, b⟩ <;> omega
  have needPos : 0 < need := by
    rcases needed_ok h4 with rfl | ⟨_, -, -, b, c⟩
    · exact heldPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  obtain ⟨most, which⟩ := taken_ok h5
  have most'' := most
  have most : qty.toNat ≤ need.toNat := most ▸ Nat.min_le_right _ _
  have le : qty ≤ held := UInt64.le_iff_toNat_le.mpr (Nat.le_trans most (UInt64.le_iff_toNat_le.mp le))
  have qtyPos : 0 < qty := by
    rcases which with rfl | ⟨b, -⟩
    · exact needPos
    · have := smallest_some h3
      rw [UInt64.lt_iff_toNat_lt, z]
      omega
  -- the fee
  obtain ⟨s', gone, added, h7, hand⟩ := hand_works sides.1 sides.2.1 part' w qtyPos le
  have le' := UInt64.le_iff_toNat_le.mp le
  have hadPos : 0 < (x.long + x.short).toNat := Nat.pos_of_ne_zero fun e => by
    rw [e] at contract
    unfold TradeSides.worth at contract
    split at contract
    · exact absurd contract (by decide)
    · rw [Nat.zero_mul, Nat.zero_div] at contract
      exact absurd contract (by decide)
  obtain ⟨fee, h6⟩ : ∃ fee, (feeFor t feeBps ⟨0, (sideAt m x).contracts, (sideAt m x).units⟩ (x.long + x.short) held
      x.lock qty).eval = .ok fee := by
    have copy := h7
    simp only [move, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure, Prod.mk.injEq] at copy
    obtain ⟨_, -, units, g, -, -, -, -, -, -, -, e, -⟩ := copy
    refine feeFor_works rate ?_ hadPos g (by rw [e]; exact hand.enough)
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans le' few)) sides.2.2.2
  obtain ⟨-, fits, -⟩ := piece_ok (s := sideAt m x) (UInt64.le_iff_toNat_le.mpr sides.1) part w
    (Nat.le_trans few sides.2.2.1) ⟨UInt64.lt_iff_toNat_lt.mp mark, limits.mark⟩ limits.bps.1 hx.mm short h3 h4 h5 h6 h7
  have paid := sub_toNat fits
  -- the hand-over
  obtain ⟨pl, pm, pi⟩ := px.parts
  obtain ⟨m', y', fy, x', fx, h8, sm, im, mm, empty, lock⟩ := hand_over_works (t := { t with feeBps := 0 }) (k := k)
    (x := { x with lock := x.lock - fee }) ⟨limits.bps, limits.order, limits.minimum, limits.mark, limits.long,
    limits.short⟩ rfl one part ⟨hx.quiet.booked, hx.quiet.owed, hx.quiet.waits⟩ h2 qtyPos le
    (by dsimp only; omega) legs
  dsimp only at lock im
  have im : y'.im.toNat ≤ marginOf t qty.toNat := by
    have z' : Quiet { t with feeBps := 0 }.toTerms (sideAt m ⟨0, 0, k, 0, 0, 0, 0⟩).k m.pool (asTrader ⟨0, 0, k, 0, 0, 0, 0⟩) :=
      ⟨.inl rfl, Nat.zero_le _, .inl rfl⟩
    obtain ⟨s', took, added, H⟩ := TakeoverHand.hand (t := { t with feeBps := 0 }) (x := { x with lock := x.lock - fee }) rfl one
      ⟨hx.quiet.booked, hx.quiet.owed, hx.quiet.waits⟩ z' ⟨.inr rfl, .inr rfl⟩ w le h8
    exact margin_uncut (t := { t with feeBps := 0 }) (x := { x with lock := x.lock - fee }) sides.1 uncut w part' qtyPos le H
  have afford := afford qty (by rw [most'']; exact Nat.min_le_left _ _)
  -- both purses
  obtain ⟨p1, p2, a1, a2, -⟩ := purse_free (p := p) (x := x) (y := x') (freed := fx) (gets := 0) (adds := false)
    px.fresh px.parts px.sums sm.2 (by rw [z]; omega)
  obtain ⟨q1, q2, b1, b2, f, l, am, ai⟩ := purse_free (p := q) (x := ⟨0, 0, k, 0, 0, 0, 0⟩) (y := y') (freed := fy)
    (gets := fee) (adds := true) fresh ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩ ⟨by omega, sums.2⟩ sm.1
    (by dsimp only; rw [z]; omega)
  dsimp only at l am ai
  rw [z] at l am ai
  have fullNat := congrArg UInt64.toNat full
  have h11 : ∃ credit, (Impl.Settle.credit t.toTerms m'.pool (topUp q2 y').2.unpaid).eval = .ok credit :=
    credit_runs h8 (by dsimp only; rw [z]; omega) _
  obtain ⟨credit, h11⟩ := h11
  have h9 : (canCarry (topUp q2 y').1 (Impl.Settle.plus other credit)).eval = .ok () := by
    have o1 := sub_toNat (a := y'.mm) (b := y'.lock) (by omega)
    have o2 := least_toNat (y'.mm - y'.lock) q2.free
    have o3 := sub_toNat (a := q2.free) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    have o4 := add_toNat (a := q2.locked) (b := Impl.Settle.least (y'.mm - y'.lock) q2.free) (by omega)
    refine canCarry_iff.mpr ⟨by dsimp only [topUp]; omega, UInt64.toNat_inj.mp ?_, ?_⟩
    · dsimp only [topUp]
      omega
    · dsimp only [topUp]
      omega
  have h10 := add_works (a := 0) (b := fee) (by rw [z]; have := fee.toNat_lt; omega)
  rw [UInt64.zero_add] at h10
  simp only [takeOver, side, Scalar.eval_ok_bind, Scalar.eval_ok_require, Scalar.eval_ok_pure]
  exact ⟨_, (), trivial, true, can, (), rfl, (), by simp, held, h2', (), decide_eq_true heldPos, smallest, h3, need,
    h4, qty,
    h5, fee, h6, _, h8, fee, h10 _, p1, a1, p2, a2, q1, b1, q2, b2, credit, h11, (), h9, rfl⟩

end

/-! ### The records -/
section
open LeanSVM LeanSVM.Verify Percolator Percolator.Core
open LeanSVM.Verify.DslArith LeanSVM.Verify.DslArithU128
open Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Hit positionAt)
open Percolator.Core.Audit.TradeText (legsIn)
open Percolator.Core.Impl.TradeFill (Book Position Purse)
open Percolator.Core.Proofs.TradeDone (termsOf bookOf positionOf read purseOf one_record)
open Percolator.Core.Proofs.TakeoverPiece (sideAt)

open Percolator.Core.Proofs Percolator.Core.Proofs.TakeoverDone

-- Otherwise Lean compares two records by reading their bytes.
attribute [local irreducible] TradeDone.read TradeDone.purseOf TakeoverText.positionAt marketAt portfolioAt

/-- The calculation accepts it, on the numbers in the records. -/
theorem never_refused {h : Hit} {vault : Pubkey} (sane : Sane h.before h.pid h.dex)
    (covers : VaultCovers h.before h.pid h.dex vault) (two : h.loser ≠ h.taker)
    (is1 : PortfolioOf h.before h.pid h.dex h.loser) (is2 : PortfolioOf h.before h.pid h.dex h.taker)
    (isM : MarketOf h.before h.pid h.dex h.market) (up1 : UpToDate h.before h.loser) (priced : h.m.markPrice ≠ 0)
    (up2 : UpToDate h.before h.taker) (some : h.x.side ≠ SIDE_FLAT) (short : h.x.lockedMm < h.x.cachedMm)
    (why : let l := portfolioAt h.before h.loser
      TakeoverText.cash l + h.gains h.loser < l.totalMm.toNat ∨
        l.capital.toNat + h.x.lockedMm.toNat + h.x.posPnl.toNat < h.x.cachedMm.toNat * 3 / 5)
    (contract : 0 < h.held)
    (rule : h.qty = h.needed ∨ (h.smallest ≤ h.qty ∧ h.smallest ≤ (h.held - h.qty) / 2))
    (uncut : sideUnits h.x h.m ≤ sideContracts h.x h.m)
    (ready : let t := portfolioAt h.before h.taker
      h.y = noPosition ∧ t.totalLockedMm = t.totalMm ∧
        ∀ qty : Nat, qty ≤ h.asks.toNat → t.totalIm.toNat + marginOf (termsOf h.m) qty ≤ TakeoverText.cash t)
    (legs : h.m.activeLegs.toNat < 2 ^ 63) {gains other : UInt64}
    (gainsAre : gains.toNat = min (h.gains h.loser) (2 ^ 64 - 1)) :
    ∃ r, (Impl.Takeover.takeOver (termsOf h.m) h.m.liqFeeBps h.asks gains true other (bookOf h.m)
      (read h.before h.loser h.market) (read h.before h.taker h.market)
      (purseOf h.before h.loser) (purseOf h.before h.taker)).eval = .ok r := by
  have tx : Tidy h.x := tidy sane is1 _
  have ex : read h.before h.loser h.market = positionOf h.x := read_is _ _ _
  have ey : read h.before h.taker h.market = ⟨0, 0, 0, 0, 0, 0, 0⟩ :=
    (read_is _ _ _).trans ((congrArg positionOf ready.1).trans empty_read)
  have limits := limits_of (sane.limits _ isM)
  have n := numbers sane is1 isM up1
  have holds := holds_of sane is1 up1 h.market
  have sum1 := small_sums sane is1 up1
  have sum2 := small_sums sane is2 up2
  have money := money_fits covers two isM is1 is2
  have one := legs_counted sane is1 isM some
  obtain ⟨p1, p2, p3⟩ := purse_is h.before h.loser
  obtain ⟨q1, q2, q3⟩ := purse_is h.before h.taker
  have q4 : (purseOf h.before h.taker).allIm = (portfolioAt h.before h.taker).totalIm := by
    unfold TradeDone.purseOf
    rfl
  have fresh : (purseOf h.before h.taker).sum = ⟨0, 0, 0, 0, false⟩ := by
    unfold TradeDone.purseOf
    rfl
  have rate : h.m.liqFeeBps.toNat ≤ 10 ^ 4 := by
    obtain ⟨-, -, -, -, -, -, -, -, ⟨fee, order⟩, top, -⟩ := sane.limits _ isM
    exact UInt64.le_iff_toNat_le.mp (UInt64.le_trans fee (UInt64.le_trans order top))
  have mark : 0 < (termsOf h.m).mark := UInt64.lt_iff_toNat_lt.mpr (Nat.pos_of_ne_zero fun e =>
    priced (UInt64.toNat_inj.mp e))
  obtain ⟨sc, su⟩ := side_of tx some h.m
  have units := units_of tx
  have raw : h.x.rawBasis ≠ 0 := fun e => some (tx.empty.mpr e)
  change Numbers (termsOf h.m) (bookOf h.m) _ at n
  rw [ex] at n holds ⊢
  rw [ey]
  have side : (⟨0, (sideAt (bookOf h.m) (positionOf h.x)).contracts, (sideAt (bookOf h.m) (positionOf h.x)).units⟩ :
      Impl.Settle.Side) = h.side := by
    rw [sc, su]
    rfl
  have words : h.held = TradeSides.worth (sideAt (bookOf h.m) (positionOf h.x)).units.toNat
      (sideAt (bookOf h.m) (positionOf h.x)).contracts.toNat
      ((positionOf h.x).long + (positionOf h.x).short).toNat := by
    rw [sc, su, units]
    exact contracts_is _
  refine piece_is_taken limits (by rw [sc, su]; exact uncut) mark rate ?_ n.part n.now
    ⟨⟨holds.lock, holds.mm, holds.im⟩, ⟨by omega, sum1.2⟩, holds.fresh⟩ (words ▸ contract) ?_ ?_ fresh ?_ sum2 ?_ money
    ⟨one, legs⟩
  · -- one side has units, the other has none
    intro e
    rcases n.oneSide with z | z
    · have w : (positionOf h.x).short = 0 := e ▸ z
      rw [z, w] at units
      exact raw units.symm
    · have w : (positionOf h.x).long = 0 := e.symm ▸ z
      rw [z, w] at units
      exact raw units.symm
  · refine allowed_works (by omega) holds.lock short ?_
    rw [p1, p2, p3]
    refine why.imp (fun k => ?_) id
    unfold TakeoverText.cash at k
    have := (portfolioAt h.before h.loser).totalMm.toNat_lt
    omega
  · intro s held smallest need h1 h2 h3
    have es : s = h.side := side
    rw [es] at h1 h2 h3
    rw [units] at h1
    obtain ⟨w1, w2, w3⟩ := words_of h1 h2 h3
    refine taken_works ?_ ?_
    · rw [UInt64.le_iff_toNat_le]
      rcases TakeoverPiece.needed_ok h3 with e | ⟨_, -, -, -, k⟩
      · rw [e]
        exact Nat.le_refl _
      · omega
    · have w4 : h.qty = min h.asks.toNat need.toNat := by
        unfold Hit.qty
        rw [w3]
      rw [w1, w2, w3, w4] at rule
      exact rule
  · rw [q2, q3]
    exact ready.2.1
  · intro qty le
    rw [q1, q2, q4]
    exact ready.2.2 qty.toNat le

end

/-! ### The call -/
section
open LeanSVM LeanSVM.Verify LeanSVM.Verify.Query LeanSVM.Verify.OfferCall
open LeanSVM.Verify.VerifiedHandler (prefixIndex)
open Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText
open Percolator.Core.Impl.TakeoverProgram
open Percolator.Core.Proofs.TakeoverRan (inp)

open Percolator.Core.Proofs Percolator.Core.Proofs.TakeoverCalls

/-- `TakerIsReady`, but with the money for what is asked for instead of the money for the whole position. -/
def HasMoney (r : Call) : Prop := let p := r.taker.before
  r.hit.y = noPosition ∧ (positions r.c r.taker.key).length < 8 ∧ p.totalLockedMm = p.totalMm ∧
  ∀ qty : Nat, qty ≤ r.hit.asks.toNat → p.totalIm.toNat + marginOf (TradeDone.termsOf r.hit.m) qty ≤ cash p

/-- The calculation accepts it, in a call. -/
theorem accepts (r : Call) (vault : Pubkey) (sane : Sane r.c r.pid r.dex.key)
    (covers : VaultCovers r.c r.pid r.dex.key vault) (a : r.Allowed) (uncut : sideUnits r.hit.x r.hit.m ≤ sideContracts r.hit.x r.hit.m) (t : HasMoney r)
    (legs : r.hit.m.activeLegs.toNat < 2 ^ 63) {gains other : UInt64}
    (gainsAre : gains.toNat = min (r.hit.gains r.hit.loser) (2 ^ 64 - 1)) :
    ∃ x, (Impl.Takeover.takeOver (TradeDone.termsOf r.hit.m) r.hit.m.liqFeeBps r.hit.asks gains true other
      (TradeDone.bookOf r.hit.m) (TradeDone.read r.c r.hit.loser r.hit.market)
      (TradeDone.read r.c r.hit.taker r.hit.market)
      (TradeDone.purseOf r.c r.hit.loser) (TradeDone.purseOf r.c r.hit.taker)).eval = .ok x := by
  obtain ⟨isM, two⟩ := named r a.1 a.2.2.1
  obtain ⟨⟨-, -, -, -, -, -, -, is1, is2, -⟩, -, -, -, -, up1, up2, -, young, -, can, contract, -, rule⟩ := a
  exact never_refused (h := r.hit) sane covers two is1 is2 isM up1 young.1 up2 can.1 can.2.1 can.2.2
    contract rule uncut ⟨t.1, t.2.2.1, t.2.2.2⟩ legs gainsAre

attribute [local irreducible] portfolioAt marketAt TakeoverText.positionAt TradeDone.read TradeDone.purseOf

/-- **The call succeeds.** -/
theorem works (r : Call) (vault : Pubkey) (sane : Sane r.c r.pid r.dex.key) (covers : VaultCovers r.c r.pid r.dex.key vault)
    (distinct : r.Distinct) (allowed : r.Allowed) (uncut : sideUnits r.hit.x r.hit.m ≤ sideContracts r.hit.x r.hit.m)
    (ready : HasMoney r) (legs : r.hit.m.activeLegs.toNat < 2 ^ 63) : r.ok := by
  have runs := @accepts r vault sane covers allowed uncut ready legs
  have asked := asked_is r allowed.2.1
  have keys := passed_keys r
  obtain ⟨⟨-, few, two, wl, wt, wm, dex, loser, taker, markets, rising, passed⟩, size, one, signed, owner, up1, up2,
    active, young, priced, can, -⟩ := allowed
  obtain ⟨⟨e, i⟩, only⟩ : ∃ a, (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.zipIdx.filter
      (fun a => call.traded (inp r.c r.metas r.sg r.ix r.pid r.enough) a.2) = [a] := by
    rw [asked, List.length_map] at one
    exact List.length_eq_one_iff.mp one
  rw [only] at asked
  have market : r.hit.market = e.key := by
    unfold Call.hit
    rw [asked]
    rfl
  have asks : r.hit.asks = call.legOf (inp r.c r.metas r.sg r.ix r.pid r.enough) i := by
    unfold Call.hit
    rw [asked]
    rfl
  have len : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.length = r.markets.length := by
    have := congrArg List.length keys
    rwa [List.length_map, List.length_map] at this
  -- a passed entry is one of the page's markets
  have entry_ : ∀ f ∈ (inp r.c r.metas r.sg r.ix r.pid r.enough).rest, MarketOf r.c r.pid r.dex.key f.key ∧
      f.writable = true := by
    intro f mem
    have both : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.map (fun f => (f.key, f.writable)) =
        (r.metas.drop 4).map fun m => (m.key, metaIsWritable r.metas m.key) := rest_map _ _ (fun _ => rfl) r.enough
    have : (f.key, f.writable) ∈ (r.metas.drop 4).map fun m => (m.key, metaIsWritable r.metas m.key) :=
      both ▸ List.mem_map_of_mem mem
    obtain ⟨t, at_, is⟩ := List.mem_map.mp this
    obtain ⟨key, writable⟩ := Prod.mk.inj is
    have mine := List.mem_map_of_mem (f := fun t => r.accountAt t Rec.Market.readBytes) at_
    rw [← key, ← writable]
    exact ⟨markets _ (List.mem_map_of_mem mine), wm _ mine⟩
  have R : TakeoverRan.Ready r.c r.metas r.ix r.pid vault (inp r.c r.metas r.sg r.ix r.pid r.enough) e i := {
    sane, covers, distinct, dex, two, loser, taker, upToDate := ⟨up1, up2⟩
    writable := ⟨wl, wt⟩
    signed := decide_eq_true signed
    owner := by
      unfold portfolioAt
      exact owner
    few := len ▸ few
    data := len ▸ size
    markets := entry_
    rising := by
      have same : (inp r.c r.metas r.sg r.ix r.pid r.enough).rest.map (fun f => (marketAt r.c f.key).marketId.toNat) =
          r.markets.map (·.before.marketId.toNat) := by
        rw [rest_map _ (fun m => (marketAt r.c m.key).marketId.toNat) (fun _ => rfl) r.enough]
        change _ = ((r.metas.drop 4).map _).map _
        rw [List.map_map]
        refine List.map_congr_left fun t _ => ?_
        unfold marketAt
        rfl
      rw [same]
      exact rising
    passed := fun p mem l at_ => by
      have := passed p mem l at_
      rw [← keys] at this
      obtain ⟨f, at_, key⟩ := List.mem_map.mp this
      exact ⟨f, at_, key⟩
    asked := only }
  obtain ⟨b, before⟩ := TakeoverRan.before_works r.enough R
  have activeE : (marketAt r.c r.hit.market).status = STATUS_ACTIVE := active
  have youngE : Young r.c (marketAt r.c r.hit.market) := young
  obtain ⟨l, held, key⟩ := holds_one can.1
  rw [market] at activeE youngE
  obtain ⟨out, after⟩ := TakeoverRan.after_works r.enough r.fits R activeE youngE priced
    ⟨l, held, key.trans market⟩ ready.2.1 (fun gains other is => by
      have ok : ∃ x, (Impl.Takeover.takeOver (TradeDone.termsOf (marketAt r.c r.hit.market))
          (marketAt r.c r.hit.market).liqFeeBps r.hit.asks gains true other
          (TradeDone.bookOf (marketAt r.c r.hit.market)) (TradeDone.read r.c r.loser.key r.hit.market)
          (TradeDone.read r.c r.taker.key r.hit.market) (TradeDone.purseOf r.c r.loser.key)
          (TradeDone.purseOf r.c r.taker.key)).eval = .ok x := runs is
      rw [market, asks] at ok
      exact ok) before
  refine CheckedCall.call_ok Impl.TakeoverProgram.works r (r.at_start Percolator.Core.routes_takeover) ?_ r.opcode.1
    before after
  exact (List.Nodup.sublist ((List.take_sublist 4 r.metas).map _) distinct)

end
end PercolatorTs.Piece
