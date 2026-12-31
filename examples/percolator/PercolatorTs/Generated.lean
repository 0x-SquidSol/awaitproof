/-
Made by awaitproof from src/next/keeper.ts, percolator-cli at 6cd66cb429347230394059178acc47842c77eb0e (Apache-2.0). Don't change it by hand.
-/
import Awaitproof.Big
import Awaitproof.Js
import PercolatorTs.Portfolio
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Keeper
open Awaitproof

/-- src/next/keeper.ts:18 -/
def LONG : Int := (1 : Int)

/-- src/next/keeper.ts:20 -/
def divUp (a : Int) (d : Int) : Option Int := do
  let v₂ ← Big.div ((a + d) - (1 : Int)) d
  some v₂

/-- src/next/keeper.ts:19 -/
def COIN : Int := (1000000 : Int)

/-- src/next/keeper.ts:19 -/
def BPS : Int := (10000 : Int)

/-- src/next/keeper.ts:21 -/
def max (a : Int) (b : Int) : Int :=
  (if (a > b) then a else b)

/-- src/next/keeper.ts:37 -/
def marginNeeded (l : Percolator.Rec.Leg) (m : Percolator.Rec.Market) (bps : Int) : Option Int := do
  if ((l.rawBasis.toNat : Int) = (0 : Int)) then
    some (0 : Int)
  else do
    let v₁ := (if ((l.side.toNat : Int) = LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int)) else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int)))
    let all := v₁.1
    let units := v₁.2
    let isCut := decide (units > all)
    let v₄ : Int ← if (isCut = true) then (do
        let v₃ ← (divUp ((l.rawBasis.toNat : Int) * all) units)
        some v₃) else (some (l.rawBasis.toNat : Int))
    let contracts := v₄
    let v₆ : Int ← if (isCut = true) then (do
        let v₅ ← (divUp contracts (2000000 : Int))
        some v₅) else (some (0 : Int))
    let cushion := v₆
    let v₇ ← (divUp (contracts * (m.markPrice.toNat : Int)) COIN)
    let v₈ ← (divUp (v₇ * bps) BPS)
    some (max (v₈ + cushion) (m.minMm.toNat : Int))

/-- src/next/keeper.ts:17 -/
def ACTIVE : Int := (0 : Int)

/-- src/next/wire.ts:5 -/
def U64_MAX : Int := (((1 : Int) * 2 ^ 64) - (1 : Int))

/-- src/next/keeper.ts:22 -/
def min (a : Int) (b : Int) : Int :=
  (if (a < b) then a else b)

/-- src/next/keeper.ts:47 -/
def payable (m : Percolator.Rec.Market) (gain : Int) : Option Int := do
  if ((m.status.toNat : Int) ≠ ACTIVE) then
    some (0 : Int)
  else do
    let v₉ ← Big.div ((min ((m.insurance.toNat : Int) + (m.insFronted.toNat : Int)) U64_MAX) * (m.maxFrontBps.toNat : Int)) BPS
    let mayLend := v₉
    let funds := ((m.realizedPool.toNat : Int) + (min (m.insurance.toNat : Int) (max (mayLend - (m.insFronted.toNat : Int)) (0 : Int))))
    some (if ((m.totalPosPnl.toNat : Int) ≤ funds) then gain else (max ((m.realizedPool.toNat : Int) - ((m.totalPosPnl.toNat : Int) - gain)) (0 : Int)))

/-- src/next/keeper.ts:24 -/
def marketOf (toBase58 : LeanSVM.Verify.Pubkey → String) (markets : (String → Option Percolator.Rec.Market)) (l : Percolator.Rec.Leg) : Option Percolator.Rec.Market := do
  let m := (markets (toBase58 l.market))
  match m with
  | none =>
    none
  | some m' =>
    some m'

/-- src/next/keeper.ts:18 -/
def FLAT : Int := (0 : Int)

/-- src/next/keeper.ts:34 -/
def indexOf (l : Percolator.Rec.Leg) (m : Percolator.Rec.Market) : Int :=
  (if ((l.side.toNat : Int) = LONG) then (m.kLong.toNat : Int) else (m.kShort.toNat : Int))

/-- src/next/keeper.ts:58 -/
def isUpToDate (toBase58 : LeanSVM.Verify.Pubkey → String) (p : PercolatorTs.Portfolio) (markets : (String → Option Percolator.Rec.Market)) (ours : (Option (String → Bool))) : Option Bool := do
  let v₁₈ ← Js.every (fun l => do
      if ((match ours with | some ours' => decide (¬ ((ours' (toBase58 l.market)) = true)) | none => false) = true) then
        some true
      else do
        let v₁₀ ← (marketOf toBase58 markets l)
        let m := v₁₀
        let v₁₅ : Bool ← if ((l.side.toNat : Int) = FLAT) then (some true) else (do
            let v₁₂ : Bool ← if ((l.entryK.toNat : Int) = (indexOf l m)) then (do
              let v₁₁ ← (marginNeeded l m (m.mmBps.toNat : Int))
              some (decide ((l.cachedMm.toNat : Int) = v₁₁))) else (some false)
            let v₁₄ : Bool ← if (v₁₂ = true) then (do
              let v₁₃ ← (marginNeeded l m (m.imBps.toNat : Int))
              some (decide ((l.cachedIm.toNat : Int) = v₁₃))) else (some false)
            some v₁₄)
        let isSettled := v₁₅
        let v₁₇ : Bool ← if (isSettled = true) then (do
            let v₁₆ ← (payable m (l.posPnl.toNat : Int))
            some (decide (v₁₆ = (0 : Int)))) else (some false)
        some (decide (((v₁₇ = true) ∧ ((l.lockedMm.toNat : Int) ≤ (l.cachedMm.toNat : Int))) ∧ (((p.capital.toNat : Int) = (0 : Int)) ∨ ((l.lockedMm.toNat : Int) = (l.cachedMm.toNat : Int)))))) p.legs
  some v₁₈

/-- src/next/keeper.ts:192 -/
def contractsOf (l : Percolator.Rec.Leg) (m : Percolator.Rec.Market) : Option Int := do
  let v₁₉ := (if ((l.side.toNat : Int) = LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int)) else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int)))
  let all := v₁₉.1
  let units := v₁₉.2
  let v₂₁ : Int ← if (units ≤ all) then (some (l.rawBasis.toNat : Int)) else (do
      let v₂₀ ← Big.div ((l.rawBasis.toNat : Int) * all) units
      some v₂₀)
  some v₂₁

/-- src/next/keeper.ts:29 -/
def isYoung (m : Percolator.Rec.Market) (slot : Int) : Bool :=
  decide (((m.markPrice.toNat : Int) ≠ (0 : Int)) ∧ (slot ≤ ((m.lastOracleSlot.toNat : Int) + (m.maxStaleness.toNat : Int))))

/-- src/next/keeper.ts:98 -/
def takeable (toBase58 : LeanSVM.Verify.Pubkey → String) (engine : Js.Engine) (p : PercolatorTs.Portfolio) (markets : (String → Option Percolator.Rec.Market)) (slot : Int) : Option (List Percolator.Rec.Leg) := do
  let counts : Percolator.Rec.Leg → Option Bool := fun l => do
    let v₂₂ ← (marketOf toBase58 markets l)
    let m := v₂₂
    some (decide (((m.status.toNat : Int) = ACTIVE) ∧ ((isYoung m slot) = true)))
  let v₂₄ ← Js.reduce (fun sum l => do
      let v₂₃ ← (counts l)
      some (if (v₂₃ = true) then (sum + (l.posPnl.toNat : Int)) else sum)) (0 : Int) p.legs
  let gains := v₂₄
  let isShort := decide ((((p.capital.toNat : Int) + (p.totalLockedMm.toNat : Int)) + gains) < (p.totalMm.toNat : Int))
  let lacks : Percolator.Rec.Leg → Int := fun l =>
    ((l.cachedMm.toNat : Int) - (l.lockedMm.toNat : Int))
  let v₃₃ ← Js.filter (fun l => do
      let v₂₆ : Bool ← if ((l.side.toNat : Int) ≠ FLAT) then (do
          let v₂₅ ← (counts l)
          some v₂₅) else (some false)
      let v₂₉ : Bool ← if (v₂₆ = true) then (do
          let v₂₇ ← (marketOf toBase58 markets l)
          let v₂₈ ← (contractsOf l v₂₇)
          some (decide (v₂₈ > (0 : Int)))) else (some false)
      let v₃₂ : Bool ← if ((v₂₉ = true) ∧ ((l.lockedMm.toNat : Int) < (l.cachedMm.toNat : Int))) then (do
          let v₃₁ : Bool ← if (isShort = true) then (some true) else (do
            let v₃₀ ← Big.div ((l.cachedMm.toNat : Int) * (3 : Int)) (5 : Int)
            some (decide ((((p.capital.toNat : Int) + (l.lockedMm.toNat : Int)) + (l.posPnl.toNat : Int)) < v₃₀)))
          some v₃₁) else (some false)
      some v₃₂) p.legs
  let v₃₅ := engine.sort (fun a b =>
      let v₃₄ := (((lacks a) * (b.cachedMm.toNat : Int)), ((lacks b) * (a.cachedMm.toNat : Int)))
      let x := v₃₄.1
      let y := v₃₄.2
      (if (x > y) then (-(1 : Int)) else (if (x < y) then (1 : Int) else (0 : Int)))) v₃₃
  some v₃₅

/-- src/next/keeper.ts:179 -/
def deadLegs (toBase58 : LeanSVM.Verify.Pubkey → String) (p : PercolatorTs.Portfolio) (markets : (String → Option Percolator.Rec.Market)) : Option (List Percolator.Rec.Leg) := do
  let v₃₉ ← Js.filter (fun l => do
      let v₃₆ ← (marketOf toBase58 markets l)
      let m := v₃₆
      let v₃₈ : Bool ← if (((l.side.toNat : Int) ≠ FLAT) ∧ ((m.status.toNat : Int) = ACTIVE)) then (do
          let v₃₇ ← (contractsOf l m)
          some (decide (v₃₇ = (0 : Int)))) else (some false)
      some v₃₈) p.legs
  some v₃₉

/-- src/next/keeper.ts:70 -/
def unsettled (toBase58 : LeanSVM.Verify.Pubkey → String) (p : PercolatorTs.Portfolio) (markets : (String → Option Percolator.Rec.Market)) : Option Int := do
  let v₄₅ ← Js.reduce (fun sum l => do
      let v₄₂ ← (marketOf toBase58 markets l)
      let m := v₄₂
      let v₄₄ : Int ← if ((l.side.toNat : Int) = FLAT) then (some sum) else (do
          let v₄₃ ← Big.div ((l.rawBasis.toNat : Int) * ((indexOf l m) - (l.entryK.toNat : Int))) (COIN * BPS)
          some (sum + v₄₃))
      some v₄₄) (0 : Int) p.legs
  some v₄₅

/-- src/next/keeper.ts:79 -/
def toRefresh (toBase58 : LeanSVM.Verify.Pubkey → String) (engine : Js.Engine) (portfolios : (List PercolatorTs.At)) (markets : (String → Option Percolator.Rec.Market)) (ours : (Option (String → Bool))) : Option (List PercolatorTs.At) := do
  let v₄₁ ← Js.filter (fun p => do
      let v₄₀ ← (isUpToDate toBase58 p.value markets ours)
      some (decide (¬ (v₄₀ = true)))) portfolios
  let v₄₇ ← Js.map (fun p => do
      let v₄₆ ← (unsettled toBase58 p.value markets)
      some (p, v₄₆)) v₄₁
  let v₄₈ := engine.sort (fun a b =>
      (if (a.2 < b.2) then (-(1 : Int)) else (if (a.2 > b.2) then (1 : Int) else (0 : Int)))) v₄₇
  let v₅₀ ← Js.map (fun v₄₉ => do
      let p := v₄₉.1
      some p) v₄₈
  some v₅₀

/-- src/next/keeper.ts:117 -/
def spare (p : PercolatorTs.Portfolio) : Int :=
  (max (((p.capital.toNat : Int) + (p.totalLockedMm.toNat : Int)) - (p.totalIm.toNat : Int)) (0 : Int))

/-- src/next/keeper.ts:120 -/
def affordable (money : Int) (m : Percolator.Rec.Market) : Option Int := do
  if (((m.markPrice.toNat : Int) = (0 : Int)) ∨ (money ≤ (m.minMm.toNat : Int))) then
    some (0 : Int)
  else do
    let v₅₁ ← Big.div ((money * BPS) * COIN) ((m.imBps.toNat : Int) * (m.markPrice.toNat : Int))
    some v₅₁

/-- src/next/keeper.ts:129 -/
def takerFor (engine : Js.Engine) (takers : (List PercolatorTs.At)) (l : Percolator.Rec.Leg) (m : Percolator.Rec.Market) : Option (Option (Int × PercolatorTs.At)) := do
  let v₅₄ ← Js.filter (fun v₅₂ => do
      let value := v₅₂.value
      let v₅₃ ← Js.find (fun x => do
          some (decide (x.market = l.market))) value.legs
      let own := v₅₃
      some (match own with | some own' => decide (((own'.side.toNat : Int) = FLAT) ∨ ((own'.side.toNat : Int) = (l.side.toNat : Int))) | none => decide ((value.legs.length : Int) < (8 : Int)))) takers
  let v₅₆ ← Js.map (fun taker => do
      let v₅₅ ← (affordable (spare taker.value) m)
      some (v₅₅, taker)) v₅₄
  let v₅₇ ← Js.filter (fun t => do
      some (decide (t.1 > (0 : Int)))) v₅₆
  let v₅₈ := engine.sort (fun a b =>
      (if (a.1 > b.1) then (-(1 : Int)) else (if (a.1 < b.1) then (1 : Int) else (0 : Int)))) v₅₇
  let fitting := v₅₈
  some fitting[0]?

/-- src/next/keeper.ts:203 -/
def sales (toBase58 : LeanSVM.Verify.Pubkey → String) (p : PercolatorTs.Portfolio) (markets : (String → Option Percolator.Rec.Market)) (slot : Int) (worstBps : Int) : Option (List (Int × LeanSVM.Verify.Pubkey × Int × Int × Bool)) := do
  let v₆₃ ← Js.flatMap (fun l => do
      let v₅₉ ← (marketOf toBase58 markets l)
      let m := v₅₉
      let v₆₁ : Int ← if ((l.side.toNat : Int) = FLAT) then (some (0 : Int)) else (do
          let v₆₀ ← (contractsOf l m)
          some v₆₀)
      let maxQty := v₆₁
      if (((maxQty = (0 : Int)) ∨ ((m.status.toNat : Int) ≠ ACTIVE)) ∨ (¬ ((isYoung m slot) = true))) then
        some []
      else do
        let takerBuys := decide ((l.side.toNat : Int) ≠ LONG)
        let v₆₂ ← Big.div ((m.markPrice.toNat : Int) * worstBps) BPS
        let off := v₆₂
        let limit := (if (takerBuys = true) then ((m.markPrice.toNat : Int) + off) else (max ((m.markPrice.toNat : Int) - off) (1 : Int)))
        some [(limit, l.market, (l.marketId.toNat : Int), maxQty, takerBuys)]) p.legs
  some v₆₃

/-- src/next/keeper.ts:215 -/
def smaller (qty : Int) : Option (List Int) := do
  let v₆₄ ← Big.div qty (4 : Int)
  let v₆₅ ← Big.div qty (16 : Int)
  let v₆₆ ← Js.filter (fun q => do
      some (decide (q > (0 : Int)))) [qty, v₆₄, v₆₅]
  some v₆₆

/-- src/next/keeper.ts:140 -/
def smallestPiece (m : Percolator.Rec.Market) (isCut : Bool) : Option (Option Int) := do
  if ((m.mmBps.toNat : Int) ≤ (m.liqFeeBps.toNat : Int)) then
    some none
  else do
    let worth : Int → Option Int := fun money => do
      let v₆₉ ← (divUp (money * COIN) (m.markPrice.toNat : Int))
      some v₆₉
    let v₇₁ : Int ← if (isCut = true) then (do
        let v₇₀ ← Big.div (m.markPrice.toNat : Int) COIN
        some ((6 : Int) + ((2 : Int) * v₇₀))) else (some (6 : Int))
    let rounding := v₇₁
    let v₇₂ ← (divUp ((m.minMm.toNat : Int) * BPS) (m.mmBps.toNat : Int))
    let v₇₃ ← (worth v₇₂)
    let v₇₄ ← (divUp (rounding * BPS) ((m.mmBps.toNat : Int) - (m.liqFeeBps.toNat : Int)))
    let v₇₅ ← (worth v₇₄)
    some (some (max v₇₃ v₇₅))

/-- src/next/keeper.ts:152 -/
def portions (contracts : Int) (l : Percolator.Rec.Leg) (m : Percolator.Rec.Market) : Option (List Int) := do
  let v₆₇ := (if ((l.side.toNat : Int) = LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int)) else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int)))
  let all := v₆₇.1
  let units := v₆₇.2
  let v₆₈ ← (contractsOf l m)
  let held := v₆₈
  let isCut := decide (units > all)
  let v₇₆ ← (smallestPiece m isCut)
  let smallest := v₇₆
  match smallest with
  | none =>
    some [U64_MAX]
  | some smallest' => do
    let v₇₈ : Int ← if (isCut = true) then (do
        let v₇₇ ← (divUp contracts (2000000 : Int))
        some v₇₇) else (some (0 : Int))
    let extra := ((6 : Int) + v₇₈)
    let v₇₉ ← (divUp ((extra * BPS) * COIN) ((m.imBps.toNat : Int) * (m.markPrice.toNat : Int)))
    let careful := (min (contracts - v₇₉) (held - ((2 : Int) * smallest')))
    some ([U64_MAX] ++ (if (contracts < held) then [contracts] else []) ++ (if (careful ≥ smallest') then [careful] else []))

end Keeper
