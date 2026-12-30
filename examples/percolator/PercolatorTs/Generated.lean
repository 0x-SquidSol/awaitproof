/-
Made by awaitproof from src/next/keeper.ts, percolator-cli at 5a4afcd5a6e47d8caf303e1f781306943dab4779 (Apache-2.0). Don't change it by hand.
-/
import Awaitproof.Big
import Percolator.Records
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Keeper
open Awaitproof

/-- src/next/keeper.ts:18 -/
def LONG : Int := (1 : Int)

/-- src/next/keeper.ts:20 -/
def divUp (a : Int) (d : Int) : Option Int := do
  let v2 ← Big.div ((a + d) - (1 : Int)) d
  some v2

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
    let v1 := (if ((l.side.toNat : Int) = LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int)) else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int)))
    let all := v1.1
    let units := v1.2
    let isCut := decide (units > all)
    let v4 : Int ← if (isCut = true) then (do
        let v3 ← (divUp ((l.rawBasis.toNat : Int) * all) units)
        some v3) else (some (l.rawBasis.toNat : Int))
    let contracts := v4
    let v6 : Int ← if (isCut = true) then (do
        let v5 ← (divUp contracts (2000000 : Int))
        some v5) else (some (0 : Int))
    let cushion := v6
    let v7 ← (divUp (contracts * (m.markPrice.toNat : Int)) COIN)
    let v8 ← (divUp (v7 * bps) BPS)
    some (max (v8 + cushion) (m.minMm.toNat : Int))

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
    let v9 ← Big.div ((min ((m.insurance.toNat : Int) + (m.insFronted.toNat : Int)) U64_MAX) * (m.maxFrontBps.toNat : Int)) BPS
    let mayLend := v9
    let funds := ((m.realizedPool.toNat : Int) + (min (m.insurance.toNat : Int) (max (mayLend - (m.insFronted.toNat : Int)) (0 : Int))))
    some (if ((m.totalPosPnl.toNat : Int) ≤ funds) then gain else (max ((m.realizedPool.toNat : Int) - ((m.totalPosPnl.toNat : Int) - gain)) (0 : Int)))

end Keeper
