/-
Made by awaitproof from src/next/records.ts, percolator-cli at 6cd66cb429347230394059178acc47842c77eb0e (Apache-2.0). Don't change it by hand.
-/
import Awaitproof.Bytes
import PercolatorTs.Portfolio
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Records
open Awaitproof

/-- src/next/records.ts:81 -/
def readMarket (make : ByteArray → Option LeanSVM.Verify.Pubkey) (data : ByteArray) : Option Percolator.Rec.Market := do
  Bytes.stopIf (¬ ((data.size = 456) ∧ (Bytes.latin1 data 0 4 = "MKTP")))
  let v₁ ← Bytes.read8 data 4
  let v₂ ← Bytes.read8 data 5
  let v₃ ← Bytes.read16 data 6
  let v₄ ← Bytes.read64 data 8
  let v₅ ← make (data.extract 16 48)
  let v₆ ← make (data.extract 48 80)
  let v₇ ← make (data.extract 80 112)
  let v₈ ← make (data.extract 112 144)
  let v₉ ← make (data.extract 144 176)
  let v₁₀ ← make (data.extract 176 208)
  let v₁₁ ← Bytes.read64 data 208
  let v₁₂ ← Bytes.read64 data 216
  let v₁₃ ← Bytes.read64 data 224
  let v₁₄ ← Bytes.read64 data 232
  let v₁₅ ← Bytes.read64 data 240
  let v₁₆ ← Bytes.read64 data 248
  let v₁₇ ← Bytes.read64 data 256
  let v₁₈ ← Bytes.read64 data 264
  let v₁₉ ← Bytes.read64 data 272
  let v₂₀ ← Bytes.read64 data 280
  let v₂₁ ← Bytes.read64 data 288
  let v₂₂ ← Bytes.read64 data 296
  let v₂₃ ← Bytes.read64 data 304
  let v₂₄ ← Bytes.read64 data 312
  let v₂₅ ← Bytes.read64 data 320
  let v₂₆ ← Bytes.read64 data 328
  let v₂₇ ← Bytes.read64 data 336
  let v₂₈ ← Bytes.read64 data 344
  let v₂₉ ← Bytes.read64 data 352
  let v₃₀ ← Bytes.read64 data 360
  let v₃₁ ← Bytes.read64 data 368
  let v₃₂ ← Bytes.read64 data 376
  let v₃₃ ← Bytes.read64 data 384
  let v₃₄ ← Bytes.read64 data 392
  let v₃₅ ← Bytes.read64 data 400
  let v₃₆ ← Bytes.read64 data 408
  let v₃₇ ← Bytes.read64 data 416
  let v₃₈ ← Bytes.read64 data 424
  let v₃₉ ← Bytes.read64 data 432
  let v₄₀ ← Bytes.read64 data 440
  let v₄₁ ← Bytes.read64 data 448
  some ({ status := v₁, reserved := v₂, maxFrontBps := v₃, marketId := v₄, dex := v₅, oracleAuth := v₆, rewardRecipient := v₇, insuranceAuth := v₈, bufferAuth := v₉, rentTo := v₁₀, imBps := v₁₁, mmBps := v₁₂, liqFeeBps := v₁₃, tradeFeeBps := v₁₄, maxMoveBps := v₁₅, maxOi := v₁₆, minMm := v₁₇, maxStaleness := v₁₈, fundingCfg := v₁₉, markPrice := v₂₀, lastOracleSlot := v₂₁, premiumEwma := v₂₂, kLong := v₂₃, kShort := v₂₄, oiLong := v₂₅, oiShort := v₂₆, rawBasisLong := v₂₇, rawBasisShort := v₂₈, activeLegs := v₂₉, realizedPool := v₃₀, insurance := v₃₁, totalPosPnl := v₃₂, insFronted := v₃₃, buffer := v₃₄, rewardAccrued := v₃₅, resolvedNum := v₃₆, resolvedDen := v₃₇, remLong := v₃₈, remShort := v₃₉, premiumSlot := v₄₀, fundingOwed := v₄₁ } : Percolator.Rec.Market)

/-- src/next/records.ts:85 -/
def readPortfolio (make : ByteArray → Option LeanSVM.Verify.Pubkey) (data : ByteArray) : Option PercolatorTs.ReadPortfolio := do
  Bytes.stopIf (¬ ((data.size = 904) ∧ (Bytes.latin1 data 0 4 = "PFLO")))
  let v₁ ← Bytes.read32 data 4
  let v₂ ← make (data.extract 8 40)
  let v₃ ← make (data.extract 40 72)
  let v₄ ← make (data.extract 72 104)
  let v₅ ← Bytes.read64 data 104
  let v₆ ← Bytes.read64 data 112
  let v₇ ← Bytes.read64 data 120
  let v₈ ← Bytes.read64 data 128
  let v₉ ← Bytes.read8 data 136
  let v₁₀ ← Bytes.read8 data 137
  let v₁₁ ← Bytes.read16 data 138
  let v₁₂ ← Bytes.read32 data 140
  let v₁₃ ← Bytes.read64 data 144
  let v₁₄ ← make (data.extract 152 184)
  let v₁₅ ← Bytes.read64 data 184
  let v₁₆ ← Bytes.read64 data 192
  let v₁₇ ← Bytes.read64 data 200
  let v₁₈ ← Bytes.read64 data 208
  let v₁₉ ← Bytes.read64 data 216
  let v₂₀ ← Bytes.read64 data 224
  let v₂₁ ← Bytes.read8 data 232
  let v₂₂ ← Bytes.read8 data 233
  let v₂₃ ← Bytes.read16 data 234
  let v₂₄ ← Bytes.read32 data 236
  let v₂₅ ← Bytes.read64 data 240
  let v₂₆ ← make (data.extract 248 280)
  let v₂₇ ← Bytes.read64 data 280
  let v₂₈ ← Bytes.read64 data 288
  let v₂₉ ← Bytes.read64 data 296
  let v₃₀ ← Bytes.read64 data 304
  let v₃₁ ← Bytes.read64 data 312
  let v₃₂ ← Bytes.read64 data 320
  let v₃₃ ← Bytes.read8 data 328
  let v₃₄ ← Bytes.read8 data 329
  let v₃₅ ← Bytes.read16 data 330
  let v₃₆ ← Bytes.read32 data 332
  let v₃₇ ← Bytes.read64 data 336
  let v₃₈ ← make (data.extract 344 376)
  let v₃₉ ← Bytes.read64 data 376
  let v₄₀ ← Bytes.read64 data 384
  let v₄₁ ← Bytes.read64 data 392
  let v₄₂ ← Bytes.read64 data 400
  let v₄₃ ← Bytes.read64 data 408
  let v₄₄ ← Bytes.read64 data 416
  let v₄₅ ← Bytes.read8 data 424
  let v₄₆ ← Bytes.read8 data 425
  let v₄₇ ← Bytes.read16 data 426
  let v₄₈ ← Bytes.read32 data 428
  let v₄₉ ← Bytes.read64 data 432
  let v₅₀ ← make (data.extract 440 472)
  let v₅₁ ← Bytes.read64 data 472
  let v₅₂ ← Bytes.read64 data 480
  let v₅₃ ← Bytes.read64 data 488
  let v₅₄ ← Bytes.read64 data 496
  let v₅₅ ← Bytes.read64 data 504
  let v₅₆ ← Bytes.read64 data 512
  let v₅₇ ← Bytes.read8 data 520
  let v₅₈ ← Bytes.read8 data 521
  let v₅₉ ← Bytes.read16 data 522
  let v₆₀ ← Bytes.read32 data 524
  let v₆₁ ← Bytes.read64 data 528
  let v₆₂ ← make (data.extract 536 568)
  let v₆₃ ← Bytes.read64 data 568
  let v₆₄ ← Bytes.read64 data 576
  let v₆₅ ← Bytes.read64 data 584
  let v₆₆ ← Bytes.read64 data 592
  let v₆₇ ← Bytes.read64 data 600
  let v₆₈ ← Bytes.read64 data 608
  let v₆₉ ← Bytes.read8 data 616
  let v₇₀ ← Bytes.read8 data 617
  let v₇₁ ← Bytes.read16 data 618
  let v₇₂ ← Bytes.read32 data 620
  let v₇₃ ← Bytes.read64 data 624
  let v₇₄ ← make (data.extract 632 664)
  let v₇₅ ← Bytes.read64 data 664
  let v₇₆ ← Bytes.read64 data 672
  let v₇₇ ← Bytes.read64 data 680
  let v₇₈ ← Bytes.read64 data 688
  let v₇₉ ← Bytes.read64 data 696
  let v₈₀ ← Bytes.read64 data 704
  let v₈₁ ← Bytes.read8 data 712
  let v₈₂ ← Bytes.read8 data 713
  let v₈₃ ← Bytes.read16 data 714
  let v₈₄ ← Bytes.read32 data 716
  let v₈₅ ← Bytes.read64 data 720
  let v₈₆ ← make (data.extract 728 760)
  let v₈₇ ← Bytes.read64 data 760
  let v₈₈ ← Bytes.read64 data 768
  let v₈₉ ← Bytes.read64 data 776
  let v₉₀ ← Bytes.read64 data 784
  let v₉₁ ← Bytes.read64 data 792
  let v₉₂ ← Bytes.read64 data 800
  let v₉₃ ← Bytes.read8 data 808
  let v₉₄ ← Bytes.read8 data 809
  let v₉₅ ← Bytes.read16 data 810
  let v₉₆ ← Bytes.read32 data 812
  let v₉₇ ← Bytes.read64 data 816
  let v₉₈ ← make (data.extract 824 856)
  let v₉₉ ← Bytes.read64 data 856
  let v₁₀₀ ← Bytes.read64 data 864
  let v₁₀₁ ← Bytes.read64 data 872
  let v₁₀₂ ← Bytes.read64 data 880
  let v₁₀₃ ← Bytes.read64 data 888
  let v₁₀₄ ← Bytes.read64 data 896
  some ({ reserved := v₁, dex := v₂, owner := v₃, matcherCtx := v₄, capital := v₅, totalLockedMm := v₆, totalMm := v₇, totalIm := v₈, legs := (Bytes.kept [
    (decide (v₉.toNat ≠ 0), ({ active := v₉, side := v₁₀, reserved := v₁₁, reserved2 := v₁₂, marketId := v₁₃, market := v₁₄, rawBasis := v₁₅, entryK := v₁₆, posPnl := v₁₇, cachedMm := v₁₈, cachedIm := v₁₉, lockedMm := v₂₀, place := (0 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₂₁.toNat ≠ 0), ({ active := v₂₁, side := v₂₂, reserved := v₂₃, reserved2 := v₂₄, marketId := v₂₅, market := v₂₆, rawBasis := v₂₇, entryK := v₂₈, posPnl := v₂₉, cachedMm := v₃₀, cachedIm := v₃₁, lockedMm := v₃₂, place := (1 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₃₃.toNat ≠ 0), ({ active := v₃₃, side := v₃₄, reserved := v₃₅, reserved2 := v₃₆, marketId := v₃₇, market := v₃₈, rawBasis := v₃₉, entryK := v₄₀, posPnl := v₄₁, cachedMm := v₄₂, cachedIm := v₄₃, lockedMm := v₄₄, place := (2 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₄₅.toNat ≠ 0), ({ active := v₄₅, side := v₄₆, reserved := v₄₇, reserved2 := v₄₈, marketId := v₄₉, market := v₅₀, rawBasis := v₅₁, entryK := v₅₂, posPnl := v₅₃, cachedMm := v₅₄, cachedIm := v₅₅, lockedMm := v₅₆, place := (3 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₅₇.toNat ≠ 0), ({ active := v₅₇, side := v₅₈, reserved := v₅₉, reserved2 := v₆₀, marketId := v₆₁, market := v₆₂, rawBasis := v₆₃, entryK := v₆₄, posPnl := v₆₅, cachedMm := v₆₆, cachedIm := v₆₇, lockedMm := v₆₈, place := (4 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₆₉.toNat ≠ 0), ({ active := v₆₉, side := v₇₀, reserved := v₇₁, reserved2 := v₇₂, marketId := v₇₃, market := v₇₄, rawBasis := v₇₅, entryK := v₇₆, posPnl := v₇₇, cachedMm := v₇₈, cachedIm := v₇₉, lockedMm := v₈₀, place := (5 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₈₁.toNat ≠ 0), ({ active := v₈₁, side := v₈₂, reserved := v₈₃, reserved2 := v₈₄, marketId := v₈₅, market := v₈₆, rawBasis := v₈₇, entryK := v₈₈, posPnl := v₈₉, cachedMm := v₉₀, cachedIm := v₉₁, lockedMm := v₉₂, place := (6 : Nat) } : PercolatorTs.PlacedLeg)),
    (decide (v₉₃.toNat ≠ 0), ({ active := v₉₃, side := v₉₄, reserved := v₉₅, reserved2 := v₉₆, marketId := v₉₇, market := v₉₈, rawBasis := v₉₉, entryK := v₁₀₀, posPnl := v₁₀₁, cachedMm := v₁₀₂, cachedIm := v₁₀₃, lockedMm := v₁₀₄, place := (7 : Nat) } : PercolatorTs.PlacedLeg))]) } : PercolatorTs.ReadPortfolio)

end Records
