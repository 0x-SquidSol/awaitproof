import PercolatorTs.ReadClaim
import PercolatorTs.GeneratedSource

/-!
# The same promises, about the TypeScript itself

In `ReadClaim.lean` the left side is a translation, and one has to trust `tool/records.ts` that it is right. Here the left side is
the file: `Records.source` is all of `src/next/records.ts` without its types (`GeneratedSource.lean`), and
`lean/Awaitproof/Source.lean` says what running it does. So for these promises nobody has to trust the translation. What is left to
trust is that page, that `tool/source.ts` wrote down what stands in the file, and that what the file imports can be loaded and leaves
what JavaScript comes with alone, such as `Object.entries`.

`Records.source.call (web3 make) "readMarket" [.bytes data]`: load the file, and call the `readMarket` that it exports with a `Buffer`. That
is the first call. For the later ones there is a check, and no proof: `SourceChangesNothing`.
-/
namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM.Verify Percolator Percolator.Core.Audit

/-- What `records.ts` imports: `new PublicKey(bytes)` does what `make` says. -/
def web3 (make : ByteArray → Option Pubkey) : World Pubkey := .ofBytes "@solana/web3.js" "PublicKey" make

/-- A market as an object in JavaScript: `u64` is a `bigint`, smaller numbers are a `number`. -/
def marketJs (m : Rec.Market) : V Pubkey := .obj [
  ("status", .num m.status.toNat), ("reserved", .num m.reserved.toNat), ("maxFrontBps", .num m.maxFrontBps.toNat),
  ("marketId", .big m.marketId.toNat), ("dex", .made m.dex), ("oracleAuth", .made m.oracleAuth),
  ("rewardRecipient", .made m.rewardRecipient), ("insuranceAuth", .made m.insuranceAuth), ("bufferAuth", .made m.bufferAuth),
  ("rentTo", .made m.rentTo), ("imBps", .big m.imBps.toNat), ("mmBps", .big m.mmBps.toNat), ("liqFeeBps", .big m.liqFeeBps.toNat),
  ("tradeFeeBps", .big m.tradeFeeBps.toNat), ("maxMoveBps", .big m.maxMoveBps.toNat), ("maxOi", .big m.maxOi.toNat),
  ("minMm", .big m.minMm.toNat), ("maxStaleness", .big m.maxStaleness.toNat), ("fundingCfg", .big m.fundingCfg.toNat),
  ("markPrice", .big m.markPrice.toNat), ("lastOracleSlot", .big m.lastOracleSlot.toNat),
  ("premiumEwma", .big m.premiumEwma.toNat), ("kLong", .big m.kLong.toNat), ("kShort", .big m.kShort.toNat),
  ("oiLong", .big m.oiLong.toNat), ("oiShort", .big m.oiShort.toNat), ("rawBasisLong", .big m.rawBasisLong.toNat),
  ("rawBasisShort", .big m.rawBasisShort.toNat), ("activeLegs", .big m.activeLegs.toNat),
  ("realizedPool", .big m.realizedPool.toNat), ("insurance", .big m.insurance.toNat), ("totalPosPnl", .big m.totalPosPnl.toNat),
  ("insFronted", .big m.insFronted.toNat), ("buffer", .big m.buffer.toNat), ("rewardAccrued", .big m.rewardAccrued.toNat),
  ("resolvedNum", .big m.resolvedNum.toNat), ("resolvedDen", .big m.resolvedDen.toNat), ("remLong", .big m.remLong.toNat),
  ("remShort", .big m.remShort.toNat), ("premiumSlot", .big m.premiumSlot.toNat), ("fundingOwed", .big m.fundingOwed.toNat)]
/-- A position as an object in JavaScript. -/
def legJs (l : PlacedLeg) : V Pubkey := .obj [
  ("active", .num l.active.toNat), ("side", .num l.side.toNat), ("reserved", .num l.reserved.toNat),
  ("reserved2", .num l.reserved2.toNat), ("marketId", .big l.marketId.toNat), ("market", .made l.market),
  ("rawBasis", .big l.rawBasis.toNat), ("entryK", .big l.entryK.toNat), ("posPnl", .big l.posPnl.toNat),
  ("cachedMm", .big l.cachedMm.toNat), ("cachedIm", .big l.cachedIm.toNat), ("lockedMm", .big l.lockedMm.toNat),
  ("place", .num l.place)]
/-- A portfolio as an object in JavaScript. -/
def portfolioJs (p : ReadPortfolio) : V Pubkey := .obj [
  ("reserved", .num p.reserved.toNat), ("dex", .made p.dex), ("owner", .made p.owner), ("matcherCtx", .made p.matcherCtx),
  ("capital", .big p.capital.toNat), ("totalLockedMm", .big p.totalLockedMm.toNat), ("totalMm", .big p.totalMm.toNat),
  ("totalIm", .big p.totalIm.toNat), ("legs", .list (p.legs.map legJs))]

/-- **The `readMarket` in the file gives back what the program reads**: an object with these 41 fields and no others. It throws
    exactly when the bytes don't look like a market. -/
def SourceReadsMarket : Prop :=
  ∀ make, KeepsKeys make → ∀ data : ByteArray,
    Records.source.call (web3 make) "readMarket" [.bytes data] =
      if LooksLikeMarket data then .ok (marketJs (Rec.Market.readBytes data)) else .throws

/-- **The `readPortfolio` in the file gives back what the program reads**: the header, and of the eight places those that are taken. It
    throws exactly when the bytes don't look like a portfolio. -/
def SourceReadsPortfolio : Prop :=
  ∀ make, KeepsKeys make → ∀ data : ByteArray,
    Records.source.call (web3 make) "readPortfolio" [.bytes data] =
      if LooksLikePortfolio data then .ok (portfolioJs {
        toPortfolio := Rec.Portfolio.readBytes data
        legs := ((List.range 8).map fun j => { toLeg := positionIn data j, place := j }).filter (·.active ≠ 0) })
      else .throws

/-- **The check for the later calls finds nothing** in the file that could change a table. What it looks for, and that it is a check of the
    text and no more, stands in `Source.lean`. That other files leave the tables alone that this one exports, it can't see. -/
def SourceChangesNothing : Prop := Records.source.changesNothing = true

/-- **The translation does what the file does**, for all bytes and whatever `new PublicKey(…)` does with them. The promises in
    `ReadClaim.lean` about the keeper use this translation. -/
def TranslationFollows : Prop :=
  ∀ (make : ByteArray → Option Pubkey) (data : ByteArray),
    Records.source.call (web3 make) "readMarket" [.bytes data] = result (Records.readMarket make data) marketJs ∧
    Records.source.call (web3 make) "readPortfolio" [.bytes data] = result (Records.readPortfolio make data) portfolioJs

end PercolatorTs
