import Percolator.Core.Audit.Positions
import PercolatorTs.Generated

/-!
# What is promised about `src/next/keeper.ts`

The keeper refreshes portfolios that aren't up to date, and `isUpToDate` decides which those are. The first promise
says that it decides right. It rests on two sums that the keeper copies from the on-chain program: the last two promises
say that the copies are right.

The left side of each `=` is made from the TypeScript (`Generated.lean`), the right side is percolator-lean's own
definition. `some` means that the TypeScript gives back a number, and doesn't throw.

`Sane` is percolator-lean's promise about every account that its program made (`Core/Audit/Positions.lean`).
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- The keeper has read the accounts right, all at one moment: the portfolio `p` as `P`, and the market of each of its positions. A market is
    looked up under the text of its key. Nothing else is assumed about `toBase58`: only that this finds the right market. -/
structure HasRead (toBase58 : Pubkey → String) (c : Chain) (p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market) : Prop where
  header : P.toPortfolio = portfolioAt c p
  legs : P.legs = positions c p
  markets : ∀ l ∈ positions c p, markets (toBase58 l.market) = some (marketAt c l.market)

/-- **The keeper says that a portfolio is up to date exactly when it is**: when a refresh now would change nothing, as
    `Positions.UpToDate` has it. And it always answers: it doesn't throw. -/
def UpToDateMatches : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets →
    ∃ answer, Keeper.isUpToDate toBase58 P markets none = some answer ∧ (answer = true ↔ UpToDate c p)

/-- What `UpToDate` asks of one position. -/
def Current (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop :=
  let m := marketAt c l.market
  (l.side ≠ SIDE_FLAT → l.entryK = index m l.side ∧ l.cachedMm.toNat = mm l m ∧ l.cachedIm.toNat = im l m) ∧
  payable m m.totalPosPnl.toNat l.posPnl.toNat = 0 ∧ l.lockedMm ≤ l.cachedMm ∧
  ((portfolioAt c p).capital = 0 ∨ l.lockedMm = l.cachedMm)

/-- With a list of our own markets, it says yes exactly when each position in one of these markets is up to date. The
    positions in other markets don't count. -/
def OursMatches : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market) (ours : String → Bool),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets →
    ∃ answer, Keeper.isUpToDate toBase58 P markets (some ours) = some answer ∧
      (answer = true ↔ ∀ l ∈ positions c p, ours (toBase58 l.market) = true → Current c p l)

/-- For every position of every portfolio, the keeper works out the margin that the program works out. -/
def MarginMatches : Prop :=
  ∀ (c : Chain) (pid dex p : Pubkey), Sane c pid dex → PortfolioOf c pid dex p → ∀ l ∈ positions c p, ∀ bps : UInt64,
    Keeper.marginNeeded l (marketAt c l.market) bps.toNat = some ↑(marginNeeded l (marketAt c l.market) bps)

/-- For every position of every portfolio, the keeper works out what the program would pay now of its booked gain. -/
def PayableMatches : Prop :=
  ∀ (c : Chain) (pid dex p : Pubkey), Sane c pid dex → PortfolioOf c pid dex p → ∀ l ∈ positions c p,
    let m := marketAt c l.market
    Keeper.payable m l.posPnl.toNat = some ↑(payable m m.totalPosPnl.toNat l.posPnl.toNat)

end PercolatorTs
