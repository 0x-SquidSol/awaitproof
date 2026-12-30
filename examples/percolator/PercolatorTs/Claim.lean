import Percolator.Core.Audit.Positions
import PercolatorTs.Generated

/-!
# What is promised about `src/next/keeper.ts`

The keeper copies two sums of the on-chain program, to know whom to refresh. These say that the copies are right.
The left side of each `=` is made from the TypeScript (`Generated.lean`), the right side is percolator-lean's own
definition. `some` means that the TypeScript gives back a number, and doesn't throw.

`Sane` is percolator-lean's promise about every account that its program made (`Core/Audit/Positions.lean`).
-/
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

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
