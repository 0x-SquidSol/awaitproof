import Percolator.Core.Audit.ClearPosition
import PercolatorTs.Claim

/-!
# What is promised about `deadLegs` in `src/next/keeper.ts`

A position can lose all its contracts while its margin stays locked: each time that a broke position is closed, the other
side of the market loses as many contracts and keeps its units, until a small position there is worth less than one. Anybody may clear such a position. `deadLegs` lists them, and the keeper
(`tend.ts`) clears the first one that is in one of its own markets.

The first promise says which positions are on the list. The other two are about percolator-lean's program itself
(`Core/Audit/ClearPosition.lean`): what is on the list can be cleared, and what can be cleared is on the list.

The accounts that the list is made from are those that the call meets. The keeper reads them earlier, and refreshes the
portfolio in the same transaction, just before. What that refresh, or somebody else, changes in between isn't covered.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition (Call)

/-- The position is open, in an active market, and worth no contract. -/
def Dead (c : Chain) (l : Rec.Leg) : Prop :=
  l.side ≠ SIDE_FLAT ∧ (marketAt c l.market).status = STATUS_ACTIVE ∧ contracts l (marketAt c l.market) = 0

/-- **The keeper lists exactly the dead positions**, each market once, and it doesn't throw. -/
def DeadMatches : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets →
    ∃ answer, Keeper.deadLegs toBase58 P markets = some answer ∧
      (∀ l, l ∈ answer ↔ l ∈ positions c p ∧ Dead c l) ∧ (answer.map (·.market)).Nodup

/-- **What is on the list can be cleared**: the program accepts the call, whoever makes it. The call has to be made as that
    page says: its two accounts, both writable, and one byte of data. The portfolio has to be up to date, which is what
    the refresh before it is for. The DEX is one that the program made, and its vault holds what it owes. -/
def ClearingWorks : Prop :=
  ∀ (toBase58 : Pubkey → String) (r : Call) (vault : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market),
    Sane r.c r.pid r.dex → VaultCovers r.c r.pid r.dex vault →
    PortfolioOf r.c r.pid r.dex r.pfl.key →
    r.metas.length = 2 → r.mkt.writable → r.pfl.writable → r.ix.size = 1 →
    UpToDate r.c r.pfl.key → HasRead toBase58 r.c r.pfl.key P markets →
    ∃ answer, Keeper.deadLegs toBase58 P markets = some answer ∧ ((∃ l ∈ answer, l.market = r.mkt.key) → r.ok)

/-- **What can be cleared is on the list**: when the program clears a position in an active market, the keeper has it on the
    list. (In a market that winds down the program clears any position. Those aren't on this list.) -/
def NoDeadIsMissed : Prop :=
  ∀ (toBase58 : Pubkey → String) (r : Call) (P : Portfolio) (markets : String → Option Rec.Market),
    r.Happened → r.m.status = STATUS_ACTIVE → HasRead toBase58 r.c r.pfl.key P markets →
    ∃ answer, Keeper.deadLegs toBase58 P markets = some answer ∧ ∃ l ∈ answer, l.market = r.mkt.key

end PercolatorTs
