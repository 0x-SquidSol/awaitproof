import Percolator.Core.Audit.Takeover
import PercolatorTs.Claim

/-!
# What is promised about `takeable` in `src/next/keeper.ts`

`takeable` lists the positions of a portfolio that can be taken over now. On a visit the keeper (`tend.ts`) tries to take over
the first one that is in one of its own markets.
The first promise says which positions are on the list, and in which order. The second one says that percolator-lean's
page about takeovers (`Core/Audit/Takeover.lean`) means the same positions, for every call to the program.

A takeover also needs both portfolios to be up to date, and `takeable` doesn't look at that: the keeper refreshes first, and
again in the same transaction. The promises here hold for every portfolio, up to date or not.

`takeable` is told which slot it is, to know how old a price is. The promises are for the slot that the chain is at
(`c.slot`), like the accounts, which are read at that moment (`HasRead`).
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash lacks)

/-- The market is active, and its price is young. -/
def Counts (c : Chain) (l : Rec.Leg) : Prop := (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market)

open Classical in
/-- The unpaid gains of `p` that hold off a takeover: all of them, in active markets with a young price. -/
noncomputable def gains (c : Chain) (p : Pubkey) : Nat :=
  ((positions c p).map fun l => if Counts c l then l.posPnl.toNat else 0).sum

/-- What a takeover asks of the position `l` of `p`: its market is active and has a young price, it is worth a contract, its
    lock isn't full, and `p` has less than all its margins together, or less than three fifths of this one. -/
def Takeable (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop :=
  let h := portfolioAt c p
  Counts c l ∧ l.side ≠ SIDE_FLAT ∧ 0 < contracts l (marketAt c l.market) ∧ l.lockedMm < l.cachedMm ∧
  (cash h + gains c p < h.totalMm.toNat ∨
    h.capital.toNat + l.lockedMm.toNat + l.posPnl.toNat < l.cachedMm.toNat * 3 / 5)

/-- **The keeper lists exactly the positions that can be taken over**, each market once, and it doesn't throw. The one that
    lacks the largest part of its margin comes first: `lacks a / a.cachedMm` never grows along the list. `engine` is
    whatever the JavaScript engine does to sort, as far as the standard promises it (`Js.Engine`). -/
def TakeableMatches : Prop :=
  ∀ (toBase58 : Pubkey → String) (engine : Awaitproof.Js.Engine) (c : Chain) (pid dex p : Pubkey) (P : Portfolio)
    (markets : String → Option Rec.Market), Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets →
    ∃ answer, Keeper.takeable toBase58 engine P markets c.slot.toNat = some answer ∧
      (∀ l, l ∈ answer ↔ l ∈ positions c p ∧ Takeable c p l) ∧
      (answer.map (·.market)).Nodup ∧
      answer.Pairwise fun a b => lacks b * a.cachedMm.toNat ≤ lacks a * b.cachedMm.toNat

/-- **The program means the same positions.** For every call that asks for a takeover: the position it asks for is on the
    keeper's list exactly when the program's rules for that position hold. They are the parts of `Call.Allowed` that are
    about it: `CanBeTaken`, an active market with a young price, and at least one contract. `Allowed` asks more, which this
    list says nothing about: that both portfolios are up to date, and what it asks of the taker, of the amount, and of how
    the call is made. -/
def ProgramAgrees : Prop :=
  ∀ (toBase58 : Pubkey → String) (engine : Awaitproof.Js.Engine) (r : Call) (P : Portfolio) (markets : String → Option Rec.Market),
    Sane r.c r.pid r.dex.key → PortfolioOf r.c r.pid r.dex.key r.loser.key → HasRead toBase58 r.c r.loser.key P markets →
    ∃ answer, Keeper.takeable toBase58 engine P markets r.c.slot.toNat = some answer ∧
      (r.hit.x ∈ answer ↔ r.hit.m.status = STATUS_ACTIVE ∧ Young r.c r.hit.m ∧ r.CanBeTaken ∧ 0 < r.hit.held)

/-- So nobody is missing on the list: when the program allows a takeover, its position is on it. (By sentence 1 of that page
    a takeover succeeds only if it is allowed.) -/
def NobodyIsMissed : Prop :=
  ∀ (toBase58 : Pubkey → String) (engine : Awaitproof.Js.Engine) (r : Call) (P : Portfolio) (markets : String → Option Rec.Market),
    Sane r.c r.pid r.dex.key → HasRead toBase58 r.c r.loser.key P markets → r.Allowed →
    ∃ answer, Keeper.takeable toBase58 engine P markets r.c.slot.toNat = some answer ∧ r.hit.x ∈ answer

/-- The contracts that a position is worth, as `Positions.contracts` has them. -/
def ContractsMatch : Prop := ∀ (l : Rec.Leg) (m : Rec.Market), Keeper.contractsOf l m = some ↑(contracts l m)

end PercolatorTs
