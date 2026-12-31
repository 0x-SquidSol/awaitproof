import PercolatorTs.TakeoverClaim

/-!
# What is promised about `spare` and `affordable` in `src/next/keeper.ts`

When the keeper takes over a position, it asks for as many contracts as its own portfolio can carry: `affordable(spare(p), m)`. The
comments there say "about", and that asking for more than needed is fine. Here is what "about" means, measured with the margin that the
program asks for (`Accounts.marginNeeded` at the market's initial rate, which is `im`).

- It is never too few, but for one amount of money: exactly the market's `minMm`.
- It can be too many, but then the margin is only 1 of the smallest units of money above what is there. On a side that was cut,
  the margin has a cushion on top, and that isn't counted at all.
- Who can pay for the whole position asks for enough, and then the program does the takeover.
- **It can be a number that doesn't fit into the call**, which has 64 bits for it (`Fits`). Then `u64` in `wire.ts` throws, and nothing is
  sent.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash)

/-- `spare` is the money that the initial margins leave, or 0. -/
def SpareMatches : Prop := ∀ P : Portfolio, Keeper.spare P = ↑(cash P.toPortfolio - P.totalIm.toNat)

/-- A market where the keeper can work out an amount. One without a price has no positions (`Sane`), and none can be made with an initial
    margin of 0 (`CreateMarket.Sound`). -/
def HasRate (m : Rec.Market) : Prop := m.markPrice ≠ 0 ∧ m.imBps ≠ 0 ∧ m.imBps ≤ BPS_DEN

/-- The part of the margin that is only there on a side that was cut: for the rounding. -/
def cushion (l : Rec.Leg) (m : Rec.Market) : Nat :=
  if sideUnits l m ≤ sideContracts l m then 0 else divUp (contractsUp l m) 2_000_000

/-- Without a price, or with no more money than the least margin, the answer is 0, whatever else is in the market. -/
def NothingWithout : Prop := ∀ (money : Int) (m : Rec.Market), m.markPrice = 0 ∨ money ≤ m.minMm.toNat → Keeper.affordable money m = some 0

/-- **Never too few.** If the money covers the initial margin of a position, the answer is at least its contracts. It has to be more than
    `minMm`: with exactly that, the answer is 0, although a small position needs no more (`Edges`). -/
def NeverTooFew : Prop :=
  ∀ (money : Nat) (m : Rec.Market) (l : Rec.Leg), HasRate m → m.minMm.toNat < money → im l m ≤ money →
    ∃ a : Nat, Keeper.affordable money m = some ↑a ∧ contractsUp l m ≤ a

/-- **Hardly too many.** A position with no more contracts than the answer needs at most the money, 1 more for the rounding, and the
    cushion. Without that 1 if the rate divides 10,000, as 5% does. -/
def HardlyTooMany : Prop :=
  ∀ (money : Nat) (m : Rec.Market), HasRate m → ∃ a : Nat, Keeper.affordable money m = some ↑a ∧
    ∀ l : Rec.Leg, 0 < contractsUp l m → contractsUp l m ≤ a →
      im l m ≤ money + 1 + cushion l m ∧ (BPS_DEN.toNat % m.imBps.toNat = 0 → im l m ≤ money + cushion l m)

/-- **Who can pay for the whole position gets it.** A call to take over asks for what the keeper works out for the taker. Everything else is
    as the program wants it, and the taker is ready (`TakerIsReady`: with the money for the initial margin of the whole position). Then
    the program does it, and takes all that is needed. -/
def ReadyTakerSucceeds : Prop :=
  ∀ (r : Call) (vault : Pubkey) (P : Portfolio),
    Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct →
    PortfolioOf r.c r.pid r.dex.key r.loser.key → UpToDate r.c r.loser.key →
    (r.hit.qty = r.hit.needed → r.Allowed) → r.TakerIsReady → r.hit.m.activeLegs.toNat < 2 ^ 63 →
    P.toPortfolio = r.taker.before → HasRate r.hit.m → (r.hit.m.minMm.toNat : Int) < Keeper.spare P →
    ∃ a : Nat, Keeper.affordable (Keeper.spare P) r.hit.m = some ↑a ∧ (r.hit.asks.toNat = a → r.ok ∧ r.hit.qty = r.hit.needed)

/-- **When the answer fits into the call**, and that it doesn't always. The second line is a million dollars, in a market at 0.000001
    dollars per coin with an initial margin of 5%. The more money and the lower the price and the rate, the sooner it happens. It takes
    a very cheap coin: a market has at most 10 million coins (`MAX_OI`), and at that price they are worth 10 dollars together. -/
def Fits : Prop :=
  (∀ (money : Nat) (m : Rec.Market), HasRate m → m.minMm.toNat < money →
    ∃ a : Nat, Keeper.affordable money m = some ↑a ∧ (a < 2 ^ 64 ↔ money * 10 ^ 10 < 2 ^ 64 * (m.imBps.toNat * m.markPrice.toNat))) ∧
  (∀ m : Rec.Market, m.markPrice = 1 → m.imBps = 500 → m.minMm.toNat < 10 ^ 12 → Keeper.affordable (10 ^ 12) m = some (2 * 10 ^ 19)) ∧
  2 ^ 64 < 2 * 10 ^ 19

/-- The two exceptions above are real. A position whose margin is all the money there is, and the answer is 0. And one with as many
    contracts as the answer, on a side that wasn't cut, whose margin is 1 more than the money. -/
def Edges : Prop :=
  (∃ (m : Rec.Market) (l : Rec.Leg) (money : Nat), HasRate m ∧ 0 < contracts l m ∧ im l m = money ∧ Keeper.affordable money m = some 0) ∧
  (∃ (m : Rec.Market) (l : Rec.Leg) (money : Nat), HasRate m ∧ cushion l m = 0 ∧
    Keeper.affordable money m = some ↑(contractsUp l m) ∧ im l m = money + 1)

end PercolatorTs
