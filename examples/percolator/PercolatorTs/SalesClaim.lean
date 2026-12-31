import Percolator.Core.Audit.TradeOp23
import PercolatorTs.TakeoverClaim

/-!
# What is promised about `sales` and `smaller` in `src/next/keeper.ts`

The keeper sells what it took over, to a market maker's portfolio. `sales` makes an order for each position that can be closed now, and
`smaller` gives the sizes to try, when the maker has no margin for all of it.

- There is an order for each position in an active market with a young price that is worth a contract, and no other.
- It closes the position: on the other side, all of it, and no further from the mark than `worstBps`.
- The program (`Core/Audit/TradeOp23.lean`) finds nothing wrong with such an order. And when it accepts a call with one, the position
  gets smaller by what was traded, never turns around, and the price was no worse than that.
- A position that is worth a contract and has no order is one where the maker's program would be told that the price is old. The PropAMM
  quotes nothing then (`Quote.Answerable` in `Matchers/Audit/PropAmm.lean`).

How an order gets into a call is up to `saleSteps` and `core.ts`, which aren't covered. `Placed` says what it has to look like there.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (position OrderLine)
open Percolator.Core.Audit.TradeOp23 (Call row)

/-- The fields of a `Sale` in `keeper.ts`. -/
structure Sale where
  (limit : Nat) (market : Pubkey) (marketId maxQty : Nat) (takerBuys : Bool)
/-- The same as the translation has it: a tuple, with the fields in the order of their names. -/
def Sale.given (s : Sale) : Int × Pubkey × Int × Int × Bool := (s.limit, s.market, s.marketId, s.maxQty, s.takerBuys)

/-- The position is worth a contract, its market is active and has a young price. -/
def CanSell (c : Chain) (l : Rec.Leg) : Prop := l.side ≠ SIDE_FLAT ∧ Counts c l ∧ 0 < contracts l (marketAt c l.market)

/-- `worst` basis points of the mark, rounded down. -/
def room (m : Rec.Market) (worst : Nat) : Nat := m.markPrice.toNat * worst / 10000

/-- `answer` is what `sales` gives, at the slot of the chain. -/
def Sells (toBase58 : Pubkey → String) (c : Chain) (P : Portfolio) (markets : String → Option Rec.Market) (worst : Nat) (answer : List Sale) : Prop :=
  Keeper.sales toBase58 P markets c.slot.toNat worst = some (answer.map Sale.given)

/-- `answer` has one order for each position of `p` that can be closed now, and that order is for all of it, within `worst`. -/
def RightSales (c : Chain) (p : Pubkey) (worst : Nat) (answer : List Sale) : Prop :=
  (answer.map (·.market)).Nodup ∧ (∀ k, k ∈ answer.map (·.market) ↔ ∃ l ∈ positions c p, l.market = k ∧ CanSell c l) ∧
  ∀ s ∈ answer, let m := marketAt c s.market
    s.marketId = m.marketId.toNat ∧ 0 < s.maxQty ∧ s.maxQty < 2 ^ 64 ∧
    position c p s.market = (if s.takerBuys then -(s.maxQty : Int) else s.maxQty) ∧
    s.limit = (if s.takerBuys then m.markPrice.toNat + room m worst else max (m.markPrice.toNat - room m worst) 1) ∧
    (worst ≤ 10000 → s.limit < 2 ^ 64)

/-- **One order for each position that can be closed now**, for all of it, and it doesn't throw. A long position is sold, for no less than the mark
    less `worst` basis points, and at least 1. A short one is bought back, for no more than the mark and as much. All numbers fit in the 64 bits
    that a call has for them. -/
def SalesMatch : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market) (worst : Nat),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets →
    ∃ answer, Sells toBase58 c P markets worst answer ∧ RightSales c p worst answer

/-- The order `o` of a call is the sale `s`, or a part of it: at its limit, and it may only reduce. -/
def Placed (s : Sale) (o : OrderLine) : Prop :=
  o.market = s.market ∧ o.flag1 = true ∧ o.flag2 = s.takerBuys ∧ 0 < o.qty.toNat ∧ o.qty.toNat ≤ s.maxQty ∧ o.price.toNat = s.limit

/-- **The program finds nothing wrong with such an order**: it has a limit, its market has a price and is active (all that `Call.Allowed` asks of an
    order by itself), the seller holds all that is to be sold, so it can be filled in full and still only reduce (`Fill.Fits`), and the maker's
    program isn't told that the price is old. -/
def SaleStands : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market) (worst : Nat) (answer : List Sale),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets → Sells toBase58 c P markets worst answer →
    ∀ s ∈ answer, ∀ o, Placed s o →
      o.price ≠ 0 ∧ 0 < (marketAt c o.market).markPrice ∧ (marketAt c o.market).status = STATUS_ACTIVE ∧
      (o.qty.toNat : Int) ≤ (if o.flag2 then -position c p o.market else position c p o.market) ∧
      ∀ maker, (row c maker o).oldPrice = false

/-- What the call `t` did to the position in the market of `s`, for the order `o`. -/
def Kept (t : Call) (worst : Nat) (s : Sale) (o : OrderLine) : Prop :=
  let m := marketAt t.c s.market
  let before := position t.c t.taker.key s.market
  let after := position t.after t.taker.key s.market
  ∃ f ∈ t.fills, f.market = s.market ∧ 0 < f.qty ∧ f.qty ≤ o.qty.toNat ∧
    (if s.takerBuys then f.price ≤ m.markPrice.toNat + room m worst else m.markPrice.toNat ≤ f.price + room m worst) ∧
    (if s.takerBuys then before < 0 ∧ after ≤ 0 else 0 < before ∧ 0 ≤ after) ∧
    after.natAbs + f.qty ≤ before.natAbs + 1 ∧ before.natAbs ≤ after.natAbs + f.qty + 1 ∧
    (f.Uncut t.c → after.natAbs + f.qty = before.natAbs)

/-- **When the program accepts a call with such an order, the position gets smaller, at a price within `worst`.** It was filled with something, and
    with no more than was asked. The position is smaller by as much, and hasn't turned around. Where no liquidation has cut the market this is exact,
    so an order that is filled in full leaves nothing. Otherwise it can be 1 of the smallest units off. -/
def SaleKept : Prop :=
  ∀ (toBase58 : Pubkey → String) (t : Call) (P : Portfolio) (markets : String → Option Rec.Market) (worst : Nat) (answer : List Sale),
    t.Happened → HasRead toBase58 t.c t.taker.key P markets → Sells toBase58 t.c P markets worst answer →
    ∀ s ∈ answer, ∀ o ∈ t.orders, Placed s o → Kept t worst s o

/-- **What has no order couldn't be sold at a young price.** A position that is worth a contract has an order exactly when the maker's program would be told,
    for an order in its market, that the price isn't old. -/
def OnlyOldIsLeft : Prop :=
  ∀ (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : Portfolio) (markets : String → Option Rec.Market) (worst : Nat) (answer : List Sale),
    Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P markets → Sells toBase58 c P markets worst answer →
    ∀ l ∈ positions c p, l.side ≠ SIDE_FLAT → 0 < contracts l (marketAt c l.market) → ∀ maker o, o.market = l.market →
      (l.market ∈ answer.map (·.market) ↔ (row c maker o).oldPrice = false)

/-- **The sizes to try**: all of it first, then always less, and never nothing. -/
def SmallerMatches : Prop :=
  ∀ qty : Nat, ∃ sizes : List Nat, Keeper.smaller qty = some (sizes.map Nat.cast) ∧
    (0 < qty → sizes.head? = some qty) ∧ (∀ q ∈ sizes, 0 < q ∧ q ≤ qty) ∧ sizes.Pairwise fun a b => b < a

end PercolatorTs
