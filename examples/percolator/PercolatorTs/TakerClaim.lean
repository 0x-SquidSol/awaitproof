import PercolatorTs.AffordClaim

/-!
# What is promised about `takerFor` in `src/next/keeper.ts`

The keeper has portfolios of its own, and `takerFor` picks the one that takes a position over: `null` if none can, or else the portfolio and how
many contracts to ask for. The comment there says that it has a free place, or is flat or on the same side in this market, and that it
is the one that can carry most.

- That is what it gives, whoever is on the list, and it never throws.
- The program means the same portfolios: it never lets another one take the position.
- If one of the keeper's portfolios can pay for the whole position, the answer isn't `null`, and asks for all contracts.
- The program then does the takeover, if the one that was picked has nothing in this market yet. For one that already has a position there,
  percolator-lean promises no success (`Takeover.Works`), so nothing is promised here either.

"Most" is counted in contracts and not in money. Two that carry equally many can differ by less than the margin of the next
contract, and then the one that stands first is taken.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call)

/-- The keeper's portfolios are portfolios of this DEX, and what it has of them is what is on the chain. -/
def OwnRead (c : Chain) (pid dex : Pubkey) (takers : List At) : Prop :=
  ∀ x ∈ takers, PortfolioOf c pid dex x.key ∧ x.value.toPortfolio = portfolioAt c x.key ∧ x.value.legs = positions c x.key

/-- **Who can take the position `l`**: somebody who has a place in its market already, and there no units or units on the same side. Or
    somebody who has no place in it, and a free one. -/
def Suits (c : Chain) (p : Pubkey) (l : Rec.Leg) : Prop :=
  (∃ own ∈ positions c p, own.market = l.market ∧ (own.side = SIDE_FLAT ∨ own.side = l.side)) ∨
  ((∀ own ∈ positions c p, own.market ≠ l.market) ∧ (positions c p).length < 8)

/-- By `affordable` and `spare`, `x` can carry `n` contracts in `m`. How good these two are, is said in `AffordClaim.lean`. -/
def Carries (m : Rec.Market) (x : At) (n : Nat) : Prop := Keeper.affordable (Keeper.spare x.value) m = some ↑n

/-- **The keeper picks somebody who can take the position, and of those one who can carry most.** It gives `null` exactly when none of those
    can carry anything, and it never throws. (A market with an initial margin of 0 can't be made, by `CreateMarket.Sound`.) -/
def TakerMatches : Prop :=
  ∀ (engine : Awaitproof.Js.Engine) (c : Chain) (pid dex : Pubkey) (takers : List At) (l : Rec.Leg) (m : Rec.Market),
    Sane c pid dex → OwnRead c pid dex takers → m.imBps ≠ 0 →
    ∃ answer, Keeper.takerFor engine takers l m = some answer ∧
      (answer = none ↔ ∀ x ∈ takers, Suits c x.key l → Carries m x 0) ∧
      ∀ n t, answer = some (n, t) → t ∈ takers ∧ Suits c t.key l ∧
        ∃ most : Nat, n = most ∧ 0 < most ∧ Carries m t most ∧ ∀ x ∈ takers, Suits c x.key l → ∃ a, Carries m x a ∧ a ≤ most

/-- **The program means the same portfolios.** Whoever took a position over was one of these. And what the program asks of the taker's own place in
    the market (in `Call.Allowed`) holds for all of these. -/
def ProgramAgreesOnTaker : Prop :=
  (∀ r : Call, r.Happened → Suits r.c r.taker.key r.hit.x) ∧
  ∀ r : Call, Sane r.c r.pid r.dex.key → PortfolioOf r.c r.pid r.dex.key r.taker.key → r.hit.x.side ≠ SIDE_FLAT →
    Suits r.c r.taker.key r.hit.x → r.hit.y.side = SIDE_FLAT ∨ r.hit.y.side = r.hit.x.side

/-- **If one of the keeper's portfolios can pay for the whole position, one is picked**, and asked for at least all its contracts. To pay for it is to
    have the initial margin to spare, and more than the market's `minMm` (`NeverTooFew`). -/
def SomebodyIsPicked : Prop :=
  ∀ (engine : Awaitproof.Js.Engine) (c : Chain) (pid dex : Pubkey) (takers : List At) (l : Rec.Leg) (m : Rec.Market),
    Sane c pid dex → OwnRead c pid dex takers → HasRate m → 0 < contractsUp l m →
    (∃ x ∈ takers, Suits c x.key l ∧ (m.minMm.toNat : Int) < Keeper.spare x.value ∧ (im l m : Int) ≤ Keeper.spare x.value) →
    ∃ (n : Nat) (t : At), Keeper.takerFor engine takers l m = some (some (↑n, t)) ∧ contractsUp l m ≤ n

/-- **And then the takeover works.** One of the keeper's portfolios can pay for the whole position, and the call is made for the one that was picked,
    with the amount that came with it. The rest is as the program wants it, and the one that was picked has nothing in this market. Then
    the program does it, and takes all that is needed.

    This is for a side that wasn't cut, and a rate that divides 10,000, as 5% does. Otherwise the one that was picked may lack 1 of the smallest
    units of money and the cushion (`HardlyTooMany`), and the program promises nothing to somebody who does. -/
def PickedSucceeds : Prop :=
  ∀ (engine : Awaitproof.Js.Engine) (r : Call) (vault : Pubkey) (takers : List At) (n : Int) (t : At),
    Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct →
    PortfolioOf r.c r.pid r.dex.key r.loser.key → UpToDate r.c r.loser.key → r.hit.x.side ≠ SIDE_FLAT →
    (r.hit.qty = r.hit.needed → r.Allowed) → r.hit.m.activeLegs.toNat < 2 ^ 63 →
    HasRate r.hit.m → cushion r.hit.x r.hit.m = 0 → BPS_DEN.toNat % r.hit.m.imBps.toNat = 0 →
    OwnRead r.c r.pid r.dex.key takers →
    (∃ x ∈ takers, Suits r.c x.key r.hit.x ∧ (r.hit.m.minMm.toNat : Int) < Keeper.spare x.value ∧
      (im r.hit.x r.hit.m : Int) ≤ Keeper.spare x.value) →
    Keeper.takerFor engine takers r.hit.x r.hit.m = some (some (n, t)) →
    t.key = r.taker.key → r.hit.y = noPosition → (r.hit.asks.toNat : Int) = n →
    r.ok ∧ r.hit.qty = r.hit.needed

end PercolatorTs
