import PercolatorTs.TakeoverClaim
import PercolatorTs.RefreshClaim
import PercolatorTs.ClearClaim
import PercolatorTs.TakerClaim
import PercolatorTs.SalesClaim
import PercolatorTs.RefusedClaim
import PercolatorTs.PortionsClaim
import PercolatorTs.KeeperJs

/-!
# The promises about `keeper.ts`, about the TypeScript itself

As in `SourceClaim.lean`: the left side is the file without its types, and nobody has to trust the translation in `Generated.lean`.
`KeeperFollows` says that the translation does what the file does. So all promises that are made with it are about the file, also
those that aren't written down again here.

What is left to trust is `lean/Awaitproof/Source.lean`, that `tool/source.ts` wrote down what stands in `keeper.ts` and in `wire.ts`,
what `keeperImports` says about `@solana/web3.js`, and that everything the two files import can be loaded and leaves alone what
JavaScript comes with. (Node alone can't load these two: they import types without saying so, and `core.ts` as `core.js`.
percolator-cli builds them first. That leaves out the imports that are only types, and nothing here depends on them.) Each promise is about a call right after the file was loaded. `SourceKeepsNothing` is for the later calls.
-/
namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call lacks)

/-- `wire.ts` makes one key when it is loaded: that doesn't throw. -/
def WireLoads (ofText : String → Option Pubkey) : Prop := (ofText "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA").isSome = true

/-- `f(args)`, for an `f` that `keeper.ts` exports. -/
def keeper (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (f : String) (args : List (V Pubkey)) : Out Pubkey :=
  Keeper.source.call (keeperImports ofText toBase58) f args

/-- **The translation does what the file does**: for every portfolio, all markets and every number. When one throws, so does the other.
    A list that is sorted is the same too: with the sort that keeps equal elements in their places, as the standard asks. Two positions
    that differ in nothing but their `place` count as the same here. -/
def KeeperFollows : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String), WireLoads ofText →
    (∀ (l : PlacedLeg) (m : Rec.Market) (bps : Int),
      keeper ofText toBase58 "marginNeeded" [legJs l, marketJs m, .big bps] = result (Keeper.marginNeeded l.toLeg m bps) .big) ∧
    (∀ (m : Rec.Market) (gain : Int), keeper ofText toBase58 "payable" [marketJs m, .big gain] = result (Keeper.payable m gain) .big) ∧
    (∀ (l : PlacedLeg) (m : Rec.Market),
      keeper ofText toBase58 "contractsOf" [legJs l, marketJs m] = result (Keeper.contractsOf l.toLeg m) .big) ∧
    (∀ P : ReadPortfolio, keeper ofText toBase58 "spare" [portfolioJs P] = .ok (.big (Keeper.spare P.seen))) ∧
    (∀ (money : Int) (m : Rec.Market), keeper ofText toBase58 "affordable" [.big money, marketJs m] = result (Keeper.affordable money m) .big) ∧
    (∀ (takers : List ReadAt) (l : PlacedLeg) (m : Rec.Market),
      SamePick takers (keeper ofText toBase58 "takerFor" [.list (takers.map atJs), legJs l, marketJs m])
        (Keeper.takerFor Js.insertion (takers.map ReadAt.seen) l.toLeg m)) ∧
    (∀ qty : Int, keeper ofText toBase58 "smaller" [.big qty] = result (Keeper.smaller qty) fun l => .list (l.map .big)) ∧
    (∀ (contracts : Int) (l : PlacedLeg) (m : Rec.Market),
      keeper ofText toBase58 "portions" [.big contracts, legJs l, marketJs m] =
        result (Keeper.portions contracts l.toLeg m) fun l => .list (l.map .big)) ∧
    ∀ markets : String → Option Rec.Market,
      (∀ (P : ReadPortfolio) (ours : Option (String → Bool)),
        keeper ofText toBase58 "isUpToDate" [portfolioJs P, marketsJs markets, oursJs ours] =
          result (Keeper.isUpToDate toBase58 P.seen markets ours) .bool) ∧
      (∀ (P : ReadPortfolio) (slot : Int),
        SameList legJs PlacedLeg.toLeg P.legs (keeper ofText toBase58 "takeable" [portfolioJs P, marketsJs markets, .big slot])
          (Keeper.takeable toBase58 Js.insertion P.seen markets slot)) ∧
      (∀ P : ReadPortfolio,
        SameList legJs PlacedLeg.toLeg P.legs (keeper ofText toBase58 "deadLegs" [portfolioJs P, marketsJs markets])
          (Keeper.deadLegs toBase58 P.seen markets)) ∧
      (∀ (portfolios : List ReadAt) (ours : Option (String → Bool)),
        SameList atJs ReadAt.seen portfolios
          (keeper ofText toBase58 "toRefresh" [.list (portfolios.map atJs), marketsJs markets, oursJs ours])
          (Keeper.toRefresh toBase58 Js.insertion (portfolios.map ReadAt.seen) markets ours)) ∧
      (∀ (P : ReadPortfolio) (slot worst : Int),
        keeper ofText toBase58 "sales" [portfolioJs P, marketsJs markets, .big slot, .big worst] =
          result (Keeper.sales toBase58 P.seen markets slot worst) fun l => .list (l.map saleJs))

/-- **The `isUpToDate` in the file says yes exactly when the portfolio is up to date** (`Positions.UpToDate`), and with a list of our
    own markets, exactly when nothing is behind in these (`Behind`). It never throws. -/
def SourceUpToDate : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : ReadPortfolio)
    (markets : String → Option Rec.Market) (ours : Option (String → Bool)),
    WireLoads ofText → Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P.seen markets →
    ∃ answer, keeper ofText toBase58 "isUpToDate" [portfolioJs P, marketsJs markets, oursJs ours] = .ok (.bool answer) ∧
      (answer = true ↔ ¬ Behind toBase58 c ours p)

/-- **The `takeable` in the file lists exactly the positions that can be taken over**, each market once, and the one that lacks the
    largest part of its margin first. It never throws. -/
def SourceTakeable : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : ReadPortfolio)
    (markets : String → Option Rec.Market),
    WireLoads ofText → Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P.seen markets →
    ∃ answer : List PlacedLeg,
      keeper ofText toBase58 "takeable" [portfolioJs P, marketsJs markets, .big c.slot.toNat] = .ok (.list (answer.map legJs)) ∧
      (∀ l, l ∈ answer ↔ l ∈ P.legs ∧ Takeable c p l.toLeg) ∧
      (answer.map (·.market)).Nodup ∧
      answer.Pairwise fun a b => lacks b.toLeg * a.cachedMm.toNat ≤ lacks a.toLeg * b.cachedMm.toNat

/-- **The `deadLegs` in the file lists exactly the dead positions**, each market once. It never throws. -/
def SourceDead : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : ReadPortfolio)
    (markets : String → Option Rec.Market),
    WireLoads ofText → Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P.seen markets →
    ∃ answer : List PlacedLeg,
      keeper ofText toBase58 "deadLegs" [portfolioJs P, marketsJs markets] = .ok (.list (answer.map legJs)) ∧
      (∀ l, l ∈ answer ↔ l ∈ P.legs ∧ Dead c l.toLeg) ∧ (answer.map (·.market)).Nodup

/-- **The `toRefresh` in the file lists exactly the portfolios that aren't up to date**, the largest losers first (as in
    `RefreshMatches`). It never throws, and what it lists are elements of the list that it was given. If a portfolio was given twice, this
    doesn't say that both are listed. -/
def SourceRefresh : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex : Pubkey) (portfolios : List ReadAt)
    (markets : String → Option Rec.Market) (ours : Option (String → Bool)),
    WireLoads ofText → Sane c pid dex → AllRead toBase58 c pid dex (portfolios.map ReadAt.seen) markets →
    ∃ answer : List ReadAt,
      keeper ofText toBase58 "toRefresh" [.list (portfolios.map atJs), marketsJs markets, oursJs ours] = .ok (.list (answer.map atJs)) ∧
      (∀ x ∈ portfolios, x.key ∈ answer.map (·.key) ↔ Behind toBase58 c ours x.key) ∧ (∀ x ∈ answer, x ∈ portfolios) ∧
      ((portfolios.map (·.key)).Nodup → (answer.map (·.key)).Nodup) ∧
      answer.Pairwise fun a b => results c a.key ≤ results c b.key + 8

/-- **A taker who can pay for the whole position gets it, with the amount that `spare` and `affordable` in the file work out**: as in
    `ReadyTakerSucceeds`. If the amount doesn't fit into 64 bits, no call can ask for it (`Fits`). -/
def SourceTaker : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (r : Call) (vault : Pubkey) (P : ReadPortfolio),
    WireLoads ofText → Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct →
    PortfolioOf r.c r.pid r.dex.key r.loser.key → UpToDate r.c r.loser.key →
    (r.hit.qty = r.hit.needed → r.Allowed) → r.TakerIsReady → r.hit.m.activeLegs.toNat < 2 ^ 63 →
    P.seen.toPortfolio = r.taker.before → HasRate r.hit.m → (r.hit.m.minMm.toNat : Int) < Keeper.spare P.seen →
    ∃ (money : Int) (a : Nat), keeper ofText toBase58 "spare" [portfolioJs P] = .ok (.big money) ∧
      keeper ofText toBase58 "affordable" [.big money, marketJs r.hit.m] = .ok (.big a) ∧
      (r.hit.asks.toNat = a → r.ok ∧ r.hit.qty = r.hit.needed)

/-- **The `takerFor` in the file picks somebody who can take the position, and of those one who can carry most**, as in `TakerMatches`. It gives
    `null` exactly when none of those can carry anything, and it never throws. -/
def SourcePick : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex : Pubkey) (takers : List ReadAt) (l : PlacedLeg)
    (m : Rec.Market), WireLoads ofText → Sane c pid dex → OwnRead c pid dex (takers.map ReadAt.seen) → m.imBps ≠ 0 →
    ∃ answer : Option (ReadAt × Int),
      keeper ofText toBase58 "takerFor" [.list (takers.map atJs), legJs l, marketJs m] = .ok (pickedJs answer) ∧
      (answer = none ↔ ∀ x ∈ takers, Suits c x.key l.toLeg → Carries m x.seen 0) ∧
      ∀ t n, answer = some (t, n) → t ∈ takers ∧ Suits c t.key l.toLeg ∧
        ∃ most : Nat, n = most ∧ 0 < most ∧ Carries m t.seen most ∧
          ∀ x ∈ takers, Suits c x.key l.toLeg → ∃ a, Carries m x.seen a ∧ a ≤ most

/-- **The `takerFor` in the file finds a taker, and the takeover works.** One of the keeper's portfolios can pay for the whole position. Then the answer
    isn't `null`. And if the call is made for the one that was picked, with the amount that came with it, the program does the takeover,
    under the conditions of `PickedSucceeds`. -/
def SourcePickSucceeds : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (r : Call) (vault : Pubkey) (takers : List ReadAt) (l : PlacedLeg),
    WireLoads ofText → Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct →
    PortfolioOf r.c r.pid r.dex.key r.loser.key → UpToDate r.c r.loser.key → l.toLeg = r.hit.x → 0 < r.hit.held →
    (r.hit.qty = r.hit.needed → r.Allowed) → r.hit.m.activeLegs.toNat < 2 ^ 63 →
    HasRate r.hit.m → cushion r.hit.x r.hit.m = 0 → BPS_DEN.toNat % r.hit.m.imBps.toNat = 0 →
    OwnRead r.c r.pid r.dex.key (takers.map ReadAt.seen) →
    (∃ x ∈ takers, Suits r.c x.key r.hit.x ∧ (r.hit.m.minMm.toNat : Int) < Keeper.spare x.value.seen ∧
      (im r.hit.x r.hit.m : Int) ≤ Keeper.spare x.value.seen) →
    ∃ (t : ReadAt) (n : Nat),
      keeper ofText toBase58 "takerFor" [.list (takers.map atJs), legJs l, marketJs r.hit.m] = .ok (pickedJs (some (t, n))) ∧ t ∈ takers ∧
      (t.key = r.taker.key → r.hit.y = noPosition → r.hit.asks.toNat = n → r.ok ∧ r.hit.qty = r.hit.needed)

/-- **Two takeovers that the file asks for, and that the program refuses although it would do them for less** (`RefusedClaim.lean`): one for its
    size, and one on a side that was cut, for the cushion of the margin. The amount `n` is what the `takerFor` in the file gives. -/
def SourceRefused : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String), WireLoads ofText →
    let asks (r : Call) (t : ReadAt) (n : Nat) := ∀ l : PlacedLeg, l.toLeg = r.hit.x →
      keeper ofText toBase58 "takerFor" [.list [atJs t], legJs l, marketJs r.hit.m] = .ok (pickedJs (some (t, n)))
    (∃ (r s : Call) (t : ReadAt) (n : Nat), asks r t n ∧ RefusedForMore r s t.seen n ∧ cushion r.hit.x r.hit.m = 0 ∧
      n < r.hit.needed ∧ (r.hit.held - n) / 2 < r.hit.smallest) ∧
    ∃ (r s : Call) (t : ReadAt) (n : Nat), asks r t n ∧ RefusedForMore r s t.seen n ∧ 0 < cushion r.hit.x r.hit.m ∧ r.Allowed

/-- **On a side that wasn't cut, the careful amount that `portions` in the file gives always works**, as in `LastAmountWorks`. `spare` and
    `affordable` in the file work out `n`. -/
def SourceLastAmount : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (r : Call) (vault : Pubkey) (P : ReadPortfolio) (l : PlacedLeg)
    (money n : Int) (amounts : List Int),
    WireLoads ofText → Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct → (KeepsSizes r → r.Allowed) →
    sideUnits r.hit.x r.hit.m ≤ sideContracts r.hit.x r.hit.m →
    r.hit.y = noPosition → (positions r.c r.taker.key).length < 8 → r.taker.before.totalLockedMm = r.taker.before.totalMm →
    r.hit.m.activeLegs.toNat < 2 ^ 63 → P.seen.toPortfolio = r.taker.before → HasRate r.hit.m → l.toLeg = r.hit.x →
    keeper ofText toBase58 "spare" [portfolioJs P] = .ok (.big money) →
    keeper ofText toBase58 "affordable" [.big money, marketJs r.hit.m] = .ok (.big n) →
    keeper ofText toBase58 "portions" [.big n, legJs l, marketJs r.hit.m] = .ok (.list (amounts.map .big)) →
    ∀ a ∈ amounts, a < n → a ≠ Keeper.U64_MAX → 0 < a ∧ a < 2 ^ 64 ∧ (r.hit.asks.toNat = a → r.ok)

/-- **On a side that was cut, all that the file asks for can be refused, although one contract less works**, as in `StillRefused`. The amount `n`
    is what the `takerFor` in the file gives, and `a`, `b` and `c` are what `portions` makes of it. -/
def SourceStillRefused : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String), WireLoads ofText →
    ∃ (s : Call) (t : ReadAt) (n a b c : Nat), s.Happened ∧ OwnRead s.c s.pid s.dex.key [t.seen] ∧ t.key = s.taker.key ∧
      (∀ l : PlacedLeg, l.toLeg = s.hit.x →
        keeper ofText toBase58 "takerFor" [.list [atJs t], legJs l, marketJs s.hit.m] = .ok (pickedJs (some (t, n))) ∧
        keeper ofText toBase58 "portions" [.big n, legJs l, marketJs s.hit.m] = .ok (.list [.big a, .big b, .big c])) ∧
      c < b ∧ b < a ∧ s.hit.asks.toNat + 1 = c ∧ ∀ x ∈ [a, b, c], ∃ r : Call, SameBut r s ∧ r.hit.asks.toNat = x ∧ ¬ r.ok

/-- **The `sales` in the file makes one order for each position that can be closed now**, for all of it and within `worst` (`RightSales`). It never
    throws. When the program accepts a call with such an order, the position gets smaller by what was traded, and the price was within
    `worst` (`Kept`). -/
def SourceSales : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (P : ReadPortfolio)
    (markets : String → Option Rec.Market) (worst : Nat),
    WireLoads ofText → Sane c pid dex → PortfolioOf c pid dex p → HasRead toBase58 c p P.seen markets →
    ∃ answer : List Sale,
      keeper ofText toBase58 "sales" [portfolioJs P, marketsJs markets, .big c.slot.toNat, .big worst] = .ok (.list (answer.map fun s => saleJs s.given)) ∧
      RightSales c p worst answer ∧
      ∀ t : TradeOp23.Call, t.Happened → t.c = c → t.taker.key = p → ∀ s ∈ answer, ∀ o ∈ t.orders, Placed s o → Kept t worst s o

/-- **The `smaller` in the file gives the sizes to try**: all of it first, then always less, and never nothing. -/
def SourceSmaller : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (qty : Nat), WireLoads ofText →
    ∃ sizes : List Nat, keeper ofText toBase58 "smaller" [.big qty] = .ok (.list (sizes.map fun q : Nat => .big q)) ∧
      (0 < qty → sizes.head? = some qty) ∧ (∀ q ∈ sizes, 0 < q ∧ q ≤ qty) ∧ sizes.Pairwise fun a b => b < a

/-- **From the bytes to the answer, with both files**: `readPortfolio` and `readMarket` in `records.ts` read the accounts, and what they
    give goes to the `isUpToDate` in `keeper.ts`. It says yes exactly when the portfolio is up to date. That the map has each
    market under the text of its key is the work of `chain.ts`, and is assumed. -/
def SourceFromBytes : Prop :=
  ∀ (make : ByteArray → Option Pubkey) (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey)
    (markets : String → Option Rec.Market),
    KeepsKeys make → WireLoads ofText → Sane c pid dex → PortfolioOf c pid dex p →
    (∀ l ∈ positions c p, ∃ m, markets (toBase58 l.market) = some m ∧
      Records.source.call (web3 make) "readMarket" [.bytes (c.acctOrEmpty l.market).data] = .ok (marketJs m)) →
    ∃ (P : V Pubkey) (answer : Bool), Records.source.call (web3 make) "readPortfolio" [.bytes (c.acctOrEmpty p).data] = .ok P ∧
      keeper ofText toBase58 "isUpToDate" [P, marketsJs markets, .undefined] = .ok (.bool answer) ∧ (answer = true ↔ UpToDate c p)

/-- **There is nothing to remember from one call to the next**: all that is made at the top of the file are functions and numbers. -/
def SourceKeepsNothing : Prop :=
  ∀ (ofText : String → Option Pubkey) (toBase58 : Pubkey → String), Keeper.source.keepsNothing (keeperImports ofText toBase58) = true

end PercolatorTs
