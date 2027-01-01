# Example: Percolator

[percolator-cli](https://github.com/aeyakovenko/percolator-cli) is a TypeScript client of an on-chain program that is
proved in [percolator-lean](https://github.com/aeyakovenko/percolator-lean). Its keeper refreshes portfolios, takes
over positions that are at risk, sells them again, and clears positions that are worth nothing any more. `src/next/records.ts` reads the
accounts, and `src/next/keeper.ts` decides who and what. The comments there name the Lean definitions that the code
follows. This folder proves that it does, with [awaitproof](../../README.md), and shows where the program still refuses what the keeper asks for.

This isn't affiliated with Percolator or its author. Both sides come from the real files, at fixed commits: percolator-cli `6cd66cb` and percolator-lean
`a6c7e9d`.

## What was found

The first three are about percolator-cli `5a4afcd`. The first two of them were reported in [percolator-cli#167](https://github.com/aeyakovenko/percolator-cli/issues/167),
confirmed there, and fixed in `6cd66cb`: since then the keeper asks for another amount when it is refused. The fourth is about that fix.

**1. A takeover of the wrong size.** `takerFor` asks for as much as the free money of the keeper's best portfolio carries. But
the program refuses a piece that is too small, and one that leaves too little (the last line of `Call.Allowed` in `Core/Audit/Takeover.lean`), and
`affordable` doesn't look at that. An example: a position of 10 coins at 100 dollars, and a taker with 98 dollars where all of it needs 100. The keeper
asks for 9.8 coins and is refused. 9.5 would work, and so would all 10: the taker also gets a fee of 10 dollars, which `affordable` doesn't
count. (All 10 was calculated with the program's own `takeOver`. It isn't part of the proof below.)

**2. A takeover that the taker can't pay for.** On a side that was cut (its units are worth fewer contracts than
before), a margin has a small cushion on top, and `affordable` leaves it out. Mostly the fee
that the taker gets pays for that, but when the lock of the position is empty there is no fee. An example: a position of 5 coins at 100 dollars,
and a taker with 40 dollars where all of it needs 50. The keeper asks for 4 coins and is refused. 3.99 would work.
[percolator-cli#158](https://github.com/aeyakovenko/percolator-cli/issues/158) already mentions in passing that this cushion is left out. It blamed the
smallest margin and the trade fee for refused takeovers, and its author closed it, because neither of the two causes that.
In the newest percolator-lean (`3a2ea82`), anybody can close most positions with an empty lock (Op 12), so this case may matter less soon.

In both, the keeper of `5a4afcd` asks for the same amount again as long as nothing changes, and the position stays where it is. No money is lost by that itself, and
a taker with the money for the whole position isn't affected. How often it comes up in practice wasn't looked at. An empty lock on a cut side may well
be rare.

Both are proved in Lean, for a whole call on a chain with these numbers: what `keeper.ts` asks for is refused, and the same call for less succeeds.
The page to read is [`RefusedClaim.lean`](PercolatorTs/RefusedClaim.lean).

That page is about the first amount that the keeper asks for. `takerFor` is the same in `6cd66cb`, so it still holds.

**3. An amount that doesn't fit.** The answer of `affordable` can need more than the 64 bits that a call has for it. Then `takeover` in `core.ts` throws, and
that takeover isn't sent. It takes a very cheap coin and a rich taker: at 0.000001 dollars per coin and an initial margin of 5%, about 922,000
dollars. A market has at most 10 million coins, so such a market is worth 10 dollars, and this hardly matters today.
This one is tested in Node, and not proved here. Since `6cd66cb`, that amount is only sent if it is less than the whole position, so it fits.

**4. What the fix does, and two rare cases that it misses.** `portions` gives up to three amounts, and the keeper asks for one after the other while it is refused:
for all of it, for what the money carries, and for a little less.

- **On a side that wasn't cut, the third amount always works**, if there is one. There is one roughly when the taker's money, less 6 of the smallest units, carries the
  smallest piece that the program allows, and the position is at least three such pieces. This is proved for every such call. In the first example above, it is 9.6 coins.
- **On a side that was cut, all three can be refused although a little less works.** An example: a position of 7 coins at 100 dollars, on a side that was
  cut to 7 tenths, with an empty lock, and a taker with 40 dollars. The keeper asks for all of it, for 4 coins and for 3.999999, and is refused each time. 3.999998
  works. This is proved for whole calls on a chain with these numbers. On such a side the taker can get one contract more than was asked for, by the
  rounding, and `portions` leaves no money for the margin of that one.
- **When the taker's money carries about the smallest piece or slightly less, there is no third amount, although the smallest piece can work**, because the
  taker also gets the fee. This comes up on both kinds of sides. An example on a side that wasn't cut: `markPrice` 290000, `imBps` 659, `mmBps` 330,
  `liqFeeBps` 229, `minMm` 1000000, a position of 810001364 contracts with a lock of 1609816, and a taker with 1996911. All of it is refused, and so are 104490136
  contracts. The smallest piece, 104493211, works. This was calculated in Lean with the program's `Takeover.takeOver`, and isn't proved for a whole call. To ask for the
  smallest piece last, when there is no other third amount and the position is at least three of them, was enough in 1,529 of 1,530 such made-up states.

The first two stand in [`PortionsClaim.lean`](PercolatorTs/PortionsClaim.lean). These are small things: no money is lost, and as soon as the price moves a little, the next try can
work. In 3,000 made-up states with a cut side and a third amount, the second one came up 133 times, and each time one contract less was enough. So
`- (isCut ? 1n : 0n)` in `careful` would do, as far as that was tried. That isn't proved. The second example above does work with the fix: there it is 3.999999 coins.

**One that was known already, to see whether a proof would have caught it.** Until December 27, `takeable` also listed positions that are worth no contract,
and the program refuses to take those over ([percolator-cli#160](https://github.com/aeyakovenko/percolator-cli/issues/160), fixed in `3a9749f`). With
`takeable` as it was before, the proof fails, at just that case. The claim was written after the fix, so this is a look back and not a find. To try it:
`node test/break.ts "worth no contract"`.

And one that is no bug: without `Sane`, the two versions of `marginNeeded` can differ, when a side counts no units although somebody has a
position on it. `Sane` rules that out.

## What is proved

- **`isUpToDate` says yes exactly when `Positions.UpToDate` holds**, which is when a refresh now would change nothing.
  And it always answers. With a list of `ours` markets, it says yes exactly when that holds for each position in one of
  them.
- **`takeable` lists exactly the positions that are at risk**, as `Call.CanBeTaken` and what else `Call.Allowed` asks of
  a position in `Core/Audit/Takeover.lean` have it. When the program allows a takeover, its position is on the list. The
  one that lacks the largest part of its margin comes first. A takeover also needs both portfolios to be up to date,
  which is what the refresh before it is for.
- **`toRefresh` lists exactly the portfolios that aren't up to date**, so an empty list means that everybody is. With a
  list of `ours` markets, only the positions there count. The largest losers come first. JavaScript rounds a loss down
  and percolator-lean rounds it up, so somebody can stand too early, but only by 8 of the smallest units of money.
- **`deadLegs` lists exactly the positions in active markets that are worth no contract.** This one goes all the way to
  the program: percolator-lean's own proofs say what it accepts. When the portfolio is up to date and the accounts are
  still those that were read, what is on the list can be cleared, and what can be cleared in an active market is on the
  list.
- **`affordable` works out how many contracts the taker of a position asks for**, from what `spare` says is left of its money. It is never fewer
  than the money carries at the initial margin that the program asks for, unless the money is exactly the market's `minMm`. It
  can be more, but then the margin is only 1 of the smallest units of money above it. On a side that was cut, the margin
  also has a cushion, which `affordable` leaves out. This one goes to the program too: a taker with the money for the
  whole position asks for enough, and the takeover succeeds, if everything else is as the program wants it. With less money, it
  can be refused (see above).
- **`takerFor` picks the portfolio that takes a position over.** It is one that can: flat or on the same side in this
  market, or with a free place. Of those it is one that can carry the most contracts, by `affordable`. The answer is `null`
  exactly when none of them can carry any. The program never lets anybody else take over. If one of those that can has the
  money for the whole position, one is picked, and asked for all of it. The program then does the takeover, if the one
  that was picked has nothing in this market yet, the side wasn't cut, the rate divides evenly (as 5% does), and
  everything else is as the program wants it.
- **`portions` gives an amount that works**, on a side that wasn't cut, if the taker's money carries at least the smallest piece and the position is large enough for one.
  The taker has nothing in this market yet and full locks, and everything else is as the program wants it. This one goes to the program too (see 4 above). That
  `tend.ts` asks for the amounts one after the other isn't covered.
- **`sales` makes one order for each position that can be closed now**: in an active market with a young price, and worth a contract. The order
  is on the other side, for all of the position, and its limit is at most `worstBps` away from the mark (but never below 1).
  This one goes to the program too: when it accepts a call with such an order, or with a part of it, the position gets smaller by what was
  traded, it never turns around, and the price was within the limit. For a position that is worth a contract and has no order, the
  maker's program would be told that the price is old. `smaller` gives the sizes to try: all of it first, then less, and
  never nothing. That `saleSteps` puts the order into the call as it is, isn't covered.
- **`readMarket` and `readPortfolio` read what the program reads.** Out of any bytes, every field is the one that
  percolator-lean's `Records.lean` says it is. They throw exactly when the size or the first four letters are wrong. The
  same page puts this together with `isUpToDate`: from the raw bytes of a portfolio and its markets to the right answer.
  The other eight readers in that file aren't covered.
- `marginNeeded` is `Accounts.marginNeeded`, `payable` is `Positions.payable`, and `contractsOf` is
  `Positions.contracts`.

What each function answers is proved about the TypeScript itself, without trusting the translation (see below).

What is said about the keeper holds for every portfolio of the program that percolator-lean's own promise `Sane` covers,
with any number of markets. The pages to read are
[`Claim.lean`](PercolatorTs/Claim.lean),
[`TakeoverClaim.lean`](PercolatorTs/TakeoverClaim.lean),
[`RefreshClaim.lean`](PercolatorTs/RefreshClaim.lean),
[`ClearClaim.lean`](PercolatorTs/ClearClaim.lean),
[`AffordClaim.lean`](PercolatorTs/AffordClaim.lean),
[`TakerClaim.lean`](PercolatorTs/TakerClaim.lean),
[`RefusedClaim.lean`](PercolatorTs/RefusedClaim.lean),
[`PortionsClaim.lean`](PercolatorTs/PortionsClaim.lean),
[`SalesClaim.lean`](PercolatorTs/SalesClaim.lean) and
[`ReadClaim.lean`](PercolatorTs/ReadClaim.lean), and
[`SourceClaim.lean`](PercolatorTs/SourceClaim.lean) and
[`KeeperSourceClaim.lean`](PercolatorTs/KeeperSourceClaim.lean) for the TypeScript itself.

## How to run it

```sh
cd ../.. && npm ci && cd -                         # needs Node 24 and Lean (elan)
node get-source.ts                                 # keeper.ts and what it imports
node ../../tool/formulas.ts keeper.json            # TypeScript -> Lean
node ../../tool/records.ts records.json
node ../../tool/source.ts records.json             # the same files as they are, to check the translation with
node ../../tool/source.ts keeper.json
lake build                                         # checks the proof; the first time takes about 30 minutes
node test/axioms.ts                                # no proof has a hole in it (`sorry`), or an axiom of its own
node test/same.ts                                  # Node and Lean: the same answers to 32,000 made-up inputs
node test/same-records.ts                          # and the same out of 4,000 made-up accounts
node test/lean-errors.ts                           # what the next four count as a lost proof, and what not
node test/break.ts                                 # 89 wrong versions lose the proof, 23 harmless ones keep it
node test/break-records.ts                         # the same for records.ts: 29 wrong, 6 harmless
node test/break-source.ts                          # what if the translation were wrong? takes about 3 minutes
node test/break-keeper-source.ts                   # the same for the keeper, about 9 minutes
```

The last four run Lean more than 300 times, three at once. Each takes up to 1.5 GB. `LEAN_JOBS=1` in front, or another number, changes
how many run at once.

On Windows, use a short folder: the dependencies have long paths.

GitHub runs all of this whenever something changes that it uses ([percolator](https://github.com/0x-SquidSol/awaitproof/actions/workflows/percolator.yml)). And every Monday it tries the
proofs on the newest percolator-cli and percolator-lean ([latest](https://github.com/0x-SquidSol/awaitproof/actions/workflows/latest.yml)), once with only
percolator-cli moved, and once with both. If that is red, something changed there that somebody has to look at. It doesn't have to be a mistake. The
summary of the run says what doesn't hold any more. The proofs are about the fixed versions. On December 31, 2026, `6cd66cb` is
the newest percolator-cli. With the newest percolator-lean too they don't build yet: some fields of a market have other names there, and there are new ones, while percolator-cli still reads the old layout.
`node latest.ts both` moves this folder to the newest versions, to try it here.

## Checking the translation

How that works stands in the [main README](../../README.md#checking-the-translation). Here it is done for all bytes, and for every portfolio and market
that `records.ts` can make of them:
`readMarket` and `readPortfolio` in `records.ts`, and `isUpToDate`, `takeable`, `toRefresh`, `deadLegs`, `marginNeeded`, `payable`,
`contractsOf`, `spare`, `affordable`, `takerFor`, `sales`, `smaller` and `portions` in `keeper.ts`.

`test/break-source.ts` and `test/break-keeper-source.ts` try it: they make the TypeScript wrong and leave the translation as it was, and then nothing is
proved.

`keeper.ts` has no tables that a call could change: Lean checks that all it makes when it is loaded are functions and numbers.

## What you still have to trust

What stands in the main README, and:

- **About the accounts:** `Sane`, that the portfolio is one of the program's own (`PortfolioOf`), and that the keeper was
  given the right bytes: a portfolio and its markets as they were at the same moment, each market under its own key
  (`HasRead`; `src/next/chain.ts` does that, and isn't covered). For `takeable` and `sales`, also that the slot it is given is the
  one of that moment. The comments there say that with more than 100 accounts a portfolio can be newer than its
  market, and then this proof says nothing about the answer. For `takerFor`, the portfolios that it is given are the program's own,
  as they are on the chain at that moment (`OwnRead`).
- **About `@solana/web3.js`:** that a `PublicKey` made from 32 bytes keeps them, and leaves the account as it is, that `toBase58()` gives a text that depends
  on the key alone, that `equals()` says whether two keys are the same, and that `new PublicKey("Tokenkeg…")` in `wire.ts`
  doesn't throw.
- **About `sort`:** that the engine keeps what the standard promises, for a comparison that is consistent. That the keeper's is consistent is proved.

What the keeper does with the answers isn't covered, such as whether the transaction gets through.

## Licence

The files `Generated*.lean` in `PercolatorTs` are made from percolator-cli, which is under [Apache 2.0](LICENSE-percolator), as this repository is.
`PieceWorks.lean` there is made from three proofs of percolator-lean, which is under the same licence.
