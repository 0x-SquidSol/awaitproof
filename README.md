# awaitproof

Proves things about the TypeScript you already have, and has [Lean](https://lean-lang.org) check the proof. It reads your
`.ts` files, writes the same thing in Lean, and refuses what is outside the small part of TypeScript that it knows. It
never skips it.

**Status: early.** It has been used on two real programs. It is for small, critical rules, such as a spending limit or a
margin formula, not for whole apps, and somebody has to write the claim and the proof.

## Three parts

| | For | What it proves |
|---|---|---|
| `tool/overlapping.ts` | `async` code around shared state: "a day's spending never passes the limit" | It holds however many calls overlap, in every order, and however each one ends |
| `tool/formulas.ts` | Functions that work something out or decide something, from `bigint`s, records, lists and lookups | They give exactly the answer that a Lean definition gives, and don't throw |
| `tool/records.ts` | Functions that read a record out of raw bytes, also from tables such as `price: ["u64", 280]` | They read every field from its right place, and throw exactly when they should |

`lean/Awaitproof/Core.lean` says what overlapping means: code between two `await`s runs in one go, and at an `await` any
other call can go on. The number of calls has no limit.

## Example: Percolator

[percolator-cli](https://github.com/aeyakovenko/percolator-cli) is a TypeScript client of an on-chain program that is
proved in [percolator-lean](https://github.com/aeyakovenko/percolator-lean). Its keeper refreshes portfolios, takes
over positions that are at risk, sells them again, and clears positions that are worth nothing any more. `src/next/records.ts` reads the
accounts, and `src/next/keeper.ts` decides who and what. The comments there name the Lean definitions that the code
follows.
[`examples/percolator`](examples/percolator) proves that it does:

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
  whole position asks for enough, and the takeover succeeds, if everything else is as the program wants it.
- **`takerFor` picks the portfolio that takes a position over.** It is one that can: flat or on the same side in this
  market, or with a free place. Of those it is one that can carry the most contracts, by `affordable`. The answer is `null`
  exactly when none of them can carry any. The program never lets anybody else take over. If one of those that can has the
  money for the whole position, one is picked, and asked for all of it. The program then does the takeover, if the one
  that was picked has nothing in this market yet, the side wasn't cut, the rate divides evenly (as 5% does), and
  everything else is as the program wants it.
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
with any number of markets. Both sides come from the real files, at fixed commits. The pages to read are
[`Claim.lean`](examples/percolator/PercolatorTs/Claim.lean),
[`TakeoverClaim.lean`](examples/percolator/PercolatorTs/TakeoverClaim.lean),
[`RefreshClaim.lean`](examples/percolator/PercolatorTs/RefreshClaim.lean),
[`ClearClaim.lean`](examples/percolator/PercolatorTs/ClearClaim.lean),
[`AffordClaim.lean`](examples/percolator/PercolatorTs/AffordClaim.lean),
[`TakerClaim.lean`](examples/percolator/PercolatorTs/TakerClaim.lean),
[`SalesClaim.lean`](examples/percolator/PercolatorTs/SalesClaim.lean) and
[`ReadClaim.lean`](examples/percolator/PercolatorTs/ReadClaim.lean), and
[`SourceClaim.lean`](examples/percolator/PercolatorTs/SourceClaim.lean) and
[`KeeperSourceClaim.lean`](examples/percolator/PercolatorTs/KeeperSourceClaim.lean) for the TypeScript itself.

What was found:

- The answer of `affordable` can need more than the 64 bits that a call has for it. Then `takeover` in `core.ts` throws, and that takeover isn't
  sent. It takes a very cheap coin and a rich taker: at 0.000001 dollars per coin and an initial margin of 5%, about 922,000
  dollars. A market has at most 10 million coins, so such a market is worth 10 dollars, and this hardly matters today.
  Taking the smaller of the answer and `U64_MAX` would do.
- Without `Sane`, the two versions of `marginNeeded` can differ, when a side counts no units although somebody has a
  position on it. `Sane` rules that out.

This isn't affiliated with Percolator or its author.

```sh
cd tool && npm ci && cd ../examples/percolator     # needs Node 24 and Lean (elan)
node get-source.ts                                 # keeper.ts and what it imports
node ../../tool/formulas.ts keeper.json            # TypeScript -> Lean
node ../../tool/records.ts records.json
node ../../tool/source.ts records.json             # the same files as they are, to check the translation with
node ../../tool/source.ts keeper.json
lake build                                         # checks the proof; the first time takes about 30 minutes
node test/same.ts                                  # Node and Lean: the same answers to 28,000 made-up inputs
node test/same-records.ts                          # and the same out of 4,000 made-up accounts
node test/lean-errors.ts                           # what the next four count as a lost proof, and what not
node test/break.ts                                 # 82 wrong versions lose the proof, 22 harmless ones keep it
node test/break-records.ts                         # the same for records.ts: 29 wrong, 6 harmless
node test/break-source.ts                          # what if the translation were wrong? takes about 3 minutes
node test/break-keeper-source.ts                   # the same for the keeper, about 9 minutes
```

The last four run Lean almost 300 times, three at once. Each takes up to 1.5 GB. `LEAN_JOBS=1` in front, or another number, changes
how many run at once.

On Windows, use a short folder: the dependencies have long paths.

## Checking the translation

For the functions in the example, Lean also checks that the translation is right, for all bytes, and for every portfolio and market
that `records.ts` can make of them:
`readMarket` and `readPortfolio` in `records.ts`, and `isUpToDate`, `takeable`, `toRefresh`, `deadLegs`, `marginNeeded`, `payable`,
`contractsOf`, `spare`, `affordable`, `takerFor`, `sales` and `smaller` in `keeper.ts`.

1. `tool/source.ts` writes the whole file down in Lean: its syntax, after Node took the types out, and nothing about
   what it means. If TypeScript's own compiler makes something else of the file than Node, it is refused. Only an import
   that is never used as a value may be left out. (Node keeps those, and it can't load `keeper.ts` and `wire.ts` without a
   build step.)
   What another build tool makes of the file isn't looked at.
2. [`Source.lean`](lean/Awaitproof/Source.lean) says what running such a file does. Those are the rules for this small part of
   TypeScript, and what they don't know is `stuck`, which is never the same as an answer.
3. Lean runs the file by these rules, with bytes, portfolios and markets that it doesn't know, and compares that with the
   translation. For lists it does so for one element, and general theorems about `every`, `filter`, `find`, `flatMap`, `map`, `reduce` and `sort`
   ([`Loops.lean`](lean/Awaitproof/Loops.lean)) make that a proof for lists of any length.

So a mistake in `tool/records.ts` or `tool/formulas.ts` can't make a wrong promise come true there. `test/break-source.ts` and
`test/break-keeper-source.ts` try it: they make the TypeScript wrong and leave the translation as it was, and then nothing is proved.

What is left to trust is less, but not nothing:

- The rules, and `tool/source.ts`. `tool/test/source.ts` runs hundreds of small files in Node and by the rules, most of them
  random: the rules may say `stuck`, but never something else than Node. A review still found files where they did, none of
  them like `records.ts`. That is fixed and tested, and there can be more.
- That what the file imports can be loaded, and leaves what JavaScript comes with alone.
- That one call doesn't change what a later one gives. The rules are about a file that was just loaded. For the rest there is
  a check in Lean that looks for anything in the file that could change a table, but no proof that this check is enough.
  `keeper.ts` has no tables: Lean checks that all it makes when it is loaded are functions and numbers.
- For the keeper, that `sort` does what the standard says for a consistent comparison, that `toBase58()` gives a text that depends
  on the key alone, that `equals()` says whether two keys are the same, and that `new PublicKey("Tokenkeg…")` in `wire.ts`
  doesn't throw.

For overlapping calls, nothing checks the translation like this yet.

## What you still have to trust

- **The translation**, but for the functions in the example only what stands above. For `tool/formulas.ts`, `tool/test/formulas.ts` and `test/same.ts` compare it
  with Node. For `tool/records.ts`, `tool/test/records.ts` and `test/same-records.ts` do, also for files where nobody has
  proved it. For `tool/overlapping.ts`
  there are only a few small tests. Reviews found mistakes: unlucky names, such as a variable called `v1` or two files
  that each have a `LIMIT`, objects that are changed after they are made, and functions that go by another name
  outside their file. What was found is fixed and tested, and there can be more. It also trusts that nobody replaced
  what JavaScript comes with, such as `Array.prototype.filter`, and that no other file changes a table that is
  exported (it has to be `as const`, and TypeScript stops most ways of changing that, but not all).
- **The claim.** A proof is about what the claim pages say, so read them.
- **What stands outside the code**, such as "the database saves a change completely or not at all". For overlapping
  calls, this goes on a page of its own, as assumptions.
- **For Percolator:** `Sane`, that the portfolio is one of the program's own (`PortfolioOf`), and that the keeper was
  given the right bytes: a portfolio and its markets as they were at the same moment, each market under its own key
  (`HasRead`; `src/next/chain.ts` does that, and isn't covered). For `takeable` and `sales`, also that the slot it is given is the
  one of that moment. The comments there say that with more than 100 accounts a portfolio can be newer than its
  market, and then this proof says nothing about the answer. That a `PublicKey` made from 32 bytes keeps them, and
  leaves the account as it is, is assumed about `@solana/web3.js`. What the keeper does with the answers isn't
  covered, such as whether the transaction gets through. For `takerFor`, the portfolios that it is given are the program's own,
  as they are on the chain at that moment (`OwnRead`).
- **The JavaScript engine's `sort`:** that it keeps what the standard promises, for a comparison that is consistent.
  That the keeper's is consistent is proved.

`number` is only exact in Lean, so `tool/overlapping.ts` leaves out rounding, `NaN` and infinity. `tool/formulas.ts` lets a
`number` only be compared or turned into a `bigint`.

The program that `tool/overlapping.ts` was made for is private, so this repository has **no example of that part yet**.

## Others

- [LemmaScript](https://github.com/midspiral/LemmaScript) and [tsproof](https://github.com/probita-ai/tsproof) prove
  contracts that you write in the TypeScript. tsproof allows `await`, and forgets what it knew about shared objects there.
- [ts-lean](https://github.com/leaderiop/tslean) translates much more of TypeScript to Lean. It refuses `await` today, and
  plans it.
- [TLA-ts](https://github.com/aidenybai/tla-ts) tries out overlapping calls, a few at a time.

As of December 2026, we know of no other tool that proves something about any number of overlapping calls of real TypeScript.

## Licence

[Apache 2.0](LICENSE). The files `Generated*.lean` in `examples/percolator/PercolatorTs` are made from percolator-cli, which is under
[Apache 2.0](examples/percolator/LICENSE-percolator) too.
