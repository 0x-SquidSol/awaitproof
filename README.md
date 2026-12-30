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
over positions that are at risk, and clears positions that are worth nothing any more. `src/next/records.ts` reads the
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
- **`readMarket` and `readPortfolio` read what the program reads.** Out of any bytes, every field is the one that
  percolator-lean's `Records.lean` says it is. They throw exactly when the size or the first four letters are wrong. The
  same page puts this together with `isUpToDate`: from the raw bytes of a portfolio and its markets to the right answer.
  The other eight readers in that file aren't covered.
- `marginNeeded` is `Accounts.marginNeeded`, `payable` is `Positions.payable`, and `contractsOf` is
  `Positions.contracts`.

What is said about the keeper holds for every portfolio of the program that percolator-lean's own promise `Sane` covers,
with any number of markets. Both sides come from the real files, at fixed commits. The pages to read are
[`Claim.lean`](examples/percolator/PercolatorTs/Claim.lean),
[`TakeoverClaim.lean`](examples/percolator/PercolatorTs/TakeoverClaim.lean),
[`RefreshClaim.lean`](examples/percolator/PercolatorTs/RefreshClaim.lean),
[`ClearClaim.lean`](examples/percolator/PercolatorTs/ClearClaim.lean) and
[`ReadClaim.lean`](examples/percolator/PercolatorTs/ReadClaim.lean). No bug was found. Without `Sane`, the two
versions of `marginNeeded` can differ, when a side counts no units although somebody has a position on it. `Sane` rules
that out.

This isn't affiliated with Percolator or its author.

```sh
cd tool && npm ci && cd ../examples/percolator     # needs Node 24 and Lean (elan)
node get-source.ts                                 # keeper.ts and what it imports
node ../../tool/formulas.ts keeper.json            # TypeScript -> Lean
node ../../tool/records.ts records.json
lake build                                         # checks the proof; the first time takes about 20 minutes
node test/same.ts                                  # Node and Lean: the same answers to 16,000 made-up inputs
node test/same-records.ts                          # and the same out of 4,000 made-up accounts
node test/break.ts                                 # 53 wrong versions lose the proof, 12 harmless ones keep it
node test/break-records.ts                         # the same for records.ts: 29 wrong, 6 harmless
```

On Windows, use a short folder: the dependencies have long paths.

## What you still have to trust

- **The translation.** It isn't proved. For `tool/formulas.ts`, `tool/test/formulas.ts` and `test/same.ts` compare it
  with Node. For `tool/records.ts`, `tool/test/records.ts` and `test/same-records.ts` do. For `tool/overlapping.ts`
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
  (`HasRead`; `src/next/chain.ts` does that, and isn't covered). For `takeable`, also that the slot it is given is the
  one of that moment. The comments there say that with more than 100 accounts a portfolio can be newer than its
  market, and then this proof says nothing about the answer. That a `PublicKey` made from 32 bytes keeps them, and
  leaves the account as it is, is assumed about `@solana/web3.js`. What the keeper does with the answers isn't
  covered: who takes over, how much, and whether the transaction gets through.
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

[Apache 2.0](LICENSE). `Generated.lean` and `GeneratedRecords.lean` in `examples/percolator/PercolatorTs` are made from percolator-cli, which is under
[Apache 2.0](examples/percolator/LICENSE-percolator) too.
