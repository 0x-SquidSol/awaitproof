# awaitproof

Proves things about the TypeScript you already have, and has [Lean](https://lean-lang.org) check the proof. It reads your
`.ts` files, writes the same thing in Lean, and refuses anything it can't translate exactly. It never skips it.

**Status: early.** It has been used on two real programs. It is for small, critical rules, such as a spending limit or a
margin formula, not for whole apps, and somebody has to write the claim and the proof.

## Two halves

| | For | What it proves |
|---|---|---|
| `tool/overlapping.ts` | `async` code around shared state: "a day's spending never passes the limit" | It holds however many calls overlap, in every order, and however each one ends |
| `tool/formulas.ts` | Functions that work something out or decide something, from `bigint`s, records, lists and lookups | They give exactly the answer that a Lean definition gives, and don't throw |

`lean/Awaitproof/Core.lean` says what overlapping means: code between two `await`s runs in one go, and at an `await` any
other call can go on. The number of calls has no limit.

## Example: Percolator

[percolator-cli](https://github.com/aeyakovenko/percolator-cli) is a TypeScript client of an on-chain program that is
proved in [percolator-lean](https://github.com/aeyakovenko/percolator-lean). Its keeper refreshes portfolios, and
`isUpToDate` in `src/next/keeper.ts` decides which ones need it. The comments there name the Lean definitions that the code
follows. [`examples/percolator`](examples/percolator) proves that it does:

- **`isUpToDate` says yes exactly when `Positions.UpToDate` holds**, which is when a refresh now would change nothing. And
  it always answers. With a list of `ours` markets, it says yes exactly when that holds for each position in one of them.
- `marginNeeded` is `Accounts.marginNeeded`, and `payable` is `Positions.payable`, for every position.

This holds for every portfolio that percolator-lean's own promise `Sane` covers, with any number of markets. Both sides come
from the real files, at fixed commits. [`Claim.lean`](examples/percolator/PercolatorTs/Claim.lean) is the page to read. No
bug was found. Without `Sane`, the two versions of `marginNeeded` can differ, when a side counts no units although somebody
has a position on it. `Sane` rules that out.

This isn't affiliated with Percolator or its author.

```sh
cd tool && npm ci && cd ../examples/percolator     # needs Node 24 and Lean (elan)
node get-source.ts                                 # keeper.ts and what it imports
node ../../tool/formulas.ts keeper.json            # TypeScript -> Lean
lake build                                         # checks the proof; the first time takes about 15 minutes
node test/same.ts                                  # Node and Lean: the same 4,000 sums and 4,000 decisions
node test/break.ts                                 # 23 wrong versions lose the proof, 6 harmless ones keep it
```

On Windows, use a short folder: the dependencies have long paths.

## What you still have to trust

- **The translation.** It isn't proved. `test/same.ts` compares it with Node for `tool/formulas.ts`.
- **The claim.** A proof is about what `Claim.lean` says, so read it.
- **What stands outside the code**, such as "the database saves a change completely or not at all". For overlapping calls,
  this goes on a page of its own, as assumptions.
- **For Percolator:** `Sane`, and that the accounts were read right (`HasRead`): each field from its place, and a portfolio
  and its markets at the same moment. percolator-cli's own tests compare the field tables. Its comments say that with more
  than 100 accounts a portfolio can be newer than its market, and then this proof says nothing about the answer.

`number` is only exact in Lean, so `tool/overlapping.ts` leaves out rounding, `NaN` and infinity. `tool/formulas.ts` lets a
`number` only be compared or turned into a `bigint`.

The program that `tool/overlapping.ts` was made for is private, so this repository has **no example of that half yet**.

## Others

- [LemmaScript](https://github.com/midspiral/LemmaScript) and [tsproof](https://github.com/probita-ai/tsproof) prove
  contracts that you write in the TypeScript. tsproof allows `await`, and forgets what it knew about shared objects there.
- [ts-lean](https://github.com/leaderiop/tslean) translates much more of TypeScript to Lean. It refuses `await` today, and
  plans it.
- [TLA-ts](https://github.com/aidenybai/tla-ts) tries out overlapping calls, a few at a time.

As of December 2026, we know of no other tool that proves something about any number of overlapping calls of real TypeScript.

## Licence

[Apache 2.0](LICENSE). `examples/percolator/PercolatorTs/Generated.lean` is made from percolator-cli, which is under
[Apache 2.0](examples/percolator/LICENSE-percolator) too.
