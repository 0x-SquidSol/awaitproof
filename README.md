# awaitproof

Proves things about the TypeScript you already have, and has [Lean](https://lean-lang.org) check the proof. It reads your
`.ts` files, writes the same thing in Lean, and refuses anything it can't translate exactly. It never skips it.

**Status: early.** It has been used on two real programs. It is for small, critical rules, such as a spending limit or a
margin formula, not for whole apps, and somebody has to write the claim and the proof.

## Two halves

| | For | What it proves |
|---|---|---|
| `tool/overlapping.ts` | `async` code around shared state: "a day's spending never passes the limit" | It holds however many calls overlap, in every order, and however each one ends |
| `tool/formulas.ts` | Functions in `bigint` that work something out | They give exactly the number that a Lean definition gives, and never throw |

`lean/Awaitproof/Core.lean` says what overlapping means: code between two `await`s runs in one go, and at an `await` any
other call can go on. The number of calls has no limit.

## Example: Percolator

[percolator-cli](https://github.com/aeyakovenko/percolator-cli) is a TypeScript client whose keeper copies two sums of an
on-chain program. The program is proved in [percolator-lean](https://github.com/aeyakovenko/percolator-lean). The comments
in `src/next/keeper.ts` name the Lean definitions that they follow. [`examples/percolator`](examples/percolator) proves
that two of them do, for every position of every portfolio that percolator-lean's own promise `Sane` covers:

- `marginNeeded` is `Accounts.marginNeeded`
- `payable` is `Positions.payable`

Both sides come from the real files, at fixed commits. [`Claim.lean`](examples/percolator/PercolatorTs/Claim.lean) is the
page to read. No bug was found. Without `Sane`, the two versions of `marginNeeded` can differ, when a side counts no
units although somebody has a position on it. `Sane` rules that out.

This isn't affiliated with Percolator or its author.

```sh
cd tool && npm ci && cd ../examples/percolator     # needs Node 24 and Lean (elan)
node get-source.ts                                 # keeper.ts and what it imports
node ../../tool/formulas.ts keeper.json            # TypeScript -> Lean
lake build                                         # checks the proof; the first time takes about 15 minutes
node test/same.ts                                  # Node and Lean give the same answers for 4,000 inputs
node test/break.ts                                 # 14 wrong versions lose the proof, 5 harmless ones keep it
```

On Windows, use a short folder: the dependencies have long paths.

## What you still have to trust

- **The translation.** It isn't proved. `test/same.ts` compares it with Node for the formulas.
- **The claim.** A proof is about what `Claim.lean` says, so read it.
- **What stands outside the code**, such as "the database saves a change completely or not at all". For overlapping calls,
  this goes on a page of its own, as assumptions.
- **For Percolator:** that an account is read right (percolator-cli's own tests compare the field tables), and `Sane`.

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

Not chosen yet. `examples/percolator/PercolatorTs/Generated.lean` is made from percolator-cli, which is under
[Apache 2.0](examples/percolator/LICENSE-percolator).
