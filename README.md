# awaitproof

[![check](https://github.com/0x-SquidSol/awaitproof/actions/workflows/check.yml/badge.svg?branch=main)](https://github.com/0x-SquidSol/awaitproof/actions/workflows/check.yml)

Proves things about the TypeScript you already have, and has [Lean](https://lean-lang.org) check the proof. It reads your
`.ts` files, writes the same thing in Lean, and refuses what is outside the small part of TypeScript that it knows. It
never skips it.

A test tries some inputs. A proof is about all of them.

**Status: early.** It has been used on two real programs. It is for small, critical rules, such as a spending limit or a
margin formula, not for whole apps.

## Try it

You need Node 24, git and [Lean](https://github.com/leanprover/elan#installation). Then, in your own TypeScript project:

```sh
npm install --save-dev github:0x-SquidSol/awaitproof
npx awaitproof
```

It asks what should hold and what your calls do, and answers with PROVED, NOT PROVED and where to look, or REFUSED and why. You don't need to know Lean. The
[guide](GUIDE.md) shows it on a refund that can be paid twice, in ten minutes. These are the rules that it knows so far, for any number of calls at once:

| | |
|---|---|
| **Limit** | Never more than a limit leaves, in all or for each person or day |
| **Once** | Nothing is paid, sent or used twice |
| **Balance** | No balance goes below zero |

## Three parts

| | For | What it proves |
|---|---|---|
| `tool/overlapping.ts` | `async` code around shared state: "a day's spending never passes the limit" | It holds however many calls overlap, in every order, and however each one ends |
| `tool/formulas.ts` | Functions that work something out or decide something, from `bigint`s, records, lists and lookups | They give exactly the answer that a Lean definition gives, and don't throw |
| `tool/records.ts` | Functions that read a record out of raw bytes, also from tables such as `price: ["u64", 280]` | They read every field from its right place, and throw exactly when they should |

`lean/Awaitproof/Core.lean` says what overlapping means: code between two `await`s runs in one go, and at an `await` any
other call can go on. The number of calls has no limit.

## A claim of your own

This part needs somebody who knows Lean, or an AI that does. Clone this repository for it. [`examples/fee`](examples/fee) is a whole project, and small enough to
copy. This is the TypeScript:

```ts
/** 0.3% of the amount, rounded up. */
export function fee(amount: bigint): bigint {
  return (amount * 3n + 999n) / 1000n;
}
```

1. Say in a settings file which functions of which file you mean: [`fee.json`](examples/fee/fee.json).
2. Let the tool write them in Lean, which makes [`Fee/Generated.lean`](examples/fee/Fee/Generated.lean).
3. Write down what has to hold, and prove it, in [`Fee.lean`](examples/fee/Fee.lean). This is the claim there:

   ```lean
   /-- For every amount above 0, `fee` answers: with at least 1, and never with more than the amount. -/
   theorem fee_is_fair (amount : Int) (paid : 0 < amount) :
       ∃ fee, Fee.fee amount = some fee ∧ 1 ≤ fee ∧ fee ≤ amount
   ```

4. Let Lean check it.

```sh
npm ci && cd examples/fee
node ../../tool/formulas.ts fee.json     # TypeScript -> Lean
lake build                               # checks the proof
```

When the TypeScript changes, do 2 and 4 again. Put `1999n` where `999n` is, and the proof is lost: an amount of 1 would pay 2.

What the settings can say stands at the top of each file in [`tool`](tool), under `Config`.

## Example: calls that overlap

[`examples/faucet`](examples/faucet) is a faucet that gives 60 to everyone who asks, until it reaches its limit of 100. This version looks right, and
it is, as long as people ask one after the other:

```ts
if (o.store.given() + DROP > LIMIT) throw new Error('the faucet is empty');
await o.bank.send(to, DROP);
o.store.add(DROP);
```

While one call waits for the bank, another one still sees the old number. So two at once get 120. The version in
[`src/faucet.ts`](examples/faucet/src/faucet.ts) counts first, then sends. Lean checks a proof about each of them, in
[`Faucet.lean`](examples/faucet/Faucet.lean):

```lean
/-- `src/faucet.ts` never gives away more than `LIMIT`: with any number of calls at once, in any order, also if some of them fail or get lost. -/
theorem never_too_much (h : Reach (Right.request o) start w) : w.state.sent ≤ Right.LIMIT

/-- `wrong/faucet.ts` can give away more than `LIMIT`. Two calls at once are enough. -/
theorem too_much : ∃ w, Reach (Wrong.request o) start w ∧ w.state.sent > Wrong.LIMIT
```

What the store and the bank do is an assumption, and stands on a page of its own: [`World.lean`](examples/faucet/Faucet/World.lean). Here all of it is written
by hand. With a ready-made claim, `npx awaitproof` does all of it. [`examples/shop`](examples/shop) has gifts with a limit, refunds and a wallet, and shows how these
proofs look as part of a Lean project. What is assumed there stands in [`Claims.lean`](lean/Awaitproof/Claims.lean).

```sh
cd examples/faucet
node ../../tool/overlapping.ts faucet.json
node ../../tool/overlapping.ts wrong.json
lake build         # checks both proofs
node test.ts       # shows the 120 in Node, and that the first proof fails for the wrong version
```

## What it can't do

- **Write a claim of your own, or its proof.** For the three ready-made claims, `prove_claim` finds the proof, or says after which call it is lost. It doesn't find
  every proof that there is. Anything else is work for somebody who knows Lean, or for an AI. Lean checks the proof either way, but it can't
  know whether the claim says what you mean. So read the claim.
- **Most of TypeScript.** `tool/formulas.ts` takes functions that work something out from what they are given: `bigint`s, records, lists with `every`,
  `filter`, `find`, `flatMap`, `map`, `reduce` and `sort`, and lookups in a `Map` or a `Set`. The answer can be `null`. The rest is refused, with its place in the file.
- **Calculate with `number`.** It is only exact in Lean, so `tool/overlapping.ts` leaves out rounding and infinity. With a ready-made claim, it refuses a number that
  could be `NaN` where it matters, until the code has checked it. With a claim of your own it doesn't look for `NaN`. `tool/formulas.ts` lets a
  `number` only be compared or turned into a `bigint`, and refuses a function that is given one directly, because it could be `NaN` or `1.5`. If it is
  always a whole number, you can say so with `"wholeNumbers": true` in the settings.
- **Follow a promise that isn't awaited.** `tool/overlapping.ts` refuses a call that touches the shared state and gives back a promise, unless it is
  awaited right there. That also catches an `await` that was forgotten.
- **Count the rounds of a loop.** For `tool/overlapping.ts`, a loop around the shared state runs any number of times, also never. The rule for it is
  `wp_loop` in `Core.lean`: what holds before a round, and still holds after it, holds after the loop.
- **Work without strict types.** `tool/overlapping.ts` needs `strict` or `strictNullChecks` in `tsconfig.json`: without them the types don't say what
  can be missing.
- **Say anything about what stands outside**: the network, a database, a library.

## Example: Percolator

[`examples/percolator`](examples/percolator) is the large example: the keeper of [percolator-cli](https://github.com/aeyakovenko/percolator-cli), a
TypeScript client of an on-chain program that is itself proved in Lean. It proves that the keeper decides what the program's own definitions say. It also found
three bugs that could stop a takeover. They were fixed after that. For the fix there is a proof of when it always works, and examples of two rare cases
that it misses. What is proved, what was found and how to run it
stands in [its own README](examples/percolator/README.md).

## Checking the translation

A proof about the Lean version says something about your TypeScript only if the translation is right. For `tool/formulas.ts` and `tool/records.ts`
Lean can check that too, as it does for fifteen functions in the Percolator example:

1. `tool/source.ts` writes the whole file down in Lean: its syntax, after Node took the types out, and nothing about
   what it means. If TypeScript's own compiler makes something else of the file than Node, it is refused. Only an import
   that is never used as a value may be left out. (Node keeps those, and then can't load the file without a build step.)
   What another build tool makes of the file isn't looked at.
2. [`Source.lean`](lean/Awaitproof/Source.lean) says what running such a file does. Those are the rules for this small part of
   TypeScript, and what they don't know is `stuck`, which is never the same as an answer.
3. Lean runs the file by these rules, with inputs that it doesn't know, and compares that with the
   translation. For lists it does so for one element, and general theorems about `every`, `filter`, `find`, `flatMap`, `map`, `reduce` and `sort`
   ([`Loops.lean`](lean/Awaitproof/Loops.lean)) make that a proof for lists of any length.

So a mistake in `tool/records.ts` or `tool/formulas.ts` can't make a wrong promise come true there. This part has to be proved for each function, and
most of that is done by the tactics in [`Follows.lean`](lean/Awaitproof/Follows.lean) and [`Agree.lean`](lean/Awaitproof/Agree.lean).

What is left to trust is less, but not nothing:

- The rules, and `tool/source.ts`. `tool/test/source.ts` runs hundreds of small files in Node and by the rules, most of them
  random: the rules may say `stuck`, but never something else than Node. A review still found files where they did, none of
  them like `records.ts`. That is fixed and tested, and there can be more.
- That what the file imports can be loaded, and leaves what JavaScript comes with alone.
- That one call doesn't change what a later one gives. The rules are about a file that was just loaded. For the rest there is
  a check in Lean that looks for anything in the file that could change a table, but no proof that this check is enough.
- What is assumed about the classes of a library, and that `sort` does what the standard says for a consistent comparison.

For overlapping calls, nothing checks the translation like this yet.

## What you still have to trust

- **The translation**, but where it was proved, only what stands above. For `tool/formulas.ts` and `tool/records.ts`, the tests in `tool/test` and in the
  Percolator example compare it with Node. For `tool/overlapping.ts` there are only small programs whose translation was thought through by hand.
  Reviews found mistakes: unlucky names, such as a variable called `v1` or two files that each have a `LIMIT`, objects that are
  changed after they are made, functions that go by another name outside their file, a forgotten `await` that was read as if it was there, arguments that
  were worked out in another order than in JavaScript, a limit that the code itself changed, `NaN`, and a second function in the same file that wasn't noticed.
  What was found is fixed and tested, and there can be more. It also trusts that your types are true (a function that gives back a promise doesn't
  say `void`), that nobody replaced what JavaScript comes with, such as `Array.prototype.filter`, with a claim of your own that nobody changes what its settings name in `"options"`, and that no other file changes a table that is
  exported (it has to be `as const`, and TypeScript stops most ways of changing that, but not all).
- **The claim.** A proof is about what the claim says, and nothing else.
- **`wholeNumbers`**, if your settings have it: that nobody calls these functions with `NaN` or a fraction.
- **What stands outside the code**, such as "the database saves a change completely or not at all". For overlapping
  calls, this goes on a page of its own, as assumptions.
- **The JavaScript engine's `sort`:** that it keeps what the standard promises, for a comparison that is consistent. That yours is, has to be proved.

The program that `tool/overlapping.ts` was made for is private. The public examples of that part, the faucet and the shop, are small.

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
