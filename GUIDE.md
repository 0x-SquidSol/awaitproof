# Getting started

This guide proves one thing about an ordinary TypeScript function: **a refund is never paid twice**, however many requests come in at the same
time. It takes about ten minutes, and you don't need to know Lean. After that, you do the same with your own code.

## 1. Install

You need [Node 24](https://nodejs.org) or newer, git, and [elan](https://github.com/leanprover/elan#installation), which gets Lean. Then put awaitproof next to your project, not in it:

```sh
git clone https://github.com/0x-SquidSol/awaitproof
cd awaitproof/tool
npm ci
```

## 2. A function that looks right

Make a folder `refunds` next to `awaitproof`, with these files.

`tsconfig.json`

```json
{ "compilerOptions": { "target": "ES2022", "module": "NodeNext", "moduleResolution": "NodeNext", "strict": true, "noEmit": true, "types": [] } }
```

`src/refunds.ts`

```ts
export interface Refunds { has(order: string): Promise<boolean>; add(order: string): Promise<void> }
export interface Bank { refund(order: string): Promise<void> }

export function makeRefunds({ refunds, bank }: { refunds: Refunds; bank: Bank }) {
  return async (order: string): Promise<string> => {
    if (await refunds.has(order)) return 'already paid back';
    await refunds.add(order);
    await bank.refund(order);
    return 'paid back';
  };
}
```

A test that asks twice, one after the other, passes. Can you see what is wrong?

## 3. Say what has to hold

The proof gets a folder of its own, `proof`, with four small files.

`proof/settings.json` says which function you mean, and what its calls are to the claim:

```json
{
  "root": "..",
  "claim": "once",
  "entry": { "file": "src/refunds.ts", "function": "makeRefunds" },
  "effects": { "refunds.has": "has", "refunds.add": "mark", "bank.refund": "pay" }
}
```

`proof/Proof.lean` is the claim. `Code.request` is your function, in Lean:

```lean
import Code
open Awaitproof.Claims

theorem never_twice (o : Code.Options) : Once.NeverTwice (Code.request o) := by prove_claim
```

`proof/lakefile.toml` and `proof/lean-toolchain` tell Lean where things are. You don't have to change them:

```toml
name = "proof"
defaultTargets = ["Proof"]

[[require]]
name = "awaitproof"
path = "../../awaitproof/lean"

[[lean_lib]]
name = "Proof"
roots = ["Code", "Proof"]
```

```
leanprover/lean4:v4.36.0
```

## 4. Check it

In the folder `proof`:

```sh
node ../../awaitproof/tool/overlapping.ts settings.json
lake build
```

The first line writes your function down in Lean, as `Code.lean`. The second one checks the claim. The first time, it also gets Lean, which takes a few minutes. This is what it says:

```text
This claim isn't proved. After `pay`, it may not hold any more.
```

And that is right. Two requests for the same order can both ask `has` before one of them gets to `add`. Then both pay.

## 5. Repair it

Looking and remembering has to be one step. In a database, that is an insert that does nothing if the row is there, and says whether it was new. Change `src/refunds.ts`:

```ts
export interface Refunds { claim(order: string): Promise<boolean> }
export interface Bank { refund(order: string): Promise<void> }

export function makeRefunds({ refunds, bank }: { refunds: Refunds; bank: Bank }) {
  return async (order: string): Promise<string> => {
    if (!(await refunds.claim(order))) return 'already paid back';
    await bank.refund(order);
    return 'paid back';
  };
}
```

and `effects` in `proof/settings.json`:

```json
{
  "root": "..",
  "claim": "once",
  "entry": { "file": "src/refunds.ts", "function": "makeRefunds" },
  "effects": { "refunds.claim": "take", "bank.refund": "pay" }
}
```

Do step 4 again. Now it says:

```text
Build completed successfully
```

This is a proof, not a test: for any number of requests, in any order, also if the bank fails or a request stops in the middle. Put both lines of step 4
into your CI, and a change that breaks the claim turns it red.

It doesn't say that everybody gets their money: if the bank fails, the order stays taken, and somebody has to look at it. Paying again by itself could pay twice, and
if you try, you will see that the proof is lost.

## Your own code

### Pick a claim

| `"claim"` | It says | In `Proof.lean` |
|---|---|---|
| `"limit"` | Never more than a limit leaves, in all or for each person or day | `Limit.NeverMoreThan Code.LIMIT (Code.request o)` |
| `"once"` | Nothing is paid, sent or used twice | `Once.NeverTwice (Code.request o)` |
| `"balance"` | No balance goes below zero | `Balance.NeverBelowZero (Code.request o)` |

`Code.LIMIT` is a `const LIMIT` in your file. If the limit comes from outside, as in `makeGifts(o: { …; limit: number })`, write `o.limit`, and add `"options": { "o": ["limit"] }` to
the settings. Your code can't change it then.

### Say what your calls are

`"effects"` names every call that matters, and what it is. The words in brackets are what it has to be told, in this order.

| Claim | Name | What your call does |
|---|---|---|
| `limit` | `count` () | says how much was counted so far |
| | `add` (amount) | counts more. A negative amount gives back. |
| | `tryAdd` (amount, limit) | counts more if it stays within the limit, and answers whether it did, **in one step** |
| | `send` (amount) | the money, message or whatever it is, leaves |
| | `countFor`, `addFor`, `tryAddFor`, `sendFor` (key, …) | the same, counted for each key, such as a person |
| `once` | `has` (id) | answers whether it is remembered |
| | `mark` (id) | remembers it |
| | `take` (id) | remembers it, and answers whether it was new, **in one step** |
| | `release` (id) | forgets it |
| | `pay` (id) | what must not happen twice |
| `balance` | `balance` (id) | says how much there is |
| | `putIn` (id, amount) | adds |
| | `takeOut` (id, amount) | takes away, whether it is there or not |
| | `tryTakeOut` (id, amount) | takes away if there is enough, and answers whether it did, **in one step** |

If your call is told more, or in another order, say which arguments count, from 0: `"effectArgs": { "bank.send": [1] }`. If something else is called on the store, such as `store.log()`, and it
doesn't change anything here, put it in `"harmless": ["store.log"]`.

**This is the part that you have to get right.** If you say that a call is `take`, and your database does it in two steps, the proof is about something else than your program.

### What the code has to look like

- A function that is given its store and its bank, and gives back the function that handles one request: `makeRefunds({ refunds, bank })` above. All forms like
  `make(o)`, `make({ store, bank })` and `make(store, bank)` work.
- Every call that matters is awaited right where it is made.
- The store isn't given to other functions or put into other objects. Functions inside `make…` can use it.
- Amounts from outside are checked with `if (!(amount > 0)) return`. That also stops `NaN`. With `if (amount <= 0) return` it would go on, so the tool refuses that.

[`examples/shop`](examples/shop) has a small program for each claim that you can copy.

### If it says REFUSED

The tool doesn't know something in your code, or in the settings, and says where. It never guesses. Often it helps to move the part that matters into a smaller function.

### If it says that the claim isn't proved

First look for a real mistake. These are the usual ones:

- an `await` between looking and changing
- paying first, and counting or remembering then
- trying again, or giving back, after an error. The bank may have paid, and only the answer got lost.
- an amount that can be negative

It can also be that the code is right and `prove_claim` doesn't see it. Then look at `Code.lean`: `Prog.anyOf` stands where the tool doesn't follow a value, such as `amount / 2`. A constant or a check
of its own often helps. The most common one is a value that is read twice, such as `request.id` or `String(id)`: the tool doesn't know that it is the same both times. Give it a name
first, `const id = request.id`, and use that.

## What a proof here doesn't say

- That your store and your bank do what the settings say. What is assumed about each call stands in [`Claims.lean`](lean/Awaitproof/Claims.lean).
- Anything about other programs, or other functions, that change the same store. The tool stops if it sees one of them in the same project with the same name, but not under another name.
- Anything about rounding. `number` is exact in Lean, so count in whole cents.
- That the store keeps what it was told. One that is only in memory forgets everything when the server starts again.
- That something good happens. It only says that the bad thing never does.

More about what you have to trust stands in the [README](README.md#what-you-still-have-to-trust). For a claim of your own, look at [`examples/faucet`](examples/faucet), where everything is written by hand.
