# Getting started

This guide proves one thing about an ordinary TypeScript function: **a refund is never paid twice**, however many requests come in at the same
time. It takes about ten minutes, and you don't need to know Lean. After that, you do the same with your own code.

## 1. Install

You need [Node 24](https://nodejs.org) or newer, git, and [elan](https://github.com/leanprover/elan#installation), which gets Lean. Lean checks the proofs. You don't have to write any.

Then, in your project:

```sh
npm install --save-dev awaitproof
```

## 2. A function that looks right

To follow along, do that in a new folder with these two files.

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

```sh
npx awaitproof
```

The first time, it asks. These are its questions about the function above, in short, with the answers:

| Question | Answer |
|---|---|
| What has to hold, however many requests come in at the same time? | 2. Nothing is paid, sent or used twice |
| What does `refunds.has(order)` do? | 1. It answers whether it is remembered |
| What does `refunds.add(order)` do? | 1. It remembers it, whether it was there or not |
| What does `bank.refund(order)` do? | 3. It pays, sends or uses it: this must not happen twice |

It writes the answers to `awaitproof.json`. That file belongs to your project, so commit it:

```json
{
  "proofs": {
    "refunds": {
      "claim": "once",
      "entry": {
        "file": "src/refunds.ts",
        "function": "makeRefunds"
      },
      "effects": {
        "refunds.has": "has",
        "refunds.add": "mark",
        "bank.refund": "pay"
      }
    }
  }
}
```

## 4. Look at the answer

Then it writes your function down in Lean, and lets Lean look for a proof. The first time, it also gets Lean, which can take a few minutes. This is what it says:

```text
NOT PROVED  refunds
    src/refunds.ts, makeRefunds
    What should hold: Nothing is paid, sent or used twice, however many requests come in at the same time, and however they end.

    The proof is lost after `bank.refund` (src/refunds.ts:8). Look for a real mistake first:
      - Is there an `await` from `refunds.has` to `refunds.add`? Then another request can come in between, and see the same.
        Looking and changing has to be one step in your store.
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

The calls are other ones now, so let it ask again:

```sh
npx awaitproof init
```

| Question | Answer |
|---|---|
| What has to hold, however many requests come in at the same time? | 2. Nothing is paid, sent or used twice |
| What does `refunds.claim(order)` do? | 3. It remembers it, and answers whether it was new, all in one step |
| What does `bank.refund(order)` do? | 3. It pays, sends or uses it: this must not happen twice |
| awaitproof.json already has this about makeRefunds, as "refunds". | 1. Put the new answers in its place |

Now it says:

```text
PROVED  refunds
```

Below that stands what this depends on. For example, all servers that run have to use the same store.

This is a proof, not a test: for any number of requests, in any order, also if the bank fails or a request stops in the middle. From now on, `npx awaitproof check` checks it
without asking. Put that into your CI, and a change that breaks the claim turns it red.

It doesn't say that everybody gets their money: if the bank fails, the order stays taken, and somebody has to look at it. Paying again by itself could pay twice, and
if you try, you will see that the proof is lost.

## Your own code

### Pick a claim

| `"claim"` | It says |
|---|---|
| `"limit"` | Never more than a limit leaves, in all or for each person or day |
| `"once"` | Nothing is paid, sent or used twice |
| `"balance"` | No balance goes below zero |

With `"limit"`, `"limit"` also says which one: a number, or the name of a `const` at the top of a file, such as `const LIMIT = 100`. If your function gives back the one that handles a
request, it can also be something that it is given once, such as `limit` in `makeGifts({ budget, bank, limit }: …)`. If it is given an object, take the limit out at the start, before the `return`: `const limit = o.limit`. The tool refuses `o.limit` itself,
because whoever made that object can still change it.

### Say what your calls are

`npx awaitproof init` asks this. You can also write it down yourself. `"effects"` names every call that matters, and what it is. The words in brackets are what it has to be told, in this order.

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

- One of these four forms:
  - A function at the top of a file that is given its store and its bank, and gives back the function that handles one request: `makeRefunds({ refunds, bank })` above. All forms like `make(o)`, `make({ store, bank })`
    and `make(store, bank)` work. The function that it gives back is an arrow function.
  - A function at the top of a file that handles one request itself. Its store and its bank are imported or stand at the top of the file.
  - A route of a web server, such as `app.post('/refund', async (req, res) => { … })`, with a store and a bank like that. Or a function that is given to a framework in the same way:
    `export const refund = onRequest(async (req, res) => { … })`.
    The route can also stand in a function that is given the store and the bank, or makes them: `export function routes(app, { refunds, bank }) { app.post('/refund', …) }`.
  - A method of a class at the top of a file. The class has its store and its bank, as in `this.bank`, or they are imported.
- A function at the top of a file is written as `function`, or as an arrow function in a `const`, with or without `return`.
- Every call that matters is awaited right where it is made.
- The store isn't given to other functions or put into other objects. Functions inside `make…` can use it, and so can functions next to one that handles a request itself, if they
  aren't exported.
- Nothing that it calls may call the function again, also not by a detour, such as a helper, a hook or an event. That would run in the middle of a request that has looked and hasn't remembered yet.
  The tool looks for every function that could run there. If one of them leads back, it says by way of which line. It can't always know which function is called: then it takes each one that fits, each one whose type is hidden on the way, as in `hooks.push(f as any)`, and each one of a file that is handed on as a whole, as in `Object.values(all)` after `import * as all`. If you know that a call never leads back, such as `events.emit(…)`, name it in `"harmless": ["events.emit"]`. Then it isn't followed, so that has to be true: nothing checks it.
- Amounts from outside are checked with `if (!(amount > 0)) return`. That also stops `NaN`. With `if (amount <= 0) return` it would go on, so the tool refuses that.

This is the refund from above as an arrow function. The settings and the answer stay the same:

```ts
export interface Refunds { claim(order: string): Promise<boolean> }
export interface Bank { refund(order: string): Promise<void> }

export const makeRefunds = ({ refunds, bank }: { refunds: Refunds; bank: Bank }) => async (order: string): Promise<string> => {
  if (!(await refunds.claim(order))) return 'already paid back';
  await bank.refund(order);
  return 'paid back';
};
```

And this is the refund as a function that handles one request itself. `awaitproof init` finds it, and asks the same questions:

```ts
import { bank, refunds } from './services.js';

export async function refund(order: string): Promise<string> {
  if (!(await refunds.claim(order))) return 'already paid back';
  await bank.refund(order);
  return 'paid back';
}
```

Every file can import `refunds` and `bank` too. So the tool looks at the whole project, and stops at each other place that uses them, also under another name. If a call there only reads,
it tells you what to add to the settings, such as `"harmless": ["refunds.find"]`. Say that only if it is true: nothing checks it. A call that only looks by what the settings say, such as `"refunds.has": "has"`,
may stand anywhere.

It follows them through your own functions and classes too, such as `getBank()`. Where it can't see what comes out, as with a map, it stops at everything that could be the same one.
Two kinds of files need a word from you:

- **Files that `tsconfig.json` leaves out**, such as a script or JavaScript. The tool looks at those that import something of your program too, or that could use what it puts on `globalThis`. If the path isn't plain text, as in `import(path)`, it counts as each file that it can be. If one of them uses the store, or does something else that
  the claim doesn't hold with, the tool stops and tells you which. Add it to `tsconfig.json`, or name it as below if it never runs together with the program.
  A script that imports what was compiled, such as `../dist/services.js`, is traced back with `"outDir"`. If something else than `tsc` makes your files, the tool doesn't know where they come from.
- **Tests**, which never run together with the real program. Name them, or their folder: `"ignoreFiles": ["test"]`. Nothing checks that either.

And this is the refund as a route. It works the same with Express, Hono, Fastify and others like them, because the tool doesn't have to know what the server does: a request can be
anything, and come at any time.

```ts
import { app } from './server.js';
import { bank, refunds } from './services.js';

app.post('/refund', async (req, res) => {
  const { order } = req.body;
  if (typeof order !== 'string') { res.status(400).send('which order?'); return; }
  if (!(await refunds.claim(order))) { res.status(409).send('already paid back'); return; }
  await bank.refund(order);
  res.send('paid back');
});
```

Many servers add their routes in a function that is given the store. That works too:

```ts
import type { App } from './server.js';
import type { Bank, Refunds } from './services.js';

export function routes(app: App, { refunds, bank }: { refunds: Refunds; bank: Bank }) {
  app.post('/refund', async (req, res) => {
    const { order } = req.body;
    if (typeof order !== 'string') { res.status(400).send('which order?'); return; }
    if (!(await refunds.claim(order))) { res.status(409).send('already paid back'); return; }
    await bank.refund(order);
    res.send('paid back');
  });
}
```

All that this function does with `refunds` and `bank` counts. If another route in there pays too, the tool stops and shows where. If it only reads, put that in `"harmless"`, unless the settings already say that this call only looks.

**Something that is made in such a function belongs to one call of it.** With `const seen = new Set<string>()` in `routes(app, bank)` or `makeRefunds(bank)`, a second call has another `seen`, and would pay the same order again. So
the tool only accepts that if the function is called once, when the program starts. Otherwise make it at the top of the file. If nothing in your project calls the function, the proof is about one call of it.

It is the same if the function is given the store, and can be given another one each time: `routes(v1, bank, new Set())` and then `routes(v2, bank, new Set())`, or `seen = new Set()` as the value that it has if nobody gives one.
Then `/v1/refund` doesn't know what `/v2/refund` paid. So make the store once, at the top of a file, and give that one to each call.

What comes with a request can be anything, so look at it first, as with `typeof` here. `req.body.order as string` is no check: it only says so, and somebody can send a list. The tool stops there, and also at `const order: string = req.body.order`.

A type for the whole request is no check either: `await c.req.json<{ order: string }>()` in Hono, `app.post<{ Body: { order: string } }>(…)` in Fastify and `req: Request<{}, {}, { order: string }>` in Express.
You can keep such a type if you look as well. A part of the path, such as `:order` in `/refund/:order`, is always a text. And Fastify looks itself if its `schema` says `order: { type: 'string' }`. What a package says about its own types is believed.

For a route, the settings have `"route": "POST /refund"` in the place of `"function"`. If the route
names a function, as in `app.post('/refund', refund)`, they have that function.

And this is the refund as a method of a class:

```ts
import type { Bank, Refunds } from './services.js';

export class Shop {
  constructor(private readonly refunds: Refunds, private readonly bank: Bank) {}

  async refund(order: string) {
    if (!(await this.refunds.claim(order))) return 'already paid back';
    await this.pay(order);
    return 'paid back';
  }

  private async pay(order: string) {
    await this.bank.refund(order);
  }
}
```

In the settings, the function is `"Shop.refund"`, and the calls are `"this.refunds.claim"` and `"this.bank.refund"`. Each `new Shop(…)` has to get the same store, and a store that the class makes itself, such as
`private readonly seen = new Set<string>()`, is only accepted if there is one `new Shop(…)`, when the program starts. This is what the class has to look like:

- What else pays, such as `pay` here, is `private`. Otherwise others can call it without the claim. A method or a getter that only looks can be public, such as `isPaidBack(order) { return this.seen.has(order); }`.
- Nobody takes the method out of its object, as in `app.post('/refund', shop.refund)`: it could be called for another one. Write `(order) => shop.refund(order)`, or make it an arrow function: `refund = async (order: string) => { … }`.
- Inside the class, `this` is only used for its parts, such as `this.bank`.
- Nobody takes an object of the class apart without saying a name, as `{ ...shop }`, `Object.values(shop)` and `shop[key]` do. If a helper does that with an `object` or an `any` that could be a `Shop`, the tool stops there.
  Give it a type that says what it is.
- It doesn't use `extends`, `static`, or a decorator such as `@Injectable()`. The tool doesn't know those yet.

[`examples/shop`](examples/shop) has a small program for each claim that you can copy.

### If it says REFUSED

The tool doesn't know something in your code, or in the settings, and says where. It never guesses. Often it helps to move the part that matters into a smaller function.

In a large project, the place can be in a file that has nothing to do with yours, such as a test that uses `Function`. If that file never runs together with the program, name it or its folder: `"ignoreFiles": ["src/__tests__"]`.

### If it says that the claim isn't proved

First look for a real mistake. These are the usual ones:

- an `await` between looking and changing
- paying first, and counting or remembering then
- trying again, or giving back, after an error. The bank may have paid, and only the answer got lost.
- an amount that can be negative

It can also be that the code is right and the tool doesn't see it. Then `npx awaitproof check --lean lean` writes down what Lean was given, in the folder `lean`: `Prog.anyOf`
stands where the tool doesn't follow a value, such as `amount / 2`. A constant or a check of its own often helps. The most common one is a value that is read twice, such as `request.id` or `String(id)`: the tool doesn't know that it is the same both times. Give it a name
first, `const id = request.id`, and use that.

## What a proof here doesn't say

- That your store and your bank do what the settings say. What is assumed about each call stands in [`Claims.lean`](lean/Awaitproof/Claims.lean).
- Anything about other programs, or other functions, that change the same store. The tool stops if it sees one of them in the same project. It follows a store that your function
  imports also under another name, but for a store that your function is given, it only knows the name. And it doesn't know whether two different
  objects stand for the same database.
- Anything about what a store does inside. With `export const bank = { refund: (order: string) => stripe.refunds.create(order) }`, the tool knows that `bank.refund` pays, because your settings say so.
  It doesn't look for other files that call `stripe.refunds.create` themselves. So let everything that pays go through `bank`.
  The same goes for what a store remembers. A `Set`, a map, a list or an object in your project is followed. But if it keeps an object of your own class or the cache of a package, a file that empties that one, as with `cache.clear()`, isn't seen.
- Anything about code outside this folder, such as another package, or what that does with an object that you give it. Nor anything in files that are neither TypeScript nor JavaScript, such as `.vue` and `.svelte`.
- Anything about code that hides on purpose what it does. TypeScript lets you call an object something that it isn't, as in `shop as unknown as Other`. The tool looks for that and for many other detours, and stops where it finds one,
  but it can't promise to find every one.
- Anything about two copies of your function that share a store and have different limits. If it makes its store itself, it has to be called once: see above. Nor anything about a limit that is `NaN`.
- Anything about rounding. `number` is exact in Lean, so count in whole cents.
- That the store keeps what it was told. One that is only in memory, such as a `Set` or a `Map`, forgets everything when the server starts again, and a second running server has one of its own. Then both can pay. The answer says so if the tool sees that it is one.
- That something good happens. It only says that the bad thing never does.

More about what you have to trust stands in the [README](README.md#what-you-still-have-to-trust). The Lean files can also be part of a Lean project of your own, as in [`examples/shop`](examples/shop). For a claim of your own, look at [`examples/faucet`](examples/faucet), where everything is written by hand.
