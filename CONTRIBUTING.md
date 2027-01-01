# Helping with awaitproof

The best help is to try it on code that handles payments, refunds, limits or balances, and to say what came out. [The guide](GUIDE.md) shows how to start.

Everything you send here is public. Send a small example with made-up names, not your private code, and no keys or passwords. If awaitproof finds a real bug in somebody else's project,
tell them privately first.

## Tell us what it said

[Open an issue](https://github.com/0x-SquidSol/awaitproof/issues/new?template=result.yml). Any answer helps:

- **PROVED, but the code is wrong.** This is the most important one. Say which requests come in, and in which order, so that it goes wrong.
- **REFUSED.** The tool can't read your style yet. These examples decide which style comes next.
- **NOT PROVED**, but you think that the code is right.
- **PROVED or NOT PROVED**, and it was right. Good to know too.

## Send an example

An example is a folder of its own in `cases`, with a name that says what it is about, such as `cases/refund-in-a-queue`:

| File | What is in it |
| --- | --- |
| `src/` | The smallest code that shows it |
| `tsconfig.json` | You can copy the one of [`examples/shop`](examples/shop/tsconfig.json) |
| `awaitproof.json` | The settings. `awaitproof init` writes them |
| `README.md` | What the tool says, what it should say, and why |

You need Node 24, git and Lean, as in [the guide](GUIDE.md#1-install). Get the repository, and run your example with the tool from there:

```
git clone https://github.com/0x-SquidSol/awaitproof
cd awaitproof
npm install
cd cases/refund-in-a-queue
node ../../tool/cli.ts init
```

After the first time, `node ../../tool/cli.ts` is enough. Then open a pull request. Nothing runs the examples in `cases` by itself yet: we look at each one, and what is right becomes a
test in `tool/test`.

## Change the tool

Open an issue first if it is more than a small repair. These are the tests for what reads your code. Run them from the top folder:

```
npm run types
node tool/test/overlapping.ts
node tool/test/plain.ts
npm ci --prefix tool/test/servers && node tool/test/servers.ts
node tool/test/cli.ts
node tool/test/guide.ts
```

GitHub runs these and more for each pull request. Three things matter most:

- If the tool isn't sure, it refuses. It never guesses.
- A new style comes with right versions that are proved, and with wrong ones that are not.
- Nothing that is proved today may change without a reason. Say so in the pull request if it does.

By sending something, you agree that it is under the [licence](LICENSE) of this project.
