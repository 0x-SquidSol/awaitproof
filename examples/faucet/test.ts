// Shows the bug in Node, and that the proof notices it.
//   node test.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { translate } from '../../tool/overlapping.ts';
import { makeFaucet as right } from './src/faucet.ts';
import { makeFaucet as wrong } from './wrong/faucet.ts';

let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };

// In Node: how much leaves the bank when two people ask, one after the other or both at once. The limit is 100, and each gets 60.
async function sent(makeFaucet: typeof right, atOnce: boolean): Promise<number> {
  let given = 0, sent = 0;
  const faucet = makeFaucet({
    store: { given: () => given, add: (amount) => { given += amount; } },
    bank: { send: async (_, amount) => { sent += amount; await new Promise((done) => setTimeout(done, 5)); } },
  });
  if (atOnce) await Promise.allSettled([faucet('Ann'), faucet('Bob')]);
  else for (const who of ['Ann', 'Bob']) await faucet(who).catch(() => {});
  return sent;
}
for (const [name, faucet, atOnce, want] of [['right', right, false, 60], ['right', right, true, 60], ['wrong', wrong, false, 60], ['wrong', wrong, true, 120]] as const) {
  const got = await sent(faucet, atOnce); say(got === want, `Node, the ${name} one, ${atOnce ? 'two calls at once' : 'one call after the other'}: ${got} of 100 sent`);
}

// In Lean: the proof about the right one, tried on other code.
const here = import.meta.dirname, dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-'));
const proof = fs.readFileSync(path.join(here, 'Faucet.lean'), 'utf8').replace(/^import .*$/gm, '').split('/-- `wrong/faucet.ts`')[0];
function tried(code: string): string {
  fs.mkdirSync(path.join(dir, 'src'), { recursive: true }); fs.copyFileSync(path.join(here, 'tsconfig.json'), path.join(dir, 'tsconfig.json')); fs.copyFileSync(path.join(here, 'faucet.json'), path.join(dir, 'faucet.json')); fs.writeFileSync(path.join(dir, 'src/faucet.ts'), code);
  let lean = ''; try { lean = translate(path.join(dir, 'faucet.json')).lean; } catch (e: any) { return `refused: ${e.message.split('\n')[0]}`; }
  const file = path.join(dir, 'Tried.lean'); fs.writeFileSync(file, lean + proof);
  try { execFileSync('lake', ['env', 'lean', file], { cwd: here, encoding: 'utf8', stdio: 'pipe' }); return 'proved'; } catch (e: any) { if (!/error: unsolved goals|error: `grind` failed/.test(e.stdout ?? '')) throw e; return 'not proved'; }
}
try {
  execFileSync('lake', ['build', 'Faucet.World'], { cwd: here, stdio: 'ignore' });
  const good = fs.readFileSync(path.join(here, 'src/faucet.ts'), 'utf8'), forgotten = good.replace('await o.bank', 'o.bank'); if (forgotten === good) throw new Error('there is no `await` to leave out');
  for (const [name, code, want] of [['src/faucet.ts', good, /^proved$/], ['wrong/faucet.ts', fs.readFileSync(path.join(here, 'wrong/faucet.ts'), 'utf8'), /^not proved$/], ['src/faucet.ts without `await`', forgotten, /^refused: .*needs an `await`/]] as const) {
    const got = tried(code); say(want.test(got), `the proof, tried on ${name}: ${got}`);
  }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
process.exit(bad ? 1 : 0);
