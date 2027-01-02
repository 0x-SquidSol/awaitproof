#!/usr/bin/env node
// The command `awaitproof`. The work is done in `init.ts`, which asks what has to hold, and in `check.ts`, which proves it.
import fs from 'node:fs';
import path from 'node:path';
import { check, FILE, NotReady, type Proof, read, type Result, unexpected } from './check.ts';
import { init } from './init.ts';
import { ROLES, says, TWO_STEPS } from './words.ts';

const GUIDE = 'https://github.com/0x-SquidSol/awaitproof/blob/main/GUIDE.md', ISSUES = 'https://github.com/0x-SquidSol/awaitproof/issues';
const HELP = `awaitproof proves things about your TypeScript, for any number of requests at the same time.

  awaitproof                   check this project. The first time, it asks what has to hold
  awaitproof init [file]       add a proof
  awaitproof check [names]     check all proofs in ${FILE}, or only these

  --lean <folder>              with check: also write down the Lean files there
  --help, --version

It ends with 0 if everything is proved, with 1 if something isn't, and with 2 if it couldn't be checked.
Guide: ${GUIDE}`;

const BROKEN = 'awaitproof itself stopped with an error', REPORT = `That is most likely a mistake in awaitproof, and not in your code.\n    Please tell us, with what stands here: ${ISSUES}`;
const say = (text: string) => console.log(text), indent = (text: string, by = '    ') => text.split('\n').map((l) => (l ? by + l : l)).join('\n');

function tell(r: Result): void {
  const p: Proof = r.proof, is = { proved: 'PROVED', open: 'NOT PROVED', refused: 'REFUSED', failed: 'FAILED' }[r.is];
  say(`\n${is}  ${r.name}`);
  if (r.is === 'refused') return say(`${indent(r.why)}\n\n    The tool doesn't know this, and doesn't guess. Nothing was checked. If your calls have changed, \`awaitproof init\` asks again. What the code has to look like: ${GUIDE}#what-the-code-has-to-look-like`);
  if (r.is === 'failed' && r.of === 'awaitproof') return say(`    ${BROKEN}, so nothing is known about this one. ${REPORT}\n${indent(r.why, '      ')}`);
  if (r.is === 'failed') return say(`    Lean stopped with something unexpected, so nothing is known about this one:\n${indent(r.why.split('\n').slice(0, 20).join('\n'), '      ')}`);
  say(`    ${p.entry.file}, ${p.entry.function ?? p.entry.route}\n    ${r.is === 'open' ? 'What should hold: ' : ''}${says(p)}, however many requests come in at the same time, and however they end.`);
  if (r.is === 'proved') {
    const w = Math.max(...Object.keys(p.effects).map((c) => c.length)); say('\n    This is only true if your calls do what the settings say. Each of them does everything or nothing:');
    for (const [c, role] of Object.entries(p.effects)) say(`      ${c.padEnd(w)}  ${ROLES[p.claim!][role].does}`);
    const m = r.inMemory.map((x) => `\`${x}\``).join(' and '); say(m ? `    ${m} ${r.inMemory.length > 1 ? 'are' : 'is'} only kept in memory, so this is about ONE running server. A second one, or the same one after a restart, doesn't know what\n    was done before, and can do it again. A database that all of them share would know.` : '    If more than one server runs, all of them have to use the same store.');
    return;
  }
  say(`\n    ${r.after.length ? `The proof is lost after ${[...new Set(r.after.map((a) => `\`${a.call}\` (${a.at})`))].join(' or ')}.` : 'The proof is lost at the start.'} Look for a real mistake first:`);
  const named = (role: string) => Object.keys(p.effects).filter((c) => p.effects[c] === role).map((c) => `\`${c}\``).join(' or ');
  for (const [looks, changes] of TWO_STEPS[p.claim!]) if (named(looks) && named(changes)) say(`      - Is there an \`await\` from ${named(looks)} to ${named(changes)}? Then another request can come in between, and see the same.\n        Looking and changing has to be one step in your store.`);
  if (p.claim !== 'balance') say(`      - Is something sent or paid before it is ${p.claim === 'once' ? 'remembered' : 'counted'}?\n      - Is it tried again, or given back, after an error? It may have worked, and only the answer got lost.`);
  if (p.claim !== 'once') say('      - Can an amount from outside be negative?');
  say(`    It can also be that the code is right, and the tool doesn't see it: ${GUIDE}#if-it-says-that-the-claim-isnt-proved`);
}

async function main(args: string[]): Promise<number> {
  const project = process.cwd(), at = args.indexOf('--lean'), keep = at < 0 ? undefined : args.splice(at, 2)[1];
  if (args.includes('--help') || args.includes('-h') || args[0] === 'help') { say(HELP); return 0; }
  if (args.includes('--version') || args.includes('-v')) { say(JSON.parse(fs.readFileSync(path.join(import.meta.dirname, '../package.json'), 'utf8')).version); return 0; }
  const odd = args.find((a) => a.startsWith('-')) ?? (at >= 0 && !keep ? '--lean' : undefined); if (odd) throw new NotReady(odd === '--lean' ? '"--lean" needs a folder' : `there is no "${odd}". See awaitproof --help`);
  const [command = fs.existsSync(path.join(project, FILE)) ? 'check' : 'init', ...names] = args;
  if (command === 'init') { if (names.length > 1) throw new NotReady('init takes one file'); names[0] = await init(project, names[0], say); }
  else if (command !== 'check') throw new NotReady(`there is no "${command}". See awaitproof --help`);
  if (keep) try { fs.mkdirSync(path.resolve(keep), { recursive: true }); } catch (e) { throw new NotReady(`"--lean" needs a folder: ${(e as Error).message}`); }
  const all = read(project); for (const n of names) if (!all.has(n)) throw new NotReady(`${FILE} has no proof "${n}", only ${[...all.keys()].join(', ')}`);
  const results = await check(project, new Map([...all].filter(([n]) => !names.length || names.includes(n))), say, tell, keep && path.resolve(keep)), count = results.filter((r) => r.is === 'proved').length;
  say(`\n${count} of ${results.length} proved`);
  if (count) say(`What a proof doesn't say: ${GUIDE}#what-a-proof-here-doesnt-say`);
  return count === results.length ? 0 : results.some((r) => r.is === 'open') ? 1 : 2;
}

try { process.exitCode = await main(process.argv.slice(2)); } catch (e) { console.error(e instanceof NotReady ? e.message : `${BROKEN}. ${REPORT}\n${indent(unexpected(e), '      ')}`); process.exitCode = 2; }
