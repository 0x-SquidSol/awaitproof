// What if `tool/formulas.ts` got it wrong? Here keeper.ts is changed and the translation isn't, as if the tool hadn't seen it. Then Lean
// may not find any more that the translation does what the file does. `break.ts` sees to it that each of the wrong changes gives another answer.
// So this shows that nothing wrong gets proved. It doesn't show that Lean saw what is wrong: with the old translation, half of the harmless
// changes lose the proof too, because the same tests in another order are something else for Lean until somebody proves that they aren't.
// The harmless ones are translated anew here, as anybody would who makes them, and the proof has to hold as it stands. One doesn't (`NAMED`).
//   node test/break-keeper-source.ts [part of a name]          (after `lake build`)
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { formulas } from '../../../tool/formulas.ts';
import { source } from '../../../tool/source.ts';
import { BAD, FINE, type Case } from './keeper-changes.ts';

const here = path.join(import.meta.dirname, '..'), file = fs.readFileSync(path.join(here, 'source/src/next/keeper.ts'), 'utf8');
const page = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', `${f}.lean`), 'utf8').replace(/^import .*$/gm, '');
const pages = ['KeeperJs', 'KeeperFollows', 'KeeperLists'].map(page).join(''), THEOREMS = [...pages.matchAll(/^theorem (\w+_follows)/gm)].map((m) => m[1]);
const imports = (l: string[]) => ['PercolatorTs.GeneratedWireSource', 'Awaitproof.Agree', 'Awaitproof.Loops', ...l].map((i) => `import ${i}\n`).join('');
const OLD = imports(['PercolatorTs.SourceClaim', 'PercolatorTs.TakeoverProof', 'PercolatorTs.RefreshProof']);
/** The same pages about a new translation. */
const anew = (text: string) => imports(['Awaitproof.Big', 'PercolatorTs.Portfolio', 'PercolatorTs.GeneratedRecords', 'PercolatorTs.GeneratedSource', 'Percolator.Core.Audit.Takeover', 'Percolator.Core.Audit.Exit']) +
  formulas(path.join(here, 'keeper.json'), (f) => (f === 'src/next/keeper.ts' ? text : undefined)).lean.replace(/^import .*$/gm, '') +
  ['Claim', 'Proof', 'TakeoverClaim', 'TakeoverProof', 'RefreshClaim', 'RefreshProof', 'ReadClaim', 'SourceClaim'].map(page).join('');

/** The theorems that are lost, or that it went wrong in another way. */
async function run([, from, to]: Case, bad: boolean): Promise<{ lost: string[] } | { wrong: string }> {
  if (file.split(from).length !== 2) return { wrong: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    const now = file.replace(from, () => to), text = (bad ? OLD : anew(now)) + await source(now, 'Keeper.source') + pages + THEOREMS.map((t) => `#print axioms PercolatorTs.${t}\n`).join('');
    fs.writeFileSync(at, text);
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const lines = text.split('\n'), lost = new Set<string>();
    for (const [, line, said] of out.matchAll(/Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/g)) {
      const name = lines.slice(0, Number(line)).findLast((l) => /^(theorem|def|loaded) /.test(l))?.split(' ')[1] ?? '';
      if (!THEOREMS.includes(name) || /unknown|expected token|maximum|deterministic/i.test(said)) return { wrong: `another error at ${name}: ${said}` };
      lost.add(name);
    }
    if (failed && !lost.size) return { wrong: 'Lean itself failed: ' + out.slice(-300) };
    const clean = [...out.matchAll(/'PercolatorTs\.(\w+)' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound|, )*\]/g)].map((m) => m[1]);
    return !lost.size && clean.length !== THEOREMS.length ? { wrong: 'other axioms' } : { lost: [...lost] };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const NAMED = ['the fields in another order']; // harmless, but the proof about `toRefresh` names these fields, in their order
const only = process.argv[2] ?? '', jobs = [...BAD.map((c) => ({ c, bad: true })), ...FINE.map((c) => ({ c, bad: NAMED.includes(c[0]) }))].filter(({ c }) => c[0].includes(only)), total = jobs.length; let good = 0;
await Promise.all(Array.from({ length: 3 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) {
  const r = await run(j.c, BAD.includes(j.c)), ok = 'lost' in r && (r.lost.length > 0) === j.bad; if (ok) good++;
  console.log(`${ok ? 'ok ' : 'BAD'} (${j.bad ? 'no proof' : 'proved'}) ${j.c[0]}: ${'wrong' in r ? r.wrong : r.lost.length ? 'no proof: ' + r.lost.join(', ') : 'proved'}`);
} }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
