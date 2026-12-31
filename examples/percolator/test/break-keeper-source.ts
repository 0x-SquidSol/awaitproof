// What if `tool/formulas.ts` got it wrong? Here keeper.ts is changed and the translation isn't, as if the tool hadn't seen it. Then Lean
// may not find any more that the translation does what the file does. `break.ts` sees to it that each of the wrong changes gives another answer.
// So this shows that nothing wrong gets proved. It doesn't show that Lean saw what is wrong: with the old translation, half of the harmless
// changes lose the proof too, because the same tests in another order are something else for Lean until somebody proves that they aren't.
// The harmless ones are translated anew here, as anybody would who makes them, and the proof has to hold as it stands. Two don't (`NAMED`).
//   node test/break-keeper-source.ts [part of a name]          (after `lake build`)
import fs from 'node:fs';
import path from 'node:path';
import { formulas } from '../../../tool/formulas.ts';
import { source } from '../../../tool/source.ts';
import { BAD, FINE, type Case, type Wrong } from './keeper-changes.ts';
import { all, lean } from './lean.ts';

const here = path.join(import.meta.dirname, '..'), file = fs.readFileSync(path.join(here, 'source/src/next/keeper.ts'), 'utf8');
const page = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', `${f}.lean`), 'utf8').replace(/^import .*$/gm, '');
const pages = ['KeeperJs', 'KeeperFollows', 'KeeperLists'].map(page).join(''), THEOREMS = [...pages.matchAll(/^theorem (\w+_follows)/gm)].map((m) => m[1]);
const imports = (l: string[]) => ['PercolatorTs.GeneratedWireSource', 'Awaitproof.Agree', 'Awaitproof.Loops', ...l].map((i) => `import ${i}\n`).join('');
const OLD = imports(['PercolatorTs.SourceClaim', 'PercolatorTs.TakeoverProof', 'PercolatorTs.RefreshProof']);
/** The same pages about a new translation. */
const anew = (text: string) => imports(['Awaitproof.Big', 'PercolatorTs.Portfolio', 'PercolatorTs.GeneratedRecords', 'PercolatorTs.GeneratedSource', 'Percolator.Core.Audit.Takeover', 'Percolator.Core.Audit.Exit']) +
  formulas(path.join(here, 'keeper.json'), (f) => (f === 'src/next/keeper.ts' ? text : undefined)).lean.replace(/^import .*$/gm, '') +
  ['Claim', 'Proof', 'TakeoverClaim', 'TakeoverProof', 'RefreshClaim', 'RefreshProof', 'ReadClaim', 'SourceClaim'].map(page).join('');

async function run([, from, to]: Case | Wrong, want: 'no proof' | 'proved', old: boolean): Promise<{ ok: boolean; said: string }> {
  if (file.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const now = file.replace(from, () => to), { wrong, clean } = await lean((old ? OLD : anew(now)) + await source(now, 'Keeper.source') + pages + THEOREMS.map((t) => `#print axioms PercolatorTs.${t}\n`).join(''));
  const other = wrong.find((w) => !w.fails || !THEOREMS.includes(w.at)); if (other) return { ok: false, said: `another error at ${other.at || 'no declaration'}: ${other.said}` };
  if (wrong.length) return { ok: want === 'no proof', said: 'no proof: ' + [...new Set(wrong.map((w) => w.at))].join(', ') };
  return clean.length === THEOREMS.length ? { ok: want === 'proved', said: 'proved' } : { ok: false, said: 'proved, but with other axioms' };
}
const NAMED = ['the fields in another order', 'the fields of an order in another order']; // harmless, but the pages about `toRefresh` and `sales` name these fields, in their order
await all([...BAD.map((c) => ({ name: c[0], c, want: 'no proof' as const, old: true })), ...FINE.map((c) => ({ name: c[0], c, want: NAMED.includes(c[0]) ? 'no proof' as const : 'proved' as const, old: false }))], ({ c, want, old }) => run(c, want, old));
