// Changes keeper.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break.ts [part of a name]
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { formulas, Refused } from '../../../tool/formulas.ts';
import { BAD, FINE, REFUSED, type Case } from './keeper-changes.ts';
import { crowds, dead, decides, inputs, lists, load, portfolios, refreshes, risks } from './run.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/keeper.ts';
const THEOREMS = ['up_to_date_matches', 'ours_matches', 'margin_matches', 'payable_matches', 'takeable_matches', 'program_agrees', 'nobody_is_missed', 'contracts_match', 'refresh_matches', 'empty_when_done', 'dead_matches', 'clearing_works', 'no_dead_is_missed'];
type Result = { ok: boolean; said: string };
const strip = (s: string) => s.replace(/^import .*$/gm, '');
const read = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'), source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8');
// a change that is called wrong has to give another answer somewhere, or it proves nothing that it is caught
const sums = inputs(20_000), cases = portfolios(20_000, await load(source)), near = risks(20_000), many = crowds(20_000, await load(source));
const answers = async (text: string) => { const k = await load(text); return [...sums.map((i) => `${k.marginNeeded(i.l, i.m, i.bps)} ${k.payable(i.m, i.gain)}`), ...cases.map((c) => decides(k, c)), ...near.map((c) => lists(k, c)), ...near.map((c) => dead(k, c)), ...many.map((c) => refreshes(k, c))]; };

async function run([name, from, to]: Case, want: 'proved' | 'no proof' | 'refused'): Promise<Result> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  if (want !== 'refused') { const now = await answers(source.replace(from, () => to)), differs = now.some((x, i) => x !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes the answers' : 'this never changes an answer' }; }
  let lean: string;
  try { lean = formulas(path.join(here, 'keeper.json'), (f) => (f === FILE ? source.replace(from, () => to) : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    const head = ['Awaitproof.Big', 'Awaitproof.Js', 'PercolatorTs.Portfolio', 'Percolator.Core.Audit.Takeover', 'Percolator.Core.Audit.Exit', 'Percolator.Core.Proofs.ClearPositionWorks'].map((i) => `import ${i}\n`).join('');
    fs.writeFileSync(at, head + strip(lean) + ['Claim', 'Proof', 'TakeoverClaim', 'TakeoverProof', 'ClearClaim', 'ClearProof', 'RefreshClaim', 'RefreshProof'].map((f) => strip(read(`${f}.lean`))).join('') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join(''));
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const text = fs.readFileSync(at, 'utf8').split('\n'), first = /Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/.exec(out);
    if (failed && !first) return { ok: false, said: 'Lean itself failed: ' + out.slice(-300) };
    if (first) return { ok: want === 'no proof', said: `no proof: ${text.slice(0, Number(first[1])).findLast((l) => /^theorem /.test(l))?.split(' ')[1]}: ${first[2].slice(0, 90)}` };
    const clean = (out.match(/depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/g) ?? []).length === THEOREMS.length; return { ok: want === 'proved' && clean, said: clean ? 'proved' : 'proved, but with other axioms: ' + out.slice(-300) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const before = await answers(source), only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want }))).filter(({ c }) => c[0].includes(only)); let good = 0; const total = jobs.length;
await Promise.all(Array.from({ length: 8 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said}`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
