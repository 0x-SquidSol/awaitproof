// Changes records.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break-records.ts [part of a name]          (after `lake build`)
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { Refused } from '../../../tool/formulas.ts';
import { records } from '../../../tool/records.ts';
import { BAD, FINE, REFUSED, type Case } from './changes.ts';
import { accounts, load, says } from './run-records.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/records.ts';

const THEOREMS = ['market_read', 'portfolio_read', 'reads_right', 'up_to_date_from_bytes'], strip = (s: string) => s.replace(/^import .*$/gm, '');
const source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8'), page = (f: string) => strip(fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'));
// a change that is called wrong has to read something else out of some account, or it proves nothing that it is caught
const like = await load(source), all = accounts(3000), before = all.map((d) => says(like, d, like));

async function run([name, from, to]: Case, want: 'proved' | 'no proof' | 'refused'): Promise<{ ok: boolean; said: string }> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const text = source.replace(from, () => to);
  if (want !== 'refused') { const now = await load(text), differs = all.some((d, i) => says(now, d, like) !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes what is read' : 'this never changes what is read' }; }
  let lean: string;
  try { lean = records(path.join(here, 'records.json'), (f) => (f === FILE ? text : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    fs.writeFileSync(at, 'import Awaitproof.Bytes\nimport PercolatorTs.Proof\n' + strip(lean) + page('ReadClaim.lean') + page('ReadProof.lean') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join('') + '\n');
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const lines = fs.readFileSync(at, 'utf8').split('\n'), first = /Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/.exec(out);
    if (failed && !first) return { ok: false, said: 'Lean itself failed: ' + out.slice(-300) };
    if (first) return { ok: want === 'no proof', said: `no proof: ${lines.slice(0, Number(first[1])).findLast((l) => /^(theorem|def) /.test(l))?.split(' ')[1]}: ${first[2].slice(0, 90)}` };
    const clean = (out.match(/depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/g) ?? []).length === THEOREMS.length; return { ok: want === 'proved' && clean, said: clean ? 'proved' : 'proved, but with other axioms: ' + out.slice(-300) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want }))).filter(({ c }) => c[0].includes(only)), total = jobs.length; let good = 0;
await Promise.all(Array.from({ length: 6 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said}`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
