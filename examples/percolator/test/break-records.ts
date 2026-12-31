// Changes records.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break-records.ts [part of a name]          (after `lake build`)
import fs from 'node:fs';
import path from 'node:path';
import { Refused } from '../../../tool/formulas.ts';
import { records } from '../../../tool/records.ts';
import { BAD, FINE, REFUSED, type Case, type Wrong } from './changes.ts';
import { all, judge, lean } from './lean.ts';
import { accounts, load, says } from './run-records.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/records.ts';

const THEOREMS = ['market_read', 'portfolio_read', 'reads_right', 'up_to_date_from_bytes'], strip = (s: string) => s.replace(/^import .*$/gm, '');
const source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8'), page = (f: string) => strip(fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'));
// a change that is called wrong has to read something else out of some account, or it proves nothing that it is caught
const like = await load(source), some = accounts(3000), before = some.map((d) => says(like, d, like));

const LONGER: Record<string, number> = { 'looks at seven places': 1_000_000 }; // Lean needs more steps than usual here to see that it doesn't hold

async function run([name, from, to]: Case | Wrong, want: 'proved' | 'no proof' | 'refused', loses?: string[]): Promise<{ ok: boolean; said: string }> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const text = source.replace(from, () => to);
  if (want !== 'refused') { const now = await load(text), differs = some.some((d, i) => says(now, d, like) !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes what is read' : 'this never changes what is read' }; }
  let made: string;
  try { made = records(path.join(here, 'records.json'), (f) => (f === FILE ? text : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  return judge(await lean('import Awaitproof.Bytes\nimport PercolatorTs.Proof\n' + strip(made) + page('ReadClaim.lean') + page('ReadProof.lean') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join('') + '\n', LONGER[name]), THEOREMS, loses);
}
await all([...BAD.map((c) => ({ name: c[0], c, want: 'no proof' as const, loses: c[3].split(' ') })), ...FINE.map((c) => ({ name: c[0], c, want: 'proved' as const, loses: undefined })), ...REFUSED.map((c) => ({ name: c[0], c, want: 'refused' as const, loses: undefined }))], ({ c, want, loses }) => run(c, want, loses));
