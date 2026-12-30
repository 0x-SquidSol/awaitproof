// What if `tool/records.ts` got it wrong? Here records.ts is changed and the translation isn't, as if the tool hadn't seen it. Then Lean
// may not find any more that the translation does what the file does.
//   node test/break-source.ts [part of a name]          (after `lake build`)
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { Refused } from '../../../tool/formulas.ts';
import { source } from '../../../tool/source.ts';
import { BAD, FINE, REFUSED, type Case } from './changes.ts';
import { accounts, load, says } from './run-records.ts';

const here = path.join(import.meta.dirname, '..'), file = fs.readFileSync(path.join(here, 'source/src/next/records.ts'), 'utf8'), page = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8').replace(/^import .*$/gm, '');
type Want = 'no proof' | 'proved' | 'refused';
const HERE: Record<string, Want> = { // where it isn't as for `tool/records.ts`
  'fields in another order': 'no proof', // the object that is given back has another order
  'bytes from the other end': 'no proof', 'a type without a case': 'no proof', 'a size that may be larger': 'no proof',
  'a table that others can change': 'proved', // only the types differ. It is about other files, and `tool/records.ts` looks at that
};
const like = await load(file), all = accounts(1000), before = all.map((d) => says(like, d, like).split('|')), READERS = ['market', 'portfolio'] as const;

async function run([name, from, to]: Case, want: Want): Promise<{ ok: boolean; said: string }> {
  if (file.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const text = file.replace(from, () => to); let lean: string;
  try { lean = await source(text, 'Records.source'); } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  // a wrong reader has to lose its proof, and for a change that is fine both have to keep it
  let readers = [...READERS]; if (want === 'no proof' && !HERE[name]) { const now = await load(text); readers = READERS.filter((_, i) => all.some((d, j) => says(now, d, like).split('|')[i] !== before[j][i])); if (!readers.length) return { ok: false, said: 'this never changes what is read' }; }
  const said = await Promise.all(readers.map(async (r) => {
    const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
    try {
      const proof = page('SourceProof.lean'), start = proof.indexOf(`theorem ${r}_follows`), end = proof.indexOf('\ntheorem ', start + 1), head = proof.slice(0, proof.indexOf('theorem '));
      fs.writeFileSync(at, `import PercolatorTs.ReadProof\nimport Awaitproof.Follows\n${lean}${page('SourceClaim.lean')}${head}${proof.slice(start, end)}\nend PercolatorTs\n#print axioms PercolatorTs.${r}_follows\n`);
      const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 200_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
      const errors = [...out.matchAll(/error[^:]*: ([^\n]*)/g)].map((m) => m[1]); if (failed && !errors.length) return 'Lean itself failed: ' + out.slice(-300); if (errors.length) return errors.length === 1 && /^\(kernel\).*type mismatch/.test(errors[0]) ? 'no proof' : `another error: ${errors[0]}`;
      return /depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/.test(out) ? 'proved' : 'proved, but with other axioms';
    } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  }));
  const ok = want === 'proved' ? said.every((s) => s === 'proved') : HERE[name] ? said.includes('no proof') && said.every((s) => s === 'proved' || s === 'no proof') : said.every((s) => s === want); return { ok, said: readers.map((r, i) => `${r} ${said[i]}`).join(', ') };
}
const only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want: HERE[c[0]] ?? want }))).filter(({ c }) => c[0].includes(only)), total = jobs.length; let good = 0;
await Promise.all(Array.from({ length: 3 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const t = Date.now(), r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said} [${Math.round((Date.now() - t) / 1000)} s]`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
