// A proof with a hole in it (`sorry`) is only a warning in Lean, and it can stand on axioms of its own. So this looks at what each theorem in
// `Check.lean` stands on, and allows only the three axioms that come with Lean and that nearly everything uses.
//   node test/axioms.ts          (after `lake build`)
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const here = path.join(import.meta.dirname, '..'), page = 'PercolatorTs/Check.lean', USUAL = ['propext', 'Classical.choice', 'Quot.sound'];
const asked = [...fs.readFileSync(path.join(here, page), 'utf8').matchAll(/^#print axioms (\w+)$/gm)].map((m) => m[1]);
const said = execFileSync('lake', ['env', 'lean', '--json', page], { cwd: here, encoding: 'utf8', maxBuffer: 1e8 }).split('\n').filter((l) => l.startsWith('{')).map((l) => (JSON.parse(l) as { data: string }).data);
const good = asked.filter((t) => said.some((s) => {
  if (s === `'PercolatorTs.${t}' does not depend on any axioms`) return true;
  const m = /^'PercolatorTs\.(\w+)' depends on axioms: \[([^\]]*)\]$/.exec(s.trim());
  return m?.[1] === t && m[2].split(',').every((a) => USUAL.includes(a.trim()));
}));
for (const t of asked) if (!good.includes(t)) console.log(`BAD ${t}: ${said.find((s) => s.startsWith(`'PercolatorTs.${t}'`)) ?? 'nothing was said about it'}`);
console.log(`${good.length} of ${asked.length} theorems stand on the usual axioms`); process.exit(good.length === asked.length && good.length > 0 ? 0 : 1);
