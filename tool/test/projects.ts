// Runs a list of cases: each one is a small project, and says what has to come out: proved, open (Lean has no proof) or refused, or what the refusal says.
// Four processes share them, and Lean looks at all that one of them has at once.
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

export type C = [what: string, want: string, files: Record<string, string>, settings?: object];

export async function runCases(L: C[]): Promise<never> {
  const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-'));
  if (!process.argv[2]) execFileSync('lake', ['build', 'Awaitproof.ProveClaim'], { cwd: lean, stdio: 'ignore' }); // what the tests import
  if (!process.argv[2]) {
    const ran = await Promise.all([0, 1, 2, 3].map((k) => new Promise<{ code: unknown; out: string }>((done) => execFile(process.execPath, [process.argv[1], `${k}`], { maxBuffer: 1e8 }, (e, a, b) => done({ code: e ? (e.code ?? 1) : 0, out: a + b }))))); fs.rmSync(dir, { recursive: true, force: true });
    const out = ran.map((r) => r.out).join(''), good = (out.match(/^ok  /gm) ?? []).length, fine = ran.every((r) => r.code === 0) && good === L.length; console.log(`${out.trimEnd()}\n${fine ? `all ${good} as they should be` : `${L.length - good} of ${L.length} wrong`}`); process.exit(fine ? 0 : 1);
  }
  L.splice(0, L.length, ...L.filter((_, i) => i % 4 === Number(process.argv[2])));
  const lines = ['import Awaitproof.ProveClaim', 'open Awaitproof.Claims'], got: string[] = []; let bad = 0;
  try {
    L.forEach(([what, , files, set = {}], i) => {
      const { extra = {}, outside, include, options, ...rest } = set as { extra?: Record<string, string>; outside?: string; include?: string[]; options?: object }, project = path.join(dir, `${i}`), put = (f: string, t: string) => { fs.mkdirSync(path.dirname(path.join(project, f)), { recursive: true }); fs.writeFileSync(path.join(project, f), t); };
      put('package.json', '{ "type": "module" }'); put('tsconfig.json', JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, types: [], jsx: 'preserve', ...options }, include }));
      for (const [f, t] of Object.entries({ ...files, ...extra })) put(f.startsWith('node_modules/') ? f : `src/${f.includes('.') ? f : `${f}.ts`}`, t); if (outside) put('lib/z.ts', outside);
      try {
        const t = translate(path.join(project, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/a.ts', function: 'refund' }, effects: { 'db.claim': 'take', 'bank.refund': 'pay' }, ...rest, namespace: `V${i}` });
        lines.push(...t.lean.replace(/^import .*$/gm, '').split('\n'), ...t.theorem!.replace('theorem holds', `theorem t${i}`).split('\n'), `#print axioms t${i}`);
      } catch (e) { if (!(e instanceof Refused)) throw e; got[i] = `refused: ${e.message.split('\n')[0]}`; }
    });
    const file = path.join(dir, 'All.lean'); fs.writeFileSync(file, lines.join('\n'));
    const out = (await new Promise<string>((done) => execFile('lake', ['env', 'lean', file], { cwd: lean, maxBuffer: 1e8 }, (_, a, b) => done(a + b)))).replace(/\n +/g, ' ');
    // proved only if Lean says so, and open only if it says that it has no proof
    L.forEach(([what, want], i) => {
      const says = new RegExp(`'t${i}' depends on axioms: \\[([^\\]]*)\\]`).exec(out)?.[1], r = got[i] ?? (says === undefined ? `Lean said nothing: ${out.slice(-200)}` : says.includes('sorry') ? 'open' : 'proved'), ok = r.startsWith(want) || (r.startsWith('refused') && r.includes(want));
      if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}: ${r.slice(0, 200)}`);
    });
    const other = [...out.matchAll(/error: ?(.*)/g)].filter((m) => !m[1].startsWith("This claim isn't proved")); if (other.length) { bad++; console.log(`BAD Lean: ${other[0][1].slice(0, 300)}`); }
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  process.exit(bad ? 1 : 0);
}
