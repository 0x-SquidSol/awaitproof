// What the ready-made claims make of numbers that could be NaN. A number in Lean never is, so the tool has to refuse them or to ask Lean about
// what a test does with NaN. Each program is translated, and Lean says whether the claim about it is proved.
//   node tool/test/nan.ts
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-'));
execFileSync('lake', ['build', 'Awaitproof.ProveClaim'], { cwd: lean, stdio: 'ignore' }); // what the tests import
const TOP = `export interface R { given(): number; add(n: number): void; claim(n: number, l: number): Promise<boolean>; take(id: string): Promise<boolean> }
export interface B { refund(n: number): Promise<void>; pay(id: string): Promise<void> }
declare function price(): Promise<number>;
const LIMIT = 100;
`;
const LIMITED = { claim: 'limit', effects: { 'o.r.given': 'count', 'o.r.add': 'add', 'o.b.refund': 'send' } };
// `body` is what a request does, `args` what it is given, and `inside` stands in `make`
const p = (body: string, args = 's: string', inside = '', settings: object = LIMITED) => [`${TOP}export function make(o: { r: R; b: B }) {\n${inside}\n  return async (${args}): Promise<string> => { ${body} };\n}\n`, settings] as const;
const END = ' if (o.r.given() + n > LIMIT) return "n"; o.r.add(n); await o.b.refund(n); return "y";';
const claimed = (look: string, args = 'n: number') => p(`${look} if (!(await o.r.claim(n, LIMIT))) return "n"; await o.b.refund(n); return "y";`, args, '', { claim: 'limit', effects: { 'o.r.claim': 'tryAdd', 'o.b.refund': 'send' } });
const once = (body: string, inside = '') => p(body, 'n: number, id: string', inside, { claim: 'once', effects: { ...(body.includes('take(') ? { 'o.r.take': 'take' } : {}), 'o.b.pay': 'pay' } });
const REFUSED = /^refused: \S+: this number could be NaN/, PROVED = /^proved$/, NOT = /^This claim isn't proved/;
const CASES: [what: string, program: readonly [code: string, settings: object], want: RegExp][] = [
  ['n <= 0', p('const n = Number(s); if (n <= 0) return "n";' + END), REFUSED],
  ['n < 1', p('const n = parseFloat(s); if (n < 1) return "n";' + END), REFUSED],
  ['no check', p('const n = Number(s);' + END), REFUSED],
  ['!(n > 0)', p('const n = Number(s); if (!(n > 0)) return "n";' + END), PROVED],
  ['throw', p('const n = Number(s); if (!(n > 0)) throw new Error();' + END), PROVED],
  ['0 < n', p('const n = Number(s); if (!(0 < n)) return "n";' + END), PROVED],
  ['n > 0 around', p('const n = Number(s); if (n > 0) {' + END + '} return "z";'), PROVED],
  ['isFinite and n <= 0', p('const n = Number(s); if (!Number.isFinite(n) || n <= 0) return "n";' + END), PROVED],
  ['isNaN or n <= 0', p('const n = Number(s); if (Number.isNaN(n) || n <= 0) return "n";' + END), PROVED],
  ['isInteger, then n < 1', p('const n = Number(s); if (!Number.isInteger(n)) return "n"; if (n < 1) return "n";' + END), PROVED],
  ['isNaN alone', p('const n = Number(s); if (isNaN(n)) return "n";' + END), NOT],
  ['n !== n', p('const n = Number(s); if (n !== n || n <= 0) return "n";' + END), PROVED],
  ['isNaN the wrong way', p('const n = Number(s); if (!Number.isNaN(n) || n <= 0) return "n";' + END), REFUSED],
  ['own isFinite', p('const Number_ = 1, n = Number(s); const isFinite = (x: number) => true; if (!isFinite(n) || n <= 0) return "n";' + END), REFUSED],
  ['a name for the test', p('const n = Number(s); const ok = n > 0; if (!ok) return "n";' + END), PROVED],
  ['a name for two tests', p('const n = Number(s); const ok = n > 0 && n < 50; if (!ok) return "n";' + END), PROVED],
  ['n > 0 && n < 50', p('const n = Number(s); if (!(n > 0 && n < 50)) return "n";' + END), PROVED],
  ['n > 0 or something else', p('const n = Number(s); if (!(n > 0 || s === "x")) return "n";' + END), REFUSED],
  ['!n', p('const n = Number(s); if (!n || n < 0) return "n";' + END), PROVED],
  ['n', p('const n = Number(s); if (n) { if (n < 0) return "n";' + END + ' } return "z";'), PROVED],
  ['|| 0', p('const n = Number(s) || 0; if (n <= 0) return "n";' + END), PROVED],
  ['?? 0', p('const n = Number(s) ?? 0; if (n <= 0) return "n";' + END), REFUSED],
  ['Math.max', p('const n = Math.max(1, Number(s));' + END), REFUSED],
  ['length', p('const n = s.length;' + END), NOT],
  ['length + 1 checked', p('const n = s.length; if (n < 1) return "n";' + END), PROVED],
  ['awaited, n <= 0', p('const n = await price(); if (n <= 0) return "n";' + END), REFUSED],
  ['awaited, checked', p('const n = await price(); if (!(n > 0)) return "n";' + END), PROVED],
  ['let', p('let n = Number(s); if (!(n > 0)) return "n";' + END), REFUSED],
  ['parameter, n <= 0', claimed('if (n <= 0) return "n";'), REFUSED],
  ['parameter, checked', claimed('if (!(n > 0)) return "n";'), PROVED],
  ['taken apart', claimed('if (!(n > 0)) return "n";', '{ n }: { n: number }'), PROVED],
  ['taken apart, n <= 0', claimed('if (n <= 0) return "n";', '{ n }: { n: number }'), REFUSED],
  ['twice as much, checked before', p('const m = Number(s); if (!(m > 0)) return "n"; const n = m * 2;' + END), PROVED],
  ['twice as much, checked after', p('const m = Number(s), n = m * 2; if (!(n > 0)) return "n";' + END), PROVED],
  ['the sum is checked', p('const n = Number(s); if (!(o.r.given() + n <= LIMIT)) return "n"; if (n <= 0) return "n"; o.r.add(n); await o.b.refund(n); return "y";'), PROVED],
  ['a function that checks', p('const n = Number(s); await give(n); return "y";', 's: string', 'const give = async (n: number) => { if (!(n > 0)) return "n";' + END + ' };'), PROVED],
  ['a function that looks wrongly', p('const n = Number(s); await give(n); return "y";', 's: string', 'const give = async (n: number) => { if (n <= 0) return "n";' + END + ' };'), REFUSED],
  ['a function, checked before', p('const n = Number(s); if (!(n > 0)) return "n"; await give(n); return "y";', 's: string', 'const give = async (n: number) => {' + END + ' };'), PROVED],
  ['the same, with a check that is wrong for NaN', p('const n = Number(s); if (!(n > 0)) return "n"; await give(n); return "y";', 's: string', 'const give = async (n: number) => { if (n <= 0) return "n";' + END + ' };'), PROVED],
  ['two calls, the second one unchecked', p('const n = Number(s); if (!(n > 0)) { await give(n); return "n"; } await give(n); return "y";', 's: string', 'const give = async (n: number) => { if (n <= 0) return "n";' + END + ' };'), REFUSED],
  ['two calls, the other order', p('const n = Number(s); if (n > 0) { await give(n); return "n"; } await give(n); return "y";', 's: string', 'const give = async (n: number) => { if (n <= 0) return "n";' + END + ' };'), REFUSED],
  ['in an object', p('const n = Number(s); await give({ n }); return "y";', 's: string', 'const give = async ({ n }: { n: number }) => { if (n <= 0) return "n";' + END + ' };'), REFUSED],
  ['in an object, checked before', p('const n = Number(s); if (!(n > 0)) return "n"; await give({ n }); return "y";', 's: string', 'const give = async ({ n }: { n: number }) => { if (n <= 0) return "n";' + END + ' };'), PROVED],
  ['a function that works it out', p('const n = twice(Number(s)); if (!(n > 0)) return "n";' + END, 's: string', 'const twice = (x: number) => x * 2;'), PROVED],
  ['the same, with n <= 0', p('const n = twice(Number(s)); if (n <= 0) return "n";' + END, 's: string', 'const twice = (x: number) => x * 2;'), REFUSED],
  ['a loop', p('for (const n of [Number(s)]) { if (!(n > 0)) continue; if (o.r.given() + n > LIMIT) continue; o.r.add(n); await o.b.refund(n); } return "y";'), PROVED],
  ['a loop, n <= 0', p('for (const n of [Number(s)]) { if (n <= 0) continue; if (o.r.given() + n > LIMIT) continue; o.r.add(n); await o.b.refund(n); } return "y";'), REFUSED],
  ['what a function gives back', p('const n = await ask(); if (n <= 0) return "n";' + END, 's: string', 'const ask = async () => { const k = Number("x"); if (o.r.given() > 5) return 1; return k; };'), REFUSED],
  ['the same, checked', p('const n = await ask(); if (n <= 0) return "n";' + END, 's: string', 'const ask = async () => { const k = Number("x"); if (o.r.given() > 5) return 1; if (!(k > 0)) return 2; return k; };'), PROVED],
  // here no number is told to anything, but with NaN both tests are false
  ['neither above nor below', once('if (n > 0) return "a"; if (n <= 0) return "b"; await o.b.pay(id); return "c";'), NOT],
  ['the same test twice, which is right, but the tool takes them for two', once('if (n > 0) return "a"; if (!(n > 0)) return "b"; await o.b.pay(id); return "c";'), NOT],
  ['neither, named', once('const a = n > 0, b = n <= 0; if (a || b) return "a"; await o.b.pay(id); return "c";'), NOT],
  ['equal to itself', once('if (n === n) return "a"; await o.b.pay(id); return "c";'), NOT],
  ['not equal to itself', once('if (n !== n) { await o.b.pay(id); } return "c";'), NOT],
  ['`? :`', once('const k = n > 0 ? 1 : n <= 0 ? 1 : 2; if (k === 1) return "a"; await o.b.pay(id); return "c";'), NOT],
  ['n and !n', once('if (n > 0 || n < 0 || n === 0) return "a"; await o.b.pay(id); return "c";'), NOT],
  ['a function that tests', once('if (up(n) || down(n)) return "a"; await o.b.pay(id); return "c";', 'const up = (x: number) => x > 0, down = (x: number) => x <= 0;'), NOT],
  ['a number that doesn\'t matter', once('if (n > 5) return "a"; if (!(await o.r.take(id))) return "n"; await o.b.pay(id); return "c";'), PROVED],
];

const all: string[] = [];
/** Lets Lean look at some of them at once. */
async function look(cases: typeof CASES, name: string): Promise<void> {
  const lines = ['import Awaitproof.ProveClaim', 'open Awaitproof.Claims'], at: number[] = [], got: string[] = [], own = path.join(dir, name); fs.mkdirSync(own);
  fs.writeFileSync(path.join(own, 'tsconfig.json'), JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'ES2022', moduleResolution: 'bundler', strict: true, noEmit: true, types: [] } }));
  cases.forEach(([, [code, settings]], i) => {
    fs.writeFileSync(path.join(own, 'm.ts'), code); fs.writeFileSync(path.join(own, 's.json'), JSON.stringify({ entry: { file: 'm.ts', function: 'make' }, namespace: `V${i}`, ...settings }));
    try {
      const t = translate(path.join(own, 's.json')).lean, claim = 'claim' in settings && settings.claim === 'once' ? 'Once.NeverTwice' : `Limit.NeverMoreThan ${t.includes('def LIMIT') ? `V${i}.LIMIT` : '100'}`;
      lines.push(...t.replace(/^import .*$/gm, '').split('\n'), `theorem t${i} (o : V${i}.Options) : ${claim} (V${i}.request o) := by prove_claim`); at[i] = lines.length; lines.push(`#print axioms t${i}`);
    } catch (e) { if (!(e instanceof Refused)) throw e; got[i] = 'refused: ' + e.message.split('\n')[0]; }
  });
  const file = path.join(own, 'All.lean'); fs.writeFileSync(file, lines.join('\n'));
  const out = await new Promise<string>((done) => execFile('lake', ['env', 'lean', file], { cwd: lean, maxBuffer: 1e8 }, (_, a, b) => done(a + b)));
  const errors = [...out.matchAll(/\.lean:(\d+):\d+: error: ?(.*)/g)].map((m) => ({ line: Number(m[1]), what: m[2] })), flat = out.replace(/\n +/g, ' ');
  for (const e of errors) if (!at.includes(e.line)) all.push(`BAD line ${e.line} of ${name}: ${e.what}`);
  // proved only if Lean says so, and not if it only didn't get there
  cases.forEach(([what, , want], i) => { const says = new RegExp(`'t${i}' depends on axioms: \\[([^\\]]*)\\]`).exec(flat)?.[1], r = got[i] ?? errors.find((e) => e.line === at[i])?.what ?? (says && !says.includes('sorry') ? 'proved' : `Lean said nothing: ${out.slice(-200)}`); all.push(`${want.test(r) ? 'ok ' : 'BAD'} ${what}: ${r}`); });
}
try { await Promise.all([0, 1, 2].map((k) => look(CASES.filter((_, i) => i % 3 === k), `part${k}`))); } finally { fs.rmSync(dir, { recursive: true, force: true }); }
const bad = all.filter((l) => l.startsWith('BAD')).length; console.log(all.join('\n')); console.log(bad ? `${bad} wrong` : `all ${all.length} as they should be`);
process.exit(bad ? 1 : 0);
