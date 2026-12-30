// What `tool/formulas.ts` makes of lists and of functions inside functions: small files, run in Node and in Lean, that have
// to agree, and files that it has to refuse.
//   node tool/test/lists.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import ts from 'typescript';
import { formulas, Refused } from '../formulas.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), config = path.join(dir, 'c.json');
fs.writeFileSync(config, JSON.stringify({ root: '.', file: 'a.ts', functions: ['f'], namespace: 'T', out: 'a.lean', imports: [], records: {}, from: 'a test' }));
const translate = (body: string) => { const text = `export function f(l: bigint[], k: bigint) {\n${body}\n}\n`; fs.writeFileSync(path.join(dir, 'a.ts'), text); return { text, lean: formulas(config).lean }; };

// [name, the function, what kind of thing it gives back]
const SAME: [string, string, 'list' | 'big' | 'bool'][] = [
  ['filter keeps the order', 'return l.filter((x) => x > k);', 'list'],
  ['filter throws', 'return l.filter((x) => k / x > 0n);', 'list'],
  ['every stops at the first that is false', 'return l.every((x) => x < k && k / x > 0n);', 'bool'],
  ['reduce goes from the first to the last', 'return l.reduce((a, x) => a * 3n - x, k);', 'big'],
  ['reduce throws', 'return l.reduce((a, x) => a / x, k);', 'big'],
  ['sort, up', 'return l.filter((x) => x !== k).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));', 'list'],
  ['sort, down', 'return l.filter((x) => x !== k).sort((a, b) => { const [x, y] = [b, a]; return x > y ? 1 : x < y ? -1 : 0; });', 'list'],
  ['sort keeps equal ones in order', 'return l.filter((x) => x !== 0n).sort((a, b) => 0);', 'list'],
  ['a function inside', 'const far = (x: bigint) => x * x > k;\n  return l.filter((x) => !far(x));', 'list'],
  ['a function inside that throws', 'const part = (x: bigint) => k / x;\n  return l.reduce((a, x) => (x > 2n ? a + part(x) : a), 0n);', 'big'],
  ['a function inside that throws, never called', 'const part = (x: bigint) => 1n / 0n;\n  return l.every((x) => x === x || part(x) > 0n);', 'bool'],
  ['a name inside hides one outside', 'const x = k + 1n;\n  return l.reduce((k, l) => k + l * x, x);', 'big'],
];
const REFUSED: [string, string, RegExp][] = [
  ['sort of a list that somebody else has', 'return l.sort((a, b) => (a < b ? -1 : 1));', /only stand right behind/],
  ['sort of a named list', 'const m = l.filter((x) => x > k);\n  const n = m.sort((a, b) => (a < b ? -1 : 1));\n  return m;', /only stand right behind/],
  ['sort without a comparison', 'return l.filter((x) => x > k).sort();', /outside the subset/],
  ['a comparison that can throw', 'return l.filter((x) => x > k).sort((a, b) => (a / b > 1n ? 1 : -1));', /never throw/],
  ['reduce without a start', 'return l.reduce((a, x) => a + x);', /value to start with/],
  ['filter by a number', 'return l.filter((x) => x);', /true or false/],
  ['filter that looks at the place', 'return l.filter((x, i) => i > 1);', /outside the subset/],
  ['an async test', 'return l.filter(async (x) => x > k);', /outside the subset/],
  ['another method', 'return l.map((x) => x + k);', /outside the subset/],
  ['a function as a value', 'const g = (x: bigint) => x > k;\n  return l.filter(g);', /outside the subset/],
  ['a function that is given back', 'const g = (x: bigint) => x > k;\n  return g;', /only be called/],
  ['a function that changes', 'let g = (x: bigint) => x > k;\n  return l.filter((x) => g(x));', /only `const`/],
  ['a function that calls itself', 'const g = (x: bigint): bigint => (x > 0n ? g(x - 1n) : 0n);\n  return g(k);', /outside the subset/],
  ['a name that the translation needs', 'const engine = k;\n  return l.filter((x) => x > engine).sort((a, b) => (a < b ? -1 : 1));', /something else is called engine/],
  ['a list that is changed', 'const m = l.filter((x) => x > k);\n  m.push(k);\n  return m;', /outside the subset/],
];

let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const lists = [[], [1n], [3n, 1n, 2n], [0n, 5n], [5n, 0n, 7n], [2n, 2n, 1n], [-3n, 4n, -1n, 4n, 9n], [6n, 5n, 4n, 3n, 2n, 1n]], ks = [0n, 1n, 4n, -7n, 100n], inputs = lists.flatMap((l) => ks.map((k) => ({ l, k })));
try {
  const parts: string[] = [], show = (kind: string) => (kind === 'list' ? '(fun x => ",".intercalate (x.map toString))' : 'toString'), want: string[] = [];
  for (const [i, [, body, kind]] of SAME.entries()) {
    const t = translate(body), js = await import('data:text/javascript;base64,' + Buffer.from(ts.transpile(t.text, { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext })).toString('base64'));
    want.push(inputs.map(({ l, k }) => { try { return String(js.f([...l], k)); } catch { return 'throws'; } }).join(';'));
    const throws = / : Option .* := do$/m.test(t.lean.split('\n').find((x) => x.startsWith('def f '))!), engine = t.lean.includes('(engine : Js.Engine)') ? ' Js.insertion' : '';
    const call = `T${i}.f${engine} l k`, answer = throws ? `(match ${call} with | some x => ${show(kind)} x | none => "throws")` : `(${show(kind)} (${call}))`;
    parts.push(t.lean.replace(/^import .*$/gm, '').replace(/^(namespace|end) T$/gm, `$1 T${i}`) + `\n#eval IO.println ("case ${i} " ++ ";".intercalate (inputs.map fun (l, k) => ${answer}))`);
  }
  const at = path.join(dir, 'All.lean'); fs.writeFileSync(at, `import Awaitproof\nopen Awaitproof\ndef inputs : List (List Int × Int) := [${inputs.map(({ l, k }) => `([${l}], ${k})`).join(', ')}]\n` + parts.join('\n'));
  let out = ''; try { out = execFileSync('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { out = e.stdout; console.log(out.slice(0, 1500)); }
  SAME.forEach(([name], i) => { const got = out.split('\n').find((x) => x.startsWith(`case ${i} `))?.trimEnd().slice(`case ${i} `.length); say(got === want[i], `the same in Node and Lean: ${name}${got === want[i] ? ` (${new Set(want[i].split(';')).size} different answers)` : `\n    Node ${want[i]}\n    Lean ${got}`}`); });
  for (const [name, body, why] of REFUSED) { try { translate(body); say(false, `refused: ${name}: it was translated`); } catch (e) { if (!(e instanceof Refused)) throw e; say(why.test(e.message), `refused: ${name}: ${e.message.split('\n')[0]}`); } }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(bad ? `${bad} wrong` : `all ${SAME.length + REFUSED.length} as they should be`); process.exit(bad ? 1 : 0);
