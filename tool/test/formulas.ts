// What `tool/formulas.ts` makes of lists, of functions inside functions, and of names: small files, run in Node and in Lean, that have
// to agree, and files that it has to refuse.
//   node tool/test/formulas.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { formulas, Refused } from '../formulas.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), config = path.join(dir, 'c.json');
execFileSync('lake', ['build'], { cwd: lean, stdio: 'ignore' }); // what the tests import
fs.writeFileSync(config, JSON.stringify({ root: '.', file: 'a.ts', functions: ['f'], namespace: 'T', out: 'a.lean', imports: [], records: {}, from: 'a test' }));
// `top` stands before the function, `other` is another file
type More = { top?: string; other?: string; types?: string }; // `types`: what the translator sees of the other file
const translate = (body: string, { top = '', other = 'export {};', types }: More = {}, as = 'a.ts') => {
  const text = `${top}\nexport function f(l: bigint[], k: bigint) {\n${body}\n}\n`; fs.rmSync(path.join(dir, 'b.d.ts'), { force: true }); fs.rmSync(path.join(dir, 'b.ts'), { force: true }); fs.writeFileSync(path.join(dir, types ? 'b.d.ts' : 'b.ts'), types ?? other); fs.writeFileSync(path.join(dir, 'a.ts'), types ? text.replace('./b.ts', './b.js') : text);
  const made = formulas(config).lean; if (as !== 'a.ts') { fs.writeFileSync(path.join(dir, `b-${as}`), other); fs.writeFileSync(path.join(dir, as), text.replace("'./b.ts'", `'./b-${as}'`)); } return made;
};

// [name, the function, what kind of thing it gives back]
const SAME: [string, string, 'list' | 'big' | 'bool' | 'maybe', More?][] = [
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
  ['map', 'return l.map((x) => x * 2n - k);', 'list'],
  ['flatMap', 'return l.flatMap((x) => {\n    if (x > k) return [];\n    return [x * 2n];\n  });', 'list'],
  ['flatMap that gives nothing last', 'return l.flatMap((x) => {\n    if (x > k) return [x - k];\n    return [];\n  });', 'list'],
  ['flatMap, on one line', 'return l.flatMap((x) => (x === k ? [] : [k - x]));', 'list'],
  ['flatMap throws', 'return l.flatMap((x) => (x < 2n ? [k / x] : []));', 'list'],
  ['flatMap with longer lists', 'return l.flatMap((x) => l.filter((y) => y < x));', 'list'],
  ['a list in flatMap', 'return l.flatMap((x) => [x, x * k, 7n].filter((y) => y !== 0n));', 'list'],
  ['filter behind flatMap', 'return l.flatMap((x) => (x > 1n ? [x] : [])).filter((x) => x !== k);', 'list'],
  ['a list written out', 'return [k, k / 4n, k / 16n].filter((x) => x > 0n);', 'list'],
  ['a list written out, that throws', 'return [k, 4n / k].map((x) => x + 1n);', 'list'],
  ['a list of one', 'return [k].map((x) => x + 1n);', 'list'],
  ['map throws', 'return l.map((x) => k / x);', 'list'],
  ['filter behind map', 'return l.map((x) => x * x).filter((x) => x > k);', 'list'],
  ['sort behind map', 'return l.map((x) => x * x - 4n * x).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));', 'list'],
  ['map does not change the list', 'const m = l.map((x) => x + 1n);\n  return l.reduce((a, x) => a * 2n + x, m.reduce((a, x) => a + x, 0n));', 'big'],
  ['an object', 'const o = { z: k, a: k * 2n, m: k > 1n };\n  return o.m ? o.z * 100n + o.a : o.a;', 'big'],
  ['an object with one field', 'const o = { only: k + 1n };\n  return o.only;', 'big'],
  ['an object in an object', 'const o = { b: { y: k, x: 2n }, a: 5n };\n  return o.b.y * 100n + o.b.x * 10n + o.a;', 'big'],
  ['objects sorted by one field', 'return l.map((x) => ({ x, by: x * x })).sort((a, b) => (a.by > b.by ? -1 : a.by < b.by ? 1 : 0)).map(({ x }) => x);', 'list'],
  ['a field under another name', 'return l.map((x) => ({ v: x, w: k })).map(({ w: v, v: w }) => v * 100n + w);', 'list'],
  ['a field that throws is worked out', 'const o = { a: k, b: 1n / k };\n  return o.a;', 'big'],
  ['a field with the name of a local', 'const x = 3n;\n  return l.map((y) => ({ x: y })).map(({ x: z }) => z * x);', 'list'],
  ['a part hides a name outside', 'const p = 3n;\n  return l.map((x) => ({ p: x + k })).map(({ p }) => p * 2n).reduce((a, x) => a + x, p);', 'big'],
  ['find gives the first', 'const o = l.map((x) => ({ x, y: x * x })).find((o) => o.y > k);\n  return o ? o.x : -1n;', 'big'],
  ['find throws', 'const o = l.map((x) => ({ x, y: 1n })).find((o) => k / o.x > 0n);\n  return o ? o.x * 2n : 0n;', 'big'],
  ['find stops before it throws', 'const o = l.map((x) => ({ x, y: 1n })).find(({ x }) => x === 5n || k / x > 100n);\n  return o ? 1n : 0n;', 'big'],
  ['what find gives, turned around', 'const o = l.map((x) => ({ x, y: 1n })).find((o) => o.x === k);\n  if (!o) return -5n;\n  return o.x + 1n;', 'big'],
  ['what find gives, with a test behind it', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x > 1n);\n  return o && o.x > o.y ? 1n : 2n;', 'big'],
  ['what is missing has the name of something else', 'const a = l.map((x) => ({ a: x, b: k }));\n  return a.every(({ a: b }) => { const x = a.find((a) => a.a > b); return x ? x.a > x.b : b > k; });', 'bool'],
  ['the length', 'return l.length < 3 && l.filter((x) => x > k).length === 1;', 'bool'],
  ['the first element, or null', 'return l[0] ?? null;', 'maybe'],
  ['the third element, or null', 'const m = l.filter((x) => x !== k);\n  return m[2] ?? null;', 'maybe'],
  ['null alone on one way', 'if (k > 1n) return null;\n  return k * 2n;', 'maybe'],
  ['null on the other way', 'if (k > 1n) return k / 2n;\n  return null;', 'maybe'],
  ['null in the middle of three ways', 'if (k > 50n) return k;\n  if (k > 1n) return null;\n  return k > 0n ? null : k - 1n;', 'maybe'],
  ['null or a value on one line', 'return k > 1n ? null : 1n / k;', 'maybe'],
  ['null, or what could be null already', 'if (k > 3n) return null;\n  return l[1] ?? null;', 'maybe'],
  ['`=== null`, and zero is not', 'const a = l[0] ?? null;\n  if (a === null) return -5n;\n  return a * 2n;', 'big'],
  ['`=== null` that throws', 'const a = l[0] ?? null;\n  if (a === null) throw new Error();\n  return k / a;', 'big'],
  ['`=== null` before what throws', 'const a = l[0] ?? null;\n  if (a === null) return [k];\n  return [k / a];', 'list'],
  ['`=== null ?`', 'const a = l[0] ?? null;\n  return a === null ? k : a + 1n;', 'big'],
  ['`!== null ?`', 'const a = l[0] ?? null;\n  return a !== null ? a + 1n : k;', 'big'],
  ['`=== null ?` that gives null', 'const a = l[0] ?? null;\n  return a === null ? null : a + 1n;', 'maybe'],
  ['a function that gives null', 'const a = part(k);\n  if (a === null) return 7n;\n  return a + 1n;', 'big', { top: 'function part(x: bigint) { if (x === 0n) return null; return 100n / x; }' }],
  ['a function that is given what could be null', 'return or(l[2] ?? null) + k;', 'big', { top: 'const or = (x: bigint | null): bigint => { if (x === null) return 1n; return x * 3n; };' }],
  ['a list with another one in it', 'return [k, ...l].map((x) => x + 1n);', 'list'],
  ['a list with others in it', 'return [...l, k, ...l.filter((x) => x > k), 3n];', 'list'],
  ['a list with parts that may be left out', 'return [9n, ...(k > 1n ? [k] : []), ...(l.length > 2 ? [] : [k * 2n])];', 'list'],
  ['a list with parts that throw', 'return [k, ...(k > 1n ? [] : [1n / k]), ...l.map((x) => k / x)];', 'list'],
  ['a list of only one other', 'return [...l];', 'list'],
  // names that the translation uses itself, or that mean something else in Lean
  ['v1', 'const v1 = k; const q = k / 2n;\n  return v1 * 100n + q;', 'big'],
  ['v1 at the top', 'const q = k / 2n;\n  return v1 * 100n + q;', 'big', { top: 'const v1 = 7n;' }],
  ['v2 in a function inside', 'return l.reduce((v2, v1) => v2 + v1 / 2n + v2 / 3n, k);', 'big'],
  ['decide', 'const decide = (x: boolean) => !x;\n  return decide(k > 0n);', 'bool'],
  ['decide at the top', 'const a = decide(k > 0n), b = k > 1n;\n  return a && b || !a && !b;', 'bool', { top: 'const decide = (x: boolean) => !x;' }],
  ['some at the top', 'return some(k) / 2n;', 'big', { top: 'const some = (x: bigint) => x + 1n;' }],
  ['none at the top', 'const none = k > 3n;\n  return l.every((x) => none || x / k > 0n);', 'bool'],
  ['Int, Js and Big', 'const Int = k + 1n, Js = Int * 2n, Big = Js + Int;\n  return l.reduce((a, x) => a + x / Int + Js, Big);', 'big'],
  ['engine', 'const engine = k;\n  return l.filter((x) => x > engine).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));', 'list'],
  ['words of Lean', 'const theorem = k, def = theorem + 1n, fun = def * 2n, at = fun - 3n;\n  return at + def;', 'big'],
  ['a name with a sign', 'const $a = k, a_ = 2n, a$ = 3n;\n  return $a * 100n + a_ * 10n + a$;', 'big'],
  ['an imported function under another name', 'const g = (x: bigint) => x + 1n;\n  return h(k) * 100n + g(k);', 'big', { top: "import { g as h } from './b.ts';", other: 'export const g = (x: bigint) => x * 2n;' }],
  ['an imported number under another name', 'return k * 100n + big;', 'big', { top: "import { k as big } from './b.ts';", other: 'export const k = 7n;' }],
  ['a number from a file with types only', 'return k * 100n + big;', 'big', { top: "import { k as big } from './b.ts';", other: 'export const k = 7n;', types: 'export declare const k = 7n;' }],
  ['a function below with the name of a local', 'const later = k * 2n;\n  return later + two(k);', 'big', { top: 'const two = (x: bigint) => later(x) + 1n;\nfunction later(x: bigint) { return x * 5n; }' }],
];
const REFUSED: [string, string, RegExp, More?][] = [
  ['sort of a list that somebody else has', 'return l.sort((a, b) => (a < b ? -1 : 1));', /only stand right behind/],
  ['sort of a named list', 'const m = l.filter((x) => x > k);\n  const n = m.sort((a, b) => (a < b ? -1 : 1));\n  return m;', /only stand right behind/],
  ['sort without a comparison', 'return l.filter((x) => x > k).sort();', /outside the subset/],
  ['a comparison that can throw', 'return l.filter((x) => x > k).sort((a, b) => (a / b > 1n ? 1 : -1));', /never throw/],
  ['reduce without a start', 'return l.reduce((a, x) => a + x);', /value to start with/],
  ['filter by a number', 'return l.filter((x) => x);', /true or false/],
  ['filter that looks at the place', 'return l.filter((x, i) => i > 1);', /outside the subset/],
  ['an async test', 'return l.filter(async (x) => x > k);', /outside the subset/],
  ['another method', 'return l.some((x) => [x + k, k]);', /outside the subset/],
  ['map that looks at the place', 'return l.map((x, i) => i);', /outside the subset/],
  ['an object with a hidden meaning', 'const o = { __proto__: k };\n  return k;', /outside the subset/],
  ['an object from another one', 'const o = { a: k }, q = { ...o };\n  return q.a;', /outside the subset/],
  ['a field that every object has', 'const o = { a: k };\n  return o.toString;', /no such field/],
  ['a field with a function', 'const g = (x: bigint) => x;\n  const o = { g };\n  return k;', /only be called/],
  ['a part with a value to fall back on', 'return l.map((x) => ({ x })).map(({ x = 1n }) => x);', /outside the subset/],
  ['flatMap that gives a number', 'return l.flatMap((x) => x);', /give back a list/],
  ['flatMap that gives a pair', 'return l.flatMap((x) => [x, k]);', /give back a list/],
  ['flatMap that only gives nothing', 'return l.flatMap((x) => []);', /what this empty list is of/],
  ['flatMap that gives two kinds', 'return l.flatMap((x) => (x > k ? [x > 1n] : [x]) as any);', /outside the subset|different kinds/],
  ['a list of two kinds', 'return [k, k > 1n].map((x) => k);', /different kinds/],
  ['a list with a hole', 'return [k, , k].map((x) => k);', /outside the subset/],
  ['a list with another one of another kind', 'return [k, ...l.map((x) => x > k)];', /different kinds/],
  ['a list with a set in it', 'return [k, ...(s as any)];', /outside the subset/, { top: 'declare const s: Set<bigint>;' }],
  ['a list with a text in it', "return [...'ab'];", /outside the subset|only a list/],
  ['a list with nothing in it but nothing', 'return [...[]];', /what this empty list is of/],
  ['sort behind a list written out', 'return [k, 1n].sort((a, b) => (a < b ? -1 : 1));', /right behind/],
  ['flatMap with `this`', 'return l.flatMap((x) => [x], l);', /outside the subset/],
  ['find among numbers', 'const x = l.find((x) => x > k);\n  return x ? x : 0n;', /0 or empty/],
  ['find by a number', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x);\n  return k;', /true or false/],
  ['find that looks at the place', 'const o = l.map((x) => ({ x, y: k })).find((o, i) => i > 1);\n  return k;', /outside the subset/],
  ['what find gives, untested', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x > k);\n  return o!.x;', /outside the subset/],
  ['a side that can throw', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x > k);\n  return o ? k / o.y : k;', /could throw/],
  ['a side of another kind', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x > k);\n  return o ? o.x : o;', /different kinds/],
  ['an element that may not be there', 'return l[0];', /outside the subset/],
  ['an element or a number', 'return l[0] ?? 0n;', /only `list\[0\] \?\? null`/],
  ['a place that has to be worked out', 'return l[l.length] ?? null;', /only `list\[0\] \?\? null`/],
  ['a number or null', 'return k ?? null;', /only `list\[0\] \?\? null`/],
  ['null alone', 'return null;', /what this `null` could be/],
  ['null that has a name', 'const a = null;\n  return a === null ? 1n : 2n;', /never `null`/],
  ['a number compared with null', 'return (k as bigint | null) === null ? 1n : 2n;', /only a name/],
  ['what is never null', 'if (k === null) return 1n;\n  return k;', /never `null`/],
  ['`== null`', 'const a = l[0] ?? null;\n  return a == null ? 1n : a;', /outside the subset/],
  ['`!== null` in an `if`', 'const a = l[0] ?? null;\n  if (a !== null) return a;\n  return 1n;', /only `=== null`/],
  ['what could be null, added', 'const a = l[0] ?? null;\n  return a! + 1n;', /outside the subset/],
  ['null or undefined', 'const o = l.map((x) => ({ x, y: k })).find((o) => o.x > k);\n  return k > 0n ? null : o;', /different kinds/],
  ['null in a list', 'return [null, k];', /could be|different kinds|outside/],
  ['what is null, tested', 'const a = l[0] ?? null;\n  return a ? 1n : 0n;', /true or false/],
  ['the length of a number', 'return (k as any).length;', /outside the subset|can be read/],
  ['an object that is changed', 'const o = { a: k };\n  o.a = 2n;\n  return o.a;', /outside the subset/],
  ['a function as a value', 'const g = (x: bigint) => x > k;\n  return l.filter(g);', /outside the subset/],
  ['a function that is given back', 'const g = (x: bigint) => x > k;\n  return g;', /only be called/],
  ['a function that changes', 'let g = (x: bigint) => x > k;\n  return l.filter((x) => g(x));', /only `const`/],
  ['a function that calls itself', 'const g = (x: bigint): bigint => (x > 0n ? g(x - 1n) : 0n);\n  return g(k);', /outside the subset/],
  ['a function that is replaced', 'return g(k);', /changed after it is made/, { top: 'export function g(x: bigint) { return x; }\ng = (x: bigint) => x + 1n;' }],
  ['a function that is replaced in a list', 'return g(k);', /changed after it is made/, { top: 'export function g(x: bigint) { return x; }\n[g] = [(x: bigint) => x + 1n];' }],
  ['a function that is replaced in an object', 'return g(k);', /changed after it is made/, { top: 'export function g(x: bigint) { return x; }\n({ a: g } = { a: (x: bigint) => x + 1n });' }],
  ['a function that is replaced, in brackets', 'return g(k);', /changed after it is made/, { top: 'export function g(x: bigint) { return x; }\n(g) = (x: bigint) => x + 1n;' }],
  ['a function that is replaced by a loop', 'return g(k);', /changed after it is made/, { top: 'export function g(x: bigint) { return x; }\nfor (g of [(x: bigint) => x + 1n]);' }],
  ['a function that is replaced where it comes from', 'return g(k);', /changed after it is made/, { top: "import { g } from './b.ts';", other: 'export function g(x: bigint) { return x; }\ng = (x: bigint) => x + 1n;' }],
  ['a function that is there twice', 'return g(k);', /outside the subset/, { top: 'function g(x: bigint) { return x; }\nfunction g(x: bigint) { return x + 1n; }' }],
  ['too many arguments', 'return g(k, k);', /more arguments/, { top: 'const g = (x: bigint) => x;' }],
  ['an object at the top that is changed', 'return k + C.a;', /could be changed/, { top: 'const C = { a: 1n };\nC.a = 5n;' }],
  ['an object at the top', 'return k + C.a;', /could be changed/, { top: 'const C = { a: 1n };' }],
  ['a list at the top', 'const [a, b] = P;\n  return a + b + k;', /could be changed/, { top: 'const P = [1n, 2n];' }],
  ['an object from another file', 'return k + C.a;', /could be changed/, { top: "import { C } from './b.ts';", other: 'export const C = { a: 1n };\nObject.assign(C, { a: 5n });' }],
  ['a list that is changed', 'const m = l.filter((x) => x > k);\n  m.push(k);\n  return m;', /outside the subset/],
];

let bad = 0, numbers = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const lists = [[], [1n], [3n, 1n, 2n], [0n, 5n], [5n, 0n, 7n], [2n, 2n, 1n], [-3n, 4n, -1n, 4n, 9n], [6n, 5n, 4n, 3n, 2n, 1n]], ks = [0n, 1n, 4n, -7n, 100n], inputs = lists.flatMap((l) => ks.map((k) => ({ l, k })));
try {
  const parts: string[] = [], show = (kind: string) => (kind === 'list' ? '(fun x => ",".intercalate (x.map toString))' : kind === 'maybe' ? '(fun x => match x with | some x => toString x | none => "null")' : 'toString'), want: string[] = [];
  for (const [i, [name, body, kind, more]] of SAME.entries()) {
    let t = { lean: '' }; try { t = { lean: translate(body, more, `a${i}.ts`) }; } catch (e) { if (!(e instanceof Refused)) throw e; want.push(''); say(false, `${name}: it was refused: ${e.message.split('\n')[0]}`); continue; }
    const js = await import(pathToFileURL(path.join(dir, `a${i}.ts`)).href);
    want.push(inputs.map(({ l, k }) => { try { return String(js.f([...l], k)); } catch { return 'throws'; } }).join(';'));
    const throws = / : Option .* := do$/m.test(t.lean.split('\n').find((x) => x.startsWith('def f '))!), engine = t.lean.includes('(engine : Js.Engine)') ? ' Js.insertion' : '';
    const call = `T${i}.f${engine} l k`, answer = throws ? `(match ${call} with | some x => ${show(kind)} x | none => "throws")` : `(${show(kind)} (${call}))`;
    parts.push(t.lean.replace(/^import .*$/gm, '').replace(/^(namespace|end) T$/gm, `$1 T${i}`) + `\n#eval IO.println ("case ${i} " ++ ";".intercalate (inputs.map fun (l, k) => ${answer}))`);
  }
  const at = path.join(dir, 'All.lean'); fs.writeFileSync(at, `import Awaitproof\nopen Awaitproof\ndef inputs : List (List Int × Int) := [${inputs.map(({ l, k }) => `([${l}], ${k})`).join(', ')}]\n` + parts.join('\n'));
  let out = ''; try { out = execFileSync('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { out = e.stdout; console.log(out.slice(0, 1500)); }
  SAME.forEach(([name], i) => { if (!want[i]) return; const got = out.split('\n').find((x) => x.startsWith(`case ${i} `))?.trimEnd().slice(`case ${i} `.length); say(got === want[i], `the same in Node and Lean: ${name}${got === want[i] ? ` (${new Set(want[i].split(';')).size} different answers)` : `\n    Node ${want[i]}\n    Lean ${got}`}`); });
  for (const [name, body, why, more] of REFUSED) { try { translate(body, more); say(false, `refused: ${name}: it was translated`); } catch (e) { if (!(e instanceof Refused)) { say(false, `refused: ${name}: it crashed: ${e}`); continue; } say(why.test(e.message), `refused: ${name}: ${e.message.split('\n')[0]}`); } }
  fs.writeFileSync(path.join(dir, 'a.ts'), 'const f = (k: bigint) => k + 1n;\nconst g = (k: bigint) => k + 2n;\nexport { g as f };'); let why = 'it was translated'; try { formulas(config); } catch (e: any) { why = e.message.split('\n')[0]; }
  say(/something else/.test(why), `refused: a function that others get under this name: ${why}`);
  // a `number` from outside could be NaN or 1.5, which Lean's whole numbers don't have
  const NUMBERS = ['export const f = (a: number, b: number) => (!(a < b) ? (a >= b ? 1n : 3n) : 2n);', 'export const f = (a: number) => BigInt(a);', 'export const f = (l: number[]) => l.every((x) => x > 1);', 'export const f = (m: ReadonlyMap<string, number>, k: bigint) => k;', 'export function f(k: bigint, a?: number) { return k; }'];
  for (const text of NUMBERS) for (const whole of [false, true]) {
    fs.writeFileSync(path.join(dir, 'a.ts'), text); const at = path.join(dir, 'n.json'); fs.writeFileSync(at, JSON.stringify({ ...JSON.parse(fs.readFileSync(config, 'utf8')), wholeNumbers: whole })); let what = 'it was translated'; try { formulas(at); } catch (e) { if (!(e instanceof Refused)) throw e; what = e.message.split('\n')[0]; }
    if (!whole) say(/could be NaN or 1\.5/.test(what), `refused: ${text}: ${what}`); else say(what === 'it was translated', `with whole numbers: ${text}: ${what}`);
  }
  numbers = 2 * NUMBERS.length;
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(bad ? `${bad} wrong` : `all ${SAME.length + REFUSED.length + numbers + 1} as they should be`); process.exit(bad ? 1 : 0);
