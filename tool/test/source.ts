// Compares the rules in `lean/Awaitproof/Source.lean` with Node: small files are run in both. Lean may say `stuck`, that is that the
// rules don't cover it, but it may never say anything else than Node.
//   node tool/test/source.ts [how many random files] [where they start]
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { Refused } from '../formulas.ts';
import { source, sourceForBoth } from '../source.ts';
import { HEAD, KEY, REFUSED, SAME, inputs } from './small.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-'));
execFileSync('lake', ['build'], { cwd: lean, stdio: 'ignore' }); // what the tests import
const body = (b: string) => `export const f = (d: Buffer, m: any, s: any): any => { ${b} };`, exp = (e: string) => body(`return ${e};`);

/** Files for which the rules have to give the answer of Node, whatever the bytes are. */
const KNOWN: [string, string][] = [
  ['numbers', exp('[1 + 2, 3 - 5, 4 * -6, -7, 0 * 5, d.length * 3, 0x10, 1_000, 1e3, 9007199254740991, -9007199254740991]')],
  ['bigints', exp('[5n, -5n, 0x10n, 123456789012345678901234567890n]')],
  ['comparing', exp('[1 < 2, 2 < 2, 2 <= 2, 3 > 2, 2 > 2, 2 >= 2, 2 === 2, 2 !== 2, "a" === "a", "a" === "b", "a" !== "b", -1 < 0, d.length > 3]')],
  ['and, or, not', exp('[true && false, true || false, !true, !(1 < 2) || 3 === 3, false && nothing(), true || nothing()]') + '\nconst nothing = (): boolean => { throw new Error("no"); };'],
  ['text', exp('["", "a b", "\\\\ \\"q\\" \\u0041", d.toString("latin1", 0, 2), d.toString("latin1", 3, 1), d.toString("latin1", 2, 99)]')],
  ['a list in a list', exp('[[1, [2]], ...[3, 4], ...[], [[5]][0][0], [6, 7].length]')],
  ['objects keep the order of their fields', exp('({ b: 1, a: 2, ...{ c: 3, b: 4 }, a: 5, "x y": 6 })')],
  ['fields', body('const o = { a: { b: [1, 2] }, "c": 3 }; return [o.a.b[1], o["a"].b.length, o.c, o["c"]];')],
  ['entries and back', body('const o = { b: 1, a: 2 }; return [Object.entries(o), Object.values(o), Object.fromEntries([["x", 1], ["y", 2], ["x", 3]]), Object.entries({})];')],
  ['the largest', exp('[Math.max(1), Math.max(3, 9, 2), Math.max(...[4, d.length]), Math.max(-3, -2)]')],
  ['map and filter', exp('[[5, 6].map((x) => x * 2), [5, 6].map((x, i) => [i, x]), [1, 2, 3].filter((x) => x !== 2), [7, 8, 9].filter((_, i) => i > 0), ([] as number[]).map((x) => x)]')],
  ['Array.from', exp('[Array.from({ length: 3 }, (_, i) => i * i), Array.from({ length: 0 }, () => 1), Array.from({ length: 2 }, (x) => [x])]')],
  ['reading', exp('[d.readUInt8(1), d.readUInt16LE(2), d.readUInt32LE(4), d.readBigUInt64LE(0)]')],
  ['pieces of bytes', exp('[d.subarray(1, 3), d.subarray(3, 1), d.subarray(5, 99), d.subarray(0, 2).length]')],
  ['a key', exp('[new Key(d.subarray(2, 4)), 1]')],
  ['a key of all bytes', exp('new Key(d)')],
  ['throwing first', body('if (d.length < 4) throw new Error(`short: ${d.length}`); return d.readUInt8(3);')],
  ['throwing in an argument', exp('[1].map((x) => d.readUInt8(x + 6)).length')],
  ['if, else', body('if (d.length === 2) { return "two"; } else if (d.length > 8) return "long"; else { const a = 1; } return "other";')],
  ['return without a value', body('if (d.length > 3) return; if (d.length > 2) return 5;')],
  ['a block hides names', body('const a = 1; { const a = 2; if (d.length > 2) return a; } return a;')],
  ['a parameter hides a name', body('const a = 1; const g = (a: number) => a + 1; return [g(5), a];')],
  ['a name in the file, hidden', body('const g = () => N; { const N = 5; return [g(), N]; }') + '\nconst N = 3;'],
  ['a function keeps the names where it was made', body('const mk = (a: number) => (b: number) => a * b; const a = 100; return mk(3)(a) + mk(4)(1);')],
  ['defaults', body('const g = (a: number, b = a + 1, c = b * 2) => [a, b, c]; return [g(1), g(1, 5), g(1, 5, 6), (g as any)(1, 2, 3, 4)];')],
  ['a default for nothing', body('const no = () => {}; const g = (a: any = 7) => a; return [g(no()), g(), g(0), g(false)];')],
  ['taking a list apart', body('const [a, , b] = [1, 2, 3, 4], [[c]] = [[9]]; const g = ([x, y]: number[]) => x - y; return [a, b, c, g([5, 7])];')],
  ['switch', body('const g = (s: string) => { switch (s) { case "a": return 1; case "b": { const x = 2; return x; } case "a": return 3; } return 4; }; return [g("a"), g("b"), g("c")];')],
  ['switch on a name', body('switch (d.toString("latin1", 0, 1)) { case "A": return "it is A"; case "C": return "it is C"; }')],
  ['functions above and below', 'const A = later(2);\nfunction later(n: number) { return n * 10; }\n' + exp('[A, later(1)]')],
  ['a const that is made with another', 'const A = 2, B = A * 3;\nconst C = [A, B];\n' + exp('[...C, C.length]')],
  ['exported under another name', 'const g = (d: Buffer) => d.length;\nconst x = 1;\nexport { x as g, g as f };'],
  ['types are nothing', 'type T = { a: number };\ninterface I { b: string }\nimport type { U } from "nowhere";\nexport const f = <X,>(d: Buffer): any => { type Q = T; const a = { a: 1 } as T satisfies T; return (a!.a as any)!; };'],
  ['types between numbers', exp('[1 + 2 as any * 3, 136 + d.length as number * 96, 5 - 2 satisfies any * 2, 1 + 1 as any as number * 5, (1 + 2 as any) * 3, 2 * 3 as number + 1]')],
  ['a `this` parameter, which is a type', 'function g(this: void, a: number, b = 1) { return a; }\n' + exp('g(2, 0)')],
  ['a type where the byte is', exp('d.readUInt8(1 + 0 as number * 2)')],
  ['a name that is only declared', 'const a = 1;\n' + body('declare const a = 5; { declare const a = 6; return [a, (() => a)()]; }')],
  ['bigint arithmetic', exp('[5n + 3n, 5n - 8n, -5n * 3n, 7n / 2n, -7n / 2n, 7n / -2n, -7n / -2n, 0n / 5n, 1n << 64n, (1n << 64n) - 1n, -3n << 2n, 5n << 0n]')],
  ['comparing bigints', exp('[1n < 2n, 2n <= 2n, 3n > 2n, 2n >= 3n, 2n === 2n, 2n !== 2n, -1n < 0n]')],
  ['dividing by zero', exp('5n / BigInt(d.length)')],
  ['BigInt', exp('[BigInt(5), BigInt(d.length) * 2n, BigInt(-3)]')],
  ['comparing with null', body('const none: any = null, no = () => {}; return [none === null, none !== null, 0 === null, 5n !== null, "" === null, no() === null, no() !== null, [1] === null, ({ a: 1 }) !== null, false === null, (() => 1) !== null];')],
  ['`? :`', exp('d.length > 2 ? "long" : d.length === 2 ? "two" : nothing()') + '\nconst nothing = () => "short";'],
  ['what counts as true', body('const no = (() => {})(), g = (x: any) => (x ? 1 : 0); return [g(0), g(1), g(-1), g(0n), g(2n), g(""), g("a"), g([]), g({}), g(no), g(g), g(d), g(m), g(s), g(true), g(false)];')],
  ['`&&` and `||` give one of both', body('const no = (() => {})(); return [0 || "x", 5 || "x", 0 && "x", 5 && "x", no || 1, no && 1, "" || 0n, !0n, !!"a", !no];')],
  ['if with a number', body('if (d.length) return "some"; else return "none";')],
  ['a field taken out', body('const o = { a: 1, b: { c: [2, 3] } }, { a, b: { c: [, x] } } = o, g = ({ b: y }: any) => y.c.length; return [a, x, g(o), [o].map(({ a }) => a + 1)];')],
  ['find', body('return [[1, 2, 3].find((x) => x > 1), [1, 2].find((x) => x > 5), ([] as any[]).find(() => true), [0, 5].find((x) => x), [7, 8, 9].find((_, i) => i === 1), [[1], [2]].find(([x]) => x === 2)];')],
  ['flatMap', body('return [[1, 2, 3].flatMap((x) => (x === 2 ? [] : [x, [x]])), ([] as any[]).flatMap(() => [1]), [4, 5].flatMap((x, i) => [i]), [[1, 2], [3]].flatMap((x) => x)];')],
  ['flatMap throws', body('return [5, 1].flatMap((x) => [d.readUInt8(x)]);')],
  ['find stops', body('return [1, 0, 2].find((x) => (x === 2 ? d.readUInt8(500) : !x));')],
  ['find throws before it stops', body('return [5, 1].find((x) => d.readUInt8(x) >= 0);')],
  ['what find gives, tested', body('const o = [{ a: d.length }, { a: 3 }].find((x) => x.a === 3); return o ? o.a : "none";')],
  ['null', body('const n = null, g = (x: any) => (x ? 1 : 0), h = (x: any = 5) => x; return [n, g(n), !n, n || 2, n && 2, h(n), [null, 1].filter((x) => x), { a: null }];')],
  ['`??`', body('const no = (() => {})(); return [no ?? 1, null ?? 2, 0 ?? 3, 0n ?? 3, "" ?? 4, false ?? 5, no ?? null, null ?? no, d.length ?? nothing(), ([] as any)[0] ?? null, [6][0] ?? null, m.get("x") ?? 7];') + '\nconst nothing = () => { throw new Error("no"); };'],
  ['a place past the end', body('const l = [1, 2].filter((x) => x > 1); return [[1][1], l[0], l[1], ([] as any)[0], [1, 2][d.length]];')],
  ['every', body('return [[1, 2].every((x) => x > 0), [1, -2, 3].every((x) => x > 0), ([] as any[]).every(() => false), [1, 0].every((x) => x), [5, 6].every((x, i) => i < 1), [1, 2].every((x) => x < 2 && d.readUInt8(1) > 0)];')],
  ['every stops', body('return [1, 0, 2].every((x) => (x === 2 ? d.readUInt8(500) : x));')],
  ['reduce', body('return [[1, 2, 3].reduce((a, x) => a + x, 10), [1n, 2n].reduce((a, x) => a * 3n + x, 0n), ([] as any[]).reduce((a) => a, "none"), [7, 8].reduce((a: any, x, i) => [...a, [x, i]], [])];')],
  ['sort', body('const by = (l: any[]) => l.map((x) => x).sort((a, b) => a[0] - b[0]); return [by([[3, "a"], [1, "b"], [2, "c"], [1, "d"], [3, "e"]]), by([]), by([[1]]), [3, 1, 2].filter((x) => x > 1).sort((a, b) => (a < b ? 1 : a > b ? -1 : 0))];')],
  ['sort by a byte', body('return [0, 1, 2, 3].map((i) => ({ i, v: d.readUInt8(i) })).sort((a, b) => a.v - b.v).map(({ i }) => i);')],
  ['a map and a set', exp('[m.get("AB"), m.get("a"), !m.get("x"), s.has("a"), s.has("b"), m.get(d.toString("latin1", 0, 2)), s.has(d.toString("latin1", 0, 1))]')],
  ['what isn\'t in a map', body('const v = m.get(d.toString("latin1", 0, 2)); if (!v) throw new Error(`no ${d.toString("latin1", 0, 2)}`); return v;')],
  ['a method of a key', body('const k = new Key(d.subarray(0, 2)); return [k.text(), m.get(k.text())];')],
  ['an error that throws while it is told', body('throw new Error(`${d.readUInt8(3)} ${d.length}`);')],
  ['another file\'s value', "import { LIMIT, LIMIT as L } from './k.ts';\nconst M = LIMIT * 2n;\n" + exp('[LIMIT, L + 1n, M, ((LIMIT: any) => LIMIT)(1)]')],
  ['a class under another name', "import { Key as K } from './k.ts';\n" + exp('new K(d.subarray(0, 2))')],
  ['a function that isn\'t covered, and isn\'t called', 'export const g = (...x: any[]) => x, h = async () => 1;\n' + exp('g ? 1 : 2')],
  ['an unused error after a return', body('return 1; nothingOf(this_);') + '\nconst this_ = 1, nothingOf = (x: any) => x;'],
  ['a test on the way', body('const ok = d.length === 4 && d.readUInt8(3) !== 0; if (!ok) throw new Error("no"); return { ok };')],
];
/** Files that change nothing, where `changesNothing` can't tell: a field is given back or handed on. */
const UNSURE = ['fields', 'types are nothing'];
/** Files that the rules don't cover, though it may look so. */
const STUCK: [string, string][] = [
  ['minus zero', exp('0 * -1')], ['minus zero, written down', exp('-0')], ['too large', exp('9007199254740991 + 1')], ['too large, written down', exp('9007199254740993')], ['a product that is too large', exp('9007199254740991 * 3')],
  ['map with no function', exp('([] as any).map(5)')], ['filter with no function', exp('([] as any).filter(5)')], ['Array.from with no function', exp('Array.from({ length: 0 }, 5 as any)')],
  ['the list that map gives', exp('[1].map((x, i, l) => l)')], ['a number that is no text', exp('1 + ("2" as any)')], ['equal to another kind', exp('1 === (1n as any)')],
  ['a field that isn\'t there', exp('({ a: 1 } as any).b')], ['a field of every object', exp('({} as any).toString')], ['a place before the start', exp('[1][-1]')], ['`null` on the left', exp('(null as any) === [1][0]')], ['a sum with `null`', exp('1 + (null as any)')], ['a place in `null`', exp('(null as any)[0]')], ['find with no function', exp('([] as any).find(5)')], ['the list that find gives', exp('[1].find((x, i, l) => l as any)')], ['`undefined`', exp('undefined')], ['a field with a number for a name', exp('({ "2": 1, "1": 2 })')], ['`__proto__`', exp('({ "__proto__": { a: 1 } } as any)')],
  ['before its line', body('return a; const a = 1;')], ['before its line, with one outside', body('{ return a; const a = 2; }') + '\nconst a = 1;'], ['before its line, in the file', 'const A = g();\nfunction g() { return B; }\nconst B = 1;\n' + exp('1')],
  ['`let` below the return', body('return a; let a = 2;') + '\nconst a = 1;'], ['`var` below the return', body('return a; { var a = 2; }') + '\nconst a = 1;'], ['a function below the return', body('return g(); function g() { return 2; }') + '\nfunction g() { return 1; }'], ['a class below the return', body('return a; class a {}') + '\nconst a = 1;'], ['an object taken apart below the return', body('return a; const { a } = { a: 2 };') + '\nconst a = 1;'], ['`var` in a loop below the return', body('return a; for (var a = 0; ;) {}') + '\nconst a = 1;'],
  ['a case that goes on', body('switch ("a" as string) { case "a": d.length; case "b": return 2; } return 3;')], ['a name in the case above', body('switch ("a" as string) { case "a": return x; case "b": const x = 2; return x; } return 3;') + '\nconst x = 1;'], ['`default`', body('switch ("a" as string) { default: return 1; }')], ['`break`', body('switch ("a" as string) { case "a": break; } return 3;')],
  ['a number that isn\'t whole', exp('0.5')], ['a place below zero', exp('d.readUInt8(-1)')], ['changing a name', body('const o: any = { a: 1 }; o.a = 2; return o.a;')], ['changing an object', body('const o: any = { a: 1 }; Object.assign(o, { a: 2 }); return o.a;')], ['a sorted list', body('const l = [2, 1]; l.sort(); return l;')], ['`this`', 'export function f(d: Buffer): any { return this; }'], ['`arguments`', 'export function f(d: Buffer): any { return arguments.length; }'],
  ['`?.`', exp('d?.length')], ['a template', exp('`a${d.length}`')], ['async', 'export const f = async (d: Buffer) => 1;'], ['a generator', 'export function* f(d: Buffer) { return 1; }'], ['a rest', body('const g = (...x: any[]) => x; return g(1, 2);')], ['a rest of a list', body('const [a, ...b] = [1, 2]; return b;')], ['a hole in a list', exp('[1, , 2]')], ['`==`', exp('(1 as any) == "1"')], ['`eval`', exp('eval("1")')], ['a getter', exp('({ get a() { return 1; } })')], ['a computed name', exp('({ ["a"]: 1 })')], ['a function that never ends', 'const g = (n: number): number => g(n);\n' + exp('g(1)')],
  ['an imported `Object`', "import { Object } from './o.ts';\nexport const f = (d: Buffer): any => (Object as any).values({ a: 1 });"], ['an own `Math`', 'const Math = { max: (a: number) => 5 };\n' + exp('Math.max(1)')], ['another\'s function with a name from here', "import { nasty } from './k.ts';\nconst g = (nasty: any) => 1;\nexport const f = (d: Buffer): any => 1 + g(2) + nasty(d);"], ['an own `Key` that is a function', body('const Key: any = () => 1; return new Key(d.subarray(0, 2));')], ['an own `Key`', body('const Key: any = class { b = [1]; }; return new Key(d);')], ['a function of another file', "import { nasty } from './k.ts';\n" + exp('nasty([])')], ['all of another file', "import * as k from './k.ts';\n" + exp('k.LIMIT')], ['a value that isn\'t known', "import { Key as K2 } from './k.ts';\n" + exp('K2')],
  ['a sort that can\'t decide', exp('[3, 1, 2].map((x) => x).sort(() => 1)')], ['a sort in circles', exp('[0, 1, 2].map((x) => x).sort((a, b) => (a === b ? 0 : (a - b === 1 || b - a === 2 ? 1 : -1)))')], ['a sort of a list that others have', body('const l = [2, 1]; const t = l.sort((a, b) => a - b); return [l, t];')], ['a sort of what filter kept, later', body('const l = [2, 1].filter(() => true); return [l.sort((a, b) => a - b), l];')], ['a sort without a function', exp('[2, 1].map((x) => x).sort()')], ['a sort with yes and no', exp('[2, 1].map((x) => x).sort((a, b) => (a > b) as any)')], ['a sort of `undefined`', body('const no = () => {}; return [2, 1].map((x) => (x === 2 ? no() : x)).sort(() => 0).length;')],
  ['flatMap that gives something else than a list', exp('[1].flatMap((x) => x)')], ['flatMap with no function', exp('([] as any).flatMap(5)')], ['every with no function', exp('([] as any).every(5)')], ['reduce with no function', exp('([] as any).reduce(5, 1)')], ['reduce without a start', exp('[1, 2].reduce((a, b) => a + b)')], ['a bigint and a number', exp('1n + (1 as any)')], ['equal to `undefined`', exp('m.get("x") === undefined')], ['dividing numbers', exp('6 / 2')], ['BigInt of a text', exp('BigInt("5")')], ['shifting back', exp('4n << -1n')], ['shifting numbers', exp('1 << 3')], ['a field that isn\'t there, taken out', body('const { b } = { a: 1 } as any; return 1;')], ['a field with a default', body('const { b = 2 } = { a: 1 } as any; return b;')], ['the rest of an object', body('const { a, ...r } = { a: 1, b: 2 }; return r;')], ['a map with another key', exp('m.get(1)')], ['changing a map', exp('m.set("a", 1)')], ['the size of a map', exp('m.size')], ['an own `BigInt` that isn\'t a function', 'const BigInt: any = 5;\n' + exp('BigInt(1)')],
];
/** Files that can't be written down at all. */
const NO: [string, string, RegExp][] = [
  ['`let` in the file', 'let a = 1;\n' + exp('a'), /only types, functions/], ['a class in the file', 'class A {}\n' + exp('1'), /only types/], ['a statement in the file', 'Object.freeze({});\n' + exp('1'), /only types/], ['another file\'s exports', "export * from './k.ts';\n" + exp('1'), /only types/], ['no TypeScript', 'export const f = (d => ;', /Node doesn't take it/], ['a const taken apart in the file', 'const [a] = [1];\n' + exp('a'), /name/],
  ['an import of nothing', "import './k.ts';\n" + exp('1'), /import/], ['an import of only a type', "import { type Key } from './k.ts';\n" + exp('1'), /import/], ['an enum in a function', 'function g() { enum E { A } return 1; }\n' + exp('1'), /Node/],
  ...([['a const made twice', body('const a = 1; const a = 2; return a;')], ['a parameter made twice', exp('((a: any, a: any) => a)(1, 2)')], ['a parameter and a const', body('const g = (a: any) => { const a = 1; return a; }; return g(2);')], ['a function made twice', 'function g() { return 1; }\nfunction g() { return 2; }\n' + exp('g()')], ['a const of the file made twice', 'const a = 1;\nconst a = 2;\n' + exp('a')], ['a const that was imported', "import { Key } from './k.ts';\nconst Key = 1;\n" + exp('Key')], ['a name exported twice', 'const g = 1;\nexport { g as h };\nexport { g as h };\n' + exp('g')], ['an export of nothing', exp('1') + '\nexport { nope };'], ['an export of a type', 'type T = 1;\nexport { T };\n' + exp('1')],
    ['a default in an object', exp('({ a = 5 } as any)')], ['a field that may be missing', exp('({ a?: 1 } as any)')], ['a field of a class in a parameter', exp('((public x: number) => x)(1)')], ['an export in a function', body('export const a = 1; return a;')], ['`eval` as a name', body('const eval = 1; return eval;')], ['`await` as a name', body('const await = 1; return 1;')], ['`yield` as a name', exp('((yield: any) => 1)(1)')], ['`package` as a name', body('const package = 1; return package;')],
    ['a const in an if', body('if (d.length > 2) const a = 1; return 1;')], ['strict with a default', 'function g(a = 1) { "use strict"; return a; }\n' + exp('g()')], ['a const without a value', body('return 1; const a;')], ['a stray break', 'function g() { break; }\n' + exp('1')], ['`await` in the wrong place', 'function g() { await 1; }\n' + exp('1')], ['deleting a name', 'function g(x: any) { delete x; }\n' + exp('1')], ['a stray `super`', 'function g() { return super.x; }\n' + exp('1')],
  ] as [string, string][]).map(([name, text]): [string, string, RegExp] => [name, text, /Node doesn't take it/]),
];

/** Random files. Most of what they do makes sense, and some of it doesn't. */
function random(n: number): string[] {
  let s = BigInt(process.argv[3] ?? 20261230); const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 13n, upTo = (n: number) => Number(next() % BigInt(n)), pick = <T,>(l: readonly T[]): T => l[upTo(l.length)];
  type Kind = 'num' | 'bool' | 'str' | 'list' | 'obj' | 'fn' | 'big'; const KINDS: Kind[] = ['num', 'bool', 'str', 'list', 'obj', 'fn', 'big']; type Names = [string, Kind][];
  const NAMES = ['a', 'b', 'c', 'g', 'o', 'T', 'U', 'V'];
  const e = (k: Kind, env: Names, deep: number): string => {
    if (upTo(60) === 0) k = pick(KINDS); const known = env.filter(([, y]) => y === k).map(([x]) => x); if (known.length && upTo(deep > 0 ? 3 : 1) === 0) return pick(known); if (upTo(150) === 0) return pick(NAMES);
    const typed = (t: string) => (upTo(12) ? t : `${t} ${pick(['as any', 'satisfies any', 'as any as any'])}`), E = (k: Kind, more: Names = []) => e(k, [...env.filter(([x]) => !more.some(([y]) => x === y)), ...more], deep - 1), leaf = deep <= 0;
    switch (k) {
      case 'num': return leaf ? pick(['0', '1', '2', '3', '7', 'd.length', '9007199254740991']) : pick([() => `(${typed(E('num'))} ${pick(['+', '-', '*'])} ${typed(E('num'))})`, () => `(${typed(`${E('num')} ${pick(['+', '-', '*'])} ${E('num')}`)} ${pick(['+', '-', '*'])} ${E('num')})`, () => `d.readUInt8(${E('num')})`, () => `d.readUInt16LE(${pick(['0', '1', '3'])})`, () => `${E('list')}.length`, () => `Math.max(${E('num')}, ${E('num')})`, () => `-${E('num')}`.replace('--', '-'), () => `(${E('fn')})(${E('num')})`, () => `(${E(pick(['bool', 'bool', 'num', 'obj', 'big']))} ? ${E('num')} : ${E('num')})`, () => { const a = pick(NAMES), x = pick(NAMES.filter((y) => y !== a)); return `${E('list')}.reduce((${a}: any, ${x}: any) => ${E('num', [[a, 'num'], [x, 'num']])}, ${E('num')})`; }, () => `m.get(${E('str')}).a`, () => `${E('obj')}.${pick(['a', 'b'])}`, () => `[${E('num')}, ${E('num')}][${pick(['0', '1', '1', '2'])}]`, () => `(${E('list')}[${pick(['0', '1', '2'])}] ?? ${E(pick(['num', 'num', 'bool']))})`, () => `(${pick(['null', E('num'), E('num')])} ?? ${E('num')})`, () => { const x = pick(NAMES); return `${E('list')}.find((${x}: any) => ${E(pick(['bool', 'num']), [[x, 'num']])})`; }, () => E('num')])();
      case 'big': return leaf ? pick(['0n', '5n', '77n']) : pick([() => `-(${E('big')})`, () => `(${E('big')} ${pick(['+', '-', '*', '/', '/', '<<'])} ${E('big')})`, () => `BigInt(${E('num')})`, () => `(${E('bool')} ? ${E('big')} : ${E('big')})`, () => `d.readBigUInt64LE(${pick(['0', '1'])})`, () => E('big')])();
      case 'bool': return leaf ? pick(['true', 'false']) : pick([() => `(${E('num')} ${pick(['<', '<=', '>', '>=', '===', '!=='])} ${E('num')})`, () => `(${E('bool')} && ${E('bool')})`, () => `(${E('bool')} || ${E('bool')})`, () => `!${E(pick(KINDS))}`, () => `(${E('big')} ${pick(['<', '<=', '>', '>=', '===', '!=='])} ${E('big')})`, () => `s.has(${E('str')})`, () => `(${E('num')} && ${E('bool')})`, () => { const x = pick(NAMES); return `${E('list')}.every((${x}: any) => ${E('bool', [[x, 'num']])})`; }, () => `(${E('str')} ${pick(['===', '!=='])} ${E('str')})`])();
      case 'str': return leaf ? pick(['"a"', '"b"', '"AB"']) : pick([() => `d.toString("latin1", ${E('num')}, ${E('num')})`, () => E('str')])();
      case 'list': return leaf ? pick(['[]', '[1]', '[1, 2]', '[3, 1, 2]']) : pick([() => `[${E('num')}, ${E('num')}]`, () => `[...${E('list')}, ${E('num')}]`, () => `${E('list')}.map(${E('fn')})`, () => `${E('list')}.flatMap((${pick(NAMES)}) => ${E('list')})`, () => { const x = pick(NAMES), i = pick(NAMES.filter((y) => y !== x)); return `${E('list')}.filter((${x}${upTo(2) ? `, ${i}` : ''}) => ${E('bool', [[x, 'num'], [i, 'num']])})`; }, () => `Array.from({ length: ${pick(['0', '1', '3'])} }, ${E('fn')})`, () => `Object.values(${E('obj')})`, () => { const [a, b] = upTo(4) ? ['a', 'b'] : ['b', 'a']; return `${E('list')}.map((x: any) => x).sort((a: any, b: any) => ${pick([`${a} - ${b}`, `${a} - ${b}`, `(${a} < ${b} ? -1 : ${a} > ${b} ? 1 : 0)`, `(${a} * 3 - ${b} * 3)`, e('num', [['a', 'num'], ['b', 'num']], 1)])})`; }, () => { const l = E('list'); return `${l}.map((x: any, i: any) => ({ a: ${E('num', [['x', 'num'], ['i', 'num']])}, b: i })).sort((x: any, y: any) => x.a - y.a).map(({ b }: any) => b)`; }])();
      case 'obj': return leaf ? pick(['{ a: 1, b: 2 }', '{ b: 3, a: 4 }']).replace(/^.*$/, '($&)') : pick([() => `({ a: ${E('num')}, b: ${E('num')} })`, () => `({ ...${E('obj')}, ${pick(['a', 'b', 'c'])}: ${E('num')} })`, () => `({ b: ${E('num')}, ...${E('obj')} })`, () => `Object.fromEntries(Object.entries(${E('obj')}).map(([k, v]) => [k, ${E('num', [['v', 'num']])}]))`, () => `Object.fromEntries([["b", ${E('num')}], ["a", ${E('num')}], ["b", ${E('num')}]])`])();
      case 'fn': { const x = pick(NAMES), y = pick(NAMES.filter((n) => n !== x)), two = upTo(2) === 0, own: Names = two ? [[x, 'num'], [y, 'num']] : [[x, 'num']]; return `((${x}: any${two ? `, ${y}: any${upTo(2) ? ` = ${E('num', [[x, 'num']])}` : ''}` : ''}) => ${upTo(3) ? E('num', own) : `{ ${body(own.reduce((l, o) => [...l.filter(([n]) => n !== o[0]), o], env), deep - 1, own.map(([n]) => n))} }`})`; }
    }
  };
  function body(env: Names, deep: number, taken: string[] = []): string {
    const own = [...taken], out: string[] = [];
    for (let i = upTo(4); i > 0; i--) {
      const kind = pick(KINDS), free = NAMES.filter((x) => !own.includes(x));
      if (free.length && upTo(3) > 0) { const x = pick(free); own.push(x); env = env.filter(([y]) => x !== y); out.push(`const ${x} = ${e(kind, env, deep)};`); env = [...env, [x, kind]]; }
      else out.push(pick([() => `if (${e('bool', env, deep)}) throw new Error("x");`, () => `if (${e('bool', env, deep)}) { ${body(env, deep - 1)} }`, () => `if (${e('bool', env, deep)}) return ${e('num', env, deep)}; else { ${body(env, deep - 1)} }`, () => `{ ${body(env, deep - 1)} }`, () => `switch (${e('str', env, deep)}) { case "a": return ${e('num', env, deep)}; case "AB": { ${body(env, deep - 1)} } }`, () => `${e('num', env, deep)};`])());
    }
    if (upTo(6)) out.push(`return ${e(pick(KINDS), env, deep)};`); return out.join(' ');
  }
  return Array.from({ length: n }, () => { const T = pick(KINDS), U = pick(KINDS); return `const T = ${e(T, [], 2)};\n${upTo(4) ? '' : 'function V(x: any, d: any) { return x; }\n'}const U = ${e(U, [['T', T]], 2)};\nexport const f = (d: any, m: any, s: any): any => { ${body([['T', T], ['U', U]], 3)} };`.replace(/^(const [TU] = .*)$/gm, (l) => l.replace(/\bd\.(length|\w+\([^()]*\))/g, '(2)').replace(/\bm\.get\(/g, '((x: any) => T)(').replace(/\bs\.has\(/g, '((x: any) => false)(')); });
}

const show = (v: any): string => (v === undefined ? 'undefined' : v instanceof Promise ? (v.catch(() => {}), 'promise') : typeof v === 'bigint' ? `${v}n` : typeof v === 'string' ? `"${v}"` : typeof v === 'function' ? 'function' : v === M ? 'map' : v === S2 ? 'set' : Buffer.isBuffer(v) ? `bytes ${[...v].join('.')}` : Array.isArray(v) ? `[${Array.from(v, show).join(', ')}]` : v instanceof Object && v.constructor?.name === 'Key' ? `key ${[...v.b].join('.')}` : v instanceof Object ? `{${Object.entries(v).map(([k, x]) => `${k}: ${show(x)}`).join(', ')}}` : Object.is(v, -0) ? '-0' : String(v));
const M = new Map<string, any>([['AB', { a: 1, b: 2 }], ['a', 5n], ['b', [1]]]), S2 = new Set(['a', 'A']);
const SHOW = `import Awaitproof
open Awaitproof.Source
def world : World ByteArray where
  new_ file name args := match args with
    | [.bytes b] => if file = "./k.ts" ∧ name = "Key" then some (if b.size = 2 then some b else none) else none
    | _ => none
  method k name args := if name = "text" ∧ args.isEmpty then some (some (.str (Awaitproof.Bytes.latin1 k 0 2))) else none
  value file name := if file = "./k.ts" ∧ name = "LIMIT" then some (.big 7) else none
def theMap : V ByteArray := .map fun x => if x = "AB" then .obj [("a", .num 1), ("b", .num 2)] else if x = "a" then .big 5 else if x = "b" then .list [.num 1] else .undefined
def theSet : V ByteArray := .set fun x => x = "a" || x = "A"
def inputs : List ByteArray := [${inputs.map((b) => `⟨#[${b}]⟩`).join(', ')}]
def bytes (b : ByteArray) : String := ".".intercalate (b.data.toList.map toString)
partial def show_ : V ByteArray → String
  | .num n => toString n | .big n => toString n ++ "n" | .str s => "\\"" ++ s ++ "\\"" | .bool b => toString b | .undefined => "undefined" | .null => "null"
  | .list l => "[" ++ ", ".intercalate (l.map show_) ++ "]" | .obj o => "{" ++ ", ".intercalate (o.map fun (x, v) => x ++ ": " ++ show_ v) ++ "}"
  | .fn .. => "function" | .bytes b => "bytes " ++ bytes b | .made b => "key " ++ bytes b | .map _ => "map" | .set _ => "set" | .notYet => "NOT YET" | .next => "NEXT"
def says (f : File) : String := (if f.changesNothing || f.keepsNothing world then "quiet;" else "loud;") ++ ";".intercalate (inputs.map fun b => match f.call world "f" [.bytes b, theMap, theSet] with
  | .ok v => (show_ v).replace "\\n" "?" | .throws => "throws" | .stuck => "stuck")
`;

type Case = { name: string; text: string; kind: 'known' | 'stuck' | 'loud' | 'any'; lean?: string; want?: string[] };
/** Files in which something may change. The rules needn't notice, but `changesNothing` has to. */
const S = 'const T: any = { a: 1 }, L: any = [3, 1, 2];\nexport const f = (d: Buffer): any => [T, L];\n';
const LOUD: [string, string][] = ([
  ['a function of JavaScript out of a field', 'export const p = () => { const s = ({} as any).constructor.assign; return s(T, { a: 2 }); };'], ['code as a text', 'const G = ((() => 1) as any).constructor;\nexport const p = () => G("t", "t.a = 2")(T);'],
  ['a field with a name from outside', 'export const p = (k: any, l: any) => { const N: any = {}, c = N[k], s = c[l]; return s(T, { a: 2 }); };'], ['a field called right away', 'export const p = () => (({} as any).constructor.assign)(T, { a: 2 });'],
  ['`this` for map', 'export const p = () => [0].map(([] as any).push, L);'], ['`this` for flatMap', 'export const p = () => [0].flatMap(([] as any).reverse, L);'], ['`this` for filter', 'export const p = () => [0].filter(([] as any).reverse, L);'], ['`this` for Array.from', 'export const p = () => Array.from([0], ([] as any).push, L);'],
  ['`Object` is a name elsewhere', 'const g = (Object: any) => 1;\nexport const p = () => { const s = Object.assign; return s(T, { a: 2 }); };'], ['`Reflect` is a name elsewhere', 'const g = (Reflect: any) => 1;\nexport const p = () => { const s = Reflect.set; return s(T, "a", 2); };'], ['`Function` is a name elsewhere', 'const g = (Function: any) => 1;\nexport const p = () => (Function as any)("t", "t.a = 2")(T);'], ['`Function` is a name in a block', 'export const p = () => { { const Function = 1; } return (Function as any)("t", "t.a = 2")(T); };'],
  ['an error that changes something when it is told', 'const h: any = { toString: ([] as any).reverse, "0": 1, "1": 2, length: 2 };\nexport const p = () => { throw new Error(`${h}`); };'], ['a sorted list', 'export const p = () => L.sort();'], ['a field that is set', 'export const p = () => { T.a = 2; };'], ['a field that is counted up', 'export const p = () => { T.a++; };'], ['a field that is deleted', 'export const p = () => { delete T.a; };'], ['a function that is never called, in a function', 'export const p = () => 1;\nconst q = () => () => { T.a = 2; };'],
  ['a list that is used up', 'const it: any = L.values();\nexport const p = () => [...it];'], ['pairs that are used up', 'const it: any = L.entries();\nexport const p = () => { const [a] = it; return a; };'],
  ['`this` for a function that was given', 'export const p = (g: any) => [0].map(g, L);'], ['`this` for a filter that was given', 'export const p = (g: any) => [0].filter(g, L);'], ['`this` for Array.from that was given', 'export const p = (g: any) => Array.from([0], g, L);'],
  ['a function taken out of an object', 'export const p = () => { const { constructor: { assign } } = {} as any; return assign(T, { a: 2 }); };'], ['a sort of what was kept', 'export const p = () => { L.sort((a: any, b: any) => a - b); };'], ['`this` for every', 'export const p = (g: any) => [0].every(g, L);'], ['`this` for find', 'export const p = (g: any) => [0].find(g, L);'], ['a change behind `??`', 'export const p = (g: any) => g ?? L.push(1);'],
  ['a default', 'export const p = (x = Object.assign(T, { a: 2 })) => 1;'], ['in a case', 'export const p = (x = "a") => { switch (x) { case "a": L.push(1); } };'],
  ['an imported `Object`', 'export const p = () => (Object as any).values(T);\nimport { Object } from "./o.ts";'],
] as [string, string][]).map(([name, text]) => [name, S + text]);
const HEADED = (t: string) => (/import \{ (Object|nasty)/.test(t) && !/new Key/.test(t) ? t : HEAD + t);
const cases: Case[] = [
  ...KNOWN.map(([name, text]): Case => ({ name, text: HEADED(text), kind: 'known' })), ...STUCK.map(([name, text]): Case => ({ name, text: HEADED(text), kind: 'stuck' })), ...LOUD.map(([name, text]): Case => ({ name, text, kind: 'loud' })),
  ...SAME.map(([name, text]): Case => ({ name, text: HEAD + text, kind: 'any' })), ...REFUSED.map(([name, text]): Case => ({ name, text: HEAD + text, kind: 'any' })),
  ...random(Number(process.argv[2] ?? 300)).map((text, i): Case => ({ name: `random ${i}`, text, kind: 'any' })),
];
// A newer Node (24.24, not 24.14) refuses by itself what it would run in another order than TypeScript. Then there is nothing to compare.
const STRICTER = /Type assertions that would change binary expression grouping/;
let bad = 0, answers = 0, stuck = 0, no = 0, whole = 0, quiet = 0; const wrong = (what: string) => { bad++; if (bad < 12) console.log('BAD ' + what); };
try {
  fs.writeFileSync(path.join(dir, 'k.ts'), KEY); fs.writeFileSync(path.join(dir, 'o.ts'), 'export const Object = { values: () => 5 };\n');
  for (const [i, c] of cases.entries()) {
    try { c.lean = await source(c.text, `S${i}`); } catch (e) { if (!(e instanceof Refused)) throw e; no++; if (STRICTER.test(e.message)) continue; if (c.kind !== 'any' || c.name.startsWith('random') && !/Node doesn't take it/.test(e.message)) wrong(`${c.name}: refused: ${e.message}`); continue; }
    fs.writeFileSync(path.join(dir, `a${i}.ts`), c.text);
  }
  /** What Node says. When the file may change something, it is loaded again for each call. */
  const node = async (c: Case, i: number, again: boolean) => {
    const load = async (n: number): Promise<any> => { try { return await import(pathToFileURL(path.join(dir, `a${i}.ts`)).href + `?${n}`); } catch (e) { if (e instanceof SyntaxError) wrong(`${c.name}: Node doesn't take it: ${e.message}`); return { f: () => { throw e; } }; } }, first = again ? [] : [await load(0)];
    c.want = []; for (const [n, b] of inputs.entries()) { const js = first[0] ?? await load(n); c.want.push(((b: number[]) => { try { return show(js.f(Buffer.from(b), M, S2)).replace(/\n/g, '?'); } catch { return 'throws'; } })(b)); }
    // in a file that changes nothing, it makes no difference what else was called
    if (first[0]) { for (const g of Object.values(first[0])) for (const args of [[], [Buffer.from([1, 2, 3])], ['constructor', 'assign'], [1, 2], [undefined, 'a']]) try { const o = (g as any)(...args); if (o instanceof Promise) o.catch(() => {}); } catch { /* it may throw */ } const old = c.want; c.want = undefined; for (const [n, b] of inputs.entries()) { let now: string; try { now = show(first[0].f(Buffer.from(b), M, S2)).replace(/\n/g, '?'); } catch { now = 'throws'; } if (now !== old[n]) { wrong(`${c.name}: Lean says that it changes nothing, and ${old[n]} became ${now}`); break; } } c.want = old; }
  };
  const all = cases.map((c, i) => [c, i] as const).filter(([c]) => c.lean), PARTS = 4;
  const outs = await Promise.all(Array.from({ length: PARTS }, (_, p) => new Promise<string>((done) => {
    const at = path.join(dir, `All${p}.lean`); fs.writeFileSync(at, SHOW + all.filter((_, j) => j % PARTS === p).map(([c, i]) => `${c.lean}\n#eval IO.println ("case ${i} " ++ says S${i})`).join('\n'));
    execFile('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8', maxBuffer: 1 << 28 }, (e, out) => { if (e) wrong(`Lean: ${out.split('\n').filter((l) => !l.startsWith('case ')).join('\n').slice(0, 1500)}`); done(out); });
  })));
  const got = new Map(outs.join('\n').split('\n').flatMap((l) => { const m = /^case (\d+) (.*?)\r?$/.exec(l); return m ? [[Number(m[1]), m[2].split(';')] as const] : []; }));
  for (const [c, i] of all) {
    const [how, ...g] = got.get(i) ?? []; await node(c, i, how !== 'quiet'); if (how === 'quiet') quiet++; if (how === 'quiet' && c.kind === 'loud' || how !== 'quiet' && c.kind === 'known' && !UNSURE.includes(c.name)) wrong(`${c.name}: Lean says that it ${how === 'quiet' ? 'changes nothing' : 'may change something'}`); if (g.length !== inputs.length) { wrong(`${c.name}: no answer from Lean`); continue; } const at = g.findIndex((x, j) => x !== c.want![j] && x !== 'stuck'), n = g.filter((x) => x === 'stuck').length;
    if (at >= 0) wrong(`${c.name}: Node says ${c.want![at]}, and Lean ${g[at]}\n${c.text}`); if (c.kind === 'known' && n) wrong(`${c.name}: stuck, Node says ${c.want![g.indexOf('stuck')]}`); if (c.kind === 'stuck' && n < g.length) wrong(`${c.name}: Lean says ${g.find((x) => x !== 'stuck')}`);
    answers += g.length - n; stuck += n; if (!n) whole++;
  }
  // where TypeScript's own compiler makes something else of a file than Node, `sourceForBoth` refuses it
  for (const [name, text, same] of [['types between numbers', exp('1 + 2 as any * 3'), false], ['types in brackets', exp('(1 + 2 as any) * 3'), true], ['only types', 'type T = 1;\nconst a = 1;\n' + body('declare const a = 5; return [a as T, a!];'), true],
    ['a type that is imported like a value', 'import { T } from "./t.js";\n' + body('const a: T = 5; return a;'), true]] as const) { let said = true; try { await sourceForBoth(text, 'S'); } catch (e) { if (!(e instanceof Refused) || !/than Node/.test(e.message) && !STRICTER.test(e.message)) wrong(`${name}: ${e}`); said = false; } if (said !== same) wrong(`${name}: TypeScript and Node ${said ? 'are said to agree' : 'are said to differ'}`); }
  for (const [name, text, why] of NO) { try { await source(text, 'S'); wrong(`${name}: it was written down`); } catch (e) { if (!(e instanceof Refused) || !why.test(e.message)) wrong(`${name}: ${e}`); } }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(`${KNOWN.length} files that the rules cover, ${STUCK.length} that they don't, ${LOUD.length} that may change something, ${NO.length} that can't be written down, ${cases.length - KNOWN.length - STUCK.length - LOUD.length} others`);
console.log(`${answers} answers the same as in Node, ${stuck} times stuck; ${whole} files never stuck, ${quiet} change nothing, ${no} refused`); console.log(bad ? `${bad} wrong` : 'all as they should be'); process.exit(bad ? 1 : 0);
