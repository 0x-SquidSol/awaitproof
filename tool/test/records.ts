// What `tool/records.ts` makes of tables and bytes: small files, run in Node and in Lean, that have to agree, and files that it has
// to refuse.
//   node tool/test/records.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { Refused } from '../formulas.ts';
import { records } from '../records.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), config = path.join(dir, 'c.json');
execFileSync('lake', ['build'], { cwd: lean, stdio: 'ignore' }); // what the tests import
// `Key` is made from two bytes, and throws when there aren't two
fs.writeFileSync(path.join(dir, 'k.ts'), 'export class Key { b: Buffer; constructor(b: Buffer) { if (b.length !== 2) throw new Error(); this.b = b; } }\nexport const nasty = (x: any): any => { for (const k of Object.keys(x)) x[k] = ["u8", 1]; };\n');
const translate = (text: string, as: string, gives = 'R', lists = {}) => {
  fs.writeFileSync(path.join(dir, as), text);
  fs.writeFileSync(config, JSON.stringify({ root: '.', file: as, functions: { f: { gives, lists } }, namespace: 'T', out: 'a.lean', imports: [], made: { class: 'Key', lean: 'ByteArray' }, from: 'a test', modules: { './k.ts': 'k.ts' } })); return records(config).lean;
};
const HEAD = "import { Key } from './k.ts';\n", READ = `const T = { a: ["u8", 1], b: ["u16", 2], k: ["key", 4] } as const;
const read = (d: Buffer, [t, at]: readonly [string, number], base = 0): any => { switch (t) { case "u8": return d.readUInt8(base + at); case "u16": return d.readUInt16LE(base + at); case "key": return new Key(d.subarray(base + at, base + at + 2)); } };
const all = (d: Buffer, base = 0): any => Object.fromEntries(Object.entries(T).map(([n, f]) => [n, read(d, f, base)]));\n`;

// [name, the file, the fields of what it gives back, those of the elements of its list `l`]
type Fields = Record<string, 'UInt8' | 'UInt16' | 'UInt32' | 'UInt64' | 'Nat' | 'ByteArray'>;
const SAME: [string, string, Fields, Fields?][] = [
  ['one byte', 'export const f = (d: Buffer) => ({ x: d.readUInt8(3) });', { x: 'UInt8' }],
  ['two bytes', 'export const f = (d: Buffer) => ({ x: d.readUInt16LE(1) });', { x: 'UInt16' }],
  ['four bytes', 'export function f(d: Buffer) { return { x: d.readUInt32LE(2) }; }', { x: 'UInt32' }],
  ['eight bytes', 'export function f(d: Buffer) { return { x: d.readBigUInt64LE(0) }; }', { x: 'UInt64' }],
  ['a class made from bytes', 'export const f = (d: Buffer) => ({ x: new Key(d.subarray(3, 5)) });', { x: 'ByteArray' }],
  ['a piece of a piece', 'export const f = (d: Buffer) => { const p = d.subarray(2, 7); return { x: p.readUInt8(3), y: p.readUInt16LE(3) }; };', { x: 'UInt8', y: 'UInt16' }],
  ['a piece that ends before it starts', 'export const f = (d: Buffer) => { if (d.subarray(5, 2).length !== 0) throw new Error(); return { x: d.readUInt8(0) }; };', { x: 'UInt8' }],
  ['a table', READ + 'export const f = (d: Buffer) => all(d);', { a: 'UInt8', b: 'UInt16', k: 'ByteArray' }],
  ['a table, at another place', READ + 'export const f = (d: Buffer) => all(d, 1 + 1);', { a: 'UInt8', b: 'UInt16', k: 'ByteArray' }],
  ['the length', 'export const f = (d: Buffer) => { if (d.length !== 8) throw new Error(); return { x: d.readUInt8(0) }; };', { x: 'UInt8' }],
  ['the first letters', 'export const f = (d: Buffer) => { if (!(d.toString("latin1", 0, 2) === "AB")) throw new Error(); return { x: d.readUInt8(2) }; };', { x: 'UInt8' }],
  ['letters past the end', 'export const f = (d: Buffer) => { if (d.toString("latin1", 1, 99) !== "B") throw new Error(); return { x: d.readUInt8(0) }; };', { x: 'UInt8' }],
  ['a length or letters', 'export const f = (d: Buffer) => { if (d.length === 3 || d.toString("latin1", 0, 1) === "A") { throw new Error(); } return { x: d.readUInt8(1) }; };', { x: 'UInt8' }],
  ['a function that gives back a function', 'const g = (at: number) => (d: Buffer) => ({ x: d.readUInt8(at) });\nexport const f = g(4);', { x: 'UInt8' }],
  ['a function called at once', 'const g = (at: number) => (d: Buffer) => ({ x: d.readUInt8(at) });\nexport const f = (d: Buffer) => g(1)(d);', { x: 'UInt8' }],
  ['a value for what is missing', 'const g = (d: Buffer, at = 2, by = at + 1) => d.readUInt8(at + by);\nexport const f = (d: Buffer) => ({ x: g(d), y: g(d, 0) });', { x: 'UInt8', y: 'UInt8' }],
  ['a value for what is given as undefined', 'export const f = (d: Buffer) => ({ l: Array.from({ length: 2 }, (x = 3, i) => ({ v: d.readUInt8((x as number) + i) })) });', {}, { v: 'UInt8' }],
  ['a list of places', READ + 'export const f = (d: Buffer) => ({ l: Array.from({ length: 2 }, (_, n) => ({ ...all(d, n * 3), n })) });', {}, { a: 'UInt8', b: 'UInt16', k: 'ByteArray', n: 'Nat' }],
  ['only some of the places', 'export const f = (d: Buffer) => ({ l: Array.from({ length: 4 }, (_, n) => ({ v: d.readUInt8(n), n })).filter((x) => x.v !== 0) });', {}, { v: 'UInt8', n: 'Nat' }],
  ['places that are known to stay', 'export const f = (d: Buffer) => ({ l: Array.from({ length: 4 }, (_, n) => ({ v: d.readUInt8(n), n })).filter((x) => x.n > 1) });', {}, { v: 'UInt8', n: 'Nat' }],
  ['the last one of a name wins', 'export const f = (d: Buffer) => { const o = { x: d.readUInt8(0), y: d.readUInt8(1) }; return { ...o, x: d.readUInt8(2) }; };', { x: 'UInt8', y: 'UInt8' }],
  ['a name behind a spread', 'export const f = (d: Buffer) => { const o = { x: d.readUInt8(0) }; return { x: d.readUInt8(1), ...o }; };', { x: 'UInt8' }],
  ['two entries with one name', 'export const f = (d: Buffer) => Object.fromEntries([["x", d.readUInt8(0)], ["y", d.readUInt8(1)], ["x", d.readUInt8(2)]]) as any;', { x: 'UInt8', y: 'UInt8' }],
  ['a size from a table', 'const W: Record<string, number> = { a: 1, b: 4 }, T = { p: ["b", 1], q: ["a", 6] } as const;\nconst S = Math.max(...Object.values(T).map(([t, at]) => at + W[t]));\nexport const f = (d: Buffer) => { if (d.length !== S) throw new Error(); return { x: d.readUInt8(S - 1), s: S }; };', { x: 'UInt8', s: 'Nat' }],
  ['a case that comes twice', 'const g = (d: Buffer, t: string) => { switch (t) { case "a": return d.readUInt8(1); case "a": return d.readUInt8(2); } };\nexport const f = (d: Buffer) => ({ x: g(d, "a")! });', { x: 'UInt8' }],
  ['an `if` that is known', 'const g = (d: Buffer, n: number) => { if (n < 2) { return d.readUInt8(n); } else return d.readUInt8(n + 1); };\nexport const f = (d: Buffer) => ({ x: g(d, 1), y: g(d, 2) });', { x: 'UInt8', y: 'UInt8' }],
  ['a read that nobody uses still throws', 'export const f = (d: Buffer) => { const x = d.readUInt8(7); return { y: d.readUInt8(0) }; };', { y: 'UInt8' }],
  ['a test of what was read', 'export const f = (d: Buffer) => { const x = d.readUInt16LE(0); if (x === 513) throw new Error(); return { x }; };', { x: 'UInt16' }],
  ['fields that are called like something in JavaScript', 'const P = { offset: 1, name: 2, "at": 0 } as const;\nexport const f = (d: Buffer) => { const h = { flags: d.readUInt8(P.offset), size: d.readUInt8(P.name) }; if (h.flags === 10) throw new Error(); return { x: h.size, y: d.readUInt8(P.at) }; };', { x: 'UInt8', y: 'UInt8' }],
  ['other things in the file', 'const NONE = -1, MOST = 10n, W: Record<string, number> = { a: 1 };\nexport const T = { x: ["u8", 1] } as const;\nexport const other = (x: any, k: string) => { if (x === undefined) throw new RangeError("no"); for (const y of [x]) if (Number(y) > NONE) return MOST; return W[k] + T.x[1]; };\nexport const more = (l: Buffer[]) => l.map(f);\nexport const f = (d: Buffer) => ({ x: d.readUInt8(T.x[1] - NONE) });\nexport default f;', { x: 'UInt8' }],
  ['a name inside hides one outside', 'const at = 1;\nconst g = (d: Buffer, at: number) => { { const at = 3; if (at > 5) return d.readUInt8(0); } return d.readUInt8(at); };\nexport const f = (d: Buffer) => ({ x: g(d, 2), y: d.readUInt8(at) });', { x: 'UInt8', y: 'UInt8' }],
];
const ONE = 'export const f = (d: Buffer) => ({ x: d.readUInt8(T.x[1]) });';
const REFUSED: [string, string, RegExp, object?][] = [
  ['a table that is changed', `const T = { x: ["u8", 1] } as const;\n(T as any).x = ["u8", 2];\n${ONE}`, /at the top/],
  ['a table that is changed in a function', `const T = { x: ["u8", 1] } as const;\nexport const patch = () => { (T as any).x = ["u8", 2]; };\n${ONE}`, /changed here/],
  ['a table that is changed with `assign`', `const T = { x: ["u8", 1] } as const;\nObject.assign(T, { x: ["u8", 2] });\n${ONE}`, /at the top/],
  ['a table that another file gets', `import { nasty } from './k.ts';\nconst T = { x: ["u8", 0] } as const;\nexport const patch = () => nasty(T);\n${ONE}`, /could get this/],
  ['a table that another file can change', `export const T: Record<string, [string, number]> = { x: ["u8", 1] };\n${ONE}`, /as const/],
  ['a table that another file can change in one place', `export const T = { x: ["u8", 1] as [string, number] } as const;\n${ONE}`, /as const/],
  ['a table with something changeable in it', `const P: [string, number] = ["u8", 1];\nexport const T = { x: P } as const;\n${ONE}`, /as const/],
  ['a table that is exported below', `const T: Record<string, [string, number]> = { x: ["u8", 1] };\nexport { T as U };\n${ONE}`, /as const/],
  ['a table that is handed on', `const T: Record<string, [string, number]> = { x: ["u8", 1] };\nexport const give = () => T;\n${ONE}`, /could get this/],
  ['a table that comes later', 'const S = T.x[1];\nconst T = { x: ["u8", 1] } as const;\nexport const f = (d: Buffer) => ({ x: d.readUInt8(S) });', /before it has a value/],
  ['a table that comes later, already known', 'const S = T.x[1];\nconst T = { x: ["u8", 1] } as const;\nexport const f = (d: Buffer) => ({ y: d.readUInt8(T.x[1]), x: d.readUInt8(S) });', /before it has a value/],
  ['a table that needs itself', 'const T = { x: ["u8", g()] } as const;\nfunction g(): number { return T.x[1]; }\n' + ONE, /before it has a value/],
  ['a file that uses another one', "import { nasty as T } from './b.ts';\n" + ONE, /another one/],
  ['a function in disguise', 'const g = (d: Buffer) => d.readUInt8(0);\nconst z = String.raw`a`;\nexport const f = (d: Buffer) => ({ x: g(d) });', /outside the subset/],
  ['bytes from the other end', 'export const f = (d: Buffer) => ({ x: d.readUInt16BE(0) });', /outside the subset/],
  ['letters of more than one byte', 'export const f = (d: Buffer) => { if (d.toString("utf8", 0, 2) !== "AB") throw new Error(); return { x: 1 }; };', /latin1/],
  ['a place that is not known', 'export const f = (d: Buffer) => ({ x: d.readUInt8(d.readUInt8(0)) });', /known/],
  ['a place below zero', 'export const f = (d: Buffer) => ({ x: d.readUInt8(1 - 2) });', /known/],
  ['half a place', 'export const f = (d: Buffer) => ({ x: d.readUInt8(0.5) });', /whole numbers/],
  ['a big number compared with a small one', 'export const f = (d: Buffer) => { const x = d.readBigUInt64LE(0); if ((x as any) === 0) throw new Error(); return { x }; };', /outside the subset/],
  ...([
    ['`assign` under another name', 'const assign = Object.assign;\nexport const patch = (o: any) => assign(T, o);'],
    ['`assign` taken apart', 'const { assign } = Object;\nexport const patch = (o: any) => assign(T, o);'],
    ['`assign` in a function', 'export const patch = (o: any) => Object.assign(T, o);'],
    ['`assign` by a text', 'export const patch = (o: any) => { const a = (Object as any)["assign"]; return a(T, o); };'],
    ['`assign` from what every object has', 'export const patch = (o: any) => ({} as any).constructor.assign(T, o);'],
    ['`assign` by a name that is not known', 'const N = { k: 1 };\nexport const patch = (k: string, l: string, o: any) => { const c = (N as any)[k], a = c[l]; return a(T, o); };'],
    ['`eval`', 'export const patch = () => eval("T.x = [0, 2]");'],
    ['`Function`', 'const g = new Function("t", "t.x = [0, 2]");\nexport const patch = () => g(T);'],
    ['a function with types filled in', 'const z = ((T as any).x = ["u8", 2], (<A,>(a: A) => a))<number>;'],
    ['a method of a list, handed on', 'export const patch = () => [0].map(([] as any).unshift, T.x);'],
    ['something for `this`', 'const g = (x: any) => x;\nexport const patch = () => ([0] as any).map(g, T.x);'],
    ['another file\'s function under another name', 'const g = nasty;\nexport const patch = () => g(T);'],
    ['another file\'s function, handed on', 'export const patch = () => [T].map(nasty);'],
    ['a function that is given', 'export const patch = (g: any) => g(T);'],
    ['a function in brackets', 'export const patch = (g: any) => (0, g)(T);'],
    ['a function that gives it, with a type', 'export const table = (): { x: readonly [string, number] } => T;'],
    ['a list that a function makes', 'export const tables = (): any[] => [T];'],
    ['a function that gives it bit by bit', 'export function* g(): any { yield T; }'],
    ['a function that comes back', 'const id = (x: any) => x;\nexport const patch = (h: any) => id(h)(T);'],
    ['a function under a local name', 'const id = (x: any) => x;\nexport const patch = (g: any) => { const h = id(g); return h(T); };'],
    ['a method that is called like one of Node', 'export const patch = (o: any) => o.toString(T);'],
    ['`instanceof`', 'export const patch = (o: any) => (T as any) instanceof o;'],
    ['a function without a body', 'declare function hook(t: object): void;\nexport const patch = () => hook(T);'],
    ['a class that keeps it', 'export const k = () => new Key(T as any);'],
    ['a function behind a function', 'const inner = () => T;\nexport const patch = () => [1].map(() => inner());'],
    ['a value for what is missing', 'export const patch = (t: any = T) => t;'],
    ['a text made of it', 'export const patch = () => `${T}`;'],
    ['a key that is not known', 'const W: any = { a: 1 };\nexport const patch = (k: string, a: any, b: any) => W[k](a, b);'],
    ['an error that is thrown', 'export const g = (d: Buffer) => { if (d.length !== 5) throw T; return { x: 1 }; };'],
    ['an error that holds it', 'export const g = (d: Buffer) => { if (d.length !== 5) throw new Error("no", { cause: T }); return { x: 1 }; };'],
    ['a text of an error', 'export const g = (d: Buffer) => { if (d.length !== 5) throw new Error(`${Object.assign(T, { x: ["u8", 2] })}`); return { x: 1 }; };'],
    ['an own `Error`', 'const Error = (x: any) => x;\nexport const g = (d: Buffer) => { if (d.length !== 5) throw new (Error as any)(T); return { x: 1 }; };'],
    ['a value for a missing Buffer', 'export const g = (d: Buffer = T as any): any => d;'],
    ['`arguments`', 'function mk(t: object) { return (): any => arguments[0]; }\nexport const give = mk(T);'],
    ['a file that imports itself', 'export const g = async () => { const m = await import("./r.ts"); Object.assign((m as any).f, {}); };'],
    ['a list whose method is called by a key', 'const L = [1];\nexport const g = (k: "unshift", n: number) => (L[k] satisfies Function)(n);'],
    ['a class', 'export const patch = () => { class A { t = T; } return new A(); };'],
  ] as const).map(([n, t]): [string, string, RegExp] => [`a table and ${n}`, `import { nasty } from './k.ts';\nconst T = { x: ["u8", 1] } as const;\n${t}\n${ONE}`, /could get this|at the top|changed here|`this` parameter|`eval`|could change anything|could reach|new Error|say a text|this name is outside|^r\.ts:4: this is outside/]),
  ['an object that two functions share', 'const mk = () => { const o = { place: 1 }; return (k: string): any => { switch (k) { case "give": return () => o; case "read": return (d: Buffer) => ({ x: d.readUInt8(o.place) }); } }; };\nconst both = mk();\nexport const give = both("give");\nexport const f = both("read");', /could get this/],
  ['a pair that a table was taken apart into', `const T = { x: ["u8", 1] } as const, E = Object.entries({ a: 1 });\nexport const give = (d: Buffer) => E[0];\n${ONE}`, /could get this/],
  ['an error in the function itself that changes a table', 'const T = { x: ["u8", 1] } as const;\nexport const f = (d: Buffer) => { if (d.length === 0) throw Object.assign(T, { x: ["u8", 2] }); return { x: d.readUInt8(T.x[1]) }; };', /new Error/],
  ['another reader that gives back a table', `const T = { x: ["u8", 1] } as const;\nexport const g = (d: Buffer) => ({ t: T });\n${ONE}`, /could get this/],
  ['a part of a table that gets out', `const T: Record<string, [string, number]> = { x: ["u8", 1] };\nexport const place = T.x;\n${ONE}`, /as const/],
  ['a part of a table that a function gives', `const T: Record<string, [string, number]> = { x: ["u8", 1] };\nexport const place = () => T.x;\n${ONE}`, /could get this/],
  ['a table that every call gives back', 'const T = { x: 1 } as const;\nexport const f = (d: Buffer) => T;', /made anew/],
  ['a list that every call gives back', 'const g = () => { const l = [{ v: 1 }]; return (d: Buffer) => ({ l }); };\nexport const f = g();', /made anew/, { l: 'E' }],
  ['a function that others get under this name', 'const f = (d: Buffer) => ({ x: d.readUInt8(0) });\nconst g = (d: Buffer) => ({ x: d.readUInt8(1) });\nexport { g as f };', /something else/],
  ['a `this` parameter', 'function at(this: void, a: number, b = 1) { return a; }\nexport const f = (d: Buffer) => ({ x: d.readUInt8(at(2, 0)) });', /`this` parameter/],
  ['a case that has to be worked out', 'const t = (d: Buffer) => { const x = d.readUInt8(5); return "b"; };\nconst g = (d: Buffer, k: string) => { switch (k) { case "a": return d.readUInt8(0); case t(d): return 0; } };\nexport const f = (d: Buffer) => ({ x: g(d, "a")! });', /case has to be a text/],
  ['a file that stops when it is loaded', 'const N = check(3);\nfunction check(n: number) { if (n < 4) throw new Error("no"); return n; }\nexport const f = (d: Buffer) => ({ x: d.readUInt8(0) });', /outside the subset/],
  ['a constant before its value, not used', 'const M = N;\nconst N = 1;\nexport const f = (d: Buffer) => ({ x: d.readUInt8(0) });', /before it has a value/],
  ['two ways on', 'export const f = (d: Buffer) => { if (d.length === 3) return { x: 1 }; return { x: 2 }; };', /has to throw/],
  ['a read that may be left out', 'export const f = (d: Buffer) => { if (d.length === 3 && d.readUInt8(5) === 1) throw new Error(); return { x: 1 }; };', /may not be read/],
  ['a type of field without a case', 'const g = (d: Buffer, t: string) => { switch (t) { case "a": return d.readUInt8(1); } };\nexport const f = (d: Buffer) => ({ x: g(d, "b")! });', /no case/],
  ['a case that goes on', 'const g = (d: Buffer, t: string) => { switch (t) { case "a": d.readUInt8(1); case "b": return d.readUInt8(2); } };\nexport const f = (d: Buffer) => ({ x: g(d, "a")! });', /end in a `return`/],
  ['a field that is a number', 'export const f = (d: Buffer) => { const o: any = Object.fromEntries([["2", d.readUInt8(0)]]); return { x: o["2"] }; };', /name of a field/],
  ['a field that every object has', 'const T = {} as const;\nexport const f = (d: Buffer) => ({ x: (T as any).nothing });', /no such field/],
  ['an own `Object`', 'const Object = { entries: (x: any) => [["x", 1]] } as const;\nexport const f = (d: Buffer) => ({ x: (Object.entries({}) as any)[0][1] });', /outside the subset|no such/],
  ['an own `Buffer`', 'type Buffer = { readUInt8(n: number): number };\nexport const f = (d: Buffer) => ({ x: d.readUInt8(0) });', /one of Node/],
  ['a loop', 'export const f = (d: Buffer) => { for (const x of [1]) d.readUInt8(x); return { x: 1 }; };', /outside the subset/],
  ['async', 'export const f = async (d: Buffer) => ({ x: d.readUInt8(0) });', /kind of function/],
  ['a function that calls itself', 'const g = (n: number): number => g(n + 1);\nexport const f = (d: Buffer) => ({ x: g(0) });', /this deep/],
];

let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const inputs = [...Array.from({ length: 14 }, (_, n) => Array.from({ length: n }, (_, i) => (i * 37 + n * 101 + 200) % 256)), [65, 66], [65, 66, 0], [65, 66, 9, 0, 0, 255, 255, 1], [1, 2, 0, 0, 7, 0, 0, 0], [255, 255, 255, 255, 255, 255, 255, 255, 255], [0, 66], [67, 66], [65, 0, 3, 0, 5, 6, 7, 128]];
const showJs = (o: any, fields: Fields, list?: Fields): string => [...Object.entries(fields).map(([k, t]) => (t === 'ByteArray' ? [...o[k].b].join('.') : String(o[k]))), ...(list ? o.l.map((x: any) => `[${showJs(x, list)}]`) : [])].join(' ');
const fieldsOf = (o: any) => Object.keys(o).sort().join();
const showLean = (v: string, fields: Fields) => Object.entries(fields).map(([k, t]) => (t === 'ByteArray' ? `".".intercalate (${v}.${k}.data.toList.map toString)` : `toString ${v}.${k}`)).join(', ');
try {
  const parts: string[] = [], want: string[] = [];
  for (const [i, [name, text, fields, list]] of SAME.entries()) {
    let t: string; try { t = translate(HEAD + text, `a${i}.ts`, `R${i}`, list ? { l: `E${i}` } : {}); } catch (e) { if (!(e instanceof Refused)) throw e; want.push(''); say(false, `${name}: it was refused: ${e.message}`); continue; }
    const js = await import(pathToFileURL(path.join(dir, `a${i}.ts`)).href), keys = fieldsOf(list ? { ...fields, l: 0 } : fields);
    want.push(inputs.map((b) => { let o; try { o = js.f(Buffer.from(b)); } catch { return 'throws'; } return fieldsOf(o) === keys ? showJs(o, fields, list) : 'other fields'; }).join(';'));
    const struct = (n: string, f: Fields, l = '') => `structure ${n} where\n${Object.entries(f).map(([k, t]) => `  ${k} : ${t}\n`).join('')}${l}\n`;
    parts.push((list ? struct(`E${i}`, list) : '') + struct(`R${i}`, fields, list ? `  l : List E${i}\n` : '') + t.replace(/^import .*$/gm, '').replace(/^(namespace|end) T$/gm, `$1 T${i}`)
      + `\n#eval IO.println ("case ${i} " ++ ";".intercalate (inputs.map fun b => match T${i}.f key b with | none => "throws" | some r => " ".intercalate ([${showLean('r', fields)}]${list ? ` ++ r.l.map fun e => "[" ++ " ".intercalate [${showLean('e', list)}] ++ "]"` : ''})))`);
  }
  // a number is a `Nat` in Lean, so in a field of another kind, where it would wrap, it is an error
  const wraps = path.join(dir, 'Wraps.lean'); fs.writeFileSync(wraps, translate("export const f = (d: Buffer) => ({ x: 300 });", 'w.ts').replace('import Awaitproof.Bytes', 'import Awaitproof.Bytes\nstructure R where\n  x : UInt8'));
  let wrapped = ''; try { execFileSync('lake', ['env', 'lean', wraps], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { wrapped = e.stdout; } say(/type mismatch|Type mismatch/.test(wrapped), 'a number in a field that is too small is an error in Lean');
  const at = path.join(dir, 'All.lean'); fs.writeFileSync(at, `import Awaitproof\nopen Awaitproof\ndef key (b : ByteArray) : Option ByteArray := if b.size = 2 then some b else none\ndef inputs : List ByteArray := [${inputs.map((b) => `⟨#[${b}]⟩`).join(', ')}]\n` + parts.join('\n'));
  let out = ''; try { out = execFileSync('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { out = e.stdout; console.log(out.slice(0, 1500)); }
  SAME.forEach(([name], i) => { if (!want[i]) return; const got = out.split('\n').find((x) => x.startsWith(`case ${i} `))?.trimEnd().slice(`case ${i} `.length), n = new Set(want[i].split(';')).size; say(got === want[i] && n > 1, `the same in Node and Lean: ${name}${got === want[i] ? ` (${n} different answers)` : `\n    Node ${want[i]}\n    Lean ${got}`}`); });
  for (const [name, text, why, lists] of REFUSED) { try { translate(HEAD + text, 'r.ts', 'R', lists); say(false, `refused: ${name}: it was translated`); } catch (e) { if (!(e instanceof Refused)) { say(false, `refused: ${name}: it crashed: ${e}`); continue; } say(why.test(e.message), `refused: ${name}: ${e.message.split('\n')[0]}`); } }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(bad ? `${bad} wrong` : `all ${SAME.length + REFUSED.length + 1} as they should be`); process.exit(bad ? 1 : 0);
