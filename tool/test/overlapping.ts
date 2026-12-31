// What `tool/overlapping.ts` makes of names: small programs whose translation has to be right, and to be Lean, and programs
// that it has to refuse. Each has a store that can be added to, and is made by `make` in `a.ts`.
//   node tool/test/overlapping.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), config = path.join(dir, 'c.json');
execFileSync('lake', ['build'], { cwd: lean, stdio: 'ignore' }); // what the tests import
const SETTINGS = { root: '.', files: ['a.ts', 'b.ts'], wholeProgram: ['.'], entry: { file: 'a.ts', function: 'make' }, namespace: 'T', out: 'x.lean', import: 'Awaitproof', types: {}, options: { o: [] }, effects: { 'o.store.add': 'add', 'o.store.now': 'now' }, guarded: {}, owner: [], paid: {}, runsOnce: {}, known: {}, quiet: [] };
// `top` stands at the top of a.ts, `inside` in `make`, `call` in what `make` gives back
type Program = { top?: string; inside?: string; call: string; b?: string; settings?: object; strict?: boolean };
const run = ({ top = '', inside = '', call, b = 'export {};', settings = {}, strict = true }: Program) => {
  fs.writeFileSync(path.join(dir, 'tsconfig.json'), JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'ES2022', moduleResolution: 'bundler', strict, noEmit: true, types: [] } }));
  fs.writeFileSync(config, JSON.stringify({ ...SETTINGS, ...settings }));
  fs.writeFileSync(path.join(dir, 'b.ts'), b);
  fs.writeFileSync(path.join(dir, 'a.ts'), `${top}\nexport interface Store { add(n: number, note?: unknown): Promise<void>; now(n: number): void }\nexport function make(o: { store: Store }) {\n${inside}\n  return async (x: number) => { ${call} };\n}\n`);
  return translate(config).lean;
};
const PLUS = "import { plus } from './b';\n", B = 'const LIMIT = 10;\nexport const plus = (x: number) => x + LIMIT;';
const G = '  const g = async (n: number) => { await o.store.add(n); };';
const ONLY_FIRST = { effectArgs: { 'o.store.add': [0] } };
const OPERATOR = (e: string) => `  const g = async (b: bigint, n: number, t: string, d: Date | null) => { try { ${e}; await o.store.add(2); } catch { await o.store.add(1); } };`;
const READS = (e: string) => `  const get = { get a(): number { throw new Error(); } }, list = [1, 2];\n  const g = async (any: any, m: { a: number } | null) => { try { ${e}; await o.store.add(2); } catch { await o.store.add(1); } };`;
const KNOWN = { known: { pick: { lean: 'add2', type: 'Rat', fields: {} }, later: { lean: 'add2', type: 'Rat', fields: {} } } };
const ASK = { top: 'interface Store { take(n: number): Promise<boolean>; owner(): string }', settings: { effects: { 'o.store.add': 'add', 'o.store.now': 'now', 'o.store.take': 'take', 'o.store.owner': 'owner' } } };
const LATER = 'declare function later(...a: unknown[]): Promise<number>;';
const RIGHT: [string, Program, RegExp[]][] = [
  ['a constant from another file', { top: PLUS + 'const MINE = 5;', call: 'await o.store.add(plus(MINE));', b: B }, [/def LIMIT : Rat := \(10 : Rat\)/, /def MINE : Rat := \(5 : Rat\)/, /add \(plus MINE\)/]],
  ['one constant, used twice', { top: 'const LIMIT = 5;', call: 'await o.store.add(LIMIT); await o.store.add(LIMIT);' }, [/^(?![^]*def LIMIT[^]*def LIMIT)[^]*def LIMIT/]],
  ['the fields of an object', { top: 'const R = { fee: 5, more: (x: number) => x + 1 };\nconst twice = R.fee * 2;', call: 'await o.store.add(R.more(R.fee));' }, [/def R\.fee : Rat := \(5 : Rat\)/, /R\.more R\.fee/]],
  ['a variable called v1', { inside: '  const g = async (v1: number) => { await o.store.add(v1); };', call: 'await g(3);' }, [/\(v1 : Rat\)[^]*add v1/]],
  ['a variable called decide', { inside: '  const g = async (decide: boolean, k: number) => { if (!decide) await o.store.add(k); };', call: 'await g(true, 3);' }, [/\(decide_ : Bool\)/]],
  ['a variable with the name of a constant', { top: "import { k as big } from './b';", inside: '  const g = async (k: number) => { await o.store.add(k * 100 + big); };', call: 'await g(3);', b: 'export const k = 7;' }, [/def big : Rat := \(7 : Rat\)/, /add \(\(k2 \* \(100 : Rat\)\) \+ big\)/]],
  ['a constant in the handler itself', { call: 'const n = 3; await o.store.add(n); const x2 = x; await o.store.add(x2);' }, [/let x ← Prog\.anyOf Rat\s+let n := \(3 : Rat\)\s+let _ ← add n\s+let x2 := x\s+let _ ← add x2/]],
  ['a handler that gives back a text', { call: "if (x > 3) return 'too much'; await o.store.add(2); return 'ok';" }, [/if \(x > \(3 : Rat\)\) then Prog\.anyOf Val\s+else \(do\s+let _ ← add \(2 : Rat\)\s+Prog\.anyOf Val\)/]],
  ['a handler that gives back what the store does, or a text', { call: "return x > 3 ? 'too much' : o.store.add(2);" }, [/then Prog\.anyOf Val\s+else \(do\s+let _ ← add \(2 : Rat\)\s+Prog\.anyOf Val\)/]],
  ['a handler that gives back what a function does', { inside: G, call: 'return g(3);' }, [/← Prog\.join \(g o \(3 : Rat\)\)\s+Prog\.anyOf Val/]],
  ['a call that is awaited', { inside: G, call: 'await g(3);' }, [/Prog\.join \(g o \(3 : Rat\)\)/]],
  ['a promise that is given back in `try`, with `await`', { inside: G + '\n  const t = async (n: number) => { try { return await g(n); } catch { await o.store.add(1); } };', call: 'await t(3);' }, [/Prog\.catch_ \(Prog\.join \(g o n\)\)/]],
  ['a promise that is given back, outside of `try`', { inside: G + '\n  const t = (n: number) => g(n + 1);', call: 'await t(3);' }, [/Prog\.join \(t o/]],
  ['a call without a promise', { inside: '  const q = (n: number) => { o.store.now(n); };', call: 'q(3); o.store.now(4);' }, [/\bq o \(3 : Rat\)[^]*\bnow \(4 : Rat\)/, /^(?![^]*Prog\.join)/]],
  // others can run at every `await`, also when there is nothing to wait for
  ['`await` without a promise', { inside: '  const q = (n: number) => { o.store.now(n); };', call: 'await q(3); await o.store.now(4);' }, [/Prog\.join \(q o \(3 : Rat\)\)/, /Prog\.join \(now \(4 : Rat\)\)/]],
  // an argument is worked out before the call, also when the function doesn't use it
  ['an argument that is not used, and can throw', { inside: '  const g = async (note: unknown) => { await o.store.add(2); };', call: "try { await g(JSON.parse('')); } catch { await o.store.add(1); }" }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← Prog\.join \(g o\)/]],
  ['an argument that is not used, and waits', { inside: '  const g = async (note: unknown) => { await o.store.add(2); };', call: 'await g(await null);' }, [/let _ ← Prog\.awaitAny Unit\s+let _ ← Prog\.join \(g o\)/]],
  ['a field that is not used, and can throw', { inside: '  const g = async ({ n }: { n: number; note: unknown }) => { await o.store.add(n); };', call: "await g({ n: 2, note: JSON.parse('') });" }, [/let _ ← Prog\.run Unit\s+let _ ← Prog\.join \(g o \(2 : Rat\)\)/]],
  ['an argument that is not used, and can\'t throw', { inside: '  const g = async (note: unknown) => { await o.store.add(2); };', call: "await g('text');" }, [/^(?![^]*← Prog\.(run|awaitAny))[^]*Prog\.join \(g o\)/]],
  ['an argument that the settings leave out, and can throw', { settings: ONLY_FIRST, call: "try { await o.store.add(2, JSON.parse('')); } catch { await o.store.add(1); }" }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← add \(2 : Rat\)/]],
  ['an argument that the settings leave out, and waits', { settings: ONLY_FIRST, call: 'await o.store.add(2, await null);' }, [/let _ ← Prog\.awaitAny Unit\s+let _ ← add \(2 : Rat\)/]],
  ['an argument that the settings leave out, and can\'t throw', { settings: ONLY_FIRST, call: "await o.store.add(2, 'text');" }, [/^(?![^]*← Prog\.(run|awaitAny))[^]*← add \(2 : Rat\)/]],
  // `b` is a bigint, `n` a number, `t` a text, `d` a date or nothing: what can go wrong in an operator, and what can't
  ...['1n / b', '1n % b', 'b / 0n', '2n ** b', '1n << b', '1n >> b', 'b /= b', '-(1n / b)', 'd! > d!', '`${d}` + d', 'd == n', 't in d!', 'd instanceof Date'].map((e): [string, Program, RegExp[]] =>
    [`\`${e}\` can throw`, { inside: OPERATOR(e), call: 'await g(1n, 2, \'\', null);' }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← add \(2 : Rat\)/]]),
  ...['b * 2n + 1n > b', 'b / 1_000n', 'b % 2n', '10n ** 18n', 'b << 3n', '-b', 'b > n', 't + b', 'n / 0', 'n % n', 'n ** -1', 'n >>> 1', 'd == null', 'd === d', 'd || t', '!d', 'b === 0n && t'].map((e): [string, Program, RegExp[]] =>
    [`\`${e}\` can't throw`, { inside: OPERATOR(e), call: 'await g(1n, 2, \'\', null);' }, [/^(?![^]*← Prog\.(run|awaitAny))[^]*catch_ \(\(?do\s+let _ ← add \(2 : Rat\)/]]),
  // `any` is anything, `m` an object or nothing: what is read from nothing, or taken apart, can throw
  ...['m!.a', '(any as { a: number }).a', 'const { a } = any', 'const { a } = m!', 'const { a: { b } } = { a: any }', "const { a = JSON.parse('') } = m ?? { a: 1 }", 'const [a] = any', 'any.a', 'get.a'].map((e): [string, Program, RegExp[]] =>
    [`\`${e}\` can throw`, { inside: READS(e), call: 'await g(null, null);' }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← add \(2 : Rat\)/]]),
  ...['m?.a', 'const { a } = m ?? { a: 1 }', 'const [a] = list', 'if (m) m.a'].map((e): [string, Program, RegExp[]] =>
    [`\`${e}\` can't throw`, { inside: READS(e), call: 'await g(null, null);' }, [/^(?![^]*← Prog\.(run|awaitAny))[^]*catch_ \(\(?do\s+let _ ← add \(2 : Rat\)/]]),
  ['a parameter that is taken apart, and could be nothing', { inside: '  const g = async ({ n }: { n: number }) => { await o.store.add(2); };\n  const t = async (any: any) => { try { await g(any); } catch { await o.store.add(1); } };', call: 'await t(null);' }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← Prog\.join \(g o\)/]],
  ['an error that is taken apart, and could be nothing', { inside: '  const t = async () => { try { await o.store.add(2); } catch ({ a }: any) { await o.store.add(1); } };', call: 'await t();' }, [/fun _ => \(do\s+let _ ← Prog\.run Unit\s+let _ ← add \(1 : Rat\)/]],
  ['a field of an error, which could be nothing', { inside: '  const t = async () => { try { await o.store.add(2); } catch (e) { if ((e as { status?: number }).status === 1) return; await o.store.add(1); } };', call: 'await t();' }, [/fun e => \(do\s+let \S+ ← Prog\.run /]],
  ['a known call with an argument that can throw', { top: 'declare function pick(s: unknown): number;', settings: KNOWN, inside: "  const t = async () => { try { const n = pick(JSON.parse('')); await o.store.add(n); } catch { await o.store.add(1); } };", call: 'await t();' }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let n ← add2/]],
  ['a known call with an argument that waits', { top: 'declare function pick(s: unknown): number;', settings: KNOWN, inside: '  const t = async () => { const n = pick(await null); await o.store.add(n); };', call: 'await t();' }, [/let _ ← Prog\.awaitAny Unit\s+let n ← add2/]],
  ['a known call that is awaited', { top: LATER, settings: KNOWN, inside: '  const t = async () => { const n = await later(5); await o.store.add(n); };', call: 'await t();' }, [/let n ← Prog\.join \(add2\)\s+let _ ← add n/]],
  ['a known call that is given back', { top: LATER, settings: KNOWN, inside: '  const t = async () => { await o.store.add(1); return later(5); };', call: 'await t();' }, [/def t \(o : Options\) : P Rat := do\s+let _ ← add \(1 : Rat\)\s+Prog\.join \(add2\)/]],
  ['a known call whose promise is awaited later', { top: LATER, settings: KNOWN, inside: '  const t = async () => { const p = later(5); const n = await p; await o.store.add(n); };', call: 'await t();' }, [/^(?![^]*add2)[^]*let n ← Prog\.awaitAny Rat\s+let _ ← add n/]],
  ['a known call that is told its argument', { top: LATER, settings: { known: { later: { lean: 'twice', type: 'Rat', fields: {}, args: [1] } } }, inside: "  const t = async (n: number) => { const m = await later(JSON.parse(''), n); await o.store.add(m); };", call: 'await t(3);' }, [/let _ ← Prog\.run Unit\s+let m ← Prog\.join \(twice n\)\s+let _ ← add m/]],
  ['an object from a known call, through functions', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket>;', settings: { known: { find: { lean: 'ticket', type: 'Ticket', fields: { n: 'Rat' } } } }, inside: '  const g = async (t: Ticket) => { await o.store.add(t.n); };\n  const t = async () => { await o.store.add(1); return find(); };', call: 'const s = await t(); await g(s);' }, [/def t \(o : Options\) : P Ticket/, /def g \(o : Options\) \(t2? : Ticket\) : P Unit := do\s+let _ ← add t2?\.n/]],
  ['a test on a known value', { top: LATER, settings: KNOWN, inside: '  const t = async () => { const n = await later(5); if (!n) return; await o.store.add(n); };', call: 'await t();' }, [/if \(¬ \(n ≠ 0\)\) then \.ret \(\)\s+else \(do\s+let _ ← add n/]],
  ['a test on a known call itself', { top: LATER, settings: KNOWN, inside: '  const t = async () => { if ((await later(5)) > 3) throw new Error(); await o.store.add(1); };', call: 'await t();' }, [/let (\S+) ← Prog\.join \(add2\)\s+if \(\1 > \(3 : Rat\)\) then \(Prog\.anyOf Err\)\.bind \.throw/]],
  ['a known object that can be missing', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const t = async () => { const s = await find(); if (!s) return; await o.store.add(s.n); };', call: 'await t();' }, [/if \(¬ \(s\.isSome = true\)\) then \.ret \(\)/, /\.map \(·\.n\)\)\.getD 0\)/]],
  ['the same, compared with null', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const g = async (t: Ticket) => { await o.store.add(t.n); };\n  const t = async () => { const s = await find(); if (s === null) return; await g(s); };', call: 'await t();' }, [/if \(s\.isNone = true\) then \.ret \(\)\s+else \(do\s+let _ ← Prog\.join \(g o s\)/, /def g \(o : Options\) \(t2? : Option Ticket\)/, /\.map \(·\.n\)\)\.getD 0\)/]],
  ['the same, compared with undefined, which it never is', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const t = async () => { const s = await find(); if (s === undefined) return; await o.store.add(1); };', call: 'await t();' }, [/let (\S+) ← Prog\.anyOf Bool\s+if \(\1 = true\) then \.ret \(\)/]],
  ['the same, with `?.`', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const t = async () => { const s = await find(); if (s?.n === 3) return; const m = s?.n ?? 7; await o.store.add(m); };', call: 'await t();' }, [/let m := \(\(s\.map \(·\.n\)\)\.getD \(7 : Rat\)\)/]],
  ['the same, taken apart after the test', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const t = async () => { const s = await find(); if (!s) return; const { n } = s; if (n > 3) return; await o.store.add(n); };', call: 'await t();' }, [/let n := \(\(s\.map \(·\.n\)\)\.getD 0\)\s+if \(n > \(3 : Rat\)\) then/]],
  ['the same, tested in a function that is given it', { top: 'interface Ticket { n: number }\ndeclare function find(): Promise<Ticket | null>;', settings: { known: { find: { lean: 'maybe', type: 'Option Ticket', fields: { n: 'Rat' } } } }, inside: '  const g = async (s: Ticket | null) => { if (!s) return; await o.store.add(s.n); };', call: 'await g(await find());' }, [/def g \(o : Options\) \(s : Option Ticket\) : P Unit := do\s+if \(¬ \(s\.isSome = true\)\) then/, /let (\S+) ← Prog\.join \(maybe\)\s+let _ ← Prog\.join \(g o \1\)/]],
  ['a known text that can be missing', { top: 'declare function name(): string | undefined;', settings: { known: { name: { lean: 'text', type: 'Option String', fields: {} } } }, inside: '  const t = async () => { const s = name(); if (!s) return; await o.store.add(1); };', call: 'await t();' }, [/if \(¬ \(s\.getD "" ≠ ""\)\) then/]],
  ['a test that can\'t be written', { top: 'interface Ticket { n: number }\ndeclare function find(): Ticket;', settings: { known: { find: { lean: 'ticket', type: 'Ticket', fields: {} } } }, inside: '  const t = async () => { const s = find(); if (!s) return; await o.store.add(1); };', call: 'await t();' }, [/let (\S+) ← Prog\.anyOf Bool\s+if \(¬ \(\1 = true\)\) then/]],
  ['a loop that tries again', { inside: '  const t = async () => { let i = 0; while (i < 3) { try { await o.store.add(1); return; } catch { i++; } } };', call: 'await t();' }, [/Prog\.orElse \([^]*Prog\.loop \(α := Unit\)[^]*Prog\.catch_ \(\(do\s+let _ ← add \(1 : Rat\)\s+\.ret \(\.done \(\)\)/]],
  ['a loop over a list', { inside: '  const t = async () => { for (const n of [1, 2]) await o.store.add(n); };', call: 'await t();' }, [/Prog\.loop \(α := Unit\) \(\(do\s+let n ← Prog\.anyOf Rat\s+let _ ← add n\s+\.ret \.next\)\)/]],
  ['a loop over something that may not be a list', { top: 'declare function many(): Iterable<number>;', inside: '  const t = async () => { for (const n of many()) await o.store.add(n); };', call: 'await t();' }, [/← Prog\.run Unit\s+let _ ← \(do\s+Prog\.loop \(α := Unit\) \(\(do\s+let _ ← Prog\.run Unit\s+let n ← Prog\.anyOf Rat/]],
  ['a loop over objects that are taken apart', { inside: '  const t = async () => { const l: { n: number }[] = []; for (const { n } of l) await o.store.add(n); };', call: 'await t();' }, [/Prog\.loop \(α := Unit\) \(\(do\s+let _ ← Prog\.run Unit\s+let n ← Prog\.anyOf Rat\s+let _ ← add n/]],
  ['`continue`, and what comes after it', { inside: '  const t = async () => { for (let i = 0; i < 9; i++) { if (i > 3) { if (i > 5) continue; await o.store.add(1); } await o.store.add(2); } };', call: 'await t();' }, [/then \.ret \.next\s+else \(do\s+let _ ← add \(1 : Rat\)\s+let _ ← add \(2 : Rat\)\s+\.ret \.next\)\)\s+else \(do\s+let _ ← add \(2 : Rat\)/]],
  ['what a loop does between two rounds, which can throw', { top: 'declare function step(): void;', inside: '  const t = async () => { for (let i = 0; i < 9; step()) await o.store.add(1); };', call: 'await t();' }, [/Prog\.loop \(α := Unit\) \(\(do\s+let _ ← Prog\.run Unit\s+let (\S+) ← Prog\.anyOf Bool\s+if \(\1 = true\)/]],
  ['a test on a known value in a loop', { top: LATER, settings: KNOWN, inside: '  const t = async () => { while ((await later(1)) > 3) await o.store.add(1); };', call: 'await t();' }, [/Prog\.loop \(α := Unit\) \(\(do\s+let (\S+) ← Prog\.join \(add2\)\s+if \(\1 > \(3 : Rat\)\) then/]],
  ['a loop that ends with a test', { top: 'declare function more(): boolean;', inside: '  const t = async () => { do { await o.store.add(1); } while (more()); await o.store.add(2); };', call: 'await t();' }, [/Prog\.loop \(α := Unit\) \(\(do\s+let _ ← Prog\.run Unit\s+let (\S+) ← Prog\.anyOf Bool\s+if \(\1 = true\)[^]*add \(1 : Rat\)[^]*let _ ← add \(2 : Rat\)/]],
  ['a loop without an end, in a function that gives a number', { inside: '  const t = async (): Promise<number> => { for (;;) { try { await o.store.add(1); return 5; } catch { } } };', call: 'await t();' }, [/Prog\.loop \(α := Rat\)[^]*Prog\.anyOf Rat/]],
  ['a loop in a loop', { inside: '  const t = async () => { for (const a of [1, 2]) { for (const b of [3]) { if (b > a) break; await o.store.add(b); } await o.store.add(a); } };', call: 'await t();' }, [/Prog\.loop[^]*let a ← Prog\.anyOf Rat[^]*Prog\.loop[^]*let b ← Prog\.anyOf Rat[^]*add b[^]*add a/]],
  ['a guarded call that answers yes or no', { ...ASK, inside: '  const t = async () => { if (!(await o.store.take(3))) return; await o.store.add(1); };', call: 'await t();' }, [/let (\S+) ← take \(3 : Rat\)\s+if \(¬ \(\1 = true\)\) then \.ret \(\)\s+else \(do\s+let _ ← add/]],
  ['the same, with a name', { ...ASK, call: 'const free = await o.store.take(3); if (free) await o.store.add(1);' }, [/let free ← take \(3 : Rat\)\s+if \(free = true\) then/]],
  ['a guarded call that gives a text', { ...ASK, call: "const who = o.store.owner(); if (who === 'me') await o.store.add(1);" }, [/let who ← owner\s+if \(who = "me"\) then/]],
  ['what a request asks for, used twice', { call: 'if (x > 5) return; await o.store.add(x); await o.store.add(x);' }, [/let x ← Prog\.anyOf Rat\s+if \(x > \(5 : Rat\)\) then \.ret Val\.undefined\s+else \(do\s+let _ ← add x\s+let _ ← add x/]],
  ['what a request asks for, when the code changes it', { call: 'if (x > 5) x = 5; await o.store.add(x); await o.store.add(x);' }, [/^(?![^]*let x )[^]*let (\S+) ← Prog\.anyOf Rat\s+let _ ← add \1\s+let (\S+) ← Prog\.anyOf Rat\s+let _ ← add \2/]],
  ['a value out of what a request asks for', { call: 'const q = { n: x }, { n } = q; if (n <= 0) return; await o.store.add(n);' }, [/let n ← Prog\.anyOf Rat\s+if \(n ≤ \(0 : Rat\)\) then \.ret Val\.undefined\s+else \(do\s+let _ ← add n/]],
  ['a field of something that could change', { inside: 'const g = async (q: { n: number }) => { if (q.n > 5) return; await o.store.add(q.n); };', call: 'await g({ n: x });' }, [/^(?![^]*add q)[^]*let (\S+) ← Prog\.anyOf Rat\s+let _ ← add \1/]],
  ['a test on a parameter', { inside: '  const g = async (n: number) => { if (n <= 0) return; await o.store.add(n); };', call: 'await g(x);' }, [/def g \(o : Options\) \(n : Rat\) : P Unit := do\s+if \(n ≤ \(0 : Rat\)\) then \.ret \(\)/, /let x ← Prog\.anyOf Rat\s+let _ ← Prog\.join \(g o x\)/]],
  ['one argument too many, which can throw', { top: 'const more = (n: number) => n + 1;', inside: "  const t = async () => { try { await o.store.add((more as (...a: unknown[]) => number)(1, JSON.parse(''))); } catch { await o.store.add(1); } };", call: 'await t();' }, [/catch_ \(\(?do\s+let \S+ ← Prog\.run /]],
  ['an argument for a function that is given', { inside: "  const twice = async (job: () => Promise<void>) => { try { await (job as any)(JSON.parse('')); } catch { await o.store.add(1); } };", call: 'await twice(() => o.store.add(2));' }, [/catch_ \(\(?do\s+let _ ← Prog\.run Unit\s+let _ ← Prog\.join \(?job/]],
  ['a promise from before that is given back', { top: 'declare function load(): Promise<number>;', inside: '  const t = async () => { await o.store.add(2); const p = load(); return p; };', call: 'await t();' }, [/← add \(2 : Rat\)\s+Prog\.awaitAny Rat/]],
  ['one of two promises from before, or a number', { top: 'declare function load(): Promise<number>;', inside: '  const t = async (n: number) => { const p = load(); await o.store.add(2); return n > 1 ? p : 3; };', call: 'await t(3);' }, [/← add \(2 : Rat\)\s+Prog\.awaitAny Rat/]],
  ['`throw` that waits first', { inside: '  const t = async () => { try { await o.store.add(2); throw await null; } catch { await o.store.add(1); } };', call: 'await t();' }, [/let _ ← Prog\.awaitAny Unit\s+\(Prog\.anyOf Err\)\.bind \.throw/]],
];
const NO_AWAIT = /needs an `await` right here/;
const REFUSED: [string, Program, RegExp][] = [
  ['a label', { inside: '  const t = async () => { a: for (;;) { await o.store.add(1); break a; } };', call: 'await t();' }, /outside the subset/],
  ['`continue` with a label', { inside: '  const t = async () => { a: for (const x of [1]) { for (;;) { await o.store.add(x); continue a; } } };', call: 'await t();' }, /outside the subset/],
  ['`for await`', { inside: '  const t = async () => { for await (const n of [1]) await o.store.add(n); };', call: 'await t();' }, /outside the subset/],
  ['`for` over the names in an object', { inside: '  const t = async () => { for (const k in { a: 1 }) await o.store.add(1); };', call: 'await t();' }, /outside the subset/],
  ['`continue` in a `try` that something follows', { inside: '  const t = async () => { for (const n of [1]) { try { if (n > 0) continue; } catch { } await o.store.add(n); } };', call: 'await t();' }, /that something follows/],
  ['the store between two rounds', { inside: '  const t = async () => { for (let i = 0; i < 9; await o.store.add(1)) i++; };', call: 'await t();' }, /this part of a loop/],
  ['the store in the test at the end of a loop', { inside: '  const t = async () => { do { } while ((await o.store.add(1)) === undefined); };', call: 'await t();' }, /this part of a loop/],
  ['`await` where a loop takes something apart', { top: 'declare function later(): Promise<number>;', inside: '  const t = async () => { const l: { n?: number }[] = []; for (const { n = await later() } of l) await o.store.add(n); };', call: 'await t();' }, /this loop is outside/],
  ['what holds the store, in an object', { call: 'const all = { o }; await all.o.store.add(1);' }, /handed on|passed on whole/],
  ['what holds the store, in an object under another name', { call: 'const all = { it: o }; await all.it.store.add(1);' }, /handed on|passed on whole/],
  ['the store, in an object', { call: 'const all = { it: o.store }; await all.it.add(1);' }, /handed on/],
  ['a call that is not awaited', { inside: G, call: 'g(3); await o.store.add(1);' }, NO_AWAIT],
  ['the store itself, not awaited', { call: 'o.store.add(3); await o.store.add(1);' }, NO_AWAIT],
  ['a promise that is awaited later', { inside: G, call: 'const p = g(3); await o.store.add(1); await p;' }, NO_AWAIT],
  ['a promise in a test', { inside: G, call: 'if (g(3)) await o.store.add(1);' }, NO_AWAIT],
  ['a promise that its type hides', { inside: '  const g: (n: number) => void = async (n) => { await o.store.add(n); };', call: 'g(3); await o.store.add(1);' }, NO_AWAIT],
  ['a promise in a function that is given', { inside: '  const twice = async (job: () => Promise<void>) => { job(); await o.store.add(2); };', call: 'await twice(() => o.store.add(1));' }, NO_AWAIT],
  ['a promise that is thrown away', { inside: G, call: 'void g(3); await o.store.add(1);' }, /outside the subset/],
  ['a promise that is given back in `try`', { inside: G + '\n  const t = async (n: number) => { try { return g(n); } catch { await o.store.add(1); } };', call: 'await t(3);' }, /write `return await`/],
  ['a promise that is given back in `try`, or another', { inside: G + '\n  const t = async (n: number) => { try { return n > 1 ? g(n) : await g(2); } catch { await o.store.add(1); } };', call: 'await t(3);' }, /write `return await`/],
  ['code in a text', { call: "eval('o.store.now(1)'); await o.store.add(1);" }, /only a text/],
  ['code in a text, under another name', { call: "const run = globalThis.eval; run('1'); await o.store.add(1);" }, /only a text/],
  ['code in a text, as a function', { call: "new Function('return 1')(); await o.store.add(1);" }, /only a text/],
  ['spread arguments, before one that is used', { inside: '  const g = async (a: unknown, n: number, c?: unknown) => { await o.store.add(n); };\n  const two: [number, number] = [7, 8];', call: 'await g(...two, 5);' }, /spread arguments/],
  ['spread arguments for the store', { inside: '  const two: [number, number] = [7, 8];', call: 'await o.store.add(...two);' }, /spread arguments/],
  ['a project where `null` is not in the types', { strict: false, call: 'await o.store.add(1);' }, /strictNullChecks/],
  ['a known call without the argument that the settings want', { top: LATER, settings: { known: { later: { lean: 'twice', type: 'Rat', fields: {}, args: [1] } } }, inside: '  const t = async () => { const m = await later(1); await o.store.add(m); };', call: 'await t();' }, /argument that is missing/],
  ['two constants with one name', { top: PLUS + 'const LIMIT = 5;', call: 'await o.store.add(plus(LIMIT));', b: B }, /two things are called LIMIT/],
  ['two objects with one name', { top: PLUS + 'const R = { fee: 5 };', call: 'await o.store.add(plus(R.fee));', b: 'const R = { fee: 10 };\nexport const plus = (x: number) => x + R.fee;' }, /two things are called R\.fee/],
  ['two functions with one name', { top: PLUS + 'const more = (x: number) => x + 1;', call: 'await o.store.add(plus(more(1)));', b: 'const more = (x: number) => x + 2;\nexport const plus = (x: number) => more(x);' }, /two things are called more/],
  ['a function that is replaced', { top: 'function more(x: number) { return x + 1; }\n[more] = [(x: number) => x + 2];', call: 'await o.store.add(more(1));' }, /changed after it is made/],
  ['an object that changes itself', { top: 'const R = { fee: 5, set(n: number) { this.fee = n; } };\nR.set(6);', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that a function changes as `this`', { top: 'function put(this: any, n: number) { this.fee = n; }\nconst R = { fee: 5, set: put };\nR.set(6);', call: 'await o.store.add(R.fee);' }, /could be changed here|`this` parameter/],
  ['a part of an object that gets out', { top: 'const R = { fee: { day: 5 } };\nexport const part = R.fee;', call: 'await o.store.add(R.fee.day);' }, /could be changed here/],
  ['a `this` parameter', { inside: '  const g = async (n: number) => { await o.store.add(n); };', top: 'function more(this: void, x: number, y: number) { return x - y; }', call: 'await g(more(3, 1));' }, /`this` parameter/],
  ['an object that is changed', { top: 'const R = { fee: 5 };\nR.fee = 6;', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that is counted up', { top: 'const R = { fee: 5 };\nR.fee++;', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that is changed by a library', { top: 'const R = { fee: 5 };\nObject.assign(R, { fee: 6 });', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that is changed under another name', { top: 'const R = { fee: 5 }, S = R;\nS.fee = 6;', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that is changed in a list', { top: 'const R = { fee: 5 };\n[R.fee] = [6];', call: 'await o.store.add(R.fee);' }, /could be changed here/],
  ['an object that is changed where it comes from', { top: "import { R } from './b';", call: 'await o.store.add(R.fee);', b: 'export const R = { fee: 5 };\nR.fee = 6;' }, /could be changed here/],
  ['an object that is changed through its file', { top: PLUS + "import * as b from './b';\nb.R.fee = 6;", call: 'await o.store.add(plus(1));', b: 'export const R = { fee: 5 };\nexport const plus = (x: number) => x + R.fee;' }, /could be changed here/],
  ['a field that is there twice', { top: 'const R = { fee: 5, fee: 6 };', call: 'await o.store.add(R.fee);' }, /there twice/],
  ['a field that another object replaces', { top: 'const R = { fee: 5, ...{ fee: 6 } };', call: 'await o.store.add(R.fee);' }, /outside the subset/],
  ['a function in an object that is changed', { top: 'const R = { fee: (x: number) => x + 1 };\nR.fee = (x: number) => x;', call: 'await o.store.add(R.fee(2));' }, /could be changed here/],
];
let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
try {
  const all: string[] = [];
  RIGHT.forEach(([name, p, has], i) => { try { const t = run(p), miss = has.find((h) => !h.test(t)); say(!miss, `right: ${name}${miss ? `: no ${miss} in\n${t}` : ''}`); all.push(t.replace(/^import .*$/gm, '').replace(/^(namespace|end) T$/gm, `$1 T${i}`)); } catch (e) { if (!(e instanceof Refused)) throw e; say(false, `right: ${name}: it was refused: ${e.message}`); } });
  const at = path.join(dir, 'All.lean'); fs.writeFileSync(at, `import Awaitproof\nstructure Options where\ninductive Val where | undefined\nabbrev P (α : Type) := Awaitproof.Prog Unit Unit α\ndef add (_ : Rat) : P Unit := .ret ()\ndef now (_ : Rat) : P Unit := .ret ()\ndef add2 : P Rat := .ret 2\ndef twice (n : Rat) : P Rat := .ret (2 * n)\nstructure Ticket where n : Rat\ndef ticket : P Ticket := .ret ⟨3⟩\ndef maybe : P (Option Ticket) := .ret none\ndef text : P (Option String) := .ret none\ndef take (_ : Rat) : P Bool := .ret true\ndef owner : P String := .ret "me"\nabbrev Err := Unit\n${all.join('\n')}`);
  try { execFileSync('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8' }); say(true, `Lean accepts all ${all.length}`); } catch (e: any) { say(false, 'Lean accepts them: ' + String(e.stdout).slice(0, 900)); }
  for (const [name, p, why] of REFUSED) { try { say(false, `refused: ${name}: it was translated:\n${run(p)}`); } catch (e) { if (!(e instanceof Refused)) throw e; say(why.test(e.message), `refused: ${name}: ${e.message.split('\n')[0]}`); } }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(bad ? `${bad} wrong` : `all ${RIGHT.length + 1 + REFUSED.length} as they should be`); process.exit(bad ? 1 : 0);
