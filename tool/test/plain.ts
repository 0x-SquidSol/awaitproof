// Functions that handle a request themselves, with a store that every file can import: `tool/overlapping.ts` has to find everybody who uses it, also
// under another name. Each case says what has to come out: proved, open (Lean has no proof) or refused, or what the refusal says.
//   node tool/test/plain.ts
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-'));
if (!process.argv[2]) execFileSync('lake', ['build', 'Awaitproof.ProveClaim'], { cwd: lean, stdio: 'ignore' }); // what the tests import
const THINGS = `export interface Db { claim(o: string): Promise<boolean>; find(o: string): Promise<string>; log(t: string): Promise<void> }\nexport interface Bank { refund(o: string): Promise<void> }\ndeclare function connect<T>(): T;\nexport const db: Db = connect(), bank: Bank = connect();\n`;
const I = `import { db, bank } from './things.js';\n`, B = `{\n  if (!(await db.claim(order))) return 'no';\n  await bank.refund(order);\n  return 'yes';\n}`, BAD = `{\n  await db.claim(order);\n  await bank.refund(order);\n  return 'yes';\n}`;
const F = `export async function refund(order: string) ${B}\n`, E1 = { 'db.claim': 'take', 'bank.refund': 'pay' };
type C = [what: string, want: string, files: Record<string, string>, settings?: object];
const more = (a: string, b?: string, t = THINGS) => ({ a: I + a, things: t, ...(b !== undefined ? { b } : {}) });
const L: C[] = [
  ['function', 'proved', more(F)],
  ['function, wrong', 'open', more(`export async function refund(order: string) ${BAD}`)],
  ['arrow', 'proved', more(`export const refund = async (order: string) => ${B};`)],
  ['arrow, wrong', 'open', more(`export const refund = async (order: string) => ${BAD};`)],
  ['default export', 'proved', more(`export default async function refund(order: string) ${B}`)],
  ['import under another name', 'proved', { a: `import { db as store, bank } from './things.js';\nexport async function refund(order: string) ${B.replace('db.', 'store.')}`, things: THINGS }, { effects: { 'store.claim': 'take', 'bank.refund': 'pay' } }],
  ['whole file', 'proved', { a: `import * as t from './things.js';\nexport async function refund(order: string) ${B.replace('db.', 't.db.').replace('bank.', 't.bank.')}`, things: THINGS }, { effects: { 't.db.claim': 'take', 't.bank.refund': 'pay' } }],
  ['functions of a file', 'proved', { a: `import * as db from './db.js';\nimport { pay } from './pay.js';\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }`, pay: `export async function pay(o: string): Promise<void> { console.log(o); }\ndeclare const console: { log(t: string): void };` }, { effects: { 'db.claim': 'take', pay: 'pay' } }],
  ['functions of a file, one used elsewhere', 'isn\'t in the claim', { a: `import * as db from './db.js';\nimport { pay } from './pay.js';\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }`, pay: `export async function pay(o: string): Promise<void> {}`, b: `import { pay as p } from './pay.js';\nexport const again = () => p('x');` }, { effects: { 'db.claim': 'take', pay: 'pay' } }],
  ['functions of a file, used in that file', 'isn\'t in the claim', { a: `import * as db from './db.js';\nimport { pay } from './pay.js';\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }`, pay: `export async function pay(o: string): Promise<void> {}\nexport const twice = () => pay('x');` }, { effects: { 'db.claim': 'take', pay: 'pay' } }],
  ['a const in the file', 'proved', { a: THINGS + F }],
  ['in memory', 'proved', { a: `${I.replace('db, ', '')}const seen = new Set<string>();\nexport async function refund(order: string) {\n  if (seen.has(order)) return 'no';\n  seen.add(order);\n  await bank.refund(order);\n  return 'yes';\n}`, things: THINGS }, { effects: { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' } }],
  ['in memory, with a wait', 'open', { a: `${I.replace('db, ', '')}const seen = new Set<string>();\nexport async function refund(order: string) {\n  if (seen.has(order)) return 'no';\n  await null;\n  seen.add(order);\n  await bank.refund(order);\n  return 'yes';\n}`, things: THINGS }, { effects: { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' } }],
  ['in memory, emptied elsewhere', 'isn\'t the only one that uses', { a: `${I.replace('db, ', '')}const seen = new Set<string>();\nexport const reset = () => seen.clear();\nexport async function refund(order: string) {\n  if (seen.has(order)) return 'no';\n  seen.add(order);\n  await bank.refund(order);\n  return 'yes';\n}`, things: THINGS }, { effects: { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' } }],
  ['a helper next to it', 'proved', more(`async function pay(o: string) { await bank.refund(o); }\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['a helper next to it, wrong', 'open', more(`async function pay(o: string) { await bank.refund(o); await bank.refund(o); }\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['a helper, exported', 'is exported, so others', more(`export async function pay(o: string) { await bank.refund(o); }\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['a helper, exported below', 'is exported, so others', more(`async function pay(o: string) { await bank.refund(o); }\nexport { pay as x };\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['a helper, used by another', 'is used here and was not translated', more(`async function pay(o: string) { await bank.refund(o); }\nexport const again = () => pay('x');\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['a helper that isn\'t called', 'isn\'t in the claim', more(`async function pay(o: string) { await bank.refund(o); }\nsetTimeout(() => pay('x'), 1);\ndeclare function setTimeout(f: () => void, n: number): void;\n${F}`)],
  ['another function reads', 'isn\'t the only one that uses', more(F, `import { db } from './things.js';\nexport const find = (o: string) => db.find(o);`)],
  ['another function reads, harmless', 'proved', more(F, `import { db as d } from './things.js';\nexport const find = (o: string) => d.find(o);`), { harmless: ['db.find'] }],
  ['a type only', 'proved', more(F, `import type { Db } from './things.js';\nimport { db } from './things.js';\nexport type X = typeof db;\nexport declare const y: Db;`)],
  ['re-exported', 'proved', more(F, `export { db as store, bank } from './things.js';`)],
  ['its caller', 'proved', more(F, `import { refund } from './a.js';\nexport const all = (l: string[]) => Promise.all(l.map((o) => refund(o)));`)],
  ['a number that is new each time', 'open', more(F.replace('order: string)', 'order: string, n: number)').replace('claim(order)', 'claim(String(n))'))],
  // what must not be proved
  ['paid elsewhere', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\nexport const again = () => bank.refund('x');`)],
  ['paid elsewhere, called harmless', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\nexport const again = () => bank.refund('x');`), { harmless: ['bank.other'] }],
  ['paid elsewhere, another name', 'isn\'t in the claim', more(F, `import { bank as b } from './things.js';\nexport const again = () => b.refund('x');`)],
  ['paid elsewhere, whole file', 'isn\'t in the claim', more(F, `import * as t from './things.js';\nexport const again = () => t.bank.refund('x');`)],
  ['paid elsewhere, re-exported', 'isn\'t in the claim', more(F, `import { x } from './c.js';\nexport const again = () => x.refund('x');`), { extra: { c: `export { bank as x } from './things.js';` } }],
  ['whole file handed on', 'is handed on whole', more(F, `import * as t from './things.js';\ndeclare function use(x: unknown): void;\nuse(t);`)],
  ['whole file by a computed name', 'is handed on whole', more(F, `import * as t from './things.js';\nexport const again = (k: 'bank') => t[k].refund('x');`)],
  ['loaded while running', 'isn\'t in the claim', more(F, `export const again = async () => { const { bank: b } = await import('./things.js'); await b.refund('x'); };`)],
  ['loaded while running, whole', 'is loaded while the program runs', more(F, `export const again = async (k: 'bank') => { const t = await import('./things.js'); await t[k].refund('x'); };`)],
  ['paid in its own file', 'isn\'t in the claim', more(F, undefined, THINGS + `export const again = () => bank.refund('x');`)],
  ['under another name in its own file', 'isn\'t in the claim', more(F, undefined, THINGS.replace('bank: Bank = connect()', 'b: Bank = connect()') + `export { b as bank };\nexport const again = () => b.refund('x');`)],
  ['made from another name', 'is another name for', more(F, undefined, THINGS.replace('bank: Bank = connect()', 'raw: Bank = connect(), bank = raw') + `export const again = () => raw.refund('x');`)],
  ['given another name', 'isn\'t in the claim', more(F + `const b = bank;\nexport const again = () => b.refund('x');`)],
  ['method kept', 'isn\'t in the claim', more(F + `const b = bank.refund;\nexport const again = () => b('x');`)],
  ['taken apart', 'isn\'t in the claim', more(F + `const { refund: r } = bank;\nexport const again = () => r('x');`)],
  ['put into an object', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\nexport const all = { bank };`)],
  ['handed on', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\ndeclare function use(x: unknown): void;\nuse(bank);`)],
  ['when the file loads', 'isn\'t in the claim', more(F + `void bank.refund('x');`)],
  ['changed method', 'isn\'t in the claim', more(F + `bank.refund = async () => {};`)],
  ['a let', 'has to be a `const`', more(F, undefined, THINGS.replace('export const db', 'export let db'))],
  ['a let that is changed', 'has to be a `const`', more(F, undefined, THINGS.replace('export const db', 'export let db') + `export const swap = (x: Db) => { db = x; };`)],
  ['computed name', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\nexport const again = (k: 'refund') => bank[k]('x');`)],
  ['the same twice in the entry', 'under another name', { a: `import { db, bank, bank as b2 } from './things.js';\nexport async function refund(order: string) ${B.replace("return 'yes'", "await b2.refund(order);\n  return 'yes'")}`, things: THINGS }],
  ['shadowed by a parameter', 'so it has to give back the function', more(`export async function refund(order: string, db: { claim(o: string): Promise<boolean> }) ${B}`)],
  ['shadowed by a const', 'nothing in refund calls', more(`export async function refund(order: string) {\n  const db = { claim: async (o: string) => true };\n  if (!(await db.claim(order))) return 'no';\n  await bank.refund(order);\n  return 'yes';\n}`)],
  ['shadowed by a function', 'nothing in refund calls', { a: `import { claim, pay } from './f.js';\nexport async function refund(order: string) {\n  async function claim(o: string) { return true; }\n  if (!(await claim(order))) return 'no';\n  await pay(order);\n  return 'yes';\n}`, f: `export async function claim(o: string): Promise<boolean> { return false; }\nexport async function pay(o: string): Promise<void> {}` }, { effects: { claim: 'take', pay: 'pay' } }],
  ['shadowed in a block', 'open', more(`export async function refund(order: string) {\n  if (!(await db.claim(order))) return 'no';\n  { const db = { claim: async (o: string) => true }; if (await db.claim(order + '1')) await bank.refund(order + '1'); }\n  return 'yes';\n}`)],
  ['calls itself', 'calls itself', more(`export async function refund(order: string): Promise<string> ${B.replace("return 'yes'", 'return refund(order)')}`)],
  ['changed afterwards', 'is changed after it is made', more(F + `// @ts-ignore\nrefund = async () => '';`)],
  ['another as refund', 'other files get something else', more(`async function refund(order: string) ${B}\nconst x = async (order: string) => ${BAD};\nexport { x as refund };`)],
  ['gives back a function', 'in a way that is outside the subset', more(`export async function refund(order: string) {\n  const f = async () => { await bank.refund(order); };\n  if (!(await db.claim(order))) return f;\n  return f;\n}`)],
  ['in a callback', 'in a way that is outside the subset', more(`declare function later(f: () => Promise<void>): void;\nexport async function refund(order: string) {\n  if (!(await db.claim(order))) return 'no';\n  later(() => bank.refund(order));\n  return 'yes';\n}`)],
  ['not awaited', 'in a way that is outside the subset', more(`export async function refund(order: string) ${B.replace('await bank', 'void bank')}`)],
  ['a default that pays', 'this touches guarded state and was not translated', more(`export async function refund(order: string, x = bank.refund('x')) ${B}`)],
  ['a generator', 'generators are outside', more(`export async function* refund(order: string) ${B}`)],
  ['another file outside of the folder', 'isn\'t in the claim', more(F), { outside: `import { bank } from '../src/things.js';\nexport const again = () => bank.refund('x');` }],
  ['the order is changed', 'open', more(`export async function refund(order: string) ${B.replace('  await bank', "  order = 'x';\n  await bank")}`)],
  ['a tsx file pays', 'isn\'t in the claim', { ...more(F), 'b.tsx': `import { bank } from './things.js';\nexport const again = () => bank.refund('x');` }],
  ['a class with it', 'isn\'t in the claim', more(F, `import { bank } from './things.js';\nexport class A { bank = bank; again() { return this.bank.refund('x'); } }`)],
  ['a param of the same type', 'isn\'t in the claim', more(F, `import type { Bank } from './things.js';\nexport const again = (bank: Bank) => bank.refund('x');`)],
  ['file of functions, another one reads', 'isn\'t the only one that uses', { a: `import * as db from './db.js';\n${I.replace('db, ', '')}${F}`, things: THINGS, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }\nexport async function find(o: string): Promise<string> { return o; }`, b: `import * as x from './db.js';\nimport { find } from './db.js';\nexport const f = (o: string) => x.find(o), g = () => find('x');` }],
  ['file of functions, another one reads, harmless', 'proved', { a: `import * as db from './db.js';\n${I.replace('db, ', '')}${F}`, things: THINGS, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }\nexport async function find(o: string): Promise<string> { return o; }`, b: `import * as x from './db.js';\nimport { find } from './db.js';\nexport const f = (o: string) => x.find(o), g = () => find('x');` }, { harmless: ['db.find'] }],
  ['file of functions, another in the entry', 'the settings don\'t say what', { a: `import { claim, find } from './db.js';\n${I.replace('db, ', '')}${F.replace('db.claim', 'claim').replace('  await', '  await find(order);\n  await')}`, things: THINGS, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }\nexport async function find(o: string): Promise<string> { return o; }` }, { effects: { claim: 'take', 'bank.refund': 'pay' } }],
  ['file of functions, one by one', 'proved', { a: `import { claim, find } from './db.js';\n${I.replace('db, ', '')}${F.replace('db.claim', 'claim').replace('  await', '  await find(order);\n  await')}`, things: THINGS, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }\nexport async function find(o: string): Promise<string> { return o; }` }, { effects: { claim: 'take', 'bank.refund': 'pay' }, harmless: ['find'] }],
  ['file of functions, claimed elsewhere', 'isn\'t in the claim', { a: `import * as db from './db.js';\n${I.replace('db, ', '')}${F}`, things: THINGS, db: `export async function claim(o: string): Promise<boolean> { return o !== ''; }\nexport async function find(o: string): Promise<string> { return o; }`, b: `import { claim as c } from './db.js';\nexport const f = () => c('x');` }],
  ['two reads elsewhere', 'isn\'t the only one that uses', more(F, `import { db } from './things.js';\nexport const f = (o: string) => db.find(o), g = () => db.log('x');`)],
];
const LT = `export interface Db { reserve(p: string, n: number, l: number): Promise<boolean> }\nexport interface Bank { send(p: string, n: number): Promise<void> }\ndeclare function connect<T>(): T;\nexport const db: Db = connect(), bank: Bank = connect();\nexport const TOP = 100;\n`;
const give = (l: string, first = '', par = 'p: string, n: number', check = `  if (!(n > 0)) return 'no';\n`) => `import { db, bank, TOP } from './things.js';\nTOP;\nconst LIMIT = 100;\nexport async function refund(${par}) {\n${first}${check}  if (!(await db.reserve(p, n, ${l}))) return 'full';\n  await bank.send(p, n);\n  return 'sent';\n}\n`;
const lim = (limit: unknown, l: string, first?: string, par?: string, check?: string): [Record<string, string>, object] => [{ a: give(l, first, par, check), things: LT }, { claim: 'limit', limit, effects: { 'db.reserve': 'tryAddFor', 'bank.send': 'sendFor' } }];
const W = `const has = new Map<string, number>();\nexport const wallet = { of: (p: string): number => has.get(p) ?? 0, add: (p: string, n: number): void => { has.set(p, (has.get(p) ?? 0) + n); }, subtract: (p: string, n: number): void => { has.set(p, (has.get(p) ?? 0) - n); } };\n`, move = (mid = '', chk = '!(n > 0)') => `import { wallet } from './things.js';\nexport async function refund(from: string, to: string, n: number) {\n  if (${chk}) return 'no';\n  if (wallet.of(from) < n) return 'no';\n${mid}  wallet.subtract(from, n);\n  wallet.add(to, n);\n  return 'yes';\n}`, WE = { claim: 'balance', effects: { 'wallet.of': 'balance', 'wallet.add': 'putIn', 'wallet.subtract': 'takeOut' } };
L.push(
  ['limit: a const', 'proved', ...lim('LIMIT', 'LIMIT')], ['limit: a number', 'proved', ...lim(100, '100')], ['limit: imported', 'proved', ...lim('TOP', 'TOP')],
  ['limit: another one', 'open', ...lim('LIMIT', '1000')], ['limit: a parameter', 'there is no `', ...lim('limit', 'limit', '', 'p: string, n: number, limit: number')],
  ['limit: a parameter that is checked', 'there is no `', ...lim('limit', 'limit', `  if (!(limit > 0)) return 'no';\n`, 'p: string, n: number, limit: number')],
  ['limit: a parameter with the name of the const', 'could be NaN', ...lim('LIMIT', 'LIMIT', '', 'p: string, n: number, LIMIT: number')], ['limit: a const with the same name inside', 'open', ...lim('LIMIT', 'LIMIT', '  const LIMIT = 1000;\n')],
  ['limit: taken from what is given', 'there is no `', ...lim('limit', 'limit', '  const limit = o.limit;\n', 'p: string, n: number, o: { limit: number }')], ['limit: o.limit', 'could be NaN', ...lim('LIMIT', 'o.limit', '', 'p: string, n: number, o: { limit: number }')],
  ['limit: the amount isn\'t checked', 'could be NaN', ...lim('LIMIT', 'LIMIT', '', undefined, '')], ['limit: the amount is changed', 'could be NaN', ...lim('LIMIT', 'LIMIT', '', undefined, `  if (!(n > 0)) return 'no';\n  n = Number('x');\n`)],
  ['balance', 'proved', { a: move(), things: W }, WE], ['balance, with a wait', 'open', { a: move('  await null;\n'), things: W }, WE], ['balance, not checked', 'could be NaN', { a: move('', 'false'), things: W }, WE], ['balance, taken elsewhere', 'isn\'t in the claim', { a: move(), things: W, b: `import { wallet as w } from './things.js';\nexport const x = () => w.subtract('a', 5);` }, WE],
  ['trap: a helper with a bank of its own', 'isn\'t in the claim', more(`async function pay(bank: Bank, o: string) { await bank.refund(o); }\ndeclare function other(): Bank;\nimport type { Bank } from './things.js';\nexport async function refund(order: string) ${B.replace("return 'yes'", 'await pay(other(), order);\n  return 1')}`)],
  ['trap: another bank inside', 'isn\'t in the claim', more(`declare function other(): Bank;\nimport type { Bank } from './things.js';\nexport async function refund(order: string) ${B.replace("return 'yes'", '{ const bank = other(); await bank.refund(order); }\n  return 1')}`)],
  ['trap: default export', 'isn\'t in the claim', more(F, `import q from './things.js';\nexport const f = () => q.refund('x');`, THINGS + 'export default bank;')],
  ['trap: getter', 'isn\'t in the claim', more(F, undefined, THINGS + 'export const all = { get b() { return bank; } };')],
  ['trap: call', 'handed on, so the tool can\'t', more(`export async function refund(order: string) ${B.replace('bank.refund(order)', 'bank.refund.call(bank, order)')}`)],
  ['trap: optional call', 'proved', more(`export async function refund(order: string) ${B.replace('bank.refund', 'bank?.refund')}`)],
  ['trap: name for it inside', 'can\'t be given another name', more(`export async function refund(order: string) ${B.replace('  await bank.refund(order);', '  const b = bank;\n  await b.refund(order);\n  await b.refund(order);')}`)],
  ['trap: method name inside', 'can\'t be given another name', more(`export async function refund(order: string) ${B.replace('  await bank.refund(order);', '  const b = bank.refund;\n  await b(order);\n  await b(order);')}`)],
  ['trap: then', 'this call is outside the subset', more(`export const refund = (order: string) => db.claim(order).then((ok) => { if (ok) return bank.refund(order); });`)],
  ['trap: all', 'in a way that is outside the subset', more(`export async function refund(order: string) ${B.replace('await bank.refund(order)', 'await Promise.all([bank.refund(order), bank.refund(order)])')}`)],
  ['trap: class with static', 'proved', { a: `import { db, Bank } from './things.js';\nexport async function refund(order: string) ${B.replace('bank.', 'Bank.')}`, things: THINGS.replace('export interface Bank { refund(o: string): Promise<void> }', 'export class Bank { static async refund(o: string): Promise<void> {} }').replace(', bank: Bank = connect()', '') }, { effects: { 'db.claim': 'take', 'Bank.refund': 'pay' } }],
  ['trap: class with static, used elsewhere', 'isn\'t in the claim', { a: `import { db, Bank } from './things.js';\nexport async function refund(order: string) ${B.replace('bank.', 'Bank.')}`, things: THINGS.replace('export interface Bank { refund(o: string): Promise<void> }', 'export class Bank { static async refund(o: string): Promise<void> {}\n static async twice() { await this.refund("x"); } }').replace(', bank: Bank = connect()', ''), b: `import { Bank as K } from './things.js';\nexport class Q extends K {}` }, { effects: { 'db.claim': 'take', 'Bank.refund': 'pay' } }],
  ['trap: no such thing', 'there is no `', more(F), { effects: { 'dbx.claim': 'take', 'bank.refund': 'pay' } }],
  ['trap: a global', 'has to be a `const`', { a: `export async function refund(order: string) {\n  await db.claim(order);\n  await bank.refund(order);\n}`, g: `export {};\ndeclare global { var db: { claim(o: string): Promise<boolean> }; var bank: { refund(o: string): Promise<void> } }` }],
  ['trap: exported from the entry', 'isn\'t in the claim', { a: THINGS + F, b: `import { bank as b } from './a.js';\nexport const f = () => b.refund('x');` }],
  ['trap: export star', 'isn\'t in the claim', more(F, `import { bank as b } from './c.js';\nexport const f = () => b.refund('x');`), { extra: { c: `export * from './things.js';` } }],
  ['trap: export star as', 'isn\'t in the claim', more(F, `import { all } from './c.js';\nexport const f = () => all.bank.refund('x');`), { extra: { c: `export * as all from './things.js';` } }],
  ['trap: export star as, whole', 'isn\'t in the claim', more(F, `import { all } from './c.js';\nconst { bank: b } = all;\nexport const f = () => b.refund('x');`), { extra: { c: `export * as all from './things.js';` } }],
  ['trap: in a namespace', 'is handed on whole', more(F, `import * as t from './things.js';\nexport const f = () => { const u = t; u.bank.refund('x'); };`)],
  ['trap: a helper used in a nested function', 'is used here and was not translated', more(`async function pay(o: string) { await bank.refund(o); }\ndeclare function later(f: unknown): void;\nlater(pay);\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['trap: helper changed', 'isn\'t in the claim', more(`let pay = async (o: string) => { await bank.refund(o); };\nexport async function refund(order: string) ${B.replace('bank.refund', 'pay')}`)],
  ['trap: overloads', 'proved', more(`export async function refund(order: string): Promise<string>;\nexport async function refund(order: string) ${B}`)],
  ['trap: two helpers in a row', 'proved', more(`const first = async (o: string) => db.claim(o);\nconst pay = async (o: string) => { await bank.refund(o); };\nexport async function refund(order: string) {\n  if (!(await first(order))) return 'no';\n  await pay(order);\n  return 'yes';\n}`)],
  ['trap: void entry', 'proved', more(`export async function refund(order: string): Promise<void> { if (await db.claim(order)) await bank.refund(order); }`)],
  ['trap: object of the request', 'proved', more(`export async function refund({ order }: { order: string }) ${B}`)],
  ['trap: read twice from the request', 'open', more(`export async function refund(req: { order: string }) ${B.replaceAll('order', 'req.order')}`)],
);

// The same for a function that gives back the one that handles a request, if it imports its store.
const MAKE = `export function refund() {\n  return async (order: string) => ${B};\n}\n`;
L.push(
  ['made, with an import', 'proved', more(MAKE)], ['made, wrong', 'open', more(MAKE.replace(B, BAD))],
  ['made, a default import, paid elsewhere', "isn't in the claim", { a: `import bank from './bank.js';\n${I.replace(', bank', '')}${MAKE}`, things: THINGS, bank: `import type { Bank } from './things.js';\nconst b: Bank = { refund: async () => {} };\nexport default b;`, b: `import x from './bank.js';\nexport const again = () => x.refund('x');` }],
  ['made, a default import', 'proved', { a: `import bank from './bank.js';\n${I.replace(', bank', '')}${MAKE}`, things: THINGS, bank: `import type { Bank } from './things.js';\nconst b: Bank = { refund: async () => {} };\nexport default b;` }],
  ['made, another name elsewhere', "isn't in the claim", more(MAKE, `import { bank as b } from './things.js';\nexport const again = () => b.refund('x');`)],
  ['made, read elsewhere, harmless', 'proved', more(MAKE, `import { db as d } from './things.js';\nexport const find = (o: string) => d.find(o);`), { harmless: ['db.find'] }],
  ['made, one is given and one imported', "isn't in the claim", { a: `import { bank, type Db } from './things.js';\n${MAKE.replace('refund()', 'refund(db: Db)')}`, things: THINGS, b: `import { bank as b } from './things.js';\nexport const again = () => b.refund('x');` }],
  ['`require`', "isn't in the claim", more(F, `declare function require(x: string): any;\nexport const again = () => require('./things.js').bank.refund('x');`)],
  ['`require`, taken apart', "isn't in the claim", more(F, `declare function require(x: string): any;\nconst { bank: b } = require('./things.js');\nexport const again = () => b.refund('x');`)],
  ['`import … = require`', 'handed on whole', more(F, `import t = require('./things.js');\nexport const again = () => t.bank.refund('x');`)],
);

// A store can be made of another thing, which other files can use by its own name.
const PARTS = `export interface Db { claim(o: string): Promise<boolean>; find(o: string): Promise<string> }\nexport interface Bank { refund(o: string): Promise<void> }\ndeclare function connect<T>(): T;\ndeclare function wrap(b: Bank): Bank;\ndeclare const live: boolean;\n`, DB = 'export const db: Db = connect();\n', RAW = `${DB}export const raw: Bank = connect();\n`;
const using = (names: string, pay: string, claim = 'db.claim') => `import { ${names} } from './things.js';\nexport async function refund(order: string) ${B.replace('db.claim', claim).replace('bank.refund', pay)}\n`, AGAIN = `import { raw as x } from './things.js';\nexport const again = () => x.refund('x');\n`;
const made = (things: string, pay: string, other = AGAIN, claim = 'db.claim', names = [...new Set([claim, pay].map((x) => x.split('.')[0]))].join(', ')): [Record<string, string>, object] => [{ a: using(names, pay, claim), things: PARTS + things, b: other || 'export {};' }, { effects: { [claim]: 'take', [pay]: 'pay' } }];
const PAY = `async function pay(o: string): Promise<void> { o; }\nexport const bank = { pay };`, USES = (path: string) => `refund uses \`${path}\` too`;
L.push(
  ['made of: in an object', USES('all.bank'), ...made(`const db: Db = connect();\nexport const raw: Bank = connect(), all = { db, bank: raw };`, 'all.bank.refund', AGAIN, 'all.db.claim')],
  ['made of: in an object, nobody else', 'proved', ...made(`const db: Db = connect(), raw: Bank = connect();\nexport const all = { db, bank: raw };`, 'all.bank.refund', '', 'all.db.claim')],
  ['made of: an object of functions', USES('bank.pay'), ...made(`${DB}export ${PAY}`, 'bank.pay', `import { pay as p } from './things.js';\nexport const again = () => p('x');`)],
  ['made of: an object of functions, nobody else', 'proved', ...made(DB + PAY, 'bank.pay', '')],
  ['made of: one of two', USES('bank'), ...made(`${RAW}export const test: Bank = connect(), bank = live ? raw : test;`, 'bank.refund')],
  ['made of: one or the other', USES('bank'), ...made(`${RAW}export const test: Bank | undefined = connect(), bank = test ?? raw;`, 'bank.refund')],
  ['made of: a copy', USES('bank'), ...made(`${RAW}export const bank = { ...raw };`, 'bank.refund')],
  ['made of: awaited', USES('bank'), ...made(`${RAW}export const bank = await raw;`, 'bank.refund')],
  ['made of: a list', 'has to be made in a `const` of its own', ...made(`${RAW}export const [bank] = [raw];`, 'bank.refund')],
  ['made of: taken apart', 'has to be made in a `const` of its own', ...made(`${RAW}export const { bank } = { bank: raw };`, 'bank.refund')],
  ['made of: bound', 'is another name for `raw.refund`', ...made(`${RAW}export const pay = raw.refund.bind(raw);`, 'pay')],
  ['made of: frozen', USES('all.bank'), ...made(`${RAW}export const all = Object.freeze({ bank: raw });`, 'all.bank.refund')],
  ['made of: a function around it', USES('bank'), ...made(`${RAW}export const bank = { refund: (o: string) => raw.refund(o) };`, 'bank.refund')],
  ['made of: a method around it', USES('bank'), ...made(`${RAW}export const bank = { async refund(o: string) { await raw.refund(o); } };`, 'bank.refund')],
  ['made of: a class around it', 'src/b.ts:2: refund uses `bank` too', ...made(`${RAW}export class bank { static async refund(o: string) { await raw.refund(o); } }`, 'bank.refund')],
  ['made of: given to a function', USES('bank'), ...made(`${RAW}export const bank = wrap(raw);`, 'bank.refund')],
  ['made of: given to a function, nobody else', 'proved', ...made(`${RAW}export const bank = wrap(raw);`, 'bank.refund', '')],
  ['made of: two of them', USES('bank'), ...made(`${RAW}export const bank = wrap(raw), other = wrap(raw);`, 'bank.refund', '')],
  ['made of: two levels', USES('all.one.bank'), ...made(`${RAW}const one = { bank: raw };\nexport const all = { one };`, 'all.one.bank.refund')],
  ['made of: by a computed name', USES('all.bank'), ...made(`${RAW}const k = 'bank' as const;\nexport const all = { [k]: raw };`, 'all.bank.refund')],
  ['made of: a connection that others use too', 'proved', ...made(`export const pool: { query(q: string): Promise<boolean> } = connect(), raw: Bank = connect();\nexport const db = { claim: (o: string) => pool.query(o) };`, 'raw.refund', `import { pool } from './things.js';\nexport const q = () => pool.query('x');`)],
);

// Each case is a project of its own. Three processes share them, and Lean looks at all that one of them has at once.
if (!process.argv[2]) {
  const ran = await Promise.all([0, 1, 2].map((k) => new Promise<{ code: unknown; out: string }>((done) => execFile(process.execPath, [import.meta.filename, `${k}`], { maxBuffer: 1e8 }, (e, a, b) => done({ code: e ? (e.code ?? 1) : 0, out: a + b }))))); fs.rmSync(dir, { recursive: true, force: true });
  const out = ran.map((r) => r.out).join(''), good = (out.match(/^ok  /gm) ?? []).length, fine = ran.every((r) => r.code === 0) && good === L.length; console.log(`${out.trimEnd()}\n${fine ? `all ${good} as they should be` : `${L.length - good} of ${L.length} wrong`}`); process.exit(fine ? 0 : 1);
}
L.splice(0, L.length, ...L.filter((_, i) => i % 3 === Number(process.argv[2])));
const lines = ['import Awaitproof.ProveClaim', 'open Awaitproof.Claims'], got: string[] = []; let bad = 0;
try {
  L.forEach(([what, , files, set = {}], i) => {
    const { extra = {}, outside, ...rest } = set as { extra?: Record<string, string>; outside?: string }, project = path.join(dir, `${i}`), put = (f: string, t: string) => { fs.mkdirSync(path.dirname(path.join(project, f)), { recursive: true }); fs.writeFileSync(path.join(project, f), t); };
    put('package.json', '{ "type": "module" }'); put('tsconfig.json', JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, types: [], jsx: 'preserve' } }));
    for (const [f, t] of Object.entries({ ...files, ...extra })) put(`src/${f.includes('.') ? f : `${f}.ts`}`, t); if (outside) put('lib/z.ts', outside);
    try {
      const t = translate(path.join(project, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/a.ts', function: 'refund' }, effects: E1, ...rest, namespace: `V${i}` });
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
