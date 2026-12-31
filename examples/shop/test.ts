// Changes the three programs, and looks whether Lean still proves the claim. Then it shows in Node what the wrong ones do.
//   node test.ts
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { promisify } from 'node:util';
import { Refused, translate } from '../../tool/overlapping.ts';

let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const here = import.meta.dirname, dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), run = promisify(execFile);
type Name = 'gifts' | 'refunds' | 'wallet';
type Try = [what: string, change: [from: string, to: string][], want: RegExp, settings?: object];
const CLAIM: Record<Name, (space: string) => string> = {
  gifts: (n) => `Limit.NeverMoreThan ${n}.LIMIT`, refunds: () => 'Once.NeverTwice', wallet: () => 'Balance.NeverBelowZero',
};
const text = Object.fromEntries((['gifts', 'refunds', 'wallet'] as const).map((n) => [n, fs.readFileSync(path.join(here, `src/${n}.ts`), 'utf8')])) as Record<Name, string>;
const changed = (name: Name, change: [string, string][]) => change.reduce((t, [from, to]) => { if (t.split(from).length !== 2) throw new Error(`"${from}" isn't there once`); return t.replace(from, () => to); }, text[name]);

const RESERVE = "    if (!(await budget.reserve(person, amount, LIMIT))) return 'that is too much';\n", SEND = '    await bank.send(person, amount);\n', CLAIMED = "    if (!(await refunds.claim(order))) return 'already paid back';\n", PAY = '    await bank.refund(order, price);\n';
const TWO_STEPS: [string, string][] = [['reserve(person: string, amount: number, limit: number): Promise<boolean>', 'given(person: string): Promise<number>; add(person: string, amount: number): Promise<void>'], [RESERVE, "    if ((await budget.given(person)) + amount > LIMIT) return 'that is too much';\n    await budget.add(person, amount);\n"]];
const LOOK_FIRST: [string, string][] = [['claim(order: string): Promise<boolean>', 'has(order: string): Promise<boolean>; add(order: string): Promise<void>'], [CLAIMED, "    if (await refunds.has(order)) return 'already paid back';\n    await refunds.add(order);\n"]];
const sync = (c: [string, string][]): [string, string][] => c.map(([a, b]) => [a, b.replace(/Promise<(\w+)>/g, '$1').replace(/await /g, '')]);
const two = { effects: { 'budget.given': 'countFor', 'budget.add': 'addFor', 'bank.send': 'sendFor' } }, look = { effects: { 'refunds.has': 'has', 'refunds.add': 'mark', 'bank.refund': 'pay' } };
const RELEASE: [string, string] = ['claim(order: string): Promise<boolean>', 'claim(order: string): Promise<boolean>; forget(order: string): Promise<void>'], release = { effects: { 'refunds.claim': 'take', 'refunds.forget': 'release', 'bank.refund': 'pay' } };
// the limit comes from outside, and is taken once
const OUTSIDE: [string, string][] = [['makeGifts({ budget, bank }: { budget: Budget; bank: Bank })', 'makeGifts(o: { budget: Budget; bank: Bank; limit: number })'], ['  return async (person', '  const limit = o.limit;\n  return async (person'], [RESERVE, RESERVE.replace('LIMIT', 'limit').replace('budget.', 'o.budget.')], ['bank.send', 'o.bank.send'], ['const LIMIT = 100;', '']], outside = { effects: { 'o.budget.reserve': 'tryAddFor', 'o.bank.send': 'sendFor' } };
const APART: [string, string][] = [['{ budget, bank }: { budget: Budget; bank: Bank }', '{ budget, bank, limit }: { budget: Budget; bank: Bank; limit: number }'], [RESERVE, RESERVE.replace('LIMIT', 'limit')], ['const LIMIT = 100;', '']];
const PROVED = /^proved$/, NAN = /^refused: this number could be NaN/, NOT = (after: string) => new RegExp(`^not proved: After \`${after}\``);

const TRIES: Record<Name, Try[]> = {
  gifts: [
    ['as it is', [], PROVED],
    ['in memory, looking and counting in one go', sync(TWO_STEPS), PROVED, two],
    ['with a database, looking first and counting then', TWO_STEPS, NOT('addFor'), two],
    ['without looking whether the amount is above 0', [["    if (!(amount > 0)) return 'ask for more than nothing';\n", '']], NAN],
    ['looking only whether the amount is a number', [['!(amount > 0)', '!Number.isFinite(amount)']], NOT('tryAddFor')],
    ['sending first', [[SEND, ''], [RESERVE, SEND + RESERVE]], NOT('sendFor')],
    ['sending again after an error', [[SEND, `    try {\n${SEND}    } catch {\n${SEND}    }\n`]], NOT('sendFor')],
    ['sending to somebody else', [['  return async (person: string,', '  return async (friend: string, person: string,'], ['bank.send(person, amount)', 'bank.send(friend, amount)']], NOT('sendFor')],
    ['in two halves, which is right, but the tool doesn\'t calculate `amount / 2`', [[SEND, '    await bank.send(person, amount / 2);\n    await bank.send(person, amount / 2);\n']], NOT('sendFor')],
    ['a loop that gives until it is too much', [[RESERVE, "    for (;;) {\n      if (!(await budget.reserve(person, amount, LIMIT))) return 'that is too much';\n"], [SEND + "    return 'sent';\n", SEND + '    }\n']], PROVED],
    ['a limit from outside', OUTSIDE, PROVED, outside],
    ['a limit from outside that is taken apart', APART, PROVED],
    ...['amount = 1000', '(amount)++', 'for ([amount] of [[1000]]) {}', '({ amount } = { amount: 1000 })'].map((e): Try => [`\`${e}\` after it was counted`, [[SEND, `    ${e};\n${SEND}`]], NAN]),
  ],
  refunds: [
    ['as it is', [], PROVED],
    ['in memory, looking and remembering in one go', sync(LOOK_FIRST), PROVED, look],
    ['with a database, looking first and remembering then', LOOK_FIRST, NOT('pay'), look],
    ['paying first', [[PAY, ''], [CLAIMED, PAY + CLAIMED]], NOT('pay')],
    ['paying again after an error', [[PAY, `    for (let i = 0; i < 3; i++) { try { await bank.refund(order, price); break; } catch {} }\n`]], NOT('pay')],
    ['forgetting the order after an error of the bank', [RELEASE, [PAY, `    try {\n${PAY}    } catch (e) { await refunds.forget(order); throw e; }\n`]], NOT('release'), release],
    ['forgetting the order before anything was paid', [RELEASE, ["    const price = await orders.priceOf(order);\n", ''], [PAY, `    let price = 0; try { price = await orders.priceOf(order); } catch (e) { await refunds.forget(order); throw e; }\n${PAY}`]], PROVED, release],
    ['in a function of its own', [['  return async', '  const pay = async (id: string, price: number) => { await bank.refund(id, price); };\n  return async'], [PAY, '    await pay(order, price);\n']], PROVED],
  ],
  wallet: [
    ['as it is', [], PROVED],
    ['without looking whether the amount is above 0', [["    if (!(amount > 0)) return 'pay more than nothing';\n", '']], NAN],
    ['waiting between looking and taking', [["    await log(`${from} pays ${to}`);\n", ''], ["return 'not enough';\n", "return 'not enough';\n    await log(`${from} pays ${to}`);\n"]], NOT('putIn')],
    ['without looking whether it is there', [["    if (balances.of(from) < amount) return 'not enough';\n", '']], /^refused: nothing in makeWallet calls/],
    ['looking at the wrong one', [['balances.of(from)', 'balances.of(to)']], NOT('putIn')],
    ['looking only whether the amount is a number', [['!(amount > 0)', '!Number.isFinite(amount)']], NOT('putIn')],
    ['looking with `<=`, which lets NaN through', [['!(amount > 0)', 'amount <= 0']], NAN],
  ],
};
// What the settings or the code can't be: each has to be refused, with a message that says what to do.
const HIDE = 'budget: Budget; bank: Bank }) {\n', REFUSED: Try[] = [
  ['a call that the settings don\'t name', [['reserve(person:', 'reset(): void; reserve(person:'], [RESERVE, '    budget.reset();\n' + RESERVE]], /don't say what `budget.reset` does/],
  ['the same, named as harmless', [['reserve(person:', 'show(): void; reserve(person:'], [RESERVE, '    budget.show();\n' + RESERVE]], /^translated$/, { harmless: ['budget.show'] }],
  ['the store, given to another function', [['export function', 'function reset(b: object) {}\nexport function'], [RESERVE, '    reset(budget);\n' + RESERVE]], /handed on/],
  ['the store, in an object', [[RESERVE, '    const all = { budget };\n' + RESERVE]], /handed on/],
  ['the store, under another name', [[RESERVE, '    const b = budget;\n' + RESERVE]], /handed on|another name/],
  ['another store with the same name', [[HIDE, HIDE + '  const other = { budget: { reserve: async (..._: unknown[]) => true } };\n'], [RESERVE, '    const { budget } = other;\n' + RESERVE]], /nothing in makeGifts calls `budget.reserve`/],
  ['a forgotten `await`', [['await bank', 'bank']], /needs an `await`/],
  ['a name that the settings have wrong', [], /nothing in makeGifts calls `o.budget.reserve`/, { effects: { 'o.budget.reserve': 'tryAddFor' } }],
  ['a claim that isn\'t there', [], /there is no claim "speed", only limit, once, balance/, { claim: 'speed' }],
  ['a call of another claim', [], /can't be "pay": the claim "limit" knows count/, { effects: { 'bank.send': 'pay' } }],
  ['too much to tell', [], /`send` has to be told a number, and this tells it a text and a number: "effectArgs"/, { effects: { 'budget.reserve': 'tryAddFor', 'bank.send': 'send' } }],
  ['an answer that doesn\'t fit', [['Promise<boolean>', 'Promise<void>'], [RESERVE, RESERVE.replace('if (!(', '').replace("))) return 'that is too much'", ')').replace('LIMIT))', 'LIMIT)')]], /`tryAddFor` answers with yes or no, and this doesn't/],
  ['options, which are for a page of one\'s own', [], /"options" is only for a page of your own/, { options: { o: ['limit'] } }],
  ['a limit that is looked up each time', OUTSIDE.map(([a, b]) => [a, b.replace('  const limit = o.limit;\n', '').replace(', limit)', ', o.limit)')]), /`o.limit` could change while the program runs, so take it once/, outside],
  ...['limit = limit + amount', 'limit += amount', 'limit++', '({ n: limit } = { n: 1000 })', '[limit] = [1000]', 'for (limit of [1000]) {}', '(() => { limit = 1000; })()']
    .map((e): Try => [`\`${e}\`, where the limit is a parameter`, [...APART, ["    if (!(amount > 0)) return", `    ${e};\n    if (!(amount > 0)) return`]], /the limit has to have one value/, { limit: 'limit' }]),
  ...['limit = 1000', 'var limit = 1000', 'var limit: number', 'for (var limit = 1000; false;) {}'].map((e): Try => [`\`${e}\` before the first request`, [...APART, ['  return async (person', `  ${e};\n  return async (person`]], /the limit has to have one value/, { limit: 'limit' }]),
  ['`var amount = 1000` after it was counted', [[SEND, `    var amount = 1000;\n${SEND}`]], /could be NaN/],
  ...([
    ['a second function that sends', 'export async function again({ bank }: { bank: Bank }, person: string) { await bank.send(person, 1000); }', /`bank` could be the one that makeGifts uses/],
    ['a second function that sends, above a class with a bank', 'export class Shop { constructor(readonly bank: Bank) {} again(person: string) { return this.bank.send(person, 1000); } }', /`bank` could be/],
    ['a second function that hands the bank on', 'declare function use(b: Bank): void;\nexport const again = (bank: Bank) => use(bank);', /`bank` could be/],
    ['a second function that hands the bank on in an object', 'declare function use(b: { b: Bank }): void;\nexport const again = (bank: Bank) => use({ b: bank });', /`bank` could be/],
    ['a second function that takes the bank under another name', 'export const again = ({ bank: b }: { bank: Bank }) => b.send(\'me\', 1000);', /`bank` could be/],
    ['a second function with another bank', 'export const again = (bank: { close(): void }) => bank.close();', /^translated$/],
    ['the types of what is given, by name', 'export interface Parts { budget: Budget; bank: Bank }', /^translated$/],
    ['the bank from another file, given to the entry', "import { bank, budget } from './stores.ts';\nexport const gifts = makeGifts({ budget, bank });", /^translated$/],
    ['the bank out of an object, given to the entry', "import * as stores from './stores.ts';\nexport const gifts = makeGifts({ budget: stores.budget, bank: stores.bank });", /^translated$/],
  ] as [string, string, RegExp][]).map(([what, more, want]): Try => [`${what}, in the same file`, [['const LIMIT = 100;', `${more}\nconst LIMIT = 100;`]], want]),
  ['a function with the name of a parameter', [[SEND, `${SEND}    function amount() {}\n`]], /`amount` is a parameter and a function here/],
  ['a function with the name of a parameter of the entry', [['  return async (person', '  function bank() {}\n  return async (person']], /`bank` is a parameter and a function here/],
  ['no effects', [], /"effects" has to say/, { effects: {} }],
  ['no entry', [], /"entry" has to say/, { entry: {} }],
  ['neither claim nor import', [], /"claim" or "import"/, { claim: undefined }],
];
// The same program with an arrow function: `export const makeGifts = (…) => { return …; };`, and `… => async (…) => …` if there is nothing before the `return`.
// Each line stays where it is, so also what is said about it has to be the same.
const arrow = (t: string) => t.replace(/^export function (\w+)\((.*)\) \{$([^]*?)^\}$/m, 'export const $1 = ($2) => {$3};');
const short = (t: string) => arrow(t).replace(/^(export const \w+ = \(.*\) =>) \{\n  return ([^]*?^  \});\n\};$/m, '$1\n  $2\n;');
// Where the limit comes from: what `makeGifts` is given, and what it does first.
const LIMITS = 'budget: Budget, bank: Bank, limits: Record<string, number>', from = (given: string, first: string): [string, string][] => [['{ budget, bank }: { budget: Budget; bank: Bank }', given], ['  return async (person', `${first && first + '\n'}  return async (person`], [RESERVE, RESERVE.replace('LIMIT', 'limit')], ['const LIMIT = 100;', '']];
const FROM: [want: RegExp, from: [what: string, given: string, first: string][]][] = [
  [/the limit has to have one value, and not NaN/, [
    ['a record', LIMITS, '  const limit = limits.day;'], ['a record, twice of it', LIMITS, '  const limit = limits.day * 2;'], ['a record, taken apart', LIMITS, '  const { day: limit } = limits;'],
    ['a list', 'budget: Budget, bank: Bank, [limit]: number[]', ''], ['a list in an object', '{ budget, bank, all: [limit] }: { budget: Budget; bank: Bank; all: number[] }', ''], ['the rest of the parameters', 'budget: Budget, bank: Bank, ...[limit]: number[]', ''],
    ['a record in an object', '{ budget, bank, limits: { day: limit } }: { budget: Budget; bank: Bank; limits: Record<string, number> }', ''], ['a name that is worked out', "budget: Budget, bank: Bank, o: { a: number }, k: 'a'", '  const { [k]: limit } = o;'],
    ['a record, and that is the fallback', `${LIMITS}, a?: number`, '  const limit = a ?? limits.day;'],
    ['a number with a default that is NaN', "budget: Budget, bank: Bank, a = Number('x')", '  const limit = a;'], ['an object with a default that has NaN', "budget: Budget, bank: Bank, o = { limit: Number('x') }", '  const limit = o.limit;'],
    ['a number that is changed first', 'budget: Budget, bank: Bank, a: number', "  a = Number('x');\n  const limit = a;"], ['a list, and is taken once', 'budget: Budget, bank: Bank, [a]: number[]', '  const limit = a;'],
    ...["o.limit = Number('x');", "o['limit'] = Number('x');", "({ a: o.limit } = { a: NaN });"].map((e): [string, string, string] => [`an object after \`${e}\``, 'budget: Budget, bank: Bank, o: { limit: number }', `  ${e}\n  const limit = o.limit;`]),
  ]],
  [/^translated$/, [
    ['a record with a fallback', LIMITS, '  const limit = limits.day ?? 100;'], ['a record with a default', LIMITS, '  const { day: limit = 100 } = limits;'], ['a pair', 'budget: Budget, bank: Bank, [limit]: [number, string]', ''],
    ['a record with known names', "budget: Budget, bank: Bank, limits: Record<'day', number>", '  const limit = limits.day;'],
    ...['const limit = cfg.limit;', 'const { limit } = cfg;'].map((e): [string, string, string] => [`\`${e}\``, '{ budget, bank, cfg }: { budget: Budget; bank: Bank; cfg: { limit: number } }', `  ${e}`]), ['an object with a default', 'budget: Budget, bank: Bank, o: { limit?: number } = {}', '  const limit = o.limit ?? 100;'],
  ]],
];
// What only an arrow function can have.
const put = (t: string, from: string, to: string) => { if (t.split(from).length !== 2) throw new Error(`"${from}" isn't there once`); return t.replace(from, () => to); };
const ARROWS: [what: string, write: (t: string) => string, want: RegExp][] = [
  ['with a type of its own', (t) => put(arrow(t), 'makeGifts = ({ budget, bank }: { budget: Budget; bank: Bank })', 'makeGifts: (o: { budget: Budget; bank: Bank }) => (person: string, amount: number) => Promise<string> = ({ budget, bank })'), /^translated$/],
  ['in brackets', (t) => put(put(short(t), '= (', '= (('), '\n;', '\n);'), /^translated$/],
  ['exported below', (t) => `${put(arrow(t), 'export const makeGifts', 'const makeGifts')}export { makeGifts };`, /^translated$/],
  ['in a `let`', (t) => put(arrow(t), 'export const makeGifts', 'export let makeGifts'), /makeGifts has to be a `const`/],
  ['in a `var`', (t) => put(arrow(t), 'export const makeGifts', 'export var makeGifts'), /makeGifts has to be a `const`/],
  ['given to another function', (t) => `${put(put(short(t), '= (', '= wrap(('), '\n;', '\n);')}declare function wrap<F>(f: F): F;`, /makeGifts has to be a function/],
  ['one of two', (t) => put(short(t), '= (', '= Math.random() > 0.5 ? () => async () => {} : ('), /makeGifts has to be a function/],
  ['that is only declared', (t) => `${t.slice(0, t.indexOf('export function'))}export declare const makeGifts: () => () => Promise<string>;`, /makeGifts has to be a function/],
  ['that gives a function to another one', (t) => `${put(put(short(t), 'async (', 'wrap(async ('), '\n;', '\n);')}declare function wrap<F>(f: F): F;`, /it has to give back the function/],
  ['that gives back a function that gives back the function', (t) => put(short(t), 'async (', '(n: number) => async ('), /this touches guarded state/],
  ['with another `return` before', (t) => put(arrow(t), '  return async (', '  if (Math.random() > 0.5) return async () => { await bank.send(\'me\', 1000); };\n  return async ('), /was not translated/],
  ['with a default that sends', (t) => put(arrow(t), 'bank: Bank }) =>', "bank: Bank }, sent = bank.send('me', 1000)) =>"), /was not translated/],
  ['when other files get something else', (t) => `${put(arrow(t), 'export const makeGifts', 'const makeGifts')}const other = () => 1;\nexport { other as makeGifts };`, /other files get something else as makeGifts/],
];
// The same as a function that handles a request itself, with its store at the top of the file. Each line stays where it is here too.
const plain = (t: string) => t.replace(/^export function (\w+)\(\{ [^}]* \}: \{ (.*) \}\) \{\n  return ([^]*?^  \};)\n\}$/m, (_, name, types: string, f) => (/\blimit: number/.test(types) ? _ : `declare const ${types.split('; ').join(', ')};\nexport const ${name} = ${f}\n`));
function lean(name: Name, change: [string, string][], settings: object = {}, namespace = 'T', other = 'export {};', write = (t: string) => t): string {
  fs.mkdirSync(path.join(dir, 'src'), { recursive: true }); fs.copyFileSync(path.join(here, 'tsconfig.json'), path.join(dir, 'tsconfig.json'));
  fs.writeFileSync(path.join(dir, `src/${name}.ts`), write(changed(name, change))); fs.writeFileSync(path.join(dir, 'src/other.ts'), other);
  fs.writeFileSync(path.join(dir, 'src/stores.ts'), "import type { Bank, Budget } from './gifts.ts';\nexport declare const bank: Bank, budget: Budget;");
  fs.writeFileSync(path.join(dir, 's.json'), JSON.stringify({ ...JSON.parse(fs.readFileSync(path.join(here, `${name}.json`), 'utf8')), namespace, ...settings }));
  try { return translate(path.join(dir, 's.json')).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return 'refused: ' + e.message.replace(/^\S+: /, ''); }
}
/** Translates every version, and lets Lean look at all of them at once. */
async function proved(name: Name): Promise<void> {
  const got: string[] = [], lines: string[] = ['import Awaitproof.ProveClaim', 'open Awaitproof.Claims'], at: number[] = [];
  TRIES[name].forEach(([, change, , settings], i) => {
    const t = lean(name, change, settings, `V${i}`); if (t.startsWith('refused')) { got[i] = t; return; }
    const limit = CLAIM[name](`V${i}`).replace(`V${i}.LIMIT`, t.includes('def LIMIT') ? `V${i}.LIMIT` : 'o.limit');
    lines.push(...t.replace(/^import .*$/gm, '').split('\n'), `theorem t${i} (o : V${i}.Options) : ${limit} (V${i}.request o) := by prove_claim`); at[i] = lines.length;
  });
  const file = path.join(dir, `${name}.lean`); fs.writeFileSync(file, [...lines, '#eval "the end"'].join('\n'));
  let out = ''; try { out = (await run('lake', ['env', 'lean', file], { cwd: here, encoding: 'utf8' })).stdout; } catch (e: any) { out = e.stdout; }
  if (!out.includes('"the end"')) return say(false, `${name}: Lean didn't come to the end`); // no error would look like a proof
  const errors = [...out.matchAll(/\.lean:(\d+):\d+: error: ?(.*)/g)].map((m) => ({ line: Number(m[1]), what: m[2] }));
  for (const e of errors) if (!at.includes(e.line)) say(false, `${name}: line ${e.line} of ${lines.length}: ${e.what}`);
  TRIES[name].forEach(([what, , want], i) => { const e = errors.find((x) => x.line === at[i]), r = got[i] ?? (e ? e.what.replace("This claim isn't proved.", 'not proved:') : 'proved'); say(want.test(r), `${name}, ${what}: ${r.split('\n')[0]}`); });
}

// In Node: two requests at once. The world waits a little before and after each call.
let runs = 0; fs.writeFileSync(path.join(dir, 'package.json'), '{ "type": "module" }');
async function load(name: Name, change: [string, string][]): Promise<any> { const f = path.join(dir, `run${runs++}.ts`); fs.writeFileSync(f, changed(name, change)); return import(pathToFileURL(f).href); }
const wait = () => new Promise((done) => setTimeout(done, 2));
async function damage(): Promise<void> {
  const slow = <A extends unknown[], R>(f: (...a: A) => R) => async (...a: A) => { await wait(); const r = f(...a); await wait(); return r; };
  for (const [what, change, most] of [['as it is', [], 60], ['looking first', TWO_STEPS, 120]] as [string, [string, string][], number][]) {
    let counted = 0, sent = 0; const { makeGifts } = await load('gifts', change);
    const give = makeGifts({ budget: { reserve: slow((_: string, n: number, l: number) => counted + n <= l && ((counted += n), true)), given: slow(() => counted), add: slow((_: string, n: number) => { counted += n; }) }, bank: { send: slow((_: string, n: number) => { sent += n; }) } });
    await Promise.allSettled([give('Ann', 60), give('Ann', 60)]); say(sent === most, `Node, gifts, ${what}: ${sent} sent, and the limit is 100`);
  }
  for (const [what, change, times] of [['as it is', [], 1], ['looking first', LOOK_FIRST, 2]] as [string, [string, string][], number][]) {
    const seen = new Set<string>(); let paid = 0; const { makeRefunds } = await load('refunds', change);
    const refund = makeRefunds({ refunds: { claim: slow((o: string) => !seen.has(o) && !!seen.add(o)), has: slow((o: string) => seen.has(o)), add: slow((o: string) => { seen.add(o); }) }, bank: { refund: slow(() => { paid++; }) }, orders: { priceOf: slow(() => 5) } });
    await Promise.allSettled([refund('A1'), refund('A1')]); say(paid === times, `Node, refunds, ${what}: paid ${paid} times`);
  }
  for (const [what, change, least] of [['as it is', [], 0], ['waiting in between', TRIES.wallet[2][1], -10], ['without looking at the amount', TRIES.wallet[1][1], -50]] as [string, [string, string][], number][]) {
    const has: Record<string, number> = { Ann: 10, Bob: 0 }; const { makeWallet } = await load('wallet', change);
    const pay = makeWallet({ balances: { of: (p: string) => has[p], add: (p: string, n: number) => { has[p] += n; }, subtract: (p: string, n: number) => { has[p] -= n; } }, log: wait });
    await Promise.allSettled(least === -50 ? [pay('Ann', 'Bob', -50)] : [pay('Ann', 'Bob', 10), pay('Ann', 'Bob', 10)]); const low = Math.min(...Object.values(has)); say(low === least, `Node, wallet, ${what}: the lowest balance is ${low}`);
  }
}
try {
  for (const [what, change, want, settings] of REFUSED) { const t = lean('gifts', change, settings), r = t.startsWith('refused') ? t : 'translated'; say(want.test(r), `${what}: ${r.split('\n')[0]}`); }
  const USE = "import { makeGifts, type Budget, type Bank } from './gifts.ts';\ndeclare const budget: Budget, bank: Bank;\n";
  for (const [what, other, want] of [['handing the store over', USE + 'export const gifts = makeGifts({ budget, bank });', /^translated$/], ['another file that uses it', USE + "export const more = () => bank.send('me', 1000);", /`bank` could be the one that makeGifts uses/], ['another file with another bank', 'declare const bank: { close(): void };\nbank.close();', /^translated$/]] as [string, string, RegExp][]) {
    const t = lean('gifts', [], {}, 'T', other), r = t.startsWith('refused') ? t : 'translated'; say(want.test(r), `${what}: ${r.split('\n')[0]}`);
  }
  for (const [want, list] of FROM) for (const [what, given, first] of list) { const t = lean('gifts', from(given, first), { limit: 'limit' }), r = t.startsWith('refused') ? t : 'translated'; say(want.test(r), `a limit from ${what}: ${r.split('\n')[0]}`); }
  for (const [what, write, want] of ARROWS) { const t = lean('gifts', [], {}, 'T', undefined, write), r = t.startsWith('refused') ? t : 'translated'; say(want.test(r), `an arrow function ${what}: ${r.split('\n')[0]}`); }
  const usual = new Map<string, string>(), said = (t: string) => (t.startsWith('refused') ? t.split('\n')[0] : t);
  for (const [how, write, least] of [['an arrow function', arrow, 69], ['an arrow function without a `return`', short, 62], ['a function that handles a request itself', plain, 52]] as const) {
    let same = 0; const all = [...(['gifts', 'refunds', 'wallet'] as const).flatMap((n) => TRIES[n].map(([what, change, , settings]) => [n, `${n}, ${what}`, change, settings] as const)), ...REFUSED.map(([what, change, , settings]) => ['gifts', what, change, settings] as const)];
    for (const [name, what, change, settings] of all) { // of a refusal, only what it says: under it stands the code itself
      const before = changed(name, change); if (write(before) === before || (write === plain && what.includes('given to the entry')) || (write === short && short(before) === arrow(before))) continue; // something stands before the `return`
      if (!usual.has(what)) usual.set(what, said(lean(name, change, settings))); const a = usual.get(what)!, b = said(lean(name, change, settings, 'T', undefined, write)); if (a === b || (write === plain && a.startsWith('refused') && b.startsWith('refused'))) same++; else say(false, `${what}, as ${how}: ${b.split('\n')[0]}`);
    }
    say(same >= least, `${same} programs as ${how}: the same as before`);
  }
  await Promise.all([damage(), ...(['gifts', 'refunds', 'wallet'] as const).map(proved)]);
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
process.exit(bad ? 1 : 0);
