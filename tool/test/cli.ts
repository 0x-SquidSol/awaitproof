// Runs the command `awaitproof` in small projects, with the answers that a person would type, and looks at what it says.
//   node tool/test/cli.ts            as it stands in `tool`
//   node tool/test/cli.ts packed     as a package that is installed in the project
import { spawn, spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { CLAIMS } from '../overlapping.ts';
import { ROLES } from '../words.ts';

const repo = path.resolve(import.meta.dirname, '../..'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-cli-')), packed = process.argv[2] === 'packed';
let bad = 0; const say = (ok: boolean, what: string, more = '') => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}${ok ? '' : `\n${more}`}`); };
let cli = path.join(repo, 'tool/cli.ts');
if (packed) { // `npm` is a script on Windows, which only a shell starts
  const npm = (args: string, cwd: string) => { const r = spawnSync(`npm ${args}`, { cwd, shell: true, encoding: 'utf8' }); if (r.status !== 0) throw new Error(`npm ${args}\n${r.stdout}${r.stderr}`); return r.stdout; };
  const [{ filename, files }] = JSON.parse(npm(`pack --json --ignore-scripts --pack-destination "${dir}"`, (spawnSync(process.execPath, ['tool/build.ts'], { cwd: repo, stdio: 'inherit' }), repo)));
  const names = files.map((f: { path: string }) => f.path); say(names.includes('dist/cli.js') && names.includes('lean/Awaitproof/ProveClaim.lean') && !names.some((f: string) => /^(tool|examples|node_modules)\/|\.lake|\.olean/.test(f)), 'the package has what it needs, and nothing else', names.join('\n'));
  fs.writeFileSync(path.join(dir, 'package.json'), '{ "name": "app", "private": true }'); npm(`install --no-audit --no-fund "./${filename}"`, dir); cli = path.join(dir, 'node_modules/awaitproof/dist/cli.js');
  const npx = spawnSync('npx --no-install awaitproof --version', { cwd: dir, shell: true, encoding: 'utf8' }); say(npx.stdout.trim() === JSON.parse(fs.readFileSync(path.join(repo, 'package.json'), 'utf8')).version, 'it brings the command `awaitproof`', npx.stdout + npx.stderr);
}
const CACHE = path.join(dir, 'cache'), TSCONFIG = JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, types: [] } });
type Ran = { code: number | null; out: string };
/** Runs it in the project `name`, which first gets these files. `answers` are what is typed. */
function run(name: string, files: Record<string, string>, args: string[] = [], answers: (string | number)[] = [], env: Record<string, string | undefined> = {}): Promise<Ran> {
  const project = path.join(dir, 'projects', name); fs.mkdirSync(path.join(project, 'src'), { recursive: true });
  for (const [f, text] of Object.entries({ 'tsconfig.json': TSCONFIG, ...files })) if (text) fs.writeFileSync(path.join(project, f), text);
  return new Promise((done) => { const p = spawn(process.execPath, [cli, ...args], { cwd: project, env: { ...process.env, AWAITPROOF_CACHE: CACHE, ...env } }); let out = ''; for (const s of [p.stdout, p.stderr]) s.setEncoding('utf8').on('data', (t) => { out += t; }); p.stdin.on('error', () => {}); p.stdin.end(answers.map((a) => `${a}\n`).join('')); p.on('close', (code) => done({ code, out })); });
}
const settings = (name: string) => JSON.parse(fs.readFileSync(path.join(dir, 'projects', name, 'awaitproof.json'), 'utf8')).proofs;
const want = (what: string, r: Ran, code: number, ...texts: (string | RegExp)[]) => { const no = texts.filter((t) => (typeof t === 'string' ? !r.out.includes(t) : !t.test(r.out))); say(r.code === code && !no.length, what, `ended with ${r.code}, wanted ${code}; missing: ${no.join(' | ')}\n${r.out}`); };

const example = (n: string) => fs.readFileSync(path.join(repo, 'examples/shop/src', `${n}.ts`), 'utf8');
const TWO_STEPS = `export interface Refunds { has(order: string): Promise<boolean>; add(order: string): Promise<void> }
export interface Bank { refund(order: string): Promise<void> }
export function makeRefunds({ refunds, bank }: { refunds: Refunds; bank: Bank }) {
  return async (order: string): Promise<string> => {
    if (await refunds.has(order)) return 'already paid back';
    await refunds.add(order);
    await bank.refund(order);
    return 'paid back';
  };
}
`;
const gifts = (params: string, limit: string, more = '') => `export interface Budget { reserve(person: string, amount: number, limit: number): Promise<boolean>; log(text: string): void }
export interface Bank { send(from: string, person: string, amount: number): Promise<void> }
export function makeGifts(${params}) {${more}
  return async (person: string, amount: number): Promise<string> => {
    if (!(amount > 0)) return 'ask for more than nothing';
    budget.log('asked');
    if (!(await budget.reserve(person, amount, ${limit}))) return 'that is too much';
    await bank.send('us', person, amount);
    return 'sent';
  };
}
`;
const APART = '{ budget, bank, limit }: { budget: Budget; bank: Bank; limit: number }', GIFTS = { claim: 'limit', limit: 'limit', entry: { file: 'src/gifts.ts', function: 'makeGifts' }, effects: { 'budget.reserve': 'tryAddFor', 'bank.send': 'sendFor' }, effectArgs: { 'bank.send': [1, 2] }, harmless: ['budget.log'] };
const file = (proofs: object) => JSON.stringify({ proofs }), REFUNDS = { claim: 'once', entry: { file: 'src/refunds.ts', function: 'makeRefunds' }, effects: { 'refunds.claim': 'take', 'bank.refund': 'pay' }, effectArgs: { 'bank.refund': [0] } };

const TESTS: (() => Promise<void>)[] = [
  async () => {
    want('a refund in two steps, asked and checked', await run('refunds', { 'src/refunds.ts': TWO_STEPS }, [], [2, 1, 1, 3]), 1, 'NOT PROVED  refunds', 'lost after `bank.refund` (src/refunds.ts:7)', 'from `refunds.has` to `refunds.add`', '0 of 1 proved');
    say(JSON.stringify(settings('refunds')) === JSON.stringify({ refunds: { claim: 'once', entry: { file: 'src/refunds.ts', function: 'makeRefunds' }, effects: { 'refunds.has': 'has', 'refunds.add': 'mark', 'bank.refund': 'pay' } } }), 'its settings', JSON.stringify(settings('refunds')));
    want('repaired, with the old settings', await run('refunds', { 'src/refunds.ts': example('refunds') }), 2, 'REFUSED  refunds', '`awaitproof init` asks again');
    want('repaired, asked again', await run('refunds', {}, ['init', 'src/refunds.ts'], [2, 4, 3, 3, 1]), 0, 'PROVED  refunds', 'refunds.claim  remembers it, and answers whether it was new, all in one step', '1 of 1 proved');
    say(Object.keys(settings('refunds')).join() === 'refunds', 'the new answers are in the place of the old ones');
    want('added to the ones that are there', await run('refunds', { 'src/wallet.ts': example('wallet') }, ['init'], [2, 3, 1, 2, 1]), 0, 'PROVED  wallet');
    say(Object.keys(settings('refunds')).join() === 'refunds,wallet', 'both are there', JSON.stringify(settings('refunds')));
    want('one by its name', await run('refunds', {}, ['check', 'refunds']), 0, '1 of 1 proved');
    want('all, and one of them is wrong now', await run('refunds', { 'src/refunds.ts': example('refunds').replace("if (!(await refunds.claim(order))) return 'already paid back';", 'await refunds.claim(order);') }), 1, 'NOT PROVED  refunds', 'PROVED  wallet', '1 of 2 proved');
  },
  async () => { // the same with arrow functions: the same questions, settings and answers
    const arrow = (t: string) => t.replace(/^export function (\w+)\((.*)\) \{$([^]*?)^\}$/m, 'export const $1 = ($2) => {$3};'), short = (t: string) => arrow(t).replace(/=> \{\n  return ([^]*?^  \});\n\};$/m, '=>\n  $1\n;');
    want('an arrow function in two steps', await run('arrow', { 'src/refunds.ts': arrow(TWO_STEPS) }, [], [2, 1, 1, 3]), 1, 'This is about makeRefunds in src/refunds.ts.', 'NOT PROVED  refunds', 'lost after `bank.refund` (src/refunds.ts:7)');
    want('an arrow function without a `return`', await run('arrow', { 'src/refunds.ts': short(example('refunds')) }, ['init'], [2, 4, 3, 3, 1]), 0, 'PROVED  refunds');
    say(JSON.stringify(settings('arrow').refunds.entry) === JSON.stringify(REFUNDS.entry), 'its settings', JSON.stringify(settings('arrow')));
    want('two arrow functions, and one that isn\'t meant', await run('arrow', { 'src/gifts.ts': `export const twice = (n: number) => n * 2;\n${short(gifts(APART, 'limit'))}` }, ['init'], [1, 1, 2, 'x', 7, 2, 1, 2, 2]), 0, '1. makeGifts  (src/gifts.ts)\n  2. makeRefunds', 'The limit is `limit`.', 'PROVED  gifts');
    say(JSON.stringify(settings('arrow').gifts) === JSON.stringify(GIFTS), 'the settings of the second', JSON.stringify(settings('arrow')));
    want('a limit taken once in an arrow function', await run('arrow', { 'src/gifts.ts': arrow(gifts('budget: Budget, bank: Bank, o: { limit: number }', 'limit', '\n  const limit = o.limit;')) }, ['check', 'gifts']), 0, 'PROVED  gifts');
    want('an arrow function in a `let`', await run('arrow', { 'src/gifts.ts': arrow(gifts(APART, 'limit')).replace('export const makeGifts', 'export let makeGifts') }, ['check', 'gifts']), 2, 'makeGifts has to be a `const`');
  },
  async () => { // functions that handle a request themselves, with a store that they import
    const SERVICES = `export interface Refunds { has(order: string): Promise<boolean>; add(order: string): Promise<void>; claim(order: string): Promise<boolean>; find(order: string): Promise<string> }
export interface Bank { refund(order: string): Promise<void> }
declare function connect<T>(): T;
export const refunds: Refunds = connect(), bank: Bank = connect();
`, body = (...lines: string[]) => `export async function refund(order: string): Promise<string> {\n${lines.map((l) => `  ${l}\n`).join('')}  return 'paid back';\n}\n`, CLAIM = "if (!(await refunds.claim(order))) return 'already paid back';";
    want('a plain function in two steps', await run('plain', { 'src/services.ts': SERVICES, 'src/refunds.ts': `import { bank, refunds } from './services.js';\n${body("if (await refunds.has(order)) return 'already paid back';", 'await refunds.add(order);', 'await bank.refund(order);')}` }, [], [2, 1, 1, 3]), 1, 'This is about refund in src/refunds.ts.', 'NOT PROVED  refund', 'lost after `bank.refund` (src/refunds.ts:5)');
    want('repaired, with a function next to it', await run('plain', { 'src/refunds.ts': `import { bank, refunds } from './services.js';\nconst pay = async (order: string) => { await bank.refund(order); };\n${body(CLAIM, 'await pay(order);')}` }, ['init'], [2, 3, 3, 1]), 0, 'This is about refund in src/refunds.ts.', 'PROVED  refund');
    say(JSON.stringify(settings('plain')) === JSON.stringify({ refund: { claim: 'once', entry: { file: 'src/refunds.ts', function: 'refund' }, effects: { 'refunds.claim': 'take', 'bank.refund': 'pay' } } }), 'its settings', JSON.stringify(settings('plain')));
    want('another file reads the same store', await run('plain', { 'src/find.ts': `import { refunds as r } from './services.js';\nconst look = (order: string) => r.find(order);\nexport const both = async (a: string, b: string) => [await look(a), await look(b)];\n` }), 2, 'REFUSED  refund', '`refunds.find` (src/find.ts:2)', '"harmless": ["refunds.find"]');
    want('which is said to be harmless', await run('plain', { 'awaitproof.json': file({ refund: { ...settings('plain').refund, harmless: ['refunds.find'] } }) }), 0, 'PROVED  refund');
    const ONLY = { 'tsconfig.json': TSCONFIG.replace(/\}$/, ',"include":["src"]}') }, ignore = (ignoreFiles: unknown) => ({ ...ONLY, 'awaitproof.json': file({ refund: { ...settings('plain').refund, ignoreFiles } }) });
    want('a script that the program leaves out', await run('plain', { ...ONLY, 'pay.ts': `import { bank } from './src/services.js';\nawait bank.refund('x');\n` }), 2, 'REFUSED  refund', 'pay.ts:1', '"ignoreFiles": ["pay.ts"]');
    want('ignored, but not in a list', await run('plain', ignore('pay.ts')), 2, '"ignoreFiles" has to be a list of texts');
    want('ignored', await run('plain', ignore(['pay.ts'])), 0, 'PROVED  refund');
    want('another file pays too', await run('plain', { 'src/again.ts': `import { bank as b } from './services.js';\nexport const again = (order: string) => b.refund(order);\n` }), 2, 'src/again.ts:2', 'refund uses `bank` too');
    const DB = `export async function claim(order: string): Promise<boolean> { return order !== ''; }\nexport async function find(order: string): Promise<string> { return order; }\n`;
    want('a store that is a file of functions', await run('files', { 'src/db.ts': DB, 'src/bank.ts': 'export async function pay(order: string): Promise<void> { order; }\n', 'src/refunds.ts': `import { claim, find } from './db.js';\nimport * as bank from './bank.js';\nexport const twice = (n: number) => n * 2;\n${body('await find(order);', "if (!(await claim(order))) return 'already paid back';", 'await bank.pay(order);')}` }, [], [2, 4, 3, 3]), 0, 'This is about refund in src/refunds.ts.', 'PROVED  refund');
    say(JSON.stringify(settings('files').refund.effects) === '{"claim":"take","bank.pay":"pay"}' && JSON.stringify(settings('files').refund.harmless) === '["find"]', 'its settings', JSON.stringify(settings('files')));
    const gift = (limit: string, more = '') => `import { bank, budget, TOP } from './services.js';\nconst LIMIT = 100;\nTOP;\nexport async function gift(person: string, amount: number${more}): Promise<string> {\n  if (!(amount > 0)) return 'no';\n  if (!(await budget.reserve(person, amount, ${limit}))) return 'that is too much';\n  await bank.send(person, amount);\n  return 'sent';\n}\n`;
    const MONEY = `export interface Budget { reserve(person: string, amount: number, limit: number): Promise<boolean> }\nexport interface Bank { send(person: string, amount: number): Promise<void> }\ndeclare function connect<T>(): T;\nexport const budget: Budget = connect(), bank: Bank = connect();\nexport const TOP = 50;\n`;
    want('a limit at the top of the file', await run('plain-limit', { 'src/services.ts': MONEY, 'src/gifts.ts': gift('LIMIT') }, [], [1, 2, 2, 1, 2, 2]), 0, 'The limit is `LIMIT`.', 'PROVED  gift');
    want('a limit that is imported', await run('plain-limit', { 'src/gifts.ts': gift('TOP') }, ['init'], [1, 2, 2, 1, 2, 2, 1]), 0, 'The limit is `TOP`.', 'PROVED  gift');
    want('a limit that comes with the request', await run('plain-limit', { 'src/gifts.ts': gift('limit', ', limit: number') }, ['init'], [1, 2, 2, 1, 2, 1, 1]), 2, '1. LIMIT, which is 100\n  2. TOP, from \'./services.js\'\n  3. A number', 'REFUSED  gift', 'could be NaN');
  },
  async () => { // the routes of a web server
    const APP = `export interface Refunds { claim(order: string): Promise<boolean>; find(order: string): Promise<string> }
export interface Bank { refund(order: string): Promise<void> }
declare function connect<T>(): T;
export const refunds: Refunds = connect(), bank: Bank = connect();
export interface Req { body: any; params: Record<string, string> }
export interface Res { status(n: number): Res; send(text: string): void }
export type Handler = (req: Req, res: Res) => unknown;
export declare const app: { get(path: string, h: Handler): void; post(path: string, h: Handler): void }, onRequest: (h: Handler) => Handler;
`, IMPORT = `import { app, bank, onRequest, refunds, type Handler } from './things.js';\nonRequest;\n`, body = (first: string) => `async (req, res) => {\n  ${first}\n  if (!(await refunds.claim(order))) { res.status(409).send('already paid back'); return; }\n  await bank.refund(order);\n  res.send('paid back');\n}`;
    const CHECKED = "const { order } = req.body; if (typeof order !== 'string') return;", hello = `app.get('/', (req, res) => { res.send('hello'); });\n`;
    want('a route', await run('route', { 'src/things.ts': APP, 'src/app.ts': `${IMPORT}${hello}app.post('/orders/:id/refund', ${body('const order = req.params.id;')});\n` }, [], [2, 3, 3]), 0, 'This is about POST /orders/:id/refund in src/app.ts.', 'PROVED  orders-refund', 'src/app.ts, POST /orders/:id/refund');
    say(JSON.stringify(settings('route')) === JSON.stringify({ 'orders-refund': { claim: 'once', entry: { file: 'src/app.ts', route: 'POST /orders/:id/refund' }, effects: { 'refunds.claim': 'take', 'bank.refund': 'pay' } } }), 'its settings', JSON.stringify(settings('route')));
    want('a route that wasn\'t checked', await run('route', { 'src/app.ts': `${IMPORT}app.post('/orders/:id/refund', ${body('const { order } = req.body;')});\n` }, ['init'], [2, 3, 3, 1]), 2, 'REFUSED  orders-refund', "`if (typeof order !== 'string') return`");
    want('and then was, with the same settings', await run('route', { 'src/app.ts': `${IMPORT}app.post('/orders/:id/refund', ${body(CHECKED)});\n` }), 0, 'PROVED  orders-refund');
    want('two routes in a function, and a function that only adds them', await run('routes', { 'src/things.ts': APP, 'src/app.ts': `${IMPORT}export function routes() {\n  const pay = async (order: string) => { await bank.refund(order); };\n  app.get('/order', async (req, res) => { res.send(await refunds.find(req.params.order)); });\n  app.post('/', ${body(CHECKED).replace('bank.refund', 'pay')});\n}\n` }, [], [2, 2, 3, 3, 4]), 0, '1. GET /order  (src/app.ts)\n  2. POST /  (src/app.ts)\n>', 'PROVED  post');
    say(JSON.stringify(settings('routes').post.harmless) === '["refunds.find"]', 'what the other route calls is harmless', JSON.stringify(settings('routes')));
    const GIVEN = 'app: Server, { refunds, bank }: { refunds: Refunds; bank: Bank }', TYPES = `import { app as server, type Bank, type Handler, type Refunds } from './things.js';\ntype Server = typeof server;\n`, adds = (inner: string, given = GIVEN) => `${TYPES}export function routes(${given}) {\n  ${inner}\n}\n`;
    want('routes in a function that is given the store', await run('given', { 'src/things.ts': APP, 'src/app.ts': adds(`${hello}  app.post('/refund', ${body(CHECKED)});\n  app.get('/order', async (req, res) => { res.send(await refunds.find(req.params.order)); });`), 'src/main.ts': `import { routes } from './app.js';\nimport { app, bank, refunds } from './things.js';\nroutes(app, { refunds, bank });\n` }, [], [1, 2, 3, 3, 4]), 0, '1. POST /refund  (src/app.ts)\n  2. GET /order  (src/app.ts)\n>', 'PROVED  refund');
    say(JSON.stringify(settings('given')) === JSON.stringify({ refund: { claim: 'once', entry: { file: 'src/app.ts', route: 'POST /refund' }, effects: { 'refunds.claim': 'take', 'bank.refund': 'pay' }, harmless: ['refunds.find'] } }), 'its settings', JSON.stringify(settings('given')));
    want('and then another route pays', await run('given', { 'src/app.ts': adds(`app.post('/refund', ${body(CHECKED)});\n  app.post('/again', async (req, res) => { await bank.refund(req.params.order); });`) }), 2, 'REFUSED  refund', 'src/app.ts:10', 'uses `bank.refund` too');
    want('and then it is in two steps', await run('given', { 'src/app.ts': adds(`app.post('/refund', ${body(CHECKED).replace("if (!(await refunds.claim(order))) { res.status(409).send('already paid back'); return; }", 'await refunds.claim(order);')});`) }), 1, 'NOT PROVED  refund');
    want('handled by a function next to it', await run('next', { 'src/things.ts': APP, 'src/app.ts': adds(`const { refunds, bank } = o;\n  const refund: Handler = ${body(CHECKED)};\n  app.post('/refund', refund);`, 'app: Server, o: { refunds: Refunds; bank: Bank }') }, [], [2, 3, 3]), 0, 'This is about POST /refund in src/app.ts.', 'PROVED  refund');
    want('a limit that the function is given', await run('given-limit', { 'src/things.ts': APP, 'src/app.ts': `${TYPES}interface Budget { reserve(amount: number, limit: number): Promise<boolean> }\ninterface Sender { send(amount: number): Promise<void> }\nexport function routes(app: Server, { budget, sender, limit }: { budget: Budget; sender: Sender; limit: number }) {\n  app.post('/gift', async (req, res) => {\n    const amount = Number(req.body.amount);\n    if (!(amount > 0)) return;\n    if (!(await budget.reserve(amount, limit))) return;\n    await sender.send(amount);\n    res.send('sent');\n  });\n}\n` }, [], [1, 1, 2, 1, 2, 2]), 0, 'The limit is `limit`.', 'PROVED  gift');
    want('a route that names its function', await run('handler', { 'src/things.ts': APP, 'src/app.ts': `${IMPORT}const refund: Handler = ${body(CHECKED)};\napp.post('/refund', refund);\n` }, [], [2, 3, 3]), 0, 'This is about refund in src/app.ts.', 'PROVED  refund');
    want('a function that a framework gets', await run('framework', { 'src/things.ts': APP, 'src/app.ts': `${IMPORT}export const refund = onRequest(${body(CHECKED)});\n` }, [], [2, 3, 3]), 0, 'This is about refund in src/app.ts.', 'PROVED  refund');
  },
  async () => {
    want('a limit for each person, that is taken apart', await run('apart', { 'src/gifts.ts': gifts(APART, 'limit') }, ['--lean', 'lean'], [1, 2, 'x', 7, 2, 1, 2, 2]), 0, 'A number from 1 to 4', 'The limit is `limit`.', 'PROVED  gifts', 'Never more than `limit` leaves, for each one');
    say(JSON.stringify(settings('apart')) === JSON.stringify({ gifts: GIFTS }), 'its settings', JSON.stringify(settings('apart')));
    say(fs.readFileSync(path.join(dir, 'projects/apart/lean/gifts.lean'), 'utf8').includes('Limit.NeverMoreThan o.limit (Code.request o)'), 'the Lean file is there to read');
    want('with a function that uses the limit', await run('apart', { 'src/gifts.ts': gifts(APART, 'limit', '\n  const left = (n: number) => limit - n;').replace("budget.log('asked');", "if (left(amount) < 0) return 'far too much';") , 'awaitproof.json': file({ gifts: { ...GIFTS, harmless: [] } }) }), 0, 'PROVED  gifts');
    want('the store is told twice the limit', await run('apart', { 'src/gifts.ts': gifts(APART, 'limit * 2'), 'awaitproof.json': file({ gifts: GIFTS }) }), 1, 'NOT PROVED  gifts');
  },
  async () => {
    const o = 'o: { budget: Budget; bank: Bank; limit: number }', code = gifts(o, 'o.limit').replace(/(?<!\w)(budget|bank)\.(?=\w+\()/g, 'o.$1.');
    want('a limit that is looked up each time', await run('outside', { 'src/gifts.ts': code }, [], [1, 2, 2, 1, 2, 2]), 2, '`o.limit` could change while the program runs, so take it once: `const limit = o.limit`', 'Nothing was written');
    want('a limit that is taken once', await run('outside', { 'src/gifts.ts': code.replace('  return async', '  const limit = o.limit;\n  return async').replace('amount, o.limit', 'amount, limit') }, [], [1, 2, 2, 1, 2, 2]), 0, 'The limit is `limit`.', 'PROVED  gifts');
    want('a limit that is a parameter of its own', await run('outside', { 'src/gifts.ts': gifts('budget: Budget, bank: Bank, limit: number', 'limit'), 'awaitproof.json': file({ gifts: GIFTS }) }), 0, 'PROVED  gifts');
    want('a number that is typed in, for all together', await run('number', { 'src/gifts.ts': gifts('{ budget, bank }: { budget: Budget; bank: Bank }', '100') }, [], [1, 1, 2, 1, 2, 1, 'many', 100]), 0, 'Only digits', 'Never more than 100 leaves in all', 'PROVED  gifts');
    want('a number that is too small', await run('number', { 'awaitproof.json': file({ gifts: { ...GIFTS, limit: 99.5 } }) }), 1, 'NOT PROVED  gifts');
    want('a constant', await run('number', { 'src/gifts.ts': `const LIMIT = 100;\n${gifts('{ budget, bank }: { budget: Budget; bank: Bank }', 'LIMIT')}`, 'awaitproof.json': file({ gifts: { ...GIFTS, limit: 'LIMIT' } }) }), 0, 'PROVED  gifts');
  },
  async () => { // what has to be refused, or can't be checked. None of this needs Lean.
    const no = async (what: string, limit: string, code: string, ...texts: string[]) => want(what, await run(`no-${what.replace(/\W/g, '')}`, { 'src/gifts.ts': code, 'awaitproof.json': file({ gifts: { ...GIFTS, limit } }) }), 2, 'REFUSED  gifts', ...texts);
    await no('a limit that changes', 'limit', gifts(APART, 'limit', '\n  limit = 1000;'), 'src/gifts.ts:3: the limit has to have one value');
    await no('a limit that changes in between', 'limit', gifts(APART, 'limit').replace("budget.log('asked');", 'limit++;'), 'the limit has to have one value');
    await no('a limit that is declared again', 'limit', gifts(APART, 'limit', '\n  var limit = 1000;'), 'the limit has to have one value');
    await no('a limit that is taken from a text', 'limit', gifts('{ budget, bank, text }: { budget: Budget; bank: Bank; text: string }', 'limit', '\n  const limit = Number(text);'), 'the limit has to have one value');
    await no('a limit that is made of itself', 'limit', gifts('{ budget, bank }: { budget: Budget; bank: Bank }', 'limit', '\n  const limit: number = limit;'), 'the limit has to have one value');
    await no('a default that is NaN', 'limit', gifts("{ budget, bank, limit = Number('x') }: { budget: Budget; bank: Bank; limit?: number }", 'limit'), 'the limit has to have one value, and not NaN');
    await no('a text that is called a number', 'limit', gifts('{ budget, bank, text }: { budget: Budget; bank: Bank; text: string }', 'limit', '\n  const limit = text as any as number;'), 'the limit has to have one value, and not NaN');
    await no('a limit that could be anything', 'limit', gifts('{ budget, bank, all }: { budget: Budget; bank: Bank; all: any }', 'limit', '\n  const limit: number = all.limit;'), 'the limit has to have one value, and not NaN');
    await no('a limit that is a `let`', 'LIMIT', `let LIMIT = 100;\n${gifts('{ budget, bank }: { budget: Budget; bank: Bank }', 'LIMIT')}`, 'the limit has to have one value');
    await no('a limit that nobody knows before', 'LIMIT', `declare const process: any;\nconst LIMIT = Number(process.env.LIMIT);\n${gifts('{ budget, bank }: { budget: Budget; bank: Bank }', 'LIMIT')}`, "can't work out what `LIMIT` is");
    await no('a limit that is a text', 'limit', gifts(APART.replace('limit: number', 'limit: string'), '100'), "isn't a number");
    await no('a limit that isn\'t there', 'MAX', gifts(APART, 'limit'), 'there is no `MAX`');
    await no('a limit in an object', 'o.limit', gifts(`${APART}, o: { limit: number }`, 'limit'), 'so take it once', 'write "limit": "limit"');
    const set = async (what: string, text: string, ...texts: string[]) => want(what, await run(`set-${what.replace(/\W/g, '')}`, { 'src/refunds.ts': example('refunds'), 'awaitproof.json': text }), 2, ...texts);
    await set('settings that aren\'t JSON', '{', 'awaitproof.json: '); await set('no proofs', '{}', '"proofs" has to name at least one'); await set('something else next to the proofs', '{ "proofs": { "a": {} }, "root": "x" }', 'there is no setting "root"');
    await set('a setting with a mistake in its name', file({ refunds: { ...REFUNDS, effect: {} } }), 'awaitproof.json, "refunds": there is no setting "effect"');
    await set('an entry with a mistake', file({ refunds: { ...REFUNDS, entry: { file: 'src/refunds.ts', fn: 'makeRefunds' } } }), 'there is no setting "fn" in "entry"'); await set('an entry without a function', file({ refunds: { ...REFUNDS, entry: { file: 'src/refunds.ts' } } }), '"entry" has to say the file and the function');
    await set('a function and a route', file({ refunds: { ...REFUNDS, entry: { ...REFUNDS.entry, route: 'POST /refund' } } }), 'it can only be one of them'); await set('a route that isn\'t there', file({ refunds: { ...REFUNDS, entry: { file: 'src/refunds.ts', route: 'POST /refund' } } }), 'there is no route POST /refund in src/refunds.ts');
    await set('no claim', file({ refunds: { ...REFUNDS, claim: undefined } }), '"claim" has to be one of limit, once, balance'); await set('a claim that there isn\'t', file({ refunds: { ...REFUNDS, claim: 'never' } }), 'there is no claim "never"');
    await set('a limit without saying which', file({ refunds: { ...REFUNDS, claim: 'limit', effects: { 'bank.refund': 'sendFor' } } }), '"limit" has to say what the limit is'); await set('a limit that nothing needs', file({ refunds: { ...REFUNDS, limit: 5 } }), '"limit" is only for');
    await set('a call that the claim doesn\'t know', file({ refunds: { ...REFUNDS, effects: { 'refunds.claim': 'toString' } } }), 'can\'t be "toString"'); await set('null', file({ refunds: null }), 'this has to be');
    want('a name that isn\'t there', await run('refused', { 'src/refunds.ts': example('refunds'), 'awaitproof.json': file({ refunds: REFUNDS }) }, ['check', 'refund']), 2, 'has no proof "refund", only refunds');
    want('no Lean', await run('refused', {}, [], [], { PATH: '', Path: '', ELAN_HOME: path.join(dir, 'none'), AWAITPROOF_CACHE: path.join(dir, 'cache2') }), 2, 'awaitproof needs Lean', 'elan-init'); say(!fs.readdirSync(path.join(dir, 'cache2')).length, 'nothing is left of what was begun');
    want('a command that there isn\'t', await run('refused', {}, ['prove']), 2, 'there is no "prove"'); want('an option that there isn\'t', await run('refused', {}, ['--all']), 2, 'there is no "--all"'); want('--lean without a folder', await run('refused', {}, ['--lean']), 2, 'needs a folder');
    want('help', await run('refused', {}, ['--help']), 0, 'awaitproof init'); want('version', await run('refused', {}, ['--version']), 0, /^\d+\.\d+\.\d+\n$/);
    const memory = (store: string, top: string) => ({ 'src/a.ts': `export interface Bank { refund(order: string): Promise<void> }\nexport declare const bank: Bank;\n${top}\nexport async function refund(order: string) {\n  if (${store}.has(order)) return;\n  ${store}.add(order);\n  await bank.refund(order);\n}\n`, 'awaitproof.json': JSON.stringify({ proofs: { refund: { claim: 'once', entry: { file: 'src/a.ts', function: 'refund' }, effects: { [`${store}.has`]: 'has', [`${store}.add`]: 'mark', 'bank.refund': 'pay' } } } }) });
    want('a store that is only in memory', await run('memory', memory('seen', 'const seen = new Set<string>();')), 0, 'PROVED  refund', '`seen` is only kept in memory', 'ONE running server');
    const shared = await run('shared', memory('db', 'export declare const db: { has(o: string): boolean; add(o: string): void };')); want('a store that may be elsewhere', shared, 0, 'PROVED  refund', 'If more than one server runs'); say(!shared.out.includes('only kept in memory'), 'and it isn\'t said to be in memory');
    const shop = { 'src/a.ts': `export interface Db { claim(o: string): Promise<boolean> }\nexport interface Bank { refund(o: string): Promise<void> }\nexport class Shop {\n  constructor(private db: Db, private bank: Bank) {}\n  async refund(o: string) {\n    if (!(await this.db.claim(o))) return;\n    await this.bank.refund(o);\n  }\n}\n` };
    const named = (f: string, on = 'this.', from = shop) => ({ ...from, 'awaitproof.json': JSON.stringify({ proofs: { x: { claim: 'once', entry: { file: 'src/a.ts', function: f }, effects: { [`${on}db.claim`]: 'take', [`${on}bank.refund`]: 'pay' } } } }) });
    want('a method', await run('method', named('Shop.refund')), 0, 'PROVED  x', 'src/a.ts, Shop.refund', 'this.db.claim', 'this.bank.refund'); want('a class', await run('class', named('Shop')), 2, 'src/a.ts:3: Shop is a class, so name the method as well: Shop.refund'); want('a method without `this`', await run('this', named('Shop.refund', '')), 2, 'src/a.ts:3', 'In a class that is `this.db.claim`', 'export class Shop {');
    want('a method, wrong', await run('wrong', named('Shop.refund', 'this.', { 'src/a.ts': shop['src/a.ts'].replace('if (!(await this.db.claim(o))) return;', 'await this.db.claim(o);') })), 1, 'NOT PROVED  x', '`this.bank.refund` (src/a.ts:7)'); want('a method, refused', await run('refused', named('Shop.refund', 'this.', { 'src/a.ts': shop['src/a.ts'].replace('return;', 'return;\n    const b = this.bank; void b;') })), 2, 'src/a.ts:7', 'b = this.bank');
    want('a name that isn\'t there', await run('typo', named('Shpo')), 2, 'there is no function Shpo at the top of src/a.ts'); 
    const giving = { 'src/a.ts': `export interface Book { given(): number; add(n: number): void }\nexport interface Mail { send(n: number): Promise<void> }\nexport class Gifts {\n  #book: Book;\n  private readonly max = 100;\n  constructor(o: { book: Book }, private readonly mail: Mail) { this.#book = o.book; }\n  async give(n: number) {\n    if (!Number.isFinite(n) || n <= 0) return;\n    if (this.#book.given() + n > this.max) return;\n    this.#book.add(n);\n    await this.mail.send(n);\n  }\n  hello() { return 'hi'; }\n}\n` };
    want('asks about a method', await run('ask-method', shop, ['init'], [2, 3, 3]), 0, 'This is about Shop.refund in src/a.ts.', 'What does `this.db.claim(o)` do? (line 6)', 'PROVED  refund'); say(JSON.stringify(settings('ask-method').refund.effects) === '{"this.db.claim":"take","this.bank.refund":"pay"}' && settings('ask-method').refund.entry.function === 'Shop.refund', 'and writes down `this.db.claim`');
    const cant = { 'another class under it': ['src/a.ts:3: Shop extends another class', shop['src/a.ts'].replace('class Shop {', 'class Shop extends Object {').replace('private bank: Bank) {}', 'private bank: Bank) { super(); }')], 'something static': ['src/a.ts:4: this is `static`', shop['src/a.ts'].replace('class Shop {', "class Shop {\n  static kind = 'shop';")], 'a decorator': ['src/a.ts:5: this is a decorator', shop['src/a.ts'].replace('  async refund', '  @log async refund').concat('function log(f: unknown, _c: unknown): any { return f; }\n')], 'the object as a whole': ['src/a.ts:7: the whole object is used here', shop['src/a.ts'].replace('return;', 'return;\n    console.log(this);')] };
    for (const [i, [what, [why, code]]] of Object.entries(cant).entries()) { const r = await run(`ask-cant-${i}`, { 'src/a.ts': code }, ['init']); want(`says so before it asks: ${what}`, r, 2, "Shop.refund can't be checked like this. Nothing was written.", why); say(!r.out.includes('What has to hold') && !fs.existsSync(path.join(dir, 'projects', `ask-cant-${i}`, 'awaitproof.json')), 'and asks nothing, and writes nothing'); }
    { const r = await run('ask-other', { ...shop, 'src/b.ts': `import { Shop } from './a.js';\nexport class More extends Shop {}\n` }, ['init']); want('says so before it asks: a class that extends it, in another file', r, 2, 'src/b.ts:2: another class extends Shop'); }
    { const r = await run('ask-two', { 'src/a.ts': cant['something static'][1], 'src/refunds.ts': example('refunds') }, ['init'], [1]); want('says so as soon as it is chosen', r, 2, 'Which function is it about?', "can't be checked like this"); say(!r.out.includes('What has to hold'), 'and then asks nothing more'); }
    want('asks about a method with a limit', await run('ask-limit', giving, ['init'], [1, 1, 1, 1, 2, 1]), 0, 'This is about Gifts.give in src/a.ts.', 'this.max, which the class has', 'PROVED  give'); say(settings('ask-limit').give?.limit === 'this.max', 'and writes down `this.max`');
    want('a test that runs text', await run('text', { ...memory('seen', 'const seen = new Set<string>();'), 'src/x.ts': 'export const make = (s: string) => new Function(s);' }), 2, '"ignoreFiles": ["src/x.ts"]');
    want('no function that fits', await run('nothing', { 'src/a.ts': 'export const a = 1;' }), 2, 'no function here', 'return async (order: string)'); want('a file that isn\'t there', await run('nothing', {}, ['init', 'src/b.ts']), 2, 'There is no file src/b.ts');
    want('answers that end too early', await run('early', { 'src/refunds.ts': TWO_STEPS }, [], [2]), 2, 'nothing was written'); want('nothing that must not happen twice', await run('early', {}, [], [2, 1, 1, 4]), 2, 'Nothing was written'); say(!fs.existsSync(path.join(dir, 'projects/early/awaitproof.json')), 'and nothing was');
    fs.mkdirSync(path.join(dir, 'projects/bare'), { recursive: true }); const bare = await run('bare', { 'tsconfig.json': '' }); want('no tsconfig.json', bare, 2, 'There is no tsconfig.json');
    for (const [c, { calls }] of Object.entries(CLAIMS)) say(Object.keys(calls).join() === Object.keys(ROLES[c]).join() && Object.entries(calls).every(([n, x]) => x.takes.length === ROLES[c][n].told.length), `there are words for each call of "${c}"`);
  },
  async () => {
    // A file that is too deep for the tool: an error that it doesn't expect. The other proofs still get their answer, and it doesn't end as if something isn't proved.
    const deep = { 'src/refunds.ts': example('refunds'), 'src/deep.ts': `export const n = ${Array(20000).fill('1').join(' + ')};\n` }, both = { ...deep, 'awaitproof.json': file({ broken: REFUNDS, fine: { ...REFUNDS, ignoreFiles: ['src/deep.ts'] } }) };
    const broken = await run('broken', both); want('an error of the tool itself', broken, 2, 'FAILED  broken', 'awaitproof itself stopped with an error', 'RangeError', 'awaitproof/issues', 'PROVED  fine', '1 of 2 proved'); say(!broken.out.includes(path.dirname(cli)) && !broken.out.includes(path.dirname(cli).replace(/\\/g, '/')), 'and it names no folder of this computer', broken.out);
    want('the same while it asks', await run('broken-init', deep, ['init', 'src/deep.ts']), 2, 'awaitproof itself stopped with an error', 'RangeError');
    const half = { 'src/refunds.ts': example('refunds'), 'tsconfig.json': '{ "compilerOptions": {', 'awaitproof.json': file({ refunds: REFUNDS }) }; want('a tsconfig.json that can\'t be read', await run('half', half), 2, 'REFUSED  refunds', "tsconfig.json: '}' expected"); want('and init with it', await run('half', half, ['init']), 2, "tsconfig.json: '}' expected");
    want('a tsconfig.json that builds on one that isn\'t there', await run('half', { 'tsconfig.json': '{ "extends": "./base.json" }' }), 2, 'tsconfig.json: Cannot read file', 'base.json'); want('--lean with a file', await run('half', {}, ['check', '--lean', 'src/refunds.ts']), 2, '"--lean" needs a folder');
  },
];
try {
  // The first two begin with an empty cache at the same time, so both want to make Lean's side of it.
  const both = await Promise.all(['one', 'two'].map((n) => run(n, { 'src/refunds.ts': example('refunds'), 'awaitproof.json': file({ refunds: REFUNDS }) }))); both.forEach((r, i) => want(`two at the same time, the first time: ${i + 1}`, r, 0, 'Getting Lean ready', 'PROVED  refunds')); say(fs.readdirSync(CACHE).length === 1, 'they share what they made', fs.readdirSync(CACHE).join());
  const ends = await Promise.allSettled(TESTS.map((t) => t())); for (const e of ends) if (e.status === 'rejected') throw e.reason; // only when all have ended: what still runs holds its folder
} finally { fs.rmSync(dir, { recursive: true, force: true, maxRetries: 5, retryDelay: 200 }); }
console.log(bad ? `${bad} wrong` : 'all as they should be'); process.exit(bad ? 1 : 0);
