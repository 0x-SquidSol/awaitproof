// Follows GUIDE.md in an empty folder: writes the files that it shows, runs what it says, and looks whether the answers are the same.
//   node tool/test/guide.ts
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const repo = path.resolve(import.meta.dirname, '../..'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'guide-')), project = path.join(dir, 'refunds');
const guide = fs.readFileSync(path.join(repo, 'GUIDE.md'), 'utf8').replace(/\r\n/g, '\n'), part = (n: number) => guide.split(/^## /m).find((p) => p.startsWith(`${n}. `)) ?? (() => { throw new Error(`no step ${n}`); })();
const blocks = (n: number, kind: string) => [...part(n).matchAll(/^```(\w*)\n([^]*?)^```$/gm)].filter((m) => m[1] === kind).map((m) => m[2]), only = (n: number, kind: string) => { const b = blocks(n, kind); if (b.length !== 1) throw new Error(`step ${n} has ${b.length} blocks of ${kind || 'plain text'}`); return b[0]; };
let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const put = (file: string, text: string) => { fs.mkdirSync(path.dirname(path.join(project, file)), { recursive: true }); fs.writeFileSync(path.join(project, file), text); };
/** `npx awaitproof …` as the guide says, but this copy of it, and with the answers from the table in that step. */
function ask(n: number, args: string[]): string {
  const table = [...part(n).matchAll(/^\| (.*?) \| (\d+)\. (.*?) \|$/gm)].map((m) => ({ question: m[1], nr: m[2], answer: m[3] }));
  const r = spawnSync(process.execPath, [path.join(repo, 'tool/cli.ts'), ...args], { cwd: project, encoding: 'utf8', input: table.map((q) => `${q.nr}\n`).join('') }), out = r.stdout + r.stderr; let at = 0;
  for (const q of table) { const found = out.indexOf(q.question, at), line = out.indexOf(`\n  ${q.nr}. ${q.answer}`, found), typed = out.indexOf(`\n> ${q.nr}\n`, line); say(found >= 0 && line > found && typed > line, `step ${n}: ${q.question} ${q.answer}`); at = Math.max(typed, at); }
  say((out.match(/^> /gm) ?? []).length === table.length, `step ${n}: these are all the questions`); if (bad) console.log(out); return out;
}
try {
  put('tsconfig.json', only(2, 'json')); put('src/refunds.ts', only(2, 'ts')); say(only(3, 'sh').trim() === 'npx awaitproof' && only(5, 'sh').trim() === 'npx awaitproof init', 'the commands');
  const first = ask(3, []); say(first.includes(only(4, 'text')), 'step 4: the first version isn\'t proved'); say(fs.readFileSync(path.join(project, 'awaitproof.json'), 'utf8') === only(3, 'json'), 'step 3: awaitproof.json');
  put('src/refunds.ts', only(5, 'ts')); const then = ask(5, ['init']); say(then.includes(`\n${only(5, 'text')}`) && then.includes('1 of 1 proved'), 'step 5: the repaired one is');
  // the same as an arrow function, with the settings that are there now
  const [[, arrow], [, plain], [, route], [, given], [, method]] = [...guide.slice(guide.indexOf('### What the code has to look like')).matchAll(/^```ts\n([^]*?)^```$/gm)]; put('src/refunds.ts', arrow);
  const again = spawnSync(process.execPath, [path.join(repo, 'tool/cli.ts')], { cwd: project, encoding: 'utf8' }).stdout; say(arrow.includes(' => async (') && again.includes(only(5, 'text')) && again.includes('1 of 1 proved'), 'the arrow function is proved too'); if (bad) console.log(again);
  // and as a function that handles a request itself, with the same answers as in step 5, but for the last one: it has another name
  const [types, rest] = [only(5, 'ts').slice(0, only(5, 'ts').indexOf('export function')), part(5).replace(/^\| awaitproof\.json already .*\n/m, '')]; put('src/refunds.ts', plain); put('src/services.ts', `${types}declare function connect<T>(): T;\nexport const refunds: Refunds = connect(), bank: Bank = connect();\n`);
  const nrs = [...rest.matchAll(/^\| .*? \| (\d+)\. /gm)].map((m) => `${m[1]}\n`), init = () => spawnSync(process.execPath, [path.join(repo, 'tool/cli.ts'), 'init'], { cwd: project, encoding: 'utf8', input: nrs.join('') }).stdout, last = init();
  say(plain.includes("from './services.js'") && nrs.length === 3 && last.includes('This is about refund in src/refunds.ts.') && last.includes('PROVED  refund\n') && !last.includes('NOT PROVED'), 'the function that handles a request itself is proved too'); if (bad) console.log(last);
  // and as a route, alone in a project that has a server
  fs.rmSync(path.join(project, 'awaitproof.json')); put('src/refunds.ts', route); put('src/server.ts', `interface Res { status(n: number): Res; send(text: string): void }\nexport declare const app: { post(path: string, h: (req: { body: any }, res: Res) => unknown): void };\n`);
  const served = init(); say(served.includes('This is about POST /refund in src/refunds.ts.') && served.includes('PROVED  refund\n') && !served.includes('NOT PROVED') && fs.readFileSync(path.join(project, 'awaitproof.json'), 'utf8').includes('"route": "POST /refund"'), 'the route is proved too'); if (bad) console.log(served);
  // and as a route in a function that is given the store; and if another route in there pays too, it says where
  fs.rmSync(path.join(project, 'awaitproof.json')); put('src/refunds.ts', given); fs.appendFileSync(path.join(project, 'src/server.ts'), 'export type App = typeof app;\n'); put('src/main.ts', `import { routes } from './refunds.js';\nimport { app } from './server.js';\nimport { bank, refunds } from './services.js';\nroutes(app, { refunds, bank });\n`);
  const added = init(); say(given.includes('export function routes(app: App, {') && added.includes('This is about POST /refund in src/refunds.ts.') && added.includes('PROVED  refund\n') && !added.includes('NOT PROVED'), 'the route in a function that is given the store is proved too'); if (bad) console.log(added);
  put('src/refunds.ts', given.replace(/\}\n$/, `  app.post('/again', async (req) => { await bank.refund(String(req.body.order)); });\n}\n`)); const twice = spawnSync(process.execPath, [path.join(repo, 'tool/cli.ts')], { cwd: project, encoding: 'utf8' }).stdout; say(twice.includes('REFUSED  refund') && twice.includes('src/refunds.ts:12'), 'and not if another route pays'); if (bad) console.log(twice);
  // and as a method of a class
  fs.rmSync(path.join(project, 'awaitproof.json')); put('src/refunds.ts', method); put('src/main.ts', `import { Shop } from './refunds.js';\nimport { bank, refunds } from './services.js';\nexport const shop = new Shop(refunds, bank);\n`);
  const inClass = init(); say(method.includes('export class Shop {') && inClass.includes('This is about Shop.refund in src/refunds.ts.') && inClass.includes('PROVED  refund\n') && !inClass.includes('NOT PROVED') && ['"Shop.refund"', '"this.refunds.claim"', '"this.bank.refund"'].every((x) => fs.readFileSync(path.join(project, 'awaitproof.json'), 'utf8').includes(x) && guide.includes(x)), 'the method of a class is proved too'); if (bad) console.log(inClass);
  put('src/refunds.ts', method.replace('private async pay', 'async pay')); const open = spawnSync(process.execPath, [path.join(repo, 'tool/cli.ts')], { cwd: project, encoding: 'utf8' }).stdout; say(open.includes('REFUSED  refund') && open.includes('make it `private`'), 'and not if others can pay'); if (bad) console.log(open);
  // the tables name exactly the calls and the claims that there are
  const tool = fs.readFileSync(path.join(repo, 'tool/overlapping.ts'), 'utf8'), named = new Set([...guide.slice(guide.indexOf('### Say what')).split('\n').filter((l) => l.startsWith('| ')).join('\n').matchAll(/`(\w+)`/g)].map((m) => m[1]));
  const calls = [...tool.slice(tool.indexOf('const LIMIT = {'), tool.indexOf('const WORD')).matchAll(/(\w+): call\(/g)].map((m) => m[1]); for (const c of calls) say(named.has(c), `the guide explains \`${c}\``);
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
process.exit(bad ? 1 : 0);
