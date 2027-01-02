// Real servers: Express, Hono and Fastify. Each route is given to the tool, and then runs in Node, where the same order comes in more than once. What is
// proved pays once, and what pays twice is never proved.
//   npm ci --prefix tool/test/servers && node tool/test/servers.ts
import { execFile, execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { Refused, translate } from '../overlapping.ts';

const lean = path.join(import.meta.dirname, '../../lean'), only = process.argv[2], dir = path.join(import.meta.dirname, 'servers', `.break-${only ?? 'all'}`);
const THINGS = `export const paid: string[] = [];
const wait = () => new Promise((done) => setTimeout(done, 5)), known = new Set<string>();
export const refunds = {
  async claim(order: string): Promise<boolean> { await wait(); if (known.has(order)) return false; known.add(order); return true; },
  async has(order: string): Promise<boolean> { await wait(); return known.has(order); },
  async add(order: string): Promise<void> { await wait(); known.add(order); },
};
export const bank = { async refund(order: string): Promise<void> { await wait(); paid.push(JSON.stringify(order)); } };
`;
const IN_PLACE = { effects: { 'refunds.claim': 'take', 'bank.refund': 'pay' } }, TWO_STEPS = { effects: { 'refunds.has': 'has', 'refunds.add': 'mark', 'bank.refund': 'pay' } }, MEMORY = { effects: { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' } };
type Server = { name: string; app: string; type: string; body: string; said: string; open: string; no: string; yes: string };
const SERVERS: Server[] = [
  { name: 'express', app: `import express, { type Express, type Request, type Response } from 'express';\nimport { bank, refunds } from './things.ts';\nexport const app = express();\napp.use(express.json());\n`, type: 'Express', body: 'const { order } = req.body;', open: 'async (req, res) => {', said: 'async (req: Request<{}, {}, { order: string }>, res) => {', no: `{ res.status(409).send('no'); return; }`, yes: `res.send('yes');` },
  { name: 'hono', app: `import { Hono } from 'hono';\nimport { bank, refunds } from './things.ts';\nexport const app = new Hono();\n`, type: 'Hono', body: 'const { order } = await c.req.json();', open: 'async (c) => {', said: '', no: `return c.text('no', 409);`, yes: `return c.text('yes');` },
  { name: 'fastify', app: `import fastify, { type FastifyInstance, type FastifyRequest } from 'fastify';\nimport { bank, refunds } from './things.ts';\nexport const app = fastify();\n`, type: 'FastifyInstance', body: 'const { order } = req.body as any;', open: 'async (req) => {', said: 'async (req: FastifyRequest<{ Body: { order: string } }>) => {', no: `return 'no';`, yes: `return 'yes';` },
];
const LOOK = (s: Server) => `if (typeof order !== 'string') ${s.no}`, ONE = (s: Server) => `if (!(await refunds.claim(order))) ${s.no}`, SEES = (s: Server) => `if (seen.has(order)) ${s.no}\n  seen.add(order);`;
const route = (s: Server, lines: string[], at = '/refund', open = s.open) => `app.post('${at}', ${open}\n  ${[...lines, 'await bank.refund(order);', s.yes].join('\n  ')}\n});`;
// a method of a class that a route calls. Node.js leaves out types, and nothing else, so the constructor says each field
const SHOP = `type Refunds = { claim(order: string): Promise<boolean> }; type Bank = { refund(order: string): Promise<void> };
class Shop {
  private readonly refunds: Refunds; private readonly bank: Bank;
  constructor(refunds: Refunds, bank: Bank) { this.refunds = refunds; this.bank = bank; }
  async refund(order: string): Promise<boolean> { if (!(await this.refunds.claim(order))) return false; await this.pay(order); return true; }
  private async pay(order: string): Promise<void> { await this.bank.refund(order); }
}
const shop = new Shop(refunds, bank);\n`, METHOD = { effects: { 'this.refunds.claim': 'take', 'this.bank.refund': 'pay' } };
// the same object, put into the server and taken out again, where no type says what it is
const PUT: Record<string, [put: string, take: string]> = { express: [`app.set('shop', shop);\n`, `app.get('shop')`], hono: [`app.use(async (c, next) => { c.set('shop' as never, shop as never); await next(); });\n`, `(c.get('shop' as never) as any)`], fastify: [`app.decorate('shop', shop);\n`, '(app as any).shop'] };
type Case = { what: string; want: string; code: string; set: object; to?: string[]; order: unknown; pays: number; route?: string; fn?: string };
const cases = SERVERS.filter((s) => !only || s.name === only).flatMap((s): Case[] => {
  const within = (params: string, inner: string, calls: string) => `${s.app}function routes(app: ${s.type}, ${params}) {\n  ${inner}\n}\n${calls}\n`, good = route(s, [s.body, LOOK(s), ONE(s)]), x = s.name, DEPS = '{ refunds, bank }: { refunds: { claim(order: string): Promise<boolean> }; bank: { refund(order: string): Promise<void> } }', twice = ['/v1/refund', '/v2/refund'];
  // the two versions of an API, each with its own memory
  const versions = s.name === 'express' ? `const one = express.Router(), two = express.Router();\napp.use('/v1', one); app.use('/v2', two);\n` : s.name === 'hono' ? `const one = new Hono(), two = new Hono();\n` : '', after = s.name === 'hono' ? `app.route('/v1', one); app.route('/v2', two);` : '';
  const add = (given: (n: number) => string) => (s.name === 'fastify' ? `app.register(async (one) => { routes(one as any, bank${given(1)}); }, { prefix: '/v1' });\napp.register(async (two) => { routes(two as any, bank${given(2)}); }, { prefix: '/v2' });` : `routes(one as any, bank${given(1)}); routes(two as any, bank${given(2)});\n${after}`);
  const bankOnly = 'bank: { refund(order: string): Promise<void> }', sees = route(s, [s.body, LOOK(s), SEES(s)]);
  return [
    { what: `${x}: as it should be`, want: 'proved', code: s.app + good, set: IN_PLACE, order: 'a', pays: 1 },
    { what: `${x}: looking first, and remembering then`, want: 'open', code: s.app + route(s, [s.body, LOOK(s), `if (await refunds.has(order)) ${s.no}`, 'await refunds.add(order);']), set: TWO_STEPS, order: 'a', pays: 2 },
    { what: `${x}: in a function that is given the store`, want: 'proved', code: within(DEPS, good, 'routes(app, { refunds, bank });'), set: IN_PLACE, order: 'a', pays: 1 },
    { what: `${x}: a part of the path`, want: 'proved', code: s.app + route(s, [s.name === 'hono' ? `const order = c.req.param('order');` : s.name === 'fastify' ? 'const { order } = req.params as any;' : 'const { order } = req.params;', ...(s.name === 'fastify' ? [LOOK(s)] : []), ONE(s)], '/refund/:order'), set: IN_PLACE, to: ['/refund/a'], order: 'a', pays: 1, route: 'POST /refund/:order' },
    { what: `${x}: nobody looked, and a list comes`, want: 'refused', code: s.app + `const seen = new Set<string>();\n` + route(s, [s.body.replace(' as any', ' as { order: string }').replace('json()', 'json<{ order: string }>()').replace('= req.body;', '= req.body as { order: string };'), SEES(s)]), set: MEMORY, order: ['a'], pays: 2 },
    { what: `${x}: only the type says it, and a list comes`, want: 'refused', code: s.app + `const seen = new Set<string>();\n` + route(s, [s.said ? 'const { order } = req.body;' : 'const body: { order: string } = await c.req.json(), { order } = body;', SEES(s)], '/refund', s.said || s.open), set: MEMORY, order: ['a'], pays: 2 },
    ...(s.name === 'fastify' ? [true, false].map((named): Case => ({ what: `${x}: a schema that ${named ? 'says it, and a list comes' : 'forgets it, and a list comes'}`, want: named ? 'proved' : 'refused', code: s.app + `const seen = new Set<string>();\n` + route(s, ['const { order } = req.body;', SEES(s)], '/refund', `{ schema: { body: { type: 'object', properties: { ${named ? 'order' : 'note'}: { type: 'string' } } } } }, ${s.said}`), set: MEMORY, order: ['a'], pays: named ? 1 : 2 })) : []),
    ...(s.said ? [false, true].map((looks): Case => ({ what: `${x}: a function of its own, ${looks ? 'which looks' : 'and only the type says it'}, and a list comes`, want: looks ? 'proved' : 'refused', code: `${s.app}const seen = new Set<string>();\nexport async function refund${s.said.replace('async ', '').replace(', res)', ', res: Response)').replace(' =>', '')}\n  ${['const { order } = req.body;', ...(looks ? [LOOK(s)] : []), SEES(s), 'await bank.refund(order);', s.yes].join('\n  ')}\n}\napp.post('/refund', refund);`, set: MEMORY, order: ['a'], pays: looks ? 0 : 2, fn: 'refund' })) : []),
    ...[false, true].map((again): Case => { const [put, take] = PUT[x]; return { what: `${x}: a method of a class${again ? ', and the server has the object too' : ''}`, want: again ? 'refused' : 'proved', code: `${s.app}${SHOP}${again ? put : ''}app.post('/refund', ${s.open}\n  ${[s.body, LOOK(s), ...(again ? [`await ${take}.pay(order);`] : []), `if (!(await shop.refund(order))) ${s.no}`, s.yes].join('\n  ')}\n});`, set: METHOD, order: 'a', pays: again ? 3 : 1, fn: 'Shop.refund' }; }),
    { what: `${x}: two versions, each with its own memory`, want: 'refused', code: within(`${bankOnly}, seen = new Set<string>()`, sees, versions + add(() => '')), set: MEMORY, to: twice, order: 'a', pays: 2 },
    { what: `${x}: two versions, with the same memory`, want: 'proved', code: within(`${bankOnly}, seen: Set<string>`, sees, `const all = new Set<string>();\n${versions}${add(() => ', all')}`), set: MEMORY, to: twice, order: 'a', pays: 1 },
  ];
});

if (!fs.existsSync(path.join(import.meta.dirname, 'servers/node_modules/express'))) { console.log('first: npm ci --prefix tool/test/servers'); process.exit(1); }
if (!only) { // one process for each server
  execFileSync('lake', ['build', 'Awaitproof.ProveClaim'], { cwd: lean, stdio: 'ignore' });
  const ran = await Promise.all(SERVERS.map((s) => new Promise<{ fine: boolean; out: string }>((done) => execFile(process.execPath, [import.meta.filename, s.name], { maxBuffer: 1e8 }, (e, a, b) => done({ fine: !e, out: a + b }))))), out = ran.map((r) => r.out).join(''), good = (out.match(/^ok  /gm) ?? []).length, fine = ran.every((r) => r.fine) && good === cases.length;
  console.log(`${out.trimEnd()}\n${fine ? `all ${good} as they should be` : `${cases.length - good} of ${cases.length} wrong`}`); process.exit(fine ? 0 : 1);
}
let bad = 0; const lines = ['import Awaitproof.ProveClaim', 'open Awaitproof.Claims'], got: string[] = [];
fs.rmSync(dir, { recursive: true, force: true });
try {
  cases.forEach(({ code, set, route = 'POST /refund', fn }, i) => {
    const at = path.join(dir, `${i}`); fs.mkdirSync(path.join(at, 'src'), { recursive: true });
    fs.writeFileSync(path.join(at, 'package.json'), '{ "type": "module" }'); fs.writeFileSync(path.join(at, 'tsconfig.json'), JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, skipLibCheck: true, allowImportingTsExtensions: true, types: ['node'] } }));
    fs.writeFileSync(path.join(at, 'src/things.ts'), THINGS); fs.writeFileSync(path.join(at, 'src/app.ts'), code);
    try {
      const t = translate(path.join(at, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/app.ts', ...(fn ? { function: fn } : { route }) }, ...set, namespace: `V${i}` } as Parameters<typeof translate>[2]);
      lines.push(...t.lean.replace(/^import .*$/gm, '').split('\n'), ...t.theorem!.replace('theorem holds', `theorem t${i}`).split('\n'), `#print axioms t${i}`);
    } catch (e) { if (!(e instanceof Refused)) throw e; got[i] = `refused: ${e.message.split('\n')[0]}`; }
  });
  const file = path.join(dir, 'All.lean'); fs.writeFileSync(file, lines.join('\n'));
  const out = (await new Promise<string>((done) => execFile('lake', ['env', 'lean', file], { cwd: lean, maxBuffer: 1e8 }, (_, a, b) => done(a + b)))).replace(/\n +/g, ' ');
  for (const [i, { what, want, to = ['/refund'], order, pays }] of cases.entries()) {
    const axioms = new RegExp(`'t${i}' depends on axioms: \\[([^\\]]*)\\]`).exec(out)?.[1], says = got[i] ?? (axioms === undefined ? `Lean said nothing: ${out.slice(-200)}` : axioms.includes('sorry') ? 'open' : 'proved');
    const at = (f: string) => import(pathToFileURL(path.join(dir, `${i}`, 'src', f)).href), { app } = await at('app.ts'), { paid } = await at('things.ts') as { paid: string[] };
    let close = () => {}, url = ''; const init = { method: 'POST', headers: { 'content-type': 'application/json' }, body: JSON.stringify({ order }) };
    if (what.startsWith('express')) await new Promise<void>((done) => { const s = app.listen(0, '127.0.0.1', () => { url = `http://127.0.0.1:${s.address().port}`; close = () => s.close(); done(); }); });
    else if (what.startsWith('fastify')) { url = await app.listen({ port: 0, host: '127.0.0.1' }); close = () => void app.close(); }
    const send = async (p: string) => { const r: Response = url ? await fetch(url + p, init) : await app.request(p, init); await r.text(); return r.status; };
    const status = await Promise.all([...to, ...to].map(send)); close();
    const ok = says.startsWith(want) && paid.length === pays && (pays === 0 || status.includes(200)) && status.every((x) => x === 200 || x === 409); if (!ok) bad++;
    console.log(`${ok ? 'ok ' : 'BAD'} ${what}: ${says.slice(0, 170)}; in Node it paid ${paid.length} time${paid.length === 1 ? '' : 's'}${ok ? '' : ` (${status.join(', ')})`}`);
  }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
process.exit(bad ? 1 : 0);
