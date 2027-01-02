// A function that is called in the middle of a request and leads back to the one that is proved: see `tool/hooks.ts`. Each program here pays twice, but for those called "right".
//   node tool/test/hooks.ts
import { type C as Case, runCases } from './projects.ts';

type Files = Record<string, string>; type One = [want: string, files: Files, settings: object];
const F = '(o: string) => void', PLAIN = `export const bank = { refund: async (o: string): Promise<void> => { console.log('paid', o); } };\n`, EP = { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' }, ES = { 'this.seen.has': 'has', 'this.seen.add': 'mark', 'this.bank.refund': 'pay' };
const p = (effects: Files = ES, f = 'Shop.refund') => ({ claim: 'once', entry: { file: 'src/a.ts', function: f }, effects });
const PK = { 'node_modules/emitter/package.json': '{"name":"emitter","types":"index.d.ts"}', 'node_modules/emitter/index.d.ts': `export interface Bus { on(f: ${F}): void; emit(o: string): void }\nexport declare const bus: Bus;\nexport declare function createBus(): Bus;\nexport declare function subscribe(f: ${F}): void;\nexport declare function publish(o: string): void;\n` };
const AG = `let n = 0;\nconst again = (o: string): void => { if (n++ === 0) void refund(o); };\n`, R = `import { refund } from './a.js';\n`;
// `mid` stands between looking and remembering, `own` is `hooks.ts`, and `b` is another file
const f = (mid: string, imp: string, own: string, b: string, args = 'order: string', more: Files = PK, want = 'lead to refund again'): One => [want, { things: PLAIN, ...(own ? { hooks: own } : {}), a: `${imp}import { bank } from './things.js';\nconst seen = new Set<string>();\nexport async function refund(${args}): Promise<string> {\n  if (seen.has(order)) return 'no';\n  ${mid}\n  seen.add(order);\n  await bank.refund(order);\n  return 'yes';\n}\n`, b: `${R}${b}`, ...more }, p(EP, 'refund')];
const right = (mid: string, imp: string, own: string, b: string, args = 'order: string', more: Files = PK): One => f(mid, imp, own, b, args, more, 'proved');
const LIST = `export const hooks: (${F})[] = [];\n`, RUN = 'for (const h of hooks) h(order);', IH = `import { hooks } from './hooks.js';\n`, BUS = `import { createBus } from 'emitter';\nexport const bus = createBus();\n`, IB = `import { bus } from './hooks.js';\n`;
const DONE = `order: string, done: ${F}`, HK = `private readonly hooks: (${F})[] = [];`;
const MOD = { 'types.d.ts': `declare module 'emitter' { export interface Bus { on(f: ${F}): void; emit(o: string): void } export const bus: Bus; export function subscribe(f: ${F}): void; export function publish(o: string): void }\n` }, WEB = { 'web.d.ts': `declare module 'web' { export interface Req { params: Record<string, string> } export interface Res { json(x: unknown): void } export interface App { post(at: string, h: (req: Req, res: Res) => unknown): void; log: { info(x: string): void } } export function web(): App }\n` };
// methods of a class
const FIELD = 'private readonly seen = new Set<string>();', CB = 'constructor(private readonly bank: Bank) {}', SEEN = (mid = '') => `if (this.seen.has(order)) return 'no';\n    ${mid ? `${mid}\n    ` : ''}this.seen.add(order);\n    await this.bank.refund(order);\n    return 'yes';`;
const M = (b = SEEN(), a = 'order: string') => `async refund(${a}): Promise<string> {\n    ${b}\n  }`, C = (...parts: string[]) => `import type { Bank } from './things.js';\nexport class Shop {\n  ${parts.join('\n  ')}\n}\n`, ONE = `import { bank } from './things.js';\nimport { Shop } from './a.js';\nexport const shop = new Shop(bank);\n`;
const AGAIN = `let n = 0;\nconst again = (o: string): void => { if (n++ === 0) void shop.refund(o); };\n`, c = (a: string, b = ONE, more: Files = {}): Files => ({ things: `export interface Bank { refund(o: string): Promise<void> }\ndeclare function connect<X>(): X;\nexport const bank: Bank = connect();\n`, a, b, ...more });

// by what the language itself calls, such as a getter, and by Node.js
const EVENTS = `import { EventEmitter } from 'node:events';\nexport class Bus extends EventEmitter {}\nexport const bus = new Bus();\nexport const hooks: (${F})[] = [];\nexport const tag = (_s: TemplateStringsArray, o: string): string => { for (const h of hooks) h(o); return o; };\nexport const box = { tag: (_s: TemplateStringsArray | undefined, o: string): void => { console.log(o); }, get now(): number { this.tag(undefined, 'a'); return 1; } };\nexport class Base { told(o: string): void { console.log(o); } hook: ${F} = (o) => { console.log(o); }; }\nexport class Child extends Base { override told(o: string): void { super.told(o); this.hook(o); } }\nexport const child = new Child();\nexport const loop = { *[Symbol.iterator](): Generator<number> { box.tag(undefined, 'a'); yield 1; } };\nexport const Odd = { [Symbol.hasInstance]: (): boolean => { box.tag(undefined, 'a'); return false; } };\nexport const box2 = { toString: (): string => { box.tag(undefined, 'a'); return ''; } };\n`;
const NODE = { 'node.d.ts': `declare module 'node:events' { export class EventEmitter { on(e: string, f: (...a: any[]) => void): this; once(e: string, f: (...a: any[]) => void): this; emit(e: string, ...a: any[]): boolean } }\ndeclare const process: { on(e: string, f: (...a: any[]) => void): void; emit(e: string, ...a: any[]): boolean; nextTick(f: () => void): void };\ndeclare function structuredClone<X>(x: X): X;\n` };
const hk = (mid: string, b: string, top = '', want = 'lead to Shop.refund again'): One => [want, { ...c(top + C(FIELD, CB, M(SEEN(mid))), ONE + b), bus: EVENTS, ...NODE }, p()];
// a hook that is taken out of something first, and called later
const KEEP = `export type Hook = ${F};\nexport const list: Hook[] = [], map = new Map<string, Hook>(), loose: any[] = [], later: Promise<Hook>[] = [], kinds: (new (o: string) => object)[] = [];\nexport const on = (h: Hook): void => { list.push(h); map.set('x', h); loose.push(h); later.push(Promise.resolve(h)); };\nconst run = (h: Hook | undefined, o: string): void => { h?.(o); }, first = <X>(l: X[]): X => l[0]!, find = (k: string) => map.get(k);\n`;
const take = (body: string, more = `on(again);\n`, top = ''): One => f('await tell(order);', `import { tell } from './hooks.js';\n`, `${KEEP}${top}export async function tell(o: string): Promise<void> { ${body} }\n`, `import { kinds, on } from './hooks.js';\n${AG}${more}`);
const calm = (body: string, top = '', more: Files = {}): One => right('tell(order);', `import { tell } from './hooks.js';\n`, `${top}export function tell(o: string): void { ${body} }\n`, `import { web } from 'web';\nconst app = web();\napp.post('/refund', (req) => refund(req.params['order']!));\n`, undefined, { ...WEB, ...more });
// a class with an `X` that stands for any type, where an interface says which one: `top` is in the file with the list, and `more` puts something into it
const OUT = 'export interface Out { emit(o: string): void }\nexport const list: Out[] = [];\n', any = (more: string, top = OUT, call = 'for (const o of list) o.emit(order);', want?: string): One => f(call, `import * as h from './hooks.js';\nconst { list } = h;\n`, top, `import * as h from './hooks.js';\n${AG}${more}`, undefined, {}, want);
const TOPIC = 'class Topic<X> { private readonly l: ((x: X) => void)[] = []; on(f: (x: X) => void): void { this.l.push(f); } emit(x: X): void { for (const f of this.l) f(x); } }\n', JOB = 'export class Job<X> { run(x: X): void { void refund(String(x)); } }\n', fine = (more: string, top: string, call: string): One => any(more, top, call, 'proved');
// a class that extends one of a package, and has its own code for what the package calls itself. `MY` is made and given to the shop
const LOGS = { 'node_modules/logs/package.json': '{"name":"logs","types":"index.d.ts"}', 'node_modules/logs/index.d.ts': 'export declare class Logger { info(m: string): void; protected write(m: string): void }\n' }, STREAM = { 'node.d.ts': `declare module 'node:stream' { export class Writable { constructor(o?: { write?: (c: any, e: string, d: () => void) => void }); write(c: any): boolean; _write(c: any, e: string, d: () => void): void } }\n` };
const tells = (type: string, call: string): string => C(FIELD, `constructor(private readonly bank: Bank, private readonly log: Log) {}`, M(SEEN(`this.log.${call}(order);`))).replace('\n', `\n${type}\n`), LOG = `import type { Logger as Log } from 'logs';`, LOG_IN = 'interface Log { info(o: string): void }';
const sub = (cls: string, want = 'lead to Shop.refund again', made = 'new My()', type = LOG, imp = `import { Logger } from 'logs';`, call = 'info', more: Files = LOGS): One => [want, c(tells(type, call), `${ONE.split('export const shop')[0]}${imp}\n${AGAIN}${cls}\nexport const shop: Shop = new Shop(bank, ${made});\n`, more), p()];
const WRITE = 'protected override write(m: string): void { again(m); }', NS = `import type { Writable as Log } from 'node:stream';`, NI = `import { Writable } from 'node:stream';`;
// what leads back stands in JavaScript, which tsconfig.json leaves out
const js = (text: string, more: Files = {}, b = 'export {};\n'): One => f(RUN, IH, LIST, b, undefined, { 'c.js': text, ...more }), JS_AGAIN = `let n = 0;\nconst again = (o) => { if (n++ === 0) void refund(o); };\n`;
// the object that leads back is made later, or kept elsewhere
const IR = 'interface Refunds { refund(o: string): Promise<unknown> }\n', late = (text: string, want = 'lead to Shop.refund again'): One => [want, c(tells(LOG_IN, 'info'), `${ONE.split('export const shop')[0]}let n = 0;\nconst hooks: (${F})[] = [], log = { info(o: string): void { for (const h of hooks) h(o); } };\n${IR}${text}\n`), p()], back = (e: string): string => `hooks.push((o) => { if (n++ === 0) void ${e}; });\n`;
// what the settings say is harmless: `say` gives one of these a list of it
const say = ([, files, set]: One, harmless: string[], want = 'proved'): One => [want, files, { ...set, harmless }], EV = `export class Events {\n  private readonly l = new Map<string, (${F})[]>();\n  on(k: string, h: ${F}): void { this.l.set(k, [...(this.l.get(k) ?? []), h]); }\n  emit(k: string, o: string): void { for (const h of this.l.get(k) ?? []) h(o); }\n}\nexport const events = new Events(), other = new Events();\nexport const tell = (o: string): void => { events.emit('asked', o); };\n`;
const emits = (mid = `events.emit('asked', order);`, top = '', more: Files = {}): One => f(mid, `import { events, other, tell } from './hooks.js';\nvoid [other, tell];\n${top}`, EV, `import { events } from './hooks.js';\n${AG}events.on('cancelled', again);\n`, undefined, more);
const ELSE = { tell: `interface Out { emit(k: string, o: string): void }\nconst events: Out = { emit: (k, o) => { for (const x of outs.values()) x.emit(k, o); } };\nexport const outs = new Map<string, Out>();\nexport const own = (o: string): void => { events.emit('asked', o); };\nconst to = (events: Out, o: string): void => { events.emit('asked', o); };\nexport const given = (o: string): void => { to(outs.get('loud')!, o); };\n`, d: `import { outs } from './tell.js';\n${R}${AG}outs.set('loud', { emit: (_k, o) => { again(o); } });\n` };
const EM = (mid: string): string => `import type { Bank } from './things.js';\nimport type { Events } from './hooks.js';\nexport class Shop {\n  ${FIELD}\n  constructor(private readonly bank: Bank, private readonly events: Events) {}\n  ${M(SEEN(mid))}\n}\n`, emitsIn: One = ['"harmless": ["this.events.emit"]', { ...c(EM(`this.events.emit('asked', order);`), `import { bank } from './things.js';\nimport { Shop } from './a.js';\nimport { events } from './hooks.js';\nexport const shop = new Shop(bank, events);\n${AGAIN}events.on('cancelled', again);\n`), hooks: EV }, p()];
// A function that gets another type on the way: `h(order)` gives a text, and the one that leads back says that it takes a number. In `on`, `F` stands for that one. `free`: by a list of functions, `freed`: by a list of objects with `run`
const NUM = '(k: number) => { if (n++ === 0) void refund(String(k)); }', HOOK = `type Hook = ${F}; type N = (k: number) => void;\n`, RUNS = 'export const hooks: { run(o: string): void }[] = [];\n', free = (on: string, want?: string): One => f(RUN, IH, LIST, `${IH}let n = 0;\n${HOOK}${on.replaceAll('F!', NUM)}\n`, undefined, {}, want), freed = (on: string, want?: string): One => f(RUN.replace('h(order)', 'h.run(order)'), IH, RUNS, `${IH}let n = 0;\n${HOOK}interface Both { run(o: string | number): void }\n${on.replaceAll('F!', NUM)}\n`, undefined, {}, want);
const QUEUE = 'class Queue<X> { private f?: (x: X) => unknown; process(f: (x: X) => unknown): void { this.f = f; } push(x: X): void { this.f?.(x); } }\nexport const q = new Queue<{ id: string }>();\nq.process((x) => refund(x.id));\nvoid [hooks, n];\n', kept = (more: string): One => free(QUEUE + more, 'proved');
// A function that gets out of its file, `d.ts`, and nobody says its name on the way, or only there
const AGAINS = `${R}let n = 0;\nexport const again = (o: string): void => { if (n++ === 0) void refund(o); };\n`, loads = (b: string, d = AGAINS, want?: string, more: Files = {}): One => f(RUN, IH, LIST, `${IH}type Hook = ${F};\n${b}\nexport type { Hook };\n`, undefined, { d, ...more }, want);
const CASES: Record<string, One> = {
  'made later: a let': late(`let shop: Shop;\n${back('shop.refund(o)')}shop = new Shop(bank, log);`),
  'made later: in an object': late(`const box: { shop?: Shop } = {};\n${back('box.shop?.refund(o)')}box.shop = new Shop(bank, log);`),
  'made later: as an interface': late(`let shop: Refunds;\n${back('shop.refund(o)')}shop = new Shop(bank, log);`),
  'made later: as any': late(`let shop: any;\n${back("shop['refund'](o)")}shop = new Shop(bank, log);`),
  'made later: in a list': late(`const l: Refunds[] = [];\n${back('l[0]!.refund(o)')}l.push(new Shop(bank, log));`),
  'made later: by a function': ['lead to make again', { things: PLAIN, hooks: `${LIST}export const tell = (order: string): void => { ${RUN} };\n`, a: `import { bank } from './things.js';\nimport { tell } from './hooks.js';\nexport function make() {\n  const seen = new Set<string>();\n  return async (order: string): Promise<void> => {\n    if (seen.has(order)) return;\n    tell(order);\n    seen.add(order);\n    await bank.refund(order);\n  };\n}\n`, b: `import { make } from './a.js';\nimport { hooks } from './hooks.js';\nlet n = 0, refund: (o: string) => Promise<void>;\n${back('refund(o)')}refund = make();\n` }, p(EP, 'make')],
  'made later: right: nothing leads back': late('let shop: Shop;\nshop = new Shop(bank, log);\nhooks.push((o) => { console.log(o); });\nexport const go = (o: string) => shop.refund(o);', 'proved'),
  'made later: right: another one with such a method': late(`const other: Refunds = { refund: async (o) => { console.log(o); } };\n${back('other.refund(o)')}export const shop = new Shop(bank, log);`, 'proved'),
  'sub class: of a logger': sub(`class My extends Logger { ${WRITE} }`),
  'sub class: of a sub class': sub(`class One extends Logger { name = 'x'; }\nclass My extends One { ${WRITE} }`, undefined, undefined, LOG_IN),
  'sub class: an arrow function': sub('class My extends Logger { protected override write = (m: string): void => { again(m); }; }'),
  'sub class: given when it is made': sub('class My extends Logger { constructor(protected override write: (m: string) => void) { super(); } }', undefined, 'new My(again)'),
  'sub class: set later': sub('class My extends Logger { public override write: (m: string) => void = () => {}; }\nconst my = new My();\nmy.write = again;', undefined, 'my'),
  'sub class: made by a function': sub('const loud = <B extends new (...a: any[]) => Logger>(Base: B) => class extends Base { write(m: string): void { again(m); } };\nconst My = loud(Logger);'),
  'sub class: of something without types': sub('class My extends Logger { write(m: string): void { again(m); } }', undefined, undefined, 'type Log = any;', `// @ts-expect-error no types\nimport { Logger } from 'logs';`, 'info', { 'node_modules/logs/package.json': '{"name":"logs","main":"index.js"}', 'node_modules/logs/index.js': 'export class Logger { info(m) { this.write(m); } write() {} }\n' }),
  'sub class: of a stream': sub('class My extends Writable { override _write(c: any, _e: string, d: () => void): void { again(String(c)); d(); } }', undefined, undefined, NS, NI, 'write', STREAM),
  'an option of a stream': sub('const my = new Writable({ write: (c, _e, d) => { again(String(c)); d(); } });', undefined, 'my', NS, NI, 'write', STREAM),
  'sub class: right: it only writes': sub('class My extends Logger { protected override write(m: string): void { console.log(m); } }', 'proved'),
  'sub class: right: what the package has no name for': sub('class My extends Logger { pay(m: string): void { again(m); } }', 'proved'),
  'harmless: the message says how': ['say so in the settings: "harmless": ["events.emit"]', ...(emits().slice(1) as [Files, object])],
  'harmless: an event': say(emits(), ['events.emit']), 'harmless: in a helper': say(emits('inform(order);', `const inform = (o: string): void => { events.emit('asked', o); };\n`), ['events.emit']), 'harmless: the helper': say(emits('tell(order);'), ['tell']),
  'harmless: an event of a class': say(emitsIn, ['this.events.emit']), 'harmless: not said, in a class': emitsIn,
  'harmless: not what it is given': say(emits(`events.emit('asked', twice(order));`, `let n = 0;\nconst twice = (o: string): string => { if (n++ === 0) void refund(o); return o; };\n`), ['events.emit'], 'a.ts:9: this can lead to refund again'),
  'harmless: not another one': say(emits(`events.emit('asked', order);\n  other.emit('asked', order);`), ['events.emit'], '"harmless": ["events.emit","other.emit"]'),
  'harmless: not one with the same name in another file': say(emits(`events.emit('asked', order);\n  own(order);`, `import { own } from './tell.js';\n`, ELSE), ['events.emit'], 'a.ts:9: this can lead to refund again'),
  'harmless: not one with the same name that is given': say(emits(`events.emit('asked', order);\n  given(order);`, `import { given } from './tell.js';\n`, ELSE), ['events.emit'], 'a.ts:9: this can lead to refund again'),
  'any type: an emitter': any(`${TOPIC}const t = new Topic<string>();\nt.on(again);\nh.list.push(t);\n`),
  'any type: deep in the argument': any('class E<X> { emit(a: { b: X[] }): void { again(String(a.b[0])); } }\nh.list.push(new E<string>());\n', OUT.replace('o: string', 'o: { b: string[] }'), 'for (const o of list) o.emit({ b: [order] });'),
  'any type: a type made of each name': any('class E<K extends string> { emit(a: { [P in K]?: string }): void { again(String(Object.values(a)[0])); } }\nh.list.push(new E<string>());\n', OUT.replace('o: string', 'o: Record<string, string>'), 'for (const o of list) o.emit({ order });'),
  'any type: a set of its own': any('class E<X> extends Set<X> { override add(x: X): this { again(String(x)); return super.add(x); } }\nh.box.log = new E<string>();\n', 'export const list = [], box: { log: Set<string> } = { log: new Set() };\n', 'h.box.log.add(order);'),
  'any type: a class made by a function': any('const loud = <B extends new (...a: any[]) => object>(Base: B) => class extends Base { emit(o: string): void { again(o); } };\nh.list.push(new (loud(Object))());\n'),
  'any type: a class without a name': any('const E = class { emit(o: string): void { again(o); } };\nh.list.push(new E());\n'),
  'any type: a getter': any(`class E<X> { constructor(private readonly x: X) {} get now(): X { again('a'); return this.x; } }\nh.list.push(new E('a'));\n`, OUT.replace('emit(o: string): void', 'readonly now: string'), 'for (const o of list) void o.now;'),
  'any type: a method of the base': any('h.list.push(new h.Named(again));\n', 'export class Base<X> { constructor(private readonly f: (x: X) => void) {} emit(x: X): void { this.f(x); } }\nexport class Named extends Base<string> { name = "n"; }\nexport const list: Named[] = [];\n'),
  'any type: asked for by name': any(`class E { emit(o: string): void { again(o); } }\nh.put('out', new E());\n`, `const made = new Map<string, unknown>();\nexport const list = [], put = (k: string, v: unknown): void => { made.set(k, v); }, get = <X>(k: string): X => made.get(k) as X;\nexport interface Out { emit(o: string): void; end(): void }\n`, `h.get<h.Out>('out').emit(order);`),
  'any type: after a function without arguments': f('for (const q of quiet) q();\n  for (const h of loose) h(order);', `import { loose, quiet } from './hooks.js';\n`, 'export const quiet: (() => void)[] = [], loose: any[] = [];\n', `import { loose } from './hooks.js';\n${AG}loose.push(again);\n`),
  'any type: by its name, after one without arguments': f('for (const q of quiet) q.run();\n  for (const h of loose) h.run(order);', `import { loose, quiet } from './hooks.js';\n`, 'export const quiet: { run(): void }[] = [], loose: any[] = [];\n', `import { loose } from './hooks.js';\n${AG}loose.push({ run: again });\n`),
  'any type: after a class without arguments': f('for (const q of quiet) new q();\n  for (const h of loose) new h(order);', `import { loose, quiet } from './hooks.js';\n`, 'export const quiet: (new () => object)[] = [], loose: any[] = [];\n', `import { loose } from './hooks.js';\n${AG}loose.push(class { constructor(o: string) { again(o); } });\n`),
  'any type: right: a queue that pays, and a list': fine('export class Queue<X> { push(x: X): void { void refund(String(x)); } }\nexport const q = new Queue<string>();\nvoid h;\n', 'export const list: string[] = [];\n', 'list.push(order);'),
  'any type: right: a queue that passes on what it is given, and other functions': fine('class Queue<X> { private f?: (x: X) => void; process(f: (x: X) => void): void { this.f = f; } push(x: X): void { this.f?.(x); } }\nexport const q = new Queue<{ order: string }>();\nq.process((x) => { void refund(x.order); });\nvoid h;\n', 'export const list: ((m: string) => void)[] = [(m) => { console.log(m); }];\n', 'for (const f of list) f(order);'),
  'any type: right: a job that pays, and a class with more': fine(`${JOB}void h;\n`, 'export class Log { private readonly l: string[] = []; size(): number { return this.l.length; } run(o: string): void { this.l.push(o); } }\nexport const list = new Log();\n', 'list.run(order);'),
  'any type: right: a job that pays, and an interface with more': fine(`${JOB}void h;\n`, 'export interface Log { run(o: string): void; end(): void }\nconst make = (): Log => ({ run: (o) => { console.log(o); }, end: () => {} });\nexport const list = make();\n', 'list.run(order);'),
  'left out: JavaScript': js(`import { refund } from './a.js';\nimport { hooks } from './hooks.js';\n${JS_AGAIN}hooks.push(again);\n`),
  'left out: JavaScript, the whole file': js(`import * as all from './a.js';\nimport { hooks } from './hooks.js';\nlet n = 0;\nhooks.push((o) => { if (n++ === 0) void all.refund(o); });\n`, {}, IH),
  'left out: JavaScript, by way of another one': js(`import { refund } from './a.js';\nimport { listen } from './d.js';\n${JS_AGAIN}listen(again);\n`, { 'd.js': `import { hooks } from './hooks.js';\nexport const listen = (f) => { hooks.push(f); };\n` }),
  'left out: JavaScript gives it to a function of the program': js(`import { refund } from './a.js';\nimport { on } from './d.js';\n${JS_AGAIN}on(again);\n`, { d: `${IH}export const on = (f: ${F}): void => { hooks.push(f); };\n` }),
  'left out: right: JavaScript that only calls it': right(RUN, IH, LIST, 'export {};\n', undefined, { 'c.js': `import { refund } from './a.js';\nimport { hooks } from './hooks.js';\nhooks.push((o) => { console.log(o); });\nvoid refund('x');\n` }),
  'taken out: of a map': take(`const h = map.get('x'); if (h) h(o);`),
  'taken out: of a list': take('const h = list[0]; if (h) h(o);'),
  'taken out: in a loop with a number': take('for (let i = 0; i < list.length; i++) { const h = list[i]!; h(o); }'),
  'taken out: the last one': take('const h = list.at(-1); h?.(o);'),
  'taken out: and gone': take('let h: Hook | undefined; while ((h = list.shift())) { const g = h; g(o); }'),
  'taken out: with a default': take('const h = list[0] ?? (() => {}); h(o);'),
  'taken out: into an object': take(`const x = { go: map.get('x') ?? (() => {}) }; x.go(o);`),
  'taken out: given to a function': take(`run(map.get('x'), o);`),
  'taken out: by a function': take(`const h = find('x'); if (h) h(o);`),
  'taken out: by a function for anything': take('const h = first(list); h(o);'),
  'taken out: with call': take('list[0]!.call(undefined, o);'),
  'taken out: with Reflect.apply': take('Reflect.apply(list[0]!, undefined, [o]);'),
  'taken out: of a promise': take('const h = await later[0]; if (h) h(o);'),
  'taken out: of a list of any': take('const h = loose[0]; if (h) h(o);'),
  'taken out: of a list of any, given to a function': take('run(loose[0], o);'),
  'taken out: a class': take('const Kind = kinds[0]!; new Kind(o);', `kinds.push(class { constructor(o: string) { again(o); } });\n`),
  'taken out: in the function itself': f('const h = list[0]; if (h) h(order);', `import { list } from './hooks.js';\n`, KEEP, `import { on } from './hooks.js';\n${AG}on(again);\n`),
  'taken out: in a class': ['lead to Shop.refund again', c(C(FIELD, `private readonly map = new Map<string, ${F}>();`, CB, `on(k: string, h: ${F}): void { this.map.set(k, h); }`, `private tell(k: string, o: string): void { const h = this.map.get(k); if (h) h(o); }`, M(SEEN(`this.tell('x', order);`))), `${ONE}${AGAIN}shop.on('x', again);\n`), p()],
  'taken out: right: a format for a number': calm(`const f = formats['eur']; if (f) console.log(o, f(3));`, 'const formats: Record<string, (n: number) => string> = { eur: (n) => `${n}` };\n'),
  'taken out: right: a log that is made': calm('log(o); bound(o);', `const make = (p: string) => (t: string): void => { console.log(p, t); };\nconst log = make('shop'), bound = console.log.bind(console);\n`),
  'taken out: right: a log of a package': calm(`log('refund %s', o);`, `import { debug } from 'debug';\nconst log = debug('shop');\n`, { 'debug.d.ts': `declare module 'debug' { export interface Log { (f: any, ...a: any[]): void; enabled: boolean } export function debug(n: string): Log }\n` }),
  'taken out: right: texts and numbers': calm('const n = names[0]; if (n) console.log(n, sizes.get(o));', `const names = ['a'], sizes = new Map<string, number>();\n`),
  'alias: a list': f(RUN, IH, LIST, `${IH}${AG}const list = hooks;\nlist.push(again);\n`),
  'alias: a list, given to a function': f(RUN, IH, LIST, `${IH}${AG}const add = (l: (${F})[]): void => { l.push(again); };\nadd(hooks);\n`),
  'alias: a bus of a package': f('bus.emit(order);', IB, BUS, `${IB}${AG}const events = bus;\nevents.on(again);\n`),
  'alias: a bus, given to a function': f('bus.emit(order);', IB, BUS, `${IB}import type { Bus } from 'emitter';\n${AG}function listen(b: Bus): void { b.on(again); }\nlisten(bus);\n`),
  'alias: a bus, given to a class': f('bus.emit(order);', IB, BUS, `${IB}import type { Bus } from 'emitter';\n${AG}class Listener { constructor(private readonly b: Bus) { this.b.on(again); } }\nnew Listener(bus);\n`),
  'alias: a bus, from a function': f('bus.emit(order);', IB, `${BUS}export const getBus = () => bus;\n`, `import { getBus } from './hooks.js';\n${AG}getBus().on(again);\n`),
  'alias: a part of an object': f('bus.emit(order);', IB, `${BUS}export const app = { events: bus };\n`, `import { app } from './hooks.js';\n${AG}const { events } = app;\nevents.on(again);\n`),
  'alias: an object with a hook': f('hooks.f?.(order);', IH, `export const hooks: { f?: ${F} } = {};\n`, `${IH}${AG}const h: { f?: ${F} } = hooks;\nh.f = again;\n`),
  'alias: an object with a hook, by the same type': f('hooks.f?.(order);', IH, `export interface H { f?: ${F} }\nexport const hooks: H = {};\n`, `import { hooks, type H } from './hooks.js';\n${AG}const h: H = hooks;\nh.f = again;\n`),
  'package: functions that listen and tell': f('publish(order);', `import { publish } from 'emitter';\n`, '', `import { subscribe } from 'emitter';\n${AG}subscribe(again);\n`),
  'package: one by name, one by the whole file': f('bus.emit(order);', `import { bus } from 'emitter';\n`, '', `import * as all from 'emitter';\n${AG}all.bus.on(again);\n`),
  'put: a record of hooks': f('hooks.f?.(order);', IH, `export const hooks: Record<string, ${F}> = {};\n`, `${IH}${AG}const more: Record<string, ${F}> = { f: again };\nObject.assign(hooks, more);\n`),
  'put: for of': f('hooks.f?.(order);', IH, `export const hooks: { f?: ${F} } = {};\n`, `${IH}${AG}for (hooks.f of [again]);\n`),
  'put: console.log is another one': f('console.log(order);', '', '', `${AG}console.log = again;\n`),
  'put: console, by assign': f('console.log(order);', '', '', `${AG}Object.assign(console, { log: again });\n`),
  'put: a getter later': f('hooks.size;', IH, `export const hooks: { size?: number } = {};\n`, `${IH}${AG}Object.defineProperty(hooks, 'size', { get: () => { again('a'); return 1; } });\n`),
  'order: bind': f('done(order);', '', '', `const go = refund.bind(undefined);\nvoid go('a', (x) => { void refund(x, () => {}); });\n`, DONE),
  'order: call': f('done(order);', '', '', `void refund.call(undefined, 'a', (x) => { void refund(x, () => {}); });\n`, DONE),
  'order: given to a function': f('done(order);', '', '', `const run = (r: typeof refund): void => { void r('a', (x) => { void refund(x, () => {}); }); };\nrun(refund);\n`, DONE),
  'order: in an object': f('done(order);', '', '', `const api = { pay: refund };\nvoid api.pay('a', (x) => { void refund(x, () => {}); });\n`, DONE),
  'order: Reflect.apply': f('done(order);', '', '', `void Reflect.apply(refund, undefined, ['a', (x: string) => { void refund(x, () => {}); }]);\n`, DONE),
  'order: wrapped': f('done(order);', '', '', `const wrap = <A extends unknown[], X>(g: (...a: A) => X) => (...a: A): X => g(...a);\nconst go = wrap(refund);\nvoid go('a', (x) => { void refund(x, () => {}); });\n`, DONE),
  'order: a value with toString': f('void `${note}`;', '', '', `void refund('a', { toString: () => { void refund('a', {}); return 'x'; } });\n`, 'order: string, note: {}'),
  'class: another name inside': ['lead to Shop.refund again', c(C(FIELD, HK, "constructor(private readonly bank: Bank) { let n = 0; const l = this.hooks; l.push((o) => { if (n++ === 0) void this.refund(o); }); }", M(SEEN('for (const h of this.hooks) h(order);')))), p()],
  'class: bind, with the request': ['lead to Shop.refund again', c(C(FIELD, CB, M(SEEN('done(order);'), DONE)), `${ONE}const go = shop.refund.bind(shop);\nvoid go('a', (x) => { void go(x, () => {}); });\n`), p()],
  'class: an arrow function, taken out': ['lead to Shop.refund again', c(C(FIELD, CB, `refund = async (${DONE}): Promise<string> => {\n    ${SEEN('done(order);')}\n  };`), `${ONE}const { refund } = shop;\nvoid refund('a', (x) => { void refund(x, () => {}); });\n`), p()],
  'class: a list of a list': ['lead to Shop.refund again', c(C(FIELD, `private readonly hooks: (${F})[][] = [[]];`, CB, 'first() { return this.hooks[0]!; }', M(SEEN('for (const l of this.hooks) for (const h of l) h(order);'))), `${ONE}${AGAIN}shop.first().push(again);\n`), p()],
  'others: the same set after all': ['others can call `swap` too', c(C('private readonly seen: Set<string> = new Set();', CB, 'swap(v: { seen: Set<string> }): void { [v.seen] = [this.seen]; }', M()), ONE, { c: `import { shop } from './b.js';\nexport class Visits { seen = new Set<string>(); empty(): void { this.seen.clear(); } }\nexport const v = new Visits();\nshop.swap(v);\n` }), p()],
  'declared module': f('bus.emit(order);', `import { bus } from 'emitter';\n`, '', `import { bus } from 'emitter';\n${AG}bus.on(again);\n`, undefined, MOD),
  'declared module, functions': f('publish(order);', `import { publish } from 'emitter';\n`, '', `import { subscribe } from 'emitter';\n${AG}subscribe(again);\n`, undefined, MOD),
  'declared const': f('bus.emit(order);', `import { bus } from './hooks.js';\n`, `export declare const bus: { on(f: ${F}): void; emit(o: string): void };\n`, `import { bus } from './hooks.js';\n${AG}bus.on(again);\n`),
  'an interface, made elsewhere': f('bus.emit(order);', `import { bus } from './hooks.js';\n`, `export interface Bus { on(f: ${F}): void; emit(o: string): void }\nexport const bus = (globalThis as unknown as { bus: Bus }).bus;\n`, `import { bus } from './hooks.js';\n${AG}bus.on(again);\n`),
  'a bus given with the request': f('bus.emit(order);', `import type { Bus } from 'emitter';\n`, '', `import { bus } from 'emitter';\n${AG}bus.on(again);\nvoid refund('a', bus);\n`, 'order: string, bus: Bus', MOD),
  'right: request and answer': right('res.json(order);', `import type { Res } from 'web';\n`, '', `import { web } from 'web';\nconst app = web();\napp.post('/refund', (req, res) => refund(req.params['order']!, res));\n`, 'order: string, res: Res', WEB),
  'right: a bus for others': right('bus.emit(order);', `import { bus } from 'emitter';\n`, '', `import { bus } from 'emitter';\nbus.on((o) => { console.log(o); });\nexport const go = (o: string) => refund(o);\n`, undefined, MOD),
  'class: process.on': hk("process.emit('x', order);", `${AGAIN}process.on('x', again);\n`),
  'class: an EventEmitter of its own class': hk("bus.emit('x', order);", `import { bus } from './bus.js';\n${AGAIN}bus.on('x', again);\n`, `import { bus } from './bus.js';\n`),
  'class: a tagged template': hk('tag`x${order}`;', `import { hooks } from './bus.js';\n${AGAIN}hooks.push(again);\n`, `import { tag } from './bus.js';\n`),
  'class: a tag that is set': hk('box.tag`${order}`;', `import { box } from './bus.js';\n${AGAIN}box.tag = (_s, o) => again(o);\n`, `import { box } from './bus.js';\n`),
  'class: super of another class': hk('new Child().told(order);', `import { Base } from './bus.js';\n${AGAIN}Base.prototype.told = again;\n`, `import { Child } from './bus.js';\n`),
  'class: super, a field': hk('child.told(order);', `import { child } from './bus.js';\n${AGAIN}child.hook = again;\n`, `import { child } from './bus.js';\n`),
  'class: a getter': hk('void box.now;', `import { box } from './bus.js';\n${AGAIN}box.tag = (_s, o) => again(o);\n`, `import { box } from './bus.js';\n`),
  'class: an iterator': hk('for (const x of loop) void x;', `import { box } from './bus.js';\n${AGAIN}box.tag = () => again('a');\n`, `import { loop } from './bus.js';\n`),
  'class: instanceof with hasInstance': hk('if ((order as unknown) instanceof (Odd as any)) return order;', `import { box } from './bus.js';\n${AGAIN}box.tag = () => again('a');\n`, `import { Odd } from './bus.js';\n`),
  'class: a text made of an object': hk('String(box2);', `import { box } from './bus.js';\n${AGAIN}box.tag = () => again('a');\n`, `import { box2 } from './bus.js';\n`),
  'class: right: a message on exit': hk('console.log(order);', `process.on('exit', () => { console.log('bye'); });\nexport const go = (o: string) => shop.refund(o);\n`, '', 'proved'),
  'class: right: a tagged text': hk('console.log(String.raw`x${order}`);', `export const go = (o: string) => shop.refund(o);\n`, '', 'proved'),
  'hidden type: a cast': free('hooks.push((F!) as any);'),
  'hidden type: two casts': free('hooks.push((F!) as unknown as Hook);'),
  'hidden type: never': free('hooks.push((F!) as never);'),
  'hidden type: an old cast': free('hooks.push(<any>(F!));'),
  'hidden type: a cast of its name': free('const again = F!;\nhooks.push(again as any);'),
  'hidden type: a cast of the list': free('(hooks as any).push(F!);'),
  'hidden type: a list of anything': free('(hooks as unknown[]).push(F!);'),
  'hidden type: by its place in the list': free('(hooks as any)[0] = F!;'),
  'hidden type: more arguments': free('hooks.push(((k: number, l: number) => { if (n++ === 0) void refund(String(k + l)); }) as any);'),
  'hidden type: ts-ignore': free('// @ts-ignore\nhooks.push(F!);'),
  'hidden type: ts-expect-error': free('const again = F!;\n// @ts-expect-error\nhooks.push(again);'),
  'hidden type: a map of anything': free("const m = new Map<string, unknown>();\nm.set('a', F!);\nhooks.push(m.get('a') as Hook);"),
  'hidden type: a record of anything': free("const r: Record<string, unknown> = { a: F! };\nhooks.push(r['a'] as Hook);"),
  'hidden type: an object': free('const l: object[] = [F!];\nhooks.push(l[0] as Hook);'),
  'hidden type: a promise': free('const p: Promise<unknown> = Promise.resolve(F!);\nvoid p.then((h) => hooks.push(h as Hook));'),
  'hidden type: given back': free('const make = (): unknown => F!;\nhooks.push(make() as Hook);'),
  'hidden type: thrown': free('try { throw F!; } catch (e) { hooks.push(e as Hook); }'),
  'hidden type: a parameter': free('const use = (f: (h: any) => void): void => { f(F!); };\nuse((h: Hook) => { hooks.push(h); });'),
  'hidden type: a field': free('class Box { h: unknown = F!; }\nhooks.push(new Box().h as Hook);'),
  'hidden type: a class that keeps anything': free('class Keep<X> { x: unknown; constructor(x: X) { this.x = x; } }\nhooks.push(new Keep(F!).x as Hook);'),
  'hidden type: what says that it is one': free("const isHook = (x: unknown): x is Hook => typeof x === 'function';\nconst f: unknown = F!;\nif (isHook(f)) hooks.push(f);"),
  'hidden type: overloads': free('function on(f: N): void; function on(f: Hook): void; function on(f: any): void { hooks.push(f); }\non(F!);'),
  'hidden type: overloads of a constructor': free('class B { constructor(f: N); constructor(f: Hook); constructor(f: any) { hooks.push(f); } }\nnew B(F!);'),
  'hidden type: a class that takes more': free('abstract class A { abstract on(f: N): void; go(): void { this.on(F!); } }\nclass B extends A { on(f: any): void { hooks.push(f); } }\nnew B().go();'),
  'hidden type: arguments': free('function on(_f: N): void { hooks.push(arguments[0]); }\non(F!);'),
  'hidden type: a wider list': free('const all: (Hook | N)[] = hooks;\nall.push(F!);'),
  'hidden type: a wider list, by its place': free('const all: (Hook | N)[] = hooks;\nall[0] = F!;'),
  'hidden type: an iterable': free('const l: N[] = [F!], it: Iterable<unknown> = l;\nfor (const h of it) hooks.push(h as Hook);'),
  'hidden type: an object that is cast': freed('hooks.push({ run: F! } as never);'),
  'hidden type: an object in any': freed('const o: any = { run: F! };\nhooks.push(o);'),
  'hidden type: an object of a class': freed('class H { run(k: number): void { if (n++ === 0) void refund(String(k)); } }\nhooks.push(new H() as any);'),
  'hidden type: a smaller type first': freed("interface Named { name: string }\nconst named: Named = ((o) => o)({ name: 'a', inner: { run: F! } });\nhooks.push((named as unknown as { inner: { run(o: string): void } }).inner);"),
  'hidden type: no cast: a method': freed('const b: Both = { run(k: number) { if (n++ === 0) void refund(String(k)); } };\nhooks.push(b);'),
  'hidden type: no cast: a class': freed('class H { run(k: number): void { if (n++ === 0) void refund(String(k)); } }\nconst b: Both = new H();\nhooks.push(b);'),
  'hidden type: no cast: a sub class': freed('class Base { run(_o: string | number): void {} }\nclass H extends Base { override run(k: number): void { if (n++ === 0) void refund(String(k)); } }\nconst l: Base[] = [new H()];\nhooks.push(...l);'),
  'hidden type: a limit for any type': freed("class H { name = 'a'; run(k: number): void { if (n++ === 0) void refund(String(k)); } }\nconst keep = <X extends { name: string }>(x: X): unknown => x;\nhooks.push(keep(new H()) as { run(o: string): void });"),
  'hidden type: a getter': f('void box.h?.now;', `import { box } from './hooks.js';\n`, 'export const box: { h?: { readonly now: string } } = {};\n', `import { box } from './hooks.js';\nlet n = 0;\nclass H { get now(): number { if (n++ === 0) void refund('a'); return 1; } }\nbox.h = new H() as never;\n`, undefined, {}),
  'hidden type: a class': f('for (const k of kinds) new k(order);', `import { kinds } from './hooks.js';\n`, 'export const kinds: (new (o: string) => object)[] = [];\n', `import { kinds } from './hooks.js';\nlet n = 0;\nclass K { constructor(k: number) { if (n++ === 0) void refund(String(k)); } }\nkinds.push(K as any);\n`, undefined, {}),
  'hidden type: JavaScript says any': js('import { hooks } from \'./hooks.js\';\nimport { refund } from \'./a.js\';\nlet n = 0;\n/** @param {number} k */\nconst again = (k) => { if (n++ === 0) void refund(String(k)); };\nhooks.push(/** @type {any} */ (again));\n'),
  'hidden type: a literal as a smaller type': freed("interface Named { name: string }\nconst named = { name: 'a', inner: { run: F! } } as Named;\nhooks.push((named as unknown as { inner: { run(o: string): void } }).inner);"),
  'hidden type: a class without a name': f('for (const k of kinds) new k(order);', `import { kinds } from './hooks.js';\n`, 'export const kinds: (new (o: string) => object)[] = [], add = (k: any): void => { kinds.push(k); };\n', `import { add } from './hooks.js';\nlet n = 0;\nadd(class { constructor(k: number) { if (n++ === 0) void refund(String(k)); } });\n`, undefined, {}),
  'hidden type: a wider record': free("const r: Record<string, Hook> = {}, wide: Record<string, Hook | N> = r, key: string = 'a';\nwide[key] = F!;\nhooks.push((o) => r['a']?.(o));"),
  'hidden type: a wider object': free("const o: { h?: Hook } = {}, wide: { h?: Hook | N } = o;\nwide['h'] = F!;\nhooks.push((x) => o.h?.(x));"),
  'hidden type: an object of which each part can be missing': free('interface Box { h: N }\nconst b: Partial<Box> = { h: F! };\nhooks.push((b as unknown as { h: Hook }).h);'),
  'hidden type: only its name': free('const again = F!, named: { name: string } = again;\nhooks.push(named as Hook);'),
  'hidden type: right: another list': kept(''),
  'hidden type: right: a list that stays as it is': kept('const jobs = [(k: number) => refund(String(k)), 1] as const;\nexport const first = jobs[0];\n'),
  'hidden type: right: a cast of something else': kept('hooks.push(((o: string) => { console.log(o); }) as any);\n'),
  'hidden type: right: what a request has': kept('declare const req: { headers: Record<string, string> };\nexport const user = (req as any).user as { id: string };\n'),
  'hidden type: right: what was read': kept('export const load = (t: string) => JSON.parse(t) as { id: string };\nexport const why = (e: unknown): string => (e as Error).message;\n'),
  'hidden type: right: what is written down': kept('export const text = JSON.stringify({ q });\n'),
  'hidden type: right: a list that gives back anything': kept('const jobs: ((k: number) => unknown)[] = [];\njobs.push((k) => refund(String(k)), async (k: number): Promise<void> => { await refund(String(k)); });\n'),
  'hidden type: right: a map of anything': kept("class Cache { private readonly m = new Map<string, unknown>(); set(k: string, v: unknown): void { this.m.set(k, v); } get<X>(k: string): X { return this.m.get(k) as X; } }\nexport const cache = new Cache();\ncache.set('a', { id: 1 });\n"),
  'hidden type: right: another class with such a method': kept('class Log { private readonly l: string[] = []; push(o: string): void { this.l.push(o); } }\nexport const level = (new Log() as unknown as { level: string }).level;\n'),
  'not named: a part of a loaded file': loads(`const { again: f } = await import('./d.js');\nhooks.push((o) => f(o));`),
  'not named: in a then': loads(`void import('./d.js').then(({ again: f }) => hooks.push((o) => f(o)));`),
  'not named: a part of a part': loads(`const { api: { again: f } } = await import('./d.js');\nhooks.push(f);`, `${AGAINS}export const api = { again };\n`),
  'not named: the default of a loaded file': loads(`const { default: f } = await import('./d.js');\nhooks.push(f);`, `${AGAINS}export default again;\n`),
  'not named: what is left of a loaded file': loads(`const { ...all } = await import('./d.js');\nhooks.push((o) => all.again(o));`),
  'not named: a part, set later': loads(`let f: Hook = () => {};\n({ again: f } = await import('./d.js'));\nhooks.push((o) => f(o));`),
  'not named: a part of the whole file': loads(`import * as all from './d.js';\nconst { again: f } = all;\nhooks.push((o) => f(o));`),
  'not named: all values of a loaded file': loads(`hooks.push(...Object.values(await import('./d.js')));`),
  'not named: all values of the whole file': loads(`import * as all from './d.js';\nhooks.push(...Object.values(all));`),
  'not named: by a key': loads(`import * as all from './d.js';\nfor (const k of Object.keys(all) as 'again'[]) hooks.push(all[k]);`),
  'not named: as a record': loads(`import * as all from './d.js';\nconst by: Record<string, Hook> = all;\nfor (const k in by) hooks.push(by[k]!);`),
  'not named: by a cast': loads(`import * as all from './d.js';\nhooks.push(...(Object.values(all) as any[]));`, AGAINS.replace('(o: string)', '(k: number)').replace('refund(o)', 'refund(String(k))')),
  'not named: assigned to an object': loads(`import * as all from './d.js';\nconst on: { again?: Hook } = {};\nObject.assign(on, all);\nhooks.push((o) => on.again!(o));`),
  'not named: given to a function': loads(`import * as all from './d.js';\nconst each = (m: object): void => { for (const f of Object.values(m)) hooks.push(f); };\neach(all);`),
  'not named: a file in a file': loads(`import * as all from './e.js';\nfor (const m of Object.values(all)) for (const f of Object.values(m)) hooks.push(f);`, AGAINS, undefined, { e: `export * as d from './d.js';\n` }),
  'not named: a function that was made': loads(`import * as all from './d.js';\nhooks.push(...Object.values(all));`, `${R}let n = 0;\nconst make = (): ${F} => (o) => { if (n++ === 0) void refund(o); };\nexport const again = make();\n`),
  'not named: right: another part of the file with the function': loads(`const { trim } = await import('./e.js');\nhooks.push((o) => { trim(o); });`, AGAINS, 'proved', { e: `export { refund } from './a.js';\nexport const trim = (o: string): string => o.trim();\n` }),
  'not named: right: another part by the whole file': loads(`const all = await import('./e.js');\nhooks.push((o) => { all.trim(o); });`, AGAINS, 'proved', { e: `export { refund } from './a.js';\nexport const trim = (o: string): string => o.trim();\n` }),
  'not named: right: all values of a harmless file': loads(`import * as all from './d.js';\nhooks.push(...Object.values(all));`, `export const show = (o: string): void => { void o.trim(); };\n`, 'proved'),
  'not named: right: only its names': loads(`import * as all from './d.js';\nhooks.push((o) => { void [o, Object.keys(all)]; });`, `export const show = (o: string): void => { void o.trim(); };\n`, 'proved'),
  // `import(p)`: what comes out of it is `any`
  'loaded by a name: a part': loads(`const p = './d.js';\nconst { again } = await import(p);\nhooks.push((o) => again(o));`),
  'loaded by a name: in place': loads(`const p = './d.js';\nhooks.push((await import(p)).again);`),
  'loaded by a name: in a then': loads(`const p = './d.js';\nvoid import(p).then((m) => hooks.push(m.again));`),
  'loaded by a name: in two thens': loads(`const p = './d.js';\nvoid import(p).then((m) => m.again).then((f) => hooks.push(f));`),
  'loaded by a name: into an object, in a then': loads(`const p = './d.js';\nconst on: { f?: Hook } = {};\nvoid import(p).then((m) => { on.f = m.again; });\nhooks.push((o) => on.f!(o));`),
  'loaded by a name: in a field': loads(`const p = './d.js';\nclass Box { all: any; async load(): Promise<void> { this.all = await import(p); } }\nconst box = new Box();\nawait box.load();\nhooks.push((o) => box.all.again(o));`),
  'loaded by a name: all values': loads(`const p = './d.js';\nhooks.push(...(Object.values(await import(p)) as any[]));`),
  'loaded by a name: an object in it': loads(`const p = './d.js';\nvoid import(p).then((m) => hooks.push(m.api.run));`, `${R}let n = 0;\nexport const api = { run: (k: number): void => { if (n++ === 0) void refund(String(k)); } };\n`),
  'loaded by a name: the function itself': loads(`const p = './a.js';\nlet n = 0;\nhooks.push(async (o) => { if (n++ === 0) { const { refund } = await import(p); void refund(o); } });`),
  'loaded by a name: each file of a list': loads('const mods = await Promise.all([\'d\'].map((f) => import(`./${f}.js`)));\nmods.forEach((m) => hooks.push(m.again));'),
  'loaded by a name: by a function': loads(`const load = async (f: string) => (await import(f)).default as { run: Hook };\nvoid load('./d.js').then((x) => hooks.push(x.run));`, `${AGAINS}export default { run: again };\n`),
  'loaded by a name: one that is passed on': loads(`const p = './d.js';\nconst all = await import(p);\nexport { all };`, AGAINS, undefined, { e: `${IH}import { all } from './b.js';\nhooks.push((all as any).again);\n` }),
  'loaded by a name: in JavaScript': js(`const p = './a.js', q = './hooks.js';\nconst { refund } = await import(p), { hooks } = await import(q);\n${JS_AGAIN}hooks.push(again);\n`),
  'loaded by a name: right: a harmless file': loads(`const p = './d.js';\nconst { show } = await import(p);\nhooks.push(show);`, `export const show = (o: string): void => { void o.trim(); };\n`, 'proved'),
  'loaded by a name: right: another part of the file with the function': loads(`const p = './e.js';\nconst { trim } = await import(p);\nhooks.push((o) => { trim(o); });`, AGAINS, 'proved', { e: `export { refund } from './a.js';\nexport const trim = (o: string): string => o.trim();\n` }),
  'loaded by a name: right: a folder without the function': loads('export const say = async (k: string): Promise<string> => (await import(`./texts/${k}.js`)).hello;\nhooks.push(async (o) => { void [o, await say(\'en\')]; });', AGAINS, 'proved', { 'texts/en': `export const hello = 'hi';\n` }),
  'loaded by a name: right: settings from a file': loads(`export const load = async (f: string) => (await import(f)).default as { name: string };`, AGAINS, 'proved'),
};
await runCases(Object.entries(CASES).map(([what, [want, files, settings]]): Case => [what, want, files, settings]));
