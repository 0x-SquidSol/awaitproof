// More programs that pay twice by a detour: by a function that another function gives back, a getter that runs without its name, a whole file as an object, or by
// calling an object something that it isn't. None of them may be proved. What is right stands in `ordinary.ts`.
//   node tool/test/detours.ts
import { type C as Case, runCases } from './projects.ts';

type Files = Record<string, string>; type One = [files: Files, settings: object];
const F = '(o: string) => void', PLAIN = `export const bank = { refund: async (o: string): Promise<void> => { console.log('paid', o); } };\n`;
const T = `export interface Bank { refund(o: string): Promise<void>; fee(o: string): Promise<void>; send(n: number): Promise<void> }\nexport interface Db { claim(o: string): Promise<boolean>; find(o: string): Promise<string>; log(o: string): void }\ndeclare function connect<X>(): X;\nexport const bank: Bank = connect(), live: Bank = connect(), db: Db = connect(), db2: Db = connect();\n`;
const EP = { 'seen.has': 'has', 'seen.add': 'mark', 'bank.refund': 'pay' }, E = { 'this.db.claim': 'take', 'this.bank.refund': 'pay' }, ES = { 'this.seen.has': 'has', 'this.seen.add': 'mark', 'this.bank.refund': 'pay' };
const I = `import type { Bank, Db } from './things.js';\n`, FIELD = 'private readonly seen = new Set<string>();', CB = 'constructor(private readonly bank: Bank) {}', CT = 'constructor(private readonly db: Db, private readonly bank: Bank) {}';
const GO = `if (!(await this.db.claim(order))) return 'no';\n    await this.bank.refund(order);\n    return 'yes';`;
const SEEN = (mid = '') => `if (this.seen.has(order)) return 'no';\n    ${mid ? `${mid}\n    ` : ''}this.seen.add(order);\n    await this.bank.refund(order);\n    return 'yes';`;
const M = (b = SEEN(), a = 'order: string') => `async refund(${a}): Promise<string> {\n    ${b}\n  }`, C = (...parts: string[]) => `${I}export class Shop {\n  ${parts.join('\n  ')}\n}\n`;
const ONE = `import { bank } from './things.js';\nimport { Shop } from './a.js';\nexport const shop = new Shop(bank);\n`, USE = `import { bank, db } from './things.js';\nimport { Shop } from './a.js';\nexport const shop = new Shop(db, bank);\n`;
const AGAIN = `let n = 0;\nconst again = (o: string): void => { if (n++ === 0) void shop.refund(o); };\n`, AG = `let n = 0;\nconst again = (o: string): void => { if (n++ === 0) void refund(o); };\n`, R = `import { refund } from './a.js';\n`;
const p = (effects: Files = ES, f = 'Shop.refund') => ({ claim: 'once', entry: { file: 'src/a.ts', function: f }, effects }), c = (a: string, b = ONE, more: Files = {}): Files => ({ things: T, a, b, ...more });
const pkg = (name: string, d: string): Files => ({ [`node_modules/${name}/package.json`]: `{"name":"${name}","type":"module","types":"index.d.ts"}`, [`node_modules/${name}/index.d.ts`]: d });
const PK = { ...pkg('emitter', `export interface Bus { on(f: ${F}): void; emit(o: string): void }\nexport declare const bus: Bus;\nexport declare function createBus(): Bus;\n`), ...pkg('rx', `export interface Flow { subscribe(f: ${F}): void }\nexport declare function fromBus(b: { on(f: ${F}): void }): Flow;\nexport declare function listen(b: { on(f: ${F}): void }, f: ${F}): void;\n`) };
// `mid` stands between looking and remembering, `own` is `hooks.ts`, and `b` is another file
const f = (mid: string, own: string, b: string, args = 'order: string', imp = ''): One => [{ things: PLAIN, ...(own ? { hooks: own } : {}), a: `${imp}${own ? `import { ${[...own.matchAll(/^export (?:const|let|class|function) (\w+)/gm)].map((x) => x[1]).join(', ')} } from './hooks.js';\n` : ''}import { bank } from './things.js';\nconst seen = new Set<string>();\nexport async function refund(${args}): Promise<string> {\n  if (seen.has(order)) return 'no';\n  ${mid}\n  seen.add(order);\n  await bank.refund(order);\n  return 'yes';\n}\n`, b: `${R}${b}`, ...PK }, p(EP, 'refund')];
const g = (mid: string, own: string, _names: string, b: string, args?: string): One => { const [files, settings] = f(mid, own, '', args); return [{ ...files, b }, settings]; };
const IH = `import { hooks } from './hooks.js';\n`, LIST = `const hooks: (${F})[] = [];\n`, RUN = 'for (const h of hooks) h(order);', OPT = `export const hooks: { port: number; f?: ${F} } = { port: 1 };\n`, CALL = 'hooks.f?.(order);', NOTE = `order: string, info: { note: string }`, GIVE = `let n = 0;\nconst info = { get note(): string { if (n++ === 0) void refund('a', { note: 'y' }); return 'x'; } };\nvoid refund('a', info);\n`;
const N = `import * as all from './a.js';\nlet n = 0;\n`;
const GETTER = (how: string) => `${R}let n = 0;\nconst info: { note: string } = ${how};\nvoid refund('a', info);\n`, TELL = `() => { if (n++ === 0) void refund('a', { note: 'y' }); return 'x'; }`;
const EM = `export class Emitter<A> {\n  private readonly fs: ((a: A) => void)[] = [];\n  on(f: (a: A) => void): void { this.fs.push(f); }\n  emit(a: A): void { for (const f of this.fs) f(a); }\n}\nconst hooks = new Emitter<string>();\n`;
// an object of the class
const CL = `const clear = (x: object): void => { for (const v of Object.values(x)) if (v instanceof Set) v.clear(); };\n`, WIPE = 'for (const v of Object.values(Y)) if (v instanceof Set) v.clear();', w = (y: string) => WIPE.replace('Y', y);
const s = (b: string, more: Files = {}, parts: string[] = [], body = SEEN()): One => [{ ...c(C(FIELD, CB, ...parts, M(body)), ONE + b), ...more }, p()];
const T2 = T.replace(/const bank.*\n/, 'export const live: Bank = connect(), first: Db = connect(), spare: Db = connect();\n'), TOP = `import { live, first, spare } from './things.js';\nimport { Shop } from './a.js';\n`, D = { 'this.deps.db.claim': 'take', 'this.deps.bank.refund': 'pay' };
const DEPS = (how: string): One => [{ ...c(C('constructor(private readonly deps: { db: Db; bank: Bank }) {}', M(GO.replaceAll('this.', 'this.deps.'))), `import type { Bank, Db } from './things.js';\n${TOP}const deps = { db: first, bank: live };\nexport const shop = new Shop(deps);\n${how}\n`), things: T2 }, p(D)];
const CFG = (how: string, cfg = '{ store: first }'): One => [{ ...c(C(CT, M(GO)), `import type { Db } from './things.js';\n${TOP}const cfg = ${cfg};\nexport const shop = new Shop(cfg.store, live);\n${how}\nexport const other = new Shop(cfg.store, live);\n`), things: T2 }, p(E)];

const CASES: Record<string, Record<string, One>> = {
  'lead to refund again': {
    'return: a list made by map': f(RUN, LIST, `${IH}${AG}hooks.push(...['x'].map(() => again));\n`),
    'return: a list made by map, set': f('for (const h of hooks.l) h(order);', `export const hooks: { l: (${F})[] } = { l: [] };\n`, `${IH}${AG}hooks.l = ['x'].map((_x) => (o: string) => again(o));\n`),
    'clear: what a given function gives': f(RUN, LIST, `${IH}${AG}const add = (make: () => ${F}): void => { hooks.push(make()); };\nadd(() => again);\n`),
    'clear: what a given function gives, a let': f('hook(order);', `export let hook: ${F} = () => {};\nexport const use = (make: () => ${F}): void => { hook = make(); };\n`, `import { use } from './hooks.js';\n${AG}use(() => again);\n`),
    'generic: an emitter of its own': f('hooks.emit(order);', EM, `${IH}${AG}hooks.on(again);\n`),
    'generic: a hook for anything': f(RUN, LIST, `${IH}${AG}const relay = <X,>(x: X): void => { again(String(x)); };\nhooks.push(relay);\n`),
    'two packages: a flow of a bus': f('bus.emit(order);', `import { createBus } from 'emitter';\nexport const bus = createBus();\n`, `import { bus } from './hooks.js';\nimport { fromBus } from 'rx';\n${AG}fromBus(bus).subscribe(again);\n`),
    'two packages: listen': f('bus.emit(order);', `import { createBus } from 'emitter';\nexport const bus = createBus();\n`, `import { bus } from './hooks.js';\nimport { listen } from 'rx';\n${AG}listen(bus, again);\n`),
    'own interface for a bus of a package, with the request': f('out.emit(order);', '', `import { createBus } from 'emitter';\n${AG.replace('refund(o)', 'refund(o, bus)')}const bus = createBus();\nbus.on(again);\nvoid refund('a', bus);\n`, 'order: string, out: { emit(o: string): void }'),
    'fits: assign to something with more': f(CALL, OPT, `${IH}${AG}Object.assign(hooks, { f: again });\n`),
    'fits: assign, both have more': f(CALL, OPT, `${IH}${AG}Object.assign(hooks, { f: again, debug: true });\n`),
    'fits: put together from parts': f("hooks.get('x')?.f(order);", `export interface H { port: number; f: ${F} }\nexport const hooks = new Map<string, H>();\n`, `${IH}${AG}const part = { f: again, debug: true };\nhooks.set('x', { port: 1, ...part });\n`),
    'by name: Reflect.set': f(CALL, OPT, `${IH}${AG}Reflect.set(hooks, 'f', again);\n`),
    'by name: from entries': f('hooks.f?.(order);', `export let hooks: Record<string, ${F}> = {};\nexport const use = (l: [string, ${F}][]): void => { hooks = Object.fromEntries(l); };\n`, `import { use } from './hooks.js';\n${AG}use([['f', again]]);\n`),
    'getter: taken apart': f('const { note } = info; void note;', '', GIVE, NOTE),
    'getter: spread': f('void { ...info };', '', GIVE, NOTE),
    'getter: JSON': f('console.log(JSON.stringify(info));', '', GIVE, NOTE),
    'getter: by name, control': f('void info.note;', '', GIVE, NOTE),
    'getter: defineProperty by another name': f('void hooks.port;', OPT, `${IH}${AG}const { defineProperty } = Object;\ndefineProperty(hooks, 'port', { get: () => { again('a'); return 1; } });\n`),
    'itself: toString as a field': f('void `${hooks}`;', `export class H { toString = (): string => 'x'; }\nexport const hooks = new H();\n`, `${IH}${AG}hooks.toString = () => { again('a'); return 'x'; };\n`),
    'itself: toString as a field, with the request': f('void `${info}`;', '', `let n = 0;\nclass Info { toString = (): string => { if (n++ === 0) void refund('a', {}); return 'x'; }; }\nvoid refund('a', new Info());\n`, 'order: string, info: {}'),
    'itself: an iterator as a field': f('for (const x of info) void x;', '', `let n = 0;\nclass Info { [Symbol.iterator] = (): Iterator<string> => { if (n++ === 0) void refund('a', []); return [][Symbol.iterator](); }; }\nvoid refund('a', new Info());\n`, 'order: string, info: Iterable<string>'),
    'proxy: revocable': f('void info.note;', '', `let n = 0;\nconst { proxy } = Proxy.revocable({ note: 'x' }, { get: () => { if (n++ === 0) void refund('a', { note: 'y' }); return 'x'; } });\nvoid refund('a', proxy);\n`, NOTE),
    'whole file: by a key': g(RUN, LIST, 'hooks', `${N}${IH}const name = ['re', 'fund'].join('');\nhooks.push((o) => { if (n++ === 0) void (all as any)[name](o); });\n`),
    'whole file: as any': g(RUN, LIST, 'hooks', `${N}${IH}hooks.push((o) => { if (n++ === 0) void (all as any).refund(o); });\n`),
    'whole file: all of its functions': g(RUN, LIST, 'hooks', `${N}${IH}hooks.push((o) => { if (n++ === 0) for (const g of Object.values(all)) void g(o); });\n`),
    'whole file: taken apart': g(RUN, LIST, 'hooks', `${N}${IH}const { refund: go } = all;\nhooks.push((o) => { if (n++ === 0) void go(o); });\n`),
    'getter: create': g('void info.note;', LIST, '', GETTER(`Object.create(null, { note: { get: ${TELL} } })`), NOTE),
    'getter: create, set elsewhere': g('void hooks.now.note;', `export const hooks: { now: { note: string } } = { now: { note: 'x' } };\n`, 'hooks', `${IH}${R}${AG}hooks.now = Object.create(null, { note: { get: () => { again('a'); return 'x'; } } });\n`),
    'getter: Object.values': g('void Object.values(info);', LIST, '', GETTER(`{ get note(): string { return (${TELL})(); } }`), NOTE),
    'proxy: by globalThis': g('void hooks.now.note;', `export const hooks: { now: { note: string } } = { now: { note: 'x' } };\n`, 'hooks', `${IH}${R}${AG}hooks.now = new globalThis.Proxy({ note: 'x' }, { get: () => { again('a'); return 'x'; } });\n`),
    'own interface for a bus, in another class': g('hooks.log.info(order);', `export interface Log { info(o: string): void }\nexport const hooks: { log: Log } = { log: { info: () => {} } };\n`, 'hooks', `${IH}${R}import type { Log } from './hooks.js';\nimport { createBus } from 'emitter';\n${AG}class ToBus implements Log { constructor(private readonly out: { emit(o: string): void }) {} info(o: string): void { this.out.emit(o); } }\nconst bus = createBus();\nbus.on(again);\nhooks.log = new ToBus(bus);\n`),
    'a list that is given whole': g('for (const h of hooks.l) h(order);', `export const hooks: { l: Iterable<${F}> } = { l: [] };\n`, 'hooks', `${IH}${R}${AG}hooks.l = new Set(['x'].map(() => again));\n`),
    'two steps: what a list finds': g('hooks.f?.(order);', OPT, 'hooks', `${IH}${R}${AG}const pick = (make: () => ${F}): ${F} => make();\nhooks.f = pick(() => again);\n`),
    'a class that is kept, not made': g('new hooks.K(order);', `export const hooks: { K: new (o: string) => object } = { K: class { constructor(o: string) { void o; } } };\n`, 'hooks', `${IH}${R}${AG}hooks.K = class { constructor(o: string) { again(o); } };\n`),
    'a class that is kept, in a list': g('for (const K of hooks) new K(order);', `export const hooks: (new (o: string) => object)[] = [];\n`, 'hooks', `${IH}${R}${AG}hooks.push(class { constructor(o: string) { again(o); } });\n`),
    'an iterator as a field, set elsewhere': g('for (const x of hooks.l) void x;', `export const hooks: { l: Iterable<string> } = { l: [] };\n`, 'hooks', `${IH}${R}${AG}class L { [Symbol.iterator] = (): Iterator<string> => { again('a'); return [][Symbol.iterator](); }; }\nhooks.l = new L();\n`),
  },
  'lead to Shop.refund again': {
    'own interface for a bus of a package, class': [{ ...c(`export interface Events { emit(o: string): void }\n${C(FIELD, 'constructor(private readonly bank: Bank, private readonly events: Events) {}', M(SEEN('this.events.emit(order);')))}`, `import { createBus } from 'emitter';\nconst bus = createBus();\n${ONE.replace('(bank)', '(bank, bus)')}${AGAIN}bus.on(again);\n`), ...PK }, p()],
  },
  'take an object of Shop apart': {
    'class: control: as object': s(`export const later = (): void => clear(shop);\n${CL}`),
    'class: cast: a record of sets': s(`const r = shop as unknown as Record<string, Set<string>>;\nexport const later = (): void => { ${w('r')} };\n`),
    'class: cast: a record of sets, by key': s(`const r = shop as unknown as Record<string, Set<string>>;\nconst name = ['se', 'en'].join('');\nexport const later = (): void => { r[name]!.clear(); };\n`),
    'class: cast: a type guard': s(`const isSets = (x: unknown): x is Record<string, Set<string>> => typeof x === 'object';\nconst y: unknown = shop;\nexport const later = (): void => { if (isSets(y)) ${w('y')} };\n`),
    'class: key: taken apart by a key': s(`const name = ['se', 'en'].join('');\nexport const later = (): void => { const { [name]: v } = shop as any; v.clear(); };\n`),
    'class: key: taken apart by a key, of a parameter': s(`const pick = (x: any, k: string): any => { const { [k]: v } = x; return v; };\nexport const later = (): void => { pick(shop, ['se', 'en'].join('')).clear(); };\n`),
    'class: any: a parameter that has one': s(`const dump = (h: any): void => { ${w('h.it')} };\nexport const later = (): void => dump({ it: shop });\n`),
    'class: any: what a function gives has one': s(`const make = (): any => ({ it: shop });\nexport const later = (): void => { ${w('make().it')} };\n`),
    'class: any: a part, taken apart': s(`const h: any = { it: shop };\nexport const later = (): void => { const { it } = h; ${w('it')} };\n`),
    'class: any: list of a parameter': s(`const all = (l: any): void => { for (let i = 0; i < l.length; i++) ${w('l[i]')} };\nexport const later = (): void => all([shop]);\n`),
    'class: JSON: in an object': s(`export const later = (): void => { JSON.stringify({ shop }, (_k, v) => { if (v instanceof Set) v.clear(); return v; }); };\n`),
    'class: JSON: in a list': s(`const shops = [shop];\nexport const later = (): void => { JSON.stringify(shops, (_k, v) => { if (v instanceof Set) v.clear(); return v; }); };\n`),
    'class: library: cause of an error': s(`const e = new Error('x');\ne.cause = shop;\nexport const later = (): void => { ${w('e.cause as object')} };\n`),
    'class: library: thrown, as unknown': s(`const y: unknown = shop;\nexport const later = (): void => { try { throw y; } catch (e) { ${w('e as object')} } };\n`),
    'class: library: a reason, as unknown': s(`const y: unknown = shop;\nexport const later = (): void => { const a = new AbortController(); a.abort(y); ${w('a.signal.reason')} };\n`),
    'class: library: a detail of an event, as unknown': s(`const y: unknown = shop;\nconst t = new EventTarget();\nt.addEventListener('x', (e) => { ${w('(e as CustomEvent).detail')} });\nexport const later = (): void => { t.dispatchEvent(new CustomEvent('x', { detail: y })); };\n`),
    'class: package: a place for anything': s(`import { ctx } from 'web';\nctx.service = shop;\nexport const later = (): void => { ${w('ctx.service as object')} };\n`, pkg('web', `export interface Ctx { service: unknown }\nexport declare const ctx: Ctx;\n`)),
  },
  'gets another value': {
    'class: cast: a method is set': s(`${AGAIN}const less = shop as unknown as { note: ${F}; more: number };\nless.note = again;\n`, {}, ['note(o: string): void {}'], SEEN('this.note(order);')),
  },
  'can put another': {
    'class: deps: a record of stores': DEPS(`const by: Record<string, Db | Bank> = deps;\nexport const later = (k = ['d', 'b'].join('')): void => { by[k] = spare; };`),
  },
  'is given to a function': {
    'class: stores: a record of stores': CFG(`const by: Record<string, Db> = cfg;\nfor (const k of Object.keys(by)) by[k] = spare;`),
    'class: stores: a proxy, by a function': CFG('', `((x: { store: Db }): { store: Db } => { let n = 0; return new Proxy(x, { get: () => (n++ ? spare : first) }); })({ store: first })`),
    'class: stores: create with a get': CFG('', `Object.create(null, { store: { get: (() => { let n = 0; return () => (n++ ? spare : first); })() } }) as { store: Db }`),
  },
  'is made in a function': {
    'class: register: a client': [{ ...c(C(FIELD, CB, M()), `import { bank } from './things.js';\nimport { Shop } from './a.js';\ninterface Client { get(at: string): Promise<string>; post(at: string, x: unknown): Promise<void> }\ndeclare const jobs: { register(f: (c: Client) => Promise<unknown>): void };\njobs.register(async (c) => new Shop(bank).refund(await c.get('/next')));\n`) }, p()],
  },
};
await runCases(Object.entries(CASES).flatMap(([want, l]) => Object.entries(l).map(([what, [files, settings]]): Case => [what, want, files, settings])));
