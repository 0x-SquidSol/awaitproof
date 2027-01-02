// Does a large project get its answer soon? 150 files with services, lists of functions and a logger that they all use, and a long chain of functions.
//   node tool/test/large.ts
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const FILES = 150, CHAIN = 3000, SECONDS = 40; // it takes a few. If the tool goes through the whole project again for each name, it takes minutes
const TSCONFIG = JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, types: [], lib: ['ES2022', 'DOM'] } });
const TYPES = `export interface Bank { refund(o: string): Promise<void> }\nexport interface Db { claim(o: string): Promise<boolean> }\nexport class Log {\n  private readonly sinks: ((text: string) => void)[] = [];\n  to(f: (text: string) => void): void { this.sinks.push(f); }\n  info(text: string): void { for (const f of this.sinks) f(text); }\n}\nexport const log = new Log();\n`;
const PLAIN = `import { type Bank, type Db, log } from './types.js';\ndeclare const db: Db, bank: Bank;\nexport async function refund(o: string): Promise<void> {\n  if (!(await db.claim(o))) return;\n  log.info(o);\n  await bank.refund(o);\n}\n`;
const SHOP = `import { type Bank, type Db, log } from './types.js';\nexport class Shop {\n  constructor(private readonly db: Db, private readonly bank: Bank) {}\n  async refund(o: string): Promise<void> {\n    if (!(await this.db.claim(o))) return;\n    log.info(o);\n    await this.bank.refund(o);\n  }\n}\n`;
const service = (i: number): string => `import { log } from './types.js';\n${i ? `import { service${i - 1} } from './s${i - 1}.js';\n` : ''}export interface Item${i} { id: string; n: number }\nexport class Service${i} {\n  private readonly items = new Map<string, Item${i}>();\n  private readonly listeners: ((x: Item${i}) => void)[] = [];\n  on(f: (x: Item${i}) => void): void { this.listeners.push(f); }\n${
  [0, 1, 2, 3, 4, 5].map((k) => `  load${k}(id: string): Item${i}[] {\n    const rows = [...this.items.values()].filter((x) => x.id !== id).map((x) => ({ ...x, n: x.n + ${k} }));\n    for (const r of rows) this.listeners.forEach((l) => l(r));\n    log.info(id);${i ? ` service${i - 1}.load${k}(id);` : ''}\n    return rows.sort((a, b) => a.n - b.n);\n  }\n`).join('')}}\nexport const service${i} = new Service${i}();\nservice${i}.on((x) => { log.info(x.id); });\nlog.to((text) => { service${i}.load0(text); });\n`;
const SERVICES = Object.fromEntries(Array.from({ length: FILES }, (_, i) => [`s${i}.ts`, service(i)])), AGAIN = { 'z.ts': `import { refund } from './a.js';\nimport { service7 } from './s7.js';\nservice7.on((x) => { void refund(x.id); });\n` };
const HIDES = Object.fromEntries(Array.from({ length: FILES }, (_, i) => [`h${i}.ts`, `import { type Item${i}, Service${i} } from './s${i}.js';\nexport const all = new Map<string, unknown>([['a', new Service${i}()]]), row = JSON.parse('{}') as Item${i}, n = (row as any).n as number;\nexport const back = all.get('a') as { on(f: (x: { id: string }) => void): void };\n`]));
const LOADS = Object.fromEntries(Array.from({ length: FILES }, (_, i) => [`l${i}.ts`, `export const load = async (f: string) => (await import(f)).default as { name: string };\nexport const text = async (k: string) => { const all = await import(\`./texts/\${k}.js\`); return Object.values(all); };\n`]));
const LONG = { 'z.ts': `import { log } from './types.js';\n${Array.from({ length: CHAIN }, (_, i) => `const f${i} = (): number => { if (Math.random() > 0.5) { return f${i + 1}() + 1; } return 1; };\n`).join('')}const f${CHAIN} = (): number => 1;\nlog.to(() => { f0(); });\n` };
const P = { f: 'refund', e: { 'db.claim': 'take', 'bank.refund': 'pay' } }, S = { f: 'Shop.refund', e: { 'this.db.claim': 'take', 'this.bank.refund': 'pay' } };
const CASES: Record<string, [want: string, files: Record<string, string>, about: { f: string; e: Record<string, string> }]> = {
  'a function in a large project': ['', { 'a.ts': PLAIN, ...SERVICES }, P],
  'a function that a listener far away calls again': ['this can lead to refund again', { 'a.ts': PLAIN, ...SERVICES, ...AGAIN }, P],
  'a method of a class in a large project': ['', { 'a.ts': SHOP, ...SERVICES }, S],
  'a large project that hides what its objects are': ['', { 'a.ts': PLAIN, ...SERVICES, ...HIDES }, P],
  'a large project that loads files by a name': ['', { 'a.ts': PLAIN, ...SERVICES, ...LOADS }, P],
  'a long chain of functions': ['', { 'a.ts': PLAIN, ...LONG }, P],
};

let bad = 0;
for (const [what, [want, files, { f, e }]] of Object.entries(CASES)) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')); let got = '', took = 0;
  try {
    fs.mkdirSync(path.join(dir, 'src')); for (const [name, text] of Object.entries({ 'tsconfig.json': TSCONFIG, 'awaitproof.json': '{}', 'package.json': '{ "type": "module" }' })) fs.writeFileSync(path.join(dir, name), text);
    for (const [name, text] of Object.entries({ 'types.ts': TYPES, ...files })) fs.writeFileSync(path.join(dir, 'src', name), text);
    const from = performance.now(); try { translate(path.join(dir, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/a.ts', function: f }, effects: e, namespace: 'V' }); } finally { took = (performance.now() - from) / 1000; }
  } catch (x) { got = x instanceof Refused ? x.message.split('\n')[0] : `${x}`; } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  const ok = (want ? got.includes(want) : !got) && took < SECONDS; if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}: ${got || 'goes to Lean'}, after ${took.toFixed(1)} s`);
}
console.log(bad ? `${bad} of ${Object.keys(CASES).length} wrong` : `all ${Object.keys(CASES).length} as they should be`); process.exit(bad ? 1 : 0);
