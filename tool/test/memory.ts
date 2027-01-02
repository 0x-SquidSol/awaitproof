// Does the answer say that a store is only kept in memory? Also where it stands behind an object, a class or a function. What could reach a database isn't called so.
//   node tool/test/memory.ts
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const TYPES = path.resolve(import.meta.dirname, '../../node_modules/@types'), tsconfig = (lib?: 'node' | 'dom'): string => JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, lib: lib === 'dom' ? ['ES2022', 'DOM'] : ['ES2022'], types: lib === 'node' ? ['node'] : [], typeRoots: [TYPES] } });
const B = `export interface Bank { refund(o: string): Promise<void> }\nexport declare const bank: Bank;\nexport interface Db { claim(o: string): Promise<boolean> }\n`, MEM = `export class Mem implements Db {\n  private readonly seen = new Set<string>();\n  async claim(id: string): Promise<boolean> { if (this.seen.has(id)) return false; this.seen.add(id); return true; }\n}\n`;
const plain = (store: string, body = 'db.claim(o)') => `${B}${store}\nexport async function refund(o: string): Promise<void> {\n  if (!(await ${body})) return;\n  await bank.refund(o);\n}\n`, P = { f: 'refund', e: { 'db.claim': 'take', 'bank.refund': 'pay' } };
const shop = `${B}${MEM}export class Shop {\n  constructor(private readonly db: Db, private readonly bank: Bank) {}\n  async refund(o: string): Promise<void> {\n    if (!(await this.db.claim(o))) return;\n    await this.bank.refund(o);\n  }\n}\n`, S = { f: 'Shop.refund', e: { 'this.db.claim': 'take', 'this.bank.refund': 'pay' } };
const PG = { 'node_modules/pg/package.json': '{"name":"pg","types":"index.d.ts"}', 'node_modules/pg/index.d.ts': 'export declare class Pool { query(q: string, a: unknown[]): Promise<{ rowCount: number }> }\nexport declare function sql(t: TemplateStringsArray, ...v: unknown[]): Promise<unknown[]>;\n' };
// a store that remembers in a `Set`, and does `more`. `made`: a function that makes one
const mem = (more: string, top = '') => plain(`${top}const seen = new Set<string>();\nconst db = { claim: async (o: string) => { if (seen.has(o)) return false; seen.add(o); ${more} return true; } };`), made = `const mem = (): Db => { const s = new Set<string>(); return { claim: async (o) => { if (s.has(o)) return false; s.add(o); return true; } }; };\n`, FS = `import fs from 'node:fs';\n`;
const hash = `class Mem implements Db { #seen = new Set<string>(); async claim(o: string): Promise<boolean> { if (this.#seen.has(o)) return false; this.#seen.add(o); return true; } }\n`;
type About = { f: string; e: Record<string, string> };
const CASES: Record<string, [inMemory: string, code: string, about: About, lib?: 'node' | 'dom']> = {
  'class, kept as its interface': ['db', plain(`${MEM}const db: Db = new Mem();`), P],
  'made by a function': ['db', plain(`const makeDb = () => { const seen = new Set<string>(); return { claim: async (o: string) => { if (seen.has(o)) return false; seen.add(o); return true; } }; };\nconst db = makeDb();`), P],
  'a table': ['db', plain(`const seen: Record<string, boolean> = {};\nconst db = { claim: async (o: string) => { if (seen[o]) return false; seen[o] = true; return true; } };`), P],
  'a helper of the store': ['db', plain(`const seen = new Set<string>();\nconst isNew = (o: string) => { const n = seen.size; seen.add(o); return seen.size > n; };\nconst db = { claim: async (o: string) => isNew(o) };`), P],
  'given to a class': ['this.db', shop + 'export const s = new Shop(new Mem(), bank);\n', S],
  'given to a maker, in an object': ['db', `${B}${MEM}export const make = ({ db, bank }: { db: Db; bank: Bank }) => async (o: string): Promise<void> => {\n  if (!(await db.claim(o))) return;\n  await bank.refund(o);\n};\nconst db = new Mem();\nexport const refund = make({ db, bank });\n`, { ...P, f: 'make' }],
  // what stays in the process
  'and writes a line': ['db', mem('console.log(o);'), P, 'node'], 'and writes a line, in a browser': ['db', mem('console.log(o);'), P, 'dom'], 'and forgets it after an hour': ['db', mem('setTimeout(() => seen.delete(o), 3600000).unref();'), P, 'node'], 'and forgets it, in a browser': ['db', mem('setTimeout(() => seen.delete(o), 3600000);'), P, 'dom'],
  'a hash of it': ['db', plain(`import { createHash } from 'node:crypto';\nconst seen = new Set<string>();\nconst db = { claim: async (o: string) => { const k = createHash('sha256').update(o).digest('hex'); if (seen.has(k)) return false; seen.add(k); return true; } };`), P, 'node'], 'a tag of its own': ['db', mem('tag`${o}`;', 'const tag = (t: TemplateStringsArray, ...v: unknown[]): string => t.join() + v.join();\n'), P],
  'a # field': ['db', plain(`${hash}const db = new Mem();`), P], 'a # field that is set': ['db', plain(`class Mem { #last = ''; async claim(o: string): Promise<boolean> { if (this.#last === o) return false; this.#last = o; return true; } }\nconst db = new Mem();`), P], 'a # field, given to a class': ['this.db', `${shop}${hash}export const s = new Shop(new Mem(), bank);\n`, S],
  'made by a function with another one in it': ['db', plain('function makeDb() { const s = new Set<string>(); async function claim(o: string): Promise<boolean> { if (s.has(o)) return false; s.add(o); return true; } return { claim }; }\nconst db = makeDb();'), P], 'made by a function that waits': ['db', plain(`${made}const makeDb = async (): Promise<Db> => mem();\nconst db = await makeDb();`), P],
  'behind a queue': ['db', plain('const seen = new Set<string>();\nlet last: Promise<unknown> = Promise.resolve();\nconst lock = <X,>(f: () => X): Promise<X> => { const next = last.then(f); last = next.catch(() => undefined); return next; };\nconst db = { claim: (o: string) => lock(() => { if (seen.has(o)) return false; seen.add(o); return true; }) };'), P], 'one of two, both in memory': ['db', plain(`${made}declare const big: boolean;\nconst db = big ? mem() : mem();`), P],
  // what may reach further
  'right: writes a file': ['', mem(`fs.appendFileSync('seen.txt', o);`, FS), P, 'node'], 'right: writes a file later': ['', mem('setTimeout(save, 10);', `${FS}function save(): void { fs.writeFileSync('seen.txt', [...seen].join()); }\n`), P, 'node'], 'right: writes a file later, by an arrow function': ['', mem('setTimeout(save, 10);', `${FS}const save = (): void => { fs.writeFileSync('seen.txt', [...seen].join()); };\n`), P, 'node'],
  'right: a database of Node.js': ['', mem(`d.exec('insert');`, `import { DatabaseSync } from 'node:sqlite';\nconst d = new DatabaseSync('x.db');\n`), P, 'node'], 'right: asks a server': ['', mem(`await fetch('http://x');`), P, 'node'], 'right: asks a server, in a browser': ['', mem(`await fetch('http://x');`), P, 'dom'], 'right: tells another process': ['', mem('process.send?.(o);'), P, 'node'], 'right: an event': ['', mem(`e.emit('x', o);`, `import { EventEmitter } from 'node:events';\nconst e = new EventEmitter();\n`), P, 'node'],
  'right: what a browser keeps': ['', mem(`localStorage.setItem(o, '1');`), P, 'dom'], 'right: what a browser keeps, by its name': ['', plain(`const db = { claim: async (o: string) => { if (localStorage[o]) return false; localStorage[o] = '1'; return true; } };`), P, 'dom'], 'right: a database by a tag, and a counter': ['', plain(`import { sql } from 'pg';\nlet asked = 0;\nconst db = { claim: async (o: string) => { asked++; return (await sql\`insert \${o}\`).length === 1; } };`), P],
  'right: memory if there is no database': ['', plain(`declare const real: Db | undefined;\n${made}const db = real ?? mem();`), P], 'right: a database or memory': ['', plain(`declare const real: Db, test: boolean;\n${made}function get(): Db { if (test) return mem(); return real; }\nconst db = get();`), P],
  'right: a database': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool();\nconst db = { claim: async (o: string) => (await pool.query('insert', [o])).rowCount === 1 };`), P],
  'right: a database behind a cache': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool(), seen = new Set<string>();\nconst db = { claim: async (o: string) => { if (seen.has(o)) return false; seen.add(o); return (await pool.query('insert', [o])).rowCount === 1; } };`), P],
  'right: not known': ['', plain('declare const db: Db;'), P],
  'right: given, not known': ['', shop + 'declare const db: Db;\nexport const s = new Shop(db, bank);\n', S],
  'right: a list that only names': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool(), TABLES = ['a'];\nconst db = { claim: async (o: string) => (await pool.query(TABLES[0]!, [o])).rowCount === 1 };`), P],
};

let bad = 0;
for (const [what, [want, code, { f, e }, lib]] of Object.entries(CASES)) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')); let got: string;
  const put = (name: string, text: string): void => { fs.mkdirSync(path.dirname(path.join(dir, name)), { recursive: true }); fs.writeFileSync(path.join(dir, name), text); };
  try {
    for (const [name, text] of Object.entries({ 'tsconfig.json': tsconfig(lib), 'awaitproof.json': '{}', 'src/a.ts': code, ...PG })) put(name, text);
    got = translate(path.join(dir, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/a.ts', function: f }, effects: e, namespace: 'V' }).inMemory.join();
  } catch (x) { if (!(x instanceof Refused)) throw x; got = `refused: ${x.message}`; } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  if (got !== want) bad++; console.log(got === want ? `ok  ${what}` : `BAD ${what}: ${got || 'nothing'}, wanted ${want || 'nothing'}`);
}
console.log(bad ? `${bad} of ${Object.keys(CASES).length} wrong` : `all ${Object.keys(CASES).length} as they should be`); process.exit(bad ? 1 : 0);
