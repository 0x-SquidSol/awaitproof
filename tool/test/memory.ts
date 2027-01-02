// Does the answer say that a store is only kept in memory? Also where it stands behind an object, a class or a function. What could reach a database isn't called so.
//   node tool/test/memory.ts
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { Refused, translate } from '../overlapping.ts';

const TSCONFIG = JSON.stringify({ compilerOptions: { target: 'ES2022', module: 'NodeNext', moduleResolution: 'NodeNext', strict: true, noEmit: true, types: [] } });
const B = `export interface Bank { refund(o: string): Promise<void> }\nexport declare const bank: Bank;\nexport interface Db { claim(o: string): Promise<boolean> }\n`, MEM = `export class Mem implements Db {\n  private readonly seen = new Set<string>();\n  async claim(id: string): Promise<boolean> { if (this.seen.has(id)) return false; this.seen.add(id); return true; }\n}\n`;
const plain = (store: string, body = 'db.claim(o)') => `${B}${store}\nexport async function refund(o: string): Promise<void> {\n  if (!(await ${body})) return;\n  await bank.refund(o);\n}\n`, P = { f: 'refund', e: { 'db.claim': 'take', 'bank.refund': 'pay' } };
const shop = `${B}${MEM}export class Shop {\n  constructor(private readonly db: Db, private readonly bank: Bank) {}\n  async refund(o: string): Promise<void> {\n    if (!(await this.db.claim(o))) return;\n    await this.bank.refund(o);\n  }\n}\n`, S = { f: 'Shop.refund', e: { 'this.db.claim': 'take', 'this.bank.refund': 'pay' } };
const PG = { 'node_modules/pg/package.json': '{"name":"pg","types":"index.d.ts"}', 'node_modules/pg/index.d.ts': 'export declare class Pool { query(q: string, a: unknown[]): Promise<{ rowCount: number }> }\n' };
type About = { f: string; e: Record<string, string> };
const CASES: Record<string, [inMemory: string, code: string, about: About]> = {
  'class, kept as its interface': ['db', plain(`${MEM}const db: Db = new Mem();`), P],
  'made by a function': ['db', plain(`const makeDb = () => { const seen = new Set<string>(); return { claim: async (o: string) => { if (seen.has(o)) return false; seen.add(o); return true; } }; };\nconst db = makeDb();`), P],
  'a table': ['db', plain(`const seen: Record<string, boolean> = {};\nconst db = { claim: async (o: string) => { if (seen[o]) return false; seen[o] = true; return true; } };`), P],
  'a helper of the store': ['db', plain(`const seen = new Set<string>();\nconst isNew = (o: string) => { const n = seen.size; seen.add(o); return seen.size > n; };\nconst db = { claim: async (o: string) => isNew(o) };`), P],
  'given to a class': ['this.db', shop + 'export const s = new Shop(new Mem(), bank);\n', S],
  'given to a maker, in an object': ['db', `${B}${MEM}export const make = ({ db, bank }: { db: Db; bank: Bank }) => async (o: string): Promise<void> => {\n  if (!(await db.claim(o))) return;\n  await bank.refund(o);\n};\nconst db = new Mem();\nexport const refund = make({ db, bank });\n`, { ...P, f: 'make' }],
  'right: a database': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool();\nconst db = { claim: async (o: string) => (await pool.query('insert', [o])).rowCount === 1 };`), P],
  'right: a database behind a cache': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool(), seen = new Set<string>();\nconst db = { claim: async (o: string) => { if (seen.has(o)) return false; seen.add(o); return (await pool.query('insert', [o])).rowCount === 1; } };`), P],
  'right: not known': ['', plain('declare const db: Db;'), P],
  'right: given, not known': ['', shop + 'declare const db: Db;\nexport const s = new Shop(db, bank);\n', S],
  'right: a list that only names': ['', plain(`import { Pool } from 'pg';\nconst pool = new Pool(), TABLES = ['a'];\nconst db = { claim: async (o: string) => (await pool.query(TABLES[0]!, [o])).rowCount === 1 };`), P],
};

let bad = 0;
for (const [what, [want, code, { f, e }]] of Object.entries(CASES)) {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')); let got: string;
  const put = (name: string, text: string): void => { fs.mkdirSync(path.dirname(path.join(dir, name)), { recursive: true }); fs.writeFileSync(path.join(dir, name), text); };
  try {
    for (const [name, text] of Object.entries({ 'tsconfig.json': TSCONFIG, 'awaitproof.json': '{}', 'src/a.ts': code, ...PG })) put(name, text);
    got = translate(path.join(dir, 'awaitproof.json'), undefined, { claim: 'once', entry: { file: 'src/a.ts', function: f }, effects: e, namespace: 'V' }).inMemory.join();
  } catch (x) { if (!(x instanceof Refused)) throw x; got = `refused: ${x.message}`; } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  if (got !== want) bad++; console.log(got === want ? `ok  ${what}` : `BAD ${what}: ${got || 'nothing'}, wanted ${want || 'nothing'}`);
}
console.log(bad ? `${bad} of ${Object.keys(CASES).length} wrong` : `all ${Object.keys(CASES).length} as they should be`); process.exit(bad ? 1 : 0);
