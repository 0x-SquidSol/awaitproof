// Changes records.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break-records.ts [part of a name]          (after `lake build`)
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { Refused } from '../../../tool/formulas.ts';
import { records } from '../../../tool/records.ts';
import { accounts, load, says } from './run-records.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/records.ts';
type Case = [name: string, from: string, to: string];
const BAD: Case[] = [
  ['reads the price from the next field', 'markPrice: ["u64", 280]', 'markPrice: ["u64", 288]'],
  ['swaps the two indexes', 'kLong: ["u64", 304], kShort: ["u64", 312]', 'kLong: ["u64", 312], kShort: ["u64", 304]'],
  ['swaps the owner and the DEX', 'dex: ["pubkey", 8], owner: ["pubkey", 40]', 'dex: ["pubkey", 40], owner: ["pubkey", 8]'],
  ['swaps two sums of a portfolio', 'totalMm: ["u64", 120], totalIm: ["u64", 128]', 'totalMm: ["u64", 128], totalIm: ["u64", 120]'],
  ['swaps two fields of a position', 'entryK: ["u64", 56], posPnl: ["u64", 64]', 'entryK: ["u64", 64], posPnl: ["u64", 56]'],
  ['one byte off', 'capital: ["u64", 104]', 'capital: ["u64", 105]'],
  ['reads one byte of two', 'case "u16": return data.readUInt16LE(o)', 'case "u16": return data.readUInt8(o)'],
  ['reads four bytes of eight', 'case "u64": return data.readBigUInt64LE(o)', 'case "u64": return data.readUInt32LE(o)'],
  ['a key of 31 bytes', 'o + 32)', 'o + 31)'],
  ['a key that starts late', 'subarray(o, o + 32)', 'subarray(o + 1, o + 33)'],
  ['forgets where the record starts', 'const o = base + at;', 'const o = at;'],
  ['forgets the size', 'data.length === size && ', ''],
  ['forgets the first letters', ' && data.toString("latin1", 0, 4) === magic', ''],
  ['looks at three letters', 'data.toString("latin1", 0, 4) === magic', 'data.toString("latin1", 0, 3) === "MKT"'],
  ['takes a portfolio for a market', 'reader("MKTP", MARKET)', 'reader("PFLO", MARKET)'],
  ['takes any account', 'if (!isRecord(data, size, magic)) throw', 'if (isRecord(data, size, magic)) throw'],
  ['a wrong width', 'u64: 8, pubkey', 'u64: 4, pubkey'],
  ['the size of the header only', 'reader("PFLO", PORTFOLIO, PORTFOLIO_SIZE)', 'reader("PFLO", PORTFOLIO)'],
  ['seven places', 'MAX_LEGS = 8', 'MAX_LEGS = 7'],
  ['looks at seven places', '{ length: MAX_LEGS }', '{ length: 7 }'],
  ['forgets the header before the places', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'place * LEG_SIZE'],
  ['every place is the first', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'sizeOf(PORTFOLIO)'],
  ['places that are too close', 'place * LEG_SIZE)', 'place * 88)'],
  ['the free places', 'l.active !== 0', 'l.active === 0'],
  ['only places with a side', 'l.active !== 0', 'l.side !== 0'],
  ['only places that say 1', 'l.active !== 0', 'l.active === 1'],
  ['also the free places', '.filter((l) => l.active !== 0)', ''],
  ['counts the places from one', ', place,\n  }))', ', place: place + 1,\n  }))'],
  ['turns the places around', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', 'sizeOf(PORTFOLIO) + (7 - place) * LEG_SIZE'],
];
const FINE: Case[] = [
  ['fields in another order', 'kLong: ["u64", 304], kShort: ["u64", 312]', 'kShort: ["u64", 312], kLong: ["u64", 304]'],
  ['the end of a key written differently', 'data.subarray(o, o + 32)', 'data.subarray(o, o + WIDTH[type])'],
  ['a free place written differently', 'l.active !== 0', '!(l.active === 0)'],
  ['the size of a position as a number', 'LEG_SIZE = sizeOf(LEG)', 'LEG_SIZE = 96'],
  ['a table that isn\'t used here', 'minShares: ["u64", 120]', 'minShares: ["u64", 128]'],
  ['the places by hand', 'sizeOf(PORTFOLIO) + place * LEG_SIZE', '136 + 96 * place'],
];
const REFUSED: Case[] = [
  ['bytes from the other end', 'readUInt16LE', 'readUInt16BE'],
  ['a table that is changed', 'export const MAX_LEGS = 8;', '(MARKET as any).markPrice = ["u64", 288];\nexport const MAX_LEGS = 8;'],
  ['a table that is changed by a function', 'export const MAX_LEGS = 8;', 'Object.assign(MARKET, { markPrice: ["u64", 288] });\nexport const MAX_LEGS = 8;'],
  ['a table that others can change', 'activeLegs: ["u64", 352],', 'activeLegs: ["u64", 352] as [FieldType, number],'],
  ['a type without a case', 'case "u32": return data.readUInt32LE(o);', ''],
  ['a size that may be larger', 'data.length === size', 'data.length >= size'],
];

const THEOREMS = ['market_read', 'portfolio_read', 'reads_right', 'up_to_date_from_bytes'], strip = (s: string) => s.replace(/^import .*$/gm, '');
const source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8'), page = (f: string) => strip(fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'));
// a change that is called wrong has to read something else out of some account, or it proves nothing that it is caught
const like = await load(source), all = accounts(3000), before = all.map((d) => says(like, d, like));

async function run([name, from, to]: Case, want: 'proved' | 'no proof' | 'refused'): Promise<{ ok: boolean; said: string }> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  const text = source.replace(from, () => to);
  if (want !== 'refused') { const now = await load(text), differs = all.some((d, i) => says(now, d, like) !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes what is read' : 'this never changes what is read' }; }
  let lean: string;
  try { lean = records(path.join(here, 'records.json'), (f) => (f === FILE ? text : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    fs.writeFileSync(at, 'import Awaitproof.Bytes\nimport PercolatorTs.Proof\n' + strip(lean) + page('ReadClaim.lean') + page('ReadProof.lean') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join('') + '\n');
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const lines = fs.readFileSync(at, 'utf8').split('\n'), first = /Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/.exec(out);
    if (failed && !first) return { ok: false, said: 'Lean itself failed: ' + out.slice(-300) };
    if (first) return { ok: want === 'no proof', said: `no proof: ${lines.slice(0, Number(first[1])).findLast((l) => /^(theorem|def) /.test(l))?.split(' ')[1]}: ${first[2].slice(0, 90)}` };
    const clean = (out.match(/depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/g) ?? []).length === THEOREMS.length; return { ok: want === 'proved' && clean, said: clean ? 'proved' : 'proved, but with other axioms: ' + out.slice(-300) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want }))).filter(({ c }) => c[0].includes(only)), total = jobs.length; let good = 0;
await Promise.all(Array.from({ length: 6 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said}`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
