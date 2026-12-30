// Runs records.ts as it is, and makes accounts for it.
import ts from '../../../tool/node_modules/typescript/lib/typescript.js';

type Table = Record<string, readonly [string, number]>;
export type Records = { MARKET: Table; PORTFOLIO: Table; LEG: Table; readMarket(d: Buffer): Record<string, any>; readPortfolio(d: Buffer): Record<string, any> };
/** The file, with a `PublicKey` that keeps 32 bytes and throws at any other number of them. */
export async function load(text: string): Promise<Records> {
  const js = ts.transpile(text.replace(/^import .*$/gm, ''), { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext });
  return import('data:text/javascript;base64,' + Buffer.from('class PublicKey { constructor(b) { if (b.length !== 32) throw new Error("not a key"); this.bytes = Buffer.from(b); } }\n' + js).toString('base64'));
}

/** Accounts: most have the size and the first letters of a market or a portfolio, and some miss it by a little. Half of the places
    for positions are free, though not always empty. */
export function accounts(n: number): Buffer[] {
  let s = 31337n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: number) => Number(next() % BigInt(n));
  return Array.from({ length: n }, (_, i) => {
    const market = i % 2 === 0, right = market ? 456 : 904, size = upTo(8) === 0 ? [0, 3, 4, right - 1, right + 1, right + 8, market ? 904 : 456, upTo(1000)][upTo(8)] : right;
    const b = Buffer.from(Array.from({ length: size }, () => [upTo(256), upTo(256), upTo(256), 0, 255][upTo(5)])), other = upTo(12) === 0;
    b.write(other ? ['MKTQ', 'PFLO', 'MKTP', 'mktp', 'PDEX', 'PFL'][upTo(6)] : market ? 'MKTP' : 'PFLO', 0, 'latin1');
    if (!market && size === right) for (let j = 0; j < 8; j++) if (upTo(2) === 0) { b[136 + j * 96] = 0; if (upTo(2) === 0) b.fill(0, 136 + j * 96, 232 + j * 96); }
    return b;
  });
}

const word = (v: any): string => (typeof v === 'object' ? [0, 8, 16, 24].map((i) => v.bytes.readBigUInt64LE(i)).join('.') : String(v)), show = (names: string[], o: Record<string, any>) => (Object.keys(o).every((k) => names.includes(k)) ? names.map((k) => word(o[k])).join(' ') : 'other fields');
/** Everything that both readers say about these bytes. The names of the fields come from `like`. */
export function says(r: Records, d: Buffer, like: Records): string {
  const tried = (f: () => string) => { try { return f(); } catch { return 'throws'; } };
  return [tried(() => show(Object.keys(like.MARKET), r.readMarket(d))), tried(() => { const { legs, ...head } = r.readPortfolio(d); return [show(Object.keys(like.PORTFOLIO), head), ...legs.map((l: any) => show([...Object.keys(like.LEG), 'place'], l))].join(','); })].join('|');
}
