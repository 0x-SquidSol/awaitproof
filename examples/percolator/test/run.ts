// Runs the functions of keeper.ts as they are, and makes inputs for them.
import ts from '../../../tool/node_modules/typescript/lib/typescript.js';

export type Input = { l: Record<string, any>; m: Record<string, any>; bps: bigint; gain: bigint };
type Keeper = { marginNeeded(l: object, m: object, bps: bigint): bigint; payable(m: object, gain: bigint): bigint };
/** The file without its imports, which these two functions don't need: only `U64_MAX`, as `wire.ts` has it. */
export async function load(text: string): Promise<Keeper> {
  const js = ts.transpile(text.replace(/^import .*$/gm, ''), { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext });
  return import('data:text/javascript;base64,' + Buffer.from('const U64_MAX = (1n << 64n) - 1n;\n' + js).toString('base64'));
}

/** Always the same inputs. Small and round numbers often, so that the edges are met: equal sides, nothing, everything. */
export function inputs(n: number): Input[] {
  let s = 12345n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n;
  const upTo = (n: bigint) => next() % n, one = <T>(l: T[]) => l[Number(upTo(BigInt(l.length)))];
  const amount = () => one([0n, 1n, upTo(10n), upTo(10_000n), upTo(10n ** 9n), upTo(10n ** 15n), (1n << 64n) - 1n - upTo(5n)]);
  return Array.from({ length: n }, () => {
    const oiLong = amount(), oiShort = amount(), rawBasisLong = one([oiLong, oiLong + upTo(100n), amount()]), rawBasisShort = one([oiShort, oiShort + upTo(100n), amount()]), side = Number(upTo(3n)), units = side === 1 ? rawBasisLong : rawBasisShort, u64 = (x: bigint) => x & ((1n << 64n) - 1n);
    const owed = amount();
    return { l: { side, rawBasis: side === 0 || units === 0n ? 0n : u64(one([units, upTo(units) + 1n])) },
      m: { status: Number(one([0n, 0n, 0n, 1n, 2n])), oiLong, oiShort, rawBasisLong: u64(rawBasisLong), rawBasisShort: u64(rawBasisShort), markPrice: amount(), minMm: amount(), insurance: amount(), insFronted: amount(), realizedPool: amount(), totalPosPnl: owed, maxFrontBps: Number(upTo(10_001n)) },
      bps: upTo(10_001n), gain: owed === 0n ? 0n : one([owed, upTo(owed) + 1n]) };
  });
}
