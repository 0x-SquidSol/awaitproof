// Runs the functions of keeper.ts as they are, and makes inputs for them.
import ts from '../../../tool/node_modules/typescript/lib/typescript.js';

export type Input = { l: Record<string, any>; m: Record<string, any>; bps: bigint; gain: bigint };
export type Case = { p: { capital: bigint; legs: Record<string, any>[] }; list: Record<string, any>[]; missing: number; ours: number };
export type Risk = { p: { capital: bigint; totalLockedMm: bigint; totalMm: bigint; legs: Record<string, any>[] }; list: Record<string, any>[]; missing: number; slot: bigint };
export type Crowd = { all: Case['p'][]; list: Record<string, any>[]; missing: number; ours: number };
export type Keeper = { deadLegs(p: object, markets: Map<string, any>): Record<string, any>[]; toRefresh(l: object[], markets: Map<string, any>, ours?: Set<string>): { key: number }[]; takeable(p: object, markets: Map<string, any>, slot: bigint): Record<string, any>[]; contractsOf(l: object, m: object): bigint; isUpToDate(p: object, markets: Map<string, any>, ours?: Set<string>): boolean; marginNeeded(l: object, m: object, bps: bigint): bigint; payable(m: object, gain: bigint): bigint; spare(p: object): bigint; affordable(money: bigint, m: object): bigint; takerFor(takers: object[], l: object, m: object): { taker: { key: number }; contracts: bigint } | null; sales(p: object, markets: Map<string, any>, slot: bigint, worstBps: bigint): Record<string, any>[]; smaller(qty: bigint): bigint[]; portions(contracts: bigint, l: object, m: object): bigint[] };
export type Amount = { p: Record<string, bigint>; money: bigint; m: Record<string, bigint> };
export type Offer = { takers: { capital: bigint; totalLockedMm: bigint; totalIm: bigint; legs: { at: number; side: number }[] }[]; l: { at: number; side: number }; m: Record<string, bigint> };
export type Part = { contracts: bigint; l: { side: number; rawBasis: bigint }; m: Record<string, bigint> };
export type Seller = Risk & { worst: bigint; qty: bigint };
/** The file without its imports, which these functions don't need: only `U64_MAX`, as `wire.ts` has it. */
export async function load(text: string): Promise<Keeper> {
  const js = ts.transpile(text.replace(/^import .*$/gm, ''), { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext });
  return import('data:text/javascript;base64,' + Buffer.from('const U64_MAX = (1n << 64n) - 1n;\n' + js).toString('base64'));
}

/** What it says about a portfolio, or that it throws. */
export function decides(k: Keeper, { p, list, missing, ours }: Case): 'yes' | 'no' | 'throws' {
  const some = (bits: number) => [0, 1, 2].filter((i) => bits & (1 << i)).map(String), markets = new Map(list.map((m, i): [string, any] => [String(i), m]));
  for (const i of some(missing)) markets.delete(i);
  try { return k.isUpToDate(p, markets, ours < 0 ? undefined : new Set(some(ours))) ? 'yes' : 'no'; } catch { return 'throws'; }
}

/** The places of the positions that it lists, in its order, or that it throws. */
export function lists(k: Keeper, { p, list, missing, slot }: Risk): string {
  const markets = new Map(list.map((m, i): [string, any] => [String(i), m])); if (missing >= 0) markets.delete(String(missing));
  try { return k.takeable(p, markets, slot).map((l) => l.n).join(',') || 'nobody'; } catch { return 'throws'; }
}

/** The places of the dead positions, or that it throws. */
export function dead(k: Keeper, { p, list, missing }: Risk): string {
  const markets = new Map(list.map((m, i): [string, any] => [String(i), m])); if (missing >= 0) markets.delete(String(missing));
  try { return k.deadLegs(p, markets).map((l) => l.n).join(',') || 'none'; } catch { return 'throws'; }
}

/** Who is refreshed, in its order, or that it throws. */
export function refreshes(k: Keeper, { all, list, missing, ours }: Crowd): string {
  const some = (bits: number) => [0, 1, 2].filter((i) => bits & (1 << i)).map(String), markets = new Map(list.map((m, i): [string, any] => [String(i), m]));
  for (const i of some(missing)) markets.delete(i);
  try { return k.toRefresh(all.map((value, key) => ({ key, value })), markets, ours < 0 ? undefined : new Set(some(ours))).map((x) => x.key).join(',') || 'nobody'; } catch { return 'throws'; }
}

/** What a portfolio has to spare, and the contracts that some money carries, or that this throws. */
export function carries(k: Keeper, { p, money, m }: Amount): string {
  let contracts: string; try { contracts = String(k.affordable(money, m)); } catch { contracts = 'throws'; }
  return `${k.spare(p)} ${contracts}`;
}

/** Money and markets for that. Often no price, no rate, just the least margin, or an amount that needs more than 64 bits. */
export function amounts(n: number): Amount[] {
  let s = 31n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, one = (...l: bigint[]) => l[Number(next() % BigInt(l.length))];
  const some = () => one(0n, 1n, next() % 10n, next() % 1_000_000n, next() % 10n ** 12n, (1n << 64n) - 1n - (next() % 5n));
  return Array.from({ length: n }, () => {
    const minMm = some(), rate = 1n + (next() % 10_000n);
    return { p: { capital: some(), totalLockedMm: some(), totalIm: some(), totalMm: some() }, money: one(some(), minMm, minMm + 1n, 10n ** 12n), m: { minMm, imBps: one(rate, rate, 300n, 500n, 0n), mmBps: 1n + (next() % 10_000n), markPrice: one(some(), some(), 1n, 100_000n) } };
  });
}

/** Who takes a position, and how many contracts of it, or that nobody can, or that it throws. */
export function picks(k: Keeper, { takers, l, m }: Offer): string {
  const market = (at: number) => ({ at, equals: (other: { at: number }) => other.at === at });
  try { const x = k.takerFor(takers.map((p, key) => ({ key, value: { ...p, legs: p.legs.map((l) => ({ ...l, market: market(l.at) })) } })), { ...l, market: market(l.at) }, m); return x === null ? 'nobody' : `${x.taker.key} ${x.contracts}`; } catch { return 'throws'; }
}

/** Up to five takers with up to eight places. Often in the market of the position, with no free place, or carrying as much as another one. */
export function offers(n: number): Offer[] {
  let s = 555n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: number) => Number(next() % BigInt(n)), seldom = <T>(x: T, or: () => T) => (upTo(12) === 0 ? or() : x);
  return Array.from({ length: n }, () => ({ l: { at: upTo(3), side: seldom(1 + upTo(2), () => 0) }, m: { minMm: BigInt(upTo(6)), imBps: seldom(500n, () => BigInt(upTo(3))), markPrice: seldom(10_000_000n, () => BigInt(upTo(3)) * 7_000_000n) },
    takers: Array.from({ length: upTo(6) }, () => ({ capital: BigInt(upTo(25)), totalLockedMm: BigInt(upTo(6)), totalIm: BigInt(upTo(8)), legs: Array.from({ length: [0, 1, 2, 7, 8, 8][upTo(6)] }, (_, i) => ({ at: i + seldom(0, () => upTo(2)) + (upTo(3) === 0 ? 3 : 0), side: upTo(3) })) })) }));
}

/** The orders for a portfolio, or that it throws, and the sizes to try for a quantity. */
export function sells(k: Keeper, { p, list, missing, slot, worst, qty }: Seller): string {
  const markets = new Map(list.map((m, i): [string, any] => [String(i), m])), sizes = k.smaller(qty).join(',') || 'none'; if (missing >= 0) markets.delete(String(missing));
  try { return `${k.sales(p, markets, slot, worst).map((s) => `${s.limit} ${s.market.toBase58()} ${s.marketId} ${s.maxQty} ${s.takerBuys}`).join(',') || 'nothing'}|${sizes}`; } catch { return `throws|${sizes}`; }
}

/** The same with prices from 0 to the highest, limits from the mark itself to further away than the price, and quantities around those that give fewer sizes. */
export function sellers(n: number): Seller[] {
  let s = 8080n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, one = (...l: bigint[]) => l[Number(next() % BigInt(l.length))];
  return risks(n).map((r) => ({ ...r, slot: one(r.slot, 1n + (next() % 5n)), worst: one(250n, 0n, 9_999n, 10_000n, 10_001n, next() % 20_000n), qty: one(next() % 70n, next() % 10n ** 12n, -(next() % 70n)),
    list: r.list.map((m) => ({ ...m, markPrice: m.markPrice === 0n ? 0n : one(1n, 7n, 1n + (next() % 100n), 1n + (next() % 1_000_000n), 10n ** 12n) })), p: { ...r.p, legs: r.p.legs.map((l) => ({ ...l, marketId: BigInt(l.n) })) } }));
}

/** Up to five portfolios in the same three markets. Some are up to date, and the others won or lost amounts that are often close together. */
export function crowds(n: number, k: Keeper): Crowd[] {
  let s = 99n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: bigint) => next() % n;
  return portfolios(n, k).map(({ p, list, missing, ours }) => ({ list, missing, ours, all: Array.from({ length: Number(upTo(6n)) }, () => ({ capital: p.capital,
    legs: upTo(3n) === 0n ? p.legs : p.legs.map((l) => (l.side === 0 ? l : { ...l, entryK: upTo(4n), rawBasis: 1n + upTo(upTo(2n) === 0n ? 40_000_000_000n : 10n ** 14n) })) })) }));
}

/** Portfolios that are often near a limit: small numbers, so that both sides of a comparison are often equal, and sides that were cut. */
export function risks(n: number): Risk[] {
  let s = 4242n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: bigint) => next() % n, seldom = <T>(x: T, or: () => T) => (upTo(10n) === 0n ? or() : x);
  return Array.from({ length: n }, () => {
    const list = Array.from({ length: 3 }, () => { const oiLong = upTo(6n), oiShort = upTo(6n); return { status: Number(seldom(0n, () => upTo(4n))), markPrice: seldom(7n, () => 0n), lastOracleSlot: upTo(6n), maxStaleness: 2n + upTo(4n), oiLong, oiShort, rawBasisLong: oiLong + (upTo(2n) === 0n ? 0n : upTo(20n)), rawBasisShort: oiShort + (upTo(2n) === 0n ? 0n : upTo(20n)) }; });
    const legs = Array.from({ length: Number(upTo(5n)) }, (_, n) => {
      const at = Number(upTo(3n)), m = list[at], side = Number(seldom(1n + upTo(2n), () => 0n)), cachedMm = upTo(40n);
      return { n, at, side, rawBasis: side === 0 ? 0n : upTo((side === 1 ? m.rawBasisLong : m.rawBasisShort) + 1n), posPnl: upTo(2n) === 0n ? 0n : upTo(12n), cachedMm, lockedMm: seldom(upTo(cachedMm + 1n), () => cachedMm + upTo(3n)), market: { toBase58: () => String(at) } };
    });
    const sum = (f: 'cachedMm' | 'lockedMm' | 'posPnl') => legs.reduce((a, l) => a + l[f], 0n), totalLockedMm = seldom(sum('lockedMm'), () => upTo(60n)), capital = upTo(20n);
    return { p: { capital, totalLockedMm, totalMm: upTo(3n) === 0n ? capital + totalLockedMm + sum('posPnl') + upTo(3n) : sum('cachedMm'), legs }, list, missing: upTo(30n) === 0n ? Number(upTo(3n)) : -1, slot: upTo(11n) };
  });
}

/** Portfolios in three markets. Most are up to date, or miss it in one place, so that every test in the code decides some of them. */
export function portfolios(n: number, k: Keeper): Case[] {
  let s = 777n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: bigint) => next() % n, often = (x: bigint, or: () => bigint) => (upTo(12n) === 0n ? or() : x), u64 = (x: bigint) => x & ((1n << 64n) - 1n);
  const from = inputs(3 * n).map((i) => i.m); return Array.from({ length: n }, (_, at) => {
    const list = from.slice(3 * at, 3 * at + 3).map((m) => ({ ...m, markPrice: m.markPrice % 1_000_000n, minMm: m.minMm % 1000n, status: Number(upTo(5n) === 0n), kLong: upTo(4n), kShort: upTo(4n), mmBps: 100n + upTo(400n), imBps: 500n + upTo(500n), realizedPool: often(0n, () => upTo(1000n)), insurance: often(0n, () => upTo(1000n)), insFronted: 0n, totalPosPnl: upTo(1000n) }));
    const capital = upTo(3n) === 0n ? 0n : 5n, legs = Array.from({ length: Number(upTo(4n)) }, () => {
      const market = Number(upTo(3n)), m = list[market], side = Number(upTo(3n)), units = side === 1 ? m.rawBasisLong : m.rawBasisShort, l: Record<string, any> = { side, rawBasis: side === 0 ? 0n : upTo(units + 1n), at: market, market: { toBase58: () => String(market) } };
      l.entryK = often(side === 1 ? m.kLong : m.kShort, () => upTo(4n)); l.posPnl = m.totalPosPnl === 0n ? 0n : often(0n, () => upTo(m.totalPosPnl + 1n));
      l.cachedMm = u64(often(k.marginNeeded(l, m, m.mmBps), () => upTo(50n))); l.cachedIm = u64(often(k.marginNeeded(l, m, m.imBps), () => upTo(50n))); l.lockedMm = u64(often(l.cachedMm, () => l.cachedMm + upTo(3n) - 1n)); if (l.lockedMm > 0n && capital === 0n) l.lockedMm = often(l.lockedMm - 1n, () => l.lockedMm); return l;
    });
    return { p: { capital, legs }, list, missing: upTo(20n) === 0n ? Number(upTo(8n)) : 0, ours: Number(upTo(3n) === 0n ? upTo(8n) : -1n) };
  });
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

/** The amounts to ask for in a takeover, or that this throws. */
export function portions(k: Keeper, { contracts, l, m }: Part): string { try { return k.portions(contracts, l, m).join(','); } catch { return 'throws'; } }

/** Positions and markets for that. Half of the sides were cut, and seldom there is no price, no rate, or a fee as high as the margin. */
export function parts(n: number): Part[] {
  let s = 77n; const next = () => (s = (s * 6364136223846793005n + 1442695040888963407n) & ((1n << 64n) - 1n)) >> 11n, upTo = (n: bigint) => next() % n, seldom = (x: bigint, or: bigint) => (upTo(15n) === 0n ? or : x), one = (...l: bigint[]) => l[Number(upTo(BigInt(l.length)))];
  return Array.from({ length: n }, () => {
    const units = 1n + upTo(one(10n, 10n ** 6n, 10n ** 9n, 10n ** 13n)), left = one(units, units, upTo(units + 1n), units - upTo(1n + units / 5n)), rawBasis = seldom(1n + upTo(units), 0n), side = Number(seldom(1n + upTo(2n), 0n)), held = (rawBasis * left) / units;
    const [oiShort, rawBasisShort] = side === 1 ? [upTo(100n), 100n] : [left, units], [oiLong, rawBasisLong] = side === 1 ? [left, units] : [upTo(100n), 100n], mmBps = seldom(1n + upTo(1000n), 0n);
    return { contracts: one(held, held + 1n, upTo(held + 1n), upTo(held + 1n), upTo(2n ** 70n)), l: { side, rawBasis }, m: { oiLong, oiShort, rawBasisLong, rawBasisShort, markPrice: seldom(1n + upTo(one(10n ** 4n, 10n ** 8n, 10n ** 12n)), 0n), minMm: upTo(one(1n, 10n, 10n ** 6n)), mmBps, imBps: seldom(1n + upTo(10_000n), 0n), liqFeeBps: seldom(upTo(1n + mmBps), mmBps + 1n) } };
  });
}
