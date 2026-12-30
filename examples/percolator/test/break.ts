// Changes keeper.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break.ts [part of a name]
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { formulas, Refused } from '../../../tool/formulas.ts';
import { crowds, dead, decides, inputs, lists, load, portfolios, refreshes, risks } from './run.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/keeper.ts';
type Case = [name: string, from: string, to: string];
const BAD: Case[] = [
  ['rounds down', '(a + d - 1n) / d', 'a / d'],
  ['takes the other side', 'return 0n;\n  const [all, units] = l.side === LONG', 'return 0n;\n  const [all, units] = l.side !== LONG'],
  ['forgets that the side was cut', 'isCut ? divUp(l.rawBasis * all, units) : l.rawBasis', 'l.rawBasis'],
  ['adds the cushion always', 'isCut ? divUp(contracts, 2_000_000n) : 0n', 'divUp(contracts, 2_000_000n)'],
  ['calls an even side cut', 'units > all', 'units >= all'],
  ['forgets the smallest margin', ', m.minMm);', ', 0n);'],
  ['forgets empty positions', 'if (l.rawBasis === 0n) return 0n;', ''],
  ['multiplies after rounding', 'divUp(contracts * m.markPrice, COIN) * bps', 'divUp(contracts, COIN) * m.markPrice * bps'],
  ['a cushion half as large', '2_000_000n', '4_000_000n'],
  ['pays in a market that is closing', 'if (m.status !== ACTIVE) return 0n;', 'if (m.status !== ACTIVE) return gain;'],
  ['lends without an end', 'min(m.insurance + m.insFronted, U64_MAX)', 'max(m.insurance + m.insFronted, U64_MAX)'],
  ['counts what is lent already twice', 'max(mayLend - m.insFronted, 0n)', 'mayLend'],
  ['pays less than nothing', 'max(m.realizedPool - (m.totalPosPnl - gain), 0n)', 'm.realizedPool - (m.totalPosPnl - gain)'],
  ['pays from the insurance alone', 'm.realizedPool + min(m.insurance,', 'min(m.insurance,'],
  ['takes the index of the other side', 'l.side === LONG ? m.kLong : m.kShort', 'l.side === LONG ? m.kShort : m.kLong'],
  ['forgets the margin for opening', ' && l.cachedIm === marginNeeded(l, m, m.imBps)', ''],
  ['forgets a gain that can be paid', ' && payable(m, l.posPnl) === 0n', ''],
  ['is content with a lock that is too small', '(p.capital === 0n || l.lockedMm === l.cachedMm)', '(p.capital === 0n || l.lockedMm <= l.cachedMm)'],
  ['forgets that there may be no money left', '(p.capital === 0n || l.lockedMm === l.cachedMm)', 'l.lockedMm === l.cachedMm'],
  ['allows a lock that is too large', ' && l.lockedMm <= l.cachedMm', ''],
  ['looks only at the markets of others', 'if (ours && !ours.has(', 'if (ours && ours.has('],
  ['never looks at a flat position', 'const isSettled =', 'if (l.side === FLAT) return true;\n    const isSettled ='],
  ['asks for settling of flat positions too', 'l.side === FLAT || (l.entryK', 'l.side === LONG && l.side === FLAT || (l.entryK'],
  ['takes over at an old price', 'm.status === ACTIVE && isYoung(m, slot)', 'm.status === ACTIVE'],
  ['takes over in a market that is closing', 'm.status === ACTIVE && isYoung(m, slot)', 'isYoung(m, slot)'],
  ['calls a price old one slot too soon', 'slot <= m.lastOracleSlot', 'slot < m.lastOracleSlot'],
  ['takes a market without a price', 'm.markPrice !== 0n && slot', 'slot'],
  ['counts gains that do not count', '(counts(l) ? sum + l.posPnl : sum)', '(sum + l.posPnl)'],
  ['counts no gains', '(counts(l) ? sum + l.posPnl : sum)', '(counts(l) ? sum : sum)'],
  ['takes from somebody who has just enough', '+ gains < p.totalMm', '+ gains <= p.totalMm'],
  ['forgets the money in the locks', 'p.capital + p.totalLockedMm + gains <', 'p.capital + gains <'],
  ['takes a position that is worth no contract', ' && contractsOf(l, marketOf(markets, l)) > 0n', ''],
  ['takes a position with a full lock', ' && l.lockedMm < l.cachedMm &&', ' &&'],
  ['four fifths', '(l.cachedMm * 3n) / 5n', '(l.cachedMm * 4n) / 5n'],
  ['forgets the gain of the position itself', 'p.capital + l.lockedMm + l.posPnl <', 'p.capital + l.lockedMm <'],
  ['asks for both reasons', '(isShort || p.capital', '(isShort && p.capital'],
  ['counts units as contracts', 'units <= all ? l.rawBasis : (l.rawBasis * all) / units', 'l.rawBasis'],
  ['counts the contracts of the other side', 'Market): bigint {\n  const [all, units] = l.side === LONG', 'Market): bigint {\n  const [all, units] = l.side !== LONG'],
  ['the wrong end first', 'x > y ? -1 : x < y ? 1 : 0', 'x > y ? 1 : x < y ? -1 : 0'],
  ['orders by the amount that is missing', '[lacks(a) * b.cachedMm, lacks(b) * a.cachedMm]', '[lacks(a), lacks(b)]'],
  ['calls all of them equal', 'x > y ? -1 : x < y ? 1 : 0', '0'],
  ['refreshes who is up to date', '.filter((p) => !isUpToDate(', '.filter((p) => isUpToDate('],
  ['refreshes for the markets of others', '!isUpToDate(p.value, markets, ours)', '!isUpToDate(p.value, markets)'],
  ['winners first', 'a.result < b.result ? -1 : a.result > b.result ? 1 : 0', 'a.result < b.result ? 1 : a.result > b.result ? -1 : 0'],
  ['refreshes in any order', 'a.result < b.result ? -1 : a.result > b.result ? 1 : 0', '0'],
  ['takes a loss for a gain', '(indexOf(l, m) - l.entryK)', '(l.entryK - indexOf(l, m))'],
  ['forgets how large a position is', '(l.rawBasis * (indexOf(l, m) - l.entryK)) /', '(COIN * COIN * (indexOf(l, m) - l.entryK)) /'],
  ['rounds a thousand times more', '/ (COIN * BPS);', '/ (COIN * BPS * 1000n) * 1000n;'],
  ['counts the last position only', 'sum + (l.rawBasis * (indexOf', '0n * sum + (l.rawBasis * (indexOf'],
  ['clears in a market that is closing', ' && m.status === ACTIVE && contractsOf(l, m) === 0n', ' && contractsOf(l, m) === 0n'],
  ['clears flat positions', 'return l.side !== FLAT && m.status === ACTIVE && contractsOf', 'return m.status === ACTIVE && contractsOf'],
  ['clears a position that is worth a contract', 'contractsOf(l, m) === 0n;', 'contractsOf(l, m) <= 1n;'],
  ['looks at the units, not the contracts', 'contractsOf(l, m) === 0n;', 'l.rawBasis === 0n;'],
];
const FINE: Case[] = [
  ['nothing', 'const COIN', 'const COIN'],
  ['a new name', 'const isCut = units > all;', 'const wasCut = units > all, isCut = wasCut;'],
  ['the test turned round', 'units > all', 'all < units'],
  ['a comment', 'const cushion', '// for the rounding\n  const cushion'],
  ['the tests in another order', 'isSettled && payable(m, l.posPnl) === 0n && l.lockedMm <= l.cachedMm', 'l.lockedMm <= l.cachedMm && isSettled && payable(m, l.posPnl) === 0n'],
  ['the number written out', 'divUp(contracts, 2_000_000n)', 'divUp(contracts, 2000000n)'],
  ['takeover tests in another order', 'l.side !== FLAT && counts(l) &&', 'counts(l) && l.side !== FLAT &&'],
  ['compares the other way round first', 'x > y ? -1 : x < y ? 1 : 0', 'x < y ? 1 : x > y ? -1 : 0'],
  ['a reason with a name', 'const lacks =', 'const poor = isShort;\n  const lacks ='],
  ['the fields in another order', '({ p, result: unsettled(p.value, markets) })', '({ result: unsettled(p.value, markets), p })'],
  ['winners last', 'a.result < b.result ? -1 : a.result > b.result ? 1 : 0', 'a.result > b.result ? 1 : b.result > a.result ? -1 : 0'],
  ['tests a dead position in another order', 'l.side !== FLAT && m.status === ACTIVE && contractsOf(l, m) === 0n', 'm.status === ACTIVE && l.side !== FLAT && contractsOf(l, m) === 0n'],
];
const REFUSED: Case[] = [
  ["changes the portfolio's own list", 'const lacks =', 'p.legs.sort((a, b) => (a.side < b.side ? -1 : 1));\n  const lacks ='],
  ['compares with floating point numbers', 'x > y ? -1 : x < y ? 1 : 0', 'Number(y - x)'],
  ['a floating point number', '2_000_000n', 'BigInt(Math.round(2e6))'],
  ['one position is enough', 'p.legs.every((l) => {', 'p.legs.some((l) => {'],
  ['a loop', 'const isCut', 'for (;;) {}\n  const isCut'],
  ['sorts the list that it was given', 'return portfolios.filter(', 'return portfolios.sort((a, b) => 0).filter('],
  ['a variable that changes', 'const isCut = units > all;', 'let isCut = units > all;'],
];

const THEOREMS = ['up_to_date_matches', 'ours_matches', 'margin_matches', 'payable_matches', 'takeable_matches', 'program_agrees', 'nobody_is_missed', 'contracts_match', 'refresh_matches', 'empty_when_done', 'dead_matches', 'clearing_works', 'no_dead_is_missed'];
type Result = { ok: boolean; said: string };
const strip = (s: string) => s.replace(/^import .*$/gm, '');
const read = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'), source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8');
// a change that is called wrong has to give another answer somewhere, or it proves nothing that it is caught
const sums = inputs(20_000), cases = portfolios(20_000, await load(source)), near = risks(20_000), many = crowds(20_000, await load(source));
const answers = async (text: string) => { const k = await load(text); return [...sums.map((i) => `${k.marginNeeded(i.l, i.m, i.bps)} ${k.payable(i.m, i.gain)}`), ...cases.map((c) => decides(k, c)), ...near.map((c) => lists(k, c)), ...near.map((c) => dead(k, c)), ...many.map((c) => refreshes(k, c))]; };

async function run([name, from, to]: Case, want: 'proved' | 'no proof' | 'refused'): Promise<Result> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  if (want !== 'refused') { const now = await answers(source.replace(from, () => to)), differs = now.some((x, i) => x !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes the answers' : 'this never changes an answer' }; }
  let lean: string;
  try { lean = formulas(path.join(here, 'keeper.json'), (f) => (f === FILE ? source.replace(from, () => to) : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    const head = ['Awaitproof.Big', 'Awaitproof.Js', 'PercolatorTs.Portfolio', 'Percolator.Core.Audit.Takeover', 'Percolator.Core.Audit.Exit', 'Percolator.Core.Proofs.ClearPositionWorks'].map((i) => `import ${i}\n`).join('');
    fs.writeFileSync(at, head + strip(lean) + ['Claim', 'Proof', 'TakeoverClaim', 'TakeoverProof', 'ClearClaim', 'ClearProof', 'RefreshClaim', 'RefreshProof'].map((f) => strip(read(`${f}.lean`))).join('') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join(''));
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const text = fs.readFileSync(at, 'utf8').split('\n'), first = /Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/.exec(out);
    if (failed && !first) return { ok: false, said: 'Lean itself failed: ' + out.slice(-300) };
    if (first) return { ok: want === 'no proof', said: `no proof: ${text.slice(0, Number(first[1])).findLast((l) => /^theorem /.test(l))?.split(' ')[1]}: ${first[2].slice(0, 90)}` };
    const clean = (out.match(/depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/g) ?? []).length === THEOREMS.length; return { ok: want === 'proved' && clean, said: clean ? 'proved' : 'proved, but with other axioms: ' + out.slice(-300) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const before = await answers(source), only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want }))).filter(({ c }) => c[0].includes(only)); let good = 0; const total = jobs.length;
await Promise.all(Array.from({ length: 8 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said}`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
