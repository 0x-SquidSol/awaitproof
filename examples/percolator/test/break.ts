// Changes keeper.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break.ts [part of a name]
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { formulas, Refused } from '../../../tool/formulas.ts';
import { decides, inputs, load, portfolios } from './run.ts';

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
];
const FINE: Case[] = [
  ['nothing', 'const COIN', 'const COIN'],
  ['a new name', 'const isCut = units > all;', 'const wasCut = units > all, isCut = wasCut;'],
  ['the test turned round', 'units > all', 'all < units'],
  ['a comment', 'const cushion', '// for the rounding\n  const cushion'],
  ['the tests in another order', 'isSettled && payable(m, l.posPnl) === 0n && l.lockedMm <= l.cachedMm', 'l.lockedMm <= l.cachedMm && isSettled && payable(m, l.posPnl) === 0n'],
  ['the number written out', 'divUp(contracts, 2_000_000n)', 'divUp(contracts, 2000000n)'],
];
const REFUSED: Case[] = [
  ['a floating point number', '2_000_000n', 'BigInt(Math.round(2e6))'],
  ['one position is enough', 'p.legs.every((l) => {', 'p.legs.some((l) => {'],
  ['a loop', 'const isCut', 'for (;;) {}\n  const isCut'],
  ['a variable that changes', 'const isCut = units > all;', 'let isCut = units > all;'],
];

type Result = { ok: boolean; said: string };
const strip = (s: string) => s.replace(/^import .*$/gm, '');
const read = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'), source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8');
// a change that is called wrong has to give another answer somewhere, or it proves nothing that it is caught
const sums = inputs(20_000), cases = portfolios(20_000, await load(source));
const answers = async (text: string) => { const k = await load(text); return [...sums.map((i) => `${k.marginNeeded(i.l, i.m, i.bps)} ${k.payable(i.m, i.gain)}`), ...cases.map((c) => decides(k, c))]; };

async function run([name, from, to]: Case, want: 'proved' | 'no proof' | 'refused'): Promise<Result> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  if (want !== 'refused') { const now = await answers(source.replace(from, () => to)), differs = now.some((x, i) => x !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes the answers' : 'this never changes an answer' }; }
  let lean: string;
  try { lean = formulas(path.join(here, 'keeper.json'), (f) => (f === FILE ? source.replace(from, () => to) : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean');
  try {
    const head = ['Awaitproof.Big', 'Awaitproof.Js', 'PercolatorTs.Portfolio', 'Percolator.Core.Audit.Positions'].map((i) => `import ${i}\n`).join('');
    fs.writeFileSync(at, head + strip(lean) + strip(read('Claim.lean')) + strip(read('Proof.lean')) + ['up_to_date', 'ours', 'margin', 'payable'].map((x) => `\n#print axioms PercolatorTs.${x}_matches`).join(''));
    const { failed, out } = await new Promise<{ failed: boolean; out: string }>((go) => execFile('lake', ['env', 'lean', at], { cwd: here, timeout: 300_000, maxBuffer: 1e8 }, (e, a, b) => go({ failed: !!e, out: a + b })));
    const text = fs.readFileSync(at, 'utf8').split('\n'), first = /Case\.lean:(\d+):\d+: error[^:]*: ([^\n]*)/.exec(out);
    if (failed && !first) return { ok: false, said: 'Lean itself failed: ' + out.slice(-300) };
    if (first) return { ok: want === 'no proof', said: `no proof: ${text.slice(0, Number(first[1])).findLast((l) => /^theorem /.test(l))?.split(' ')[1]}: ${first[2].slice(0, 90)}` };
    const clean = (out.match(/depends on axioms: \[(propext|Classical\.choice|Quot\.sound|, )*\]/g) ?? []).length === 4; return { ok: want === 'proved' && clean, said: clean ? 'proved' : 'proved, but with other axioms: ' + out.slice(-300) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
}
const before = await answers(source), only = process.argv[2] ?? '', jobs = ([[BAD, 'no proof'], [FINE, 'proved'], [REFUSED, 'refused']] as const).flatMap(([l, want]) => l.map((c) => ({ c, want }))).filter(({ c }) => c[0].includes(only)); let good = 0; const total = jobs.length;
await Promise.all(Array.from({ length: 5 }, async () => { for (let j = jobs.shift(); j; j = jobs.shift()) { const r = await run(j.c, j.want); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.c[0]}: ${r.said}`); } }));
console.log(`${good} of ${total} as they should be`); process.exit(good === total ? 0 : 1);
