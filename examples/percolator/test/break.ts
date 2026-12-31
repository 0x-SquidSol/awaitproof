// Changes keeper.ts in ways that make it wrong, and in ways that don't. The first have to lose the proof, the second have to keep it.
//   node test/break.ts [part of a name]
import fs from 'node:fs';
import path from 'node:path';
import { formulas, Refused } from '../../../tool/formulas.ts';
import { BAD, FINE, REFUSED, type Case, type Wrong } from './keeper-changes.ts';
import { all, judge, lean } from './lean.ts';
import { amounts, carries, crowds, dead, decides, inputs, lists, load, offers, parts, picks, portfolios, portions, refreshes, risks, sellers, sells } from './run.ts';

const here = path.join(import.meta.dirname, '..'), FILE = 'src/next/keeper.ts';
const THEOREMS = ['up_to_date_matches', 'ours_matches', 'margin_matches', 'payable_matches', 'takeable_matches', 'program_agrees', 'nobody_is_missed', 'contracts_match', 'refresh_matches', 'empty_when_done', 'dead_matches', 'clearing_works', 'no_dead_is_missed', 'spare_matches', 'nothing_without', 'never_too_few', 'hardly_too_many', 'ready_taker_succeeds', 'fits', 'edges', 'taker_matches', 'program_agrees_on_taker', 'somebody_is_picked', 'picked_succeeds', 'last_amount_works', 'sales_match', 'sale_stands', 'sale_kept', 'only_old_is_left', 'smaller_matches'];
type Result = { ok: boolean; said: string };
const strip = (s: string) => s.replace(/^import .*$/gm, '');
const read = (f: string) => fs.readFileSync(path.join(here, 'PercolatorTs', f), 'utf8'), source = fs.readFileSync(path.join(here, 'source', FILE), 'utf8');
// a change that is called wrong has to give another answer somewhere, or it proves nothing that it is caught
const sums = inputs(20_000), cases = portfolios(20_000, await load(source)), near = risks(20_000), many = crowds(20_000, await load(source)), money = amounts(20_000), asked = offers(20_000), pieces = parts(20_000), holders = sellers(20_000);
const answers = async (text: string) => { const k = await load(text); return [...sums.map((i) => `${k.marginNeeded(i.l, i.m, i.bps)} ${k.payable(i.m, i.gain)}`), ...cases.map((c) => decides(k, c)), ...near.map((c) => lists(k, c)), ...near.map((c) => dead(k, c)), ...many.map((c) => refreshes(k, c)), ...money.map((c) => carries(k, c)), ...asked.map((c) => picks(k, c)), ...pieces.map((c) => portions(k, c)), ...holders.map((c) => sells(k, c))]; };

async function run([, from, to]: Case | Wrong, want: 'proved' | 'no proof' | 'refused', loses?: string[]): Promise<Result> {
  if (source.split(from).length !== 2) return { ok: false, said: 'TEST IS OUT OF DATE: the text to change is not there once' };
  if (want !== 'refused') { const now = await answers(source.replace(from, () => to)), differs = now.some((x, i) => x !== before[i]); if (differs !== (want === 'no proof')) return { ok: false, said: differs ? 'this changes the answers' : 'this never changes an answer' }; }
  let made: string;
  try { made = formulas(path.join(here, 'keeper.json'), (f) => (f === FILE ? source.replace(from, () => to) : undefined)).lean; } catch (e) { if (!(e instanceof Refused)) throw e; return { ok: want === 'refused', said: 'refused: ' + e.message.split('\n')[0] }; }
  const head = ['Awaitproof.Big', 'Awaitproof.Js', 'PercolatorTs.Portfolio', 'PercolatorTs.PieceWorks', 'Percolator.Core.Audit.Takeover', 'Percolator.Core.Audit.Exit', 'Percolator.Core.Proofs.ClearPositionWorks', 'Percolator.Core.Proofs.TakeoverCallWorks', 'Percolator.Core.Proofs.TradeWithMatcherPage'].map((i) => `import ${i}\n`).join('');
  return judge(await lean(head + strip(made) + ['Claim', 'Proof', 'TakeoverClaim', 'TakeoverProof', 'ClearClaim', 'ClearProof', 'RefreshClaim', 'RefreshProof', 'AffordClaim', 'AffordProof', 'TakerClaim', 'TakerProof', 'PortionsClaim', 'PortionsProof', 'SalesClaim', 'SalesProof'].map((f) => strip(read(`${f}.lean`))).join('') + THEOREMS.map((x) => `\n#print axioms PercolatorTs.${x}`).join('')), THEOREMS, loses);
}
const before = await answers(source);
await all([...BAD.map((c) => ({ name: c[0], c, want: 'no proof' as const, loses: c[3].split(' ') })), ...FINE.map((c) => ({ name: c[0], c, want: 'proved' as const, loses: undefined })), ...REFUSED.map((c) => ({ name: c[0], c, want: 'refused' as const, loses: undefined }))], ({ c, want, loses }) => run(c, want, loses));
