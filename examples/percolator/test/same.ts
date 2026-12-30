// The translation is trusted, not proved. So: the TypeScript in Node and the Lean made from it get the same inputs, and have to agree.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { decides, inputs, load, portfolios } from './run.ts';
const here = path.join(import.meta.dirname, '..'), k = await load(fs.readFileSync(path.join(here, 'source/src/next/keeper.ts'), 'utf8')), all = inputs(3000);
// also what `Sane` rules out, where the two formulas may differ but the translation may not: units that don't add up
const odd = inputs(1000).map((i) => ({ ...i, l: { ...i.l, side: 1 + (Number(i.bps) % 2), rawBasis: 7n }, m: { ...i.m, rawBasisLong: i.bps % 5n, oiLong: i.bps % 3n } }));
const rows = [...all, ...odd].map((i) => { const { l, m } = i; return [l.side, l.rawBasis, m.status, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.insurance, m.insFronted, m.realizedPool, m.totalPosPnl, m.maxFrontBps, i.bps, i.gain, k.marginNeeded(l, m, i.bps), k.payable(m, i.gain)].join(' '); });
const cases = portfolios(4000, k), said = cases.map((c) => decides(k, c));
const lines = cases.map(({ p, list, missing, ours }, i) => [p.capital, missing, ours, ...list.flatMap((m) => [m.status, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.insurance, m.insFronted, m.realizedPool, m.totalPosPnl, m.maxFrontBps, m.kLong, m.kShort, m.mmBps, m.imBps]),
  ...p.legs.flatMap((l) => [l.at, l.side, l.rawBasis, l.entryK, l.posPnl, l.cachedMm, l.cachedIm, l.lockedMm])].join(' ') + ` ${['no', 'yes', 'throws'].indexOf(said[i])}`);
console.log(`isUpToDate says ${(['yes', 'no', 'throws'] as const).map((x) => `${x} ${said.filter((y) => y === x).length} times`).join(', ')}`);
const decided = path.join(here, '.lake/decided.txt'); fs.writeFileSync(decided, lines.join('\n'));
const data = path.join(here, '.lake/same.txt'), lean = path.join(here, '.lake/Same.lean'); fs.writeFileSync(data, rows.join('\n'));
fs.writeFileSync(lean, `import PercolatorTs.Generated
open Percolator
def check (r : String) : Bool :=
  match (r.splitOn " ").map String.toInt! with
  | [side, raw, status, ol, os, rl, rs, mark, minMm, ins, lent, pool, owed, front, bps, gain, margin, pay] =>
    let u (x : Int) := UInt64.ofNat x.toNat
    let l := { Rec.Leg.readBytes ByteArray.empty with side := UInt8.ofNat side.toNat, rawBasis := u raw }
    let m := { Rec.Market.readBytes ByteArray.empty with status := UInt8.ofNat status.toNat, oiLong := u ol, oiShort := u os, rawBasisLong := u rl, rawBasisShort := u rs, markPrice := u mark, minMm := u minMm, insurance := u ins, insFronted := u lent, realizedPool := u pool, totalPosPnl := u owed, maxFrontBps := UInt16.ofNat front.toNat }
    Keeper.marginNeeded l m bps == some margin && Keeper.payable m gain == some pay
  | _ => false
def u (x : Int) := UInt64.ofNat x.toNat
def market : List Int → Rec.Market
  | [status, ol, os, rl, rs, mark, minMm, ins, lent, pool, owed, front, kl, ks, mm, im] =>
    { Rec.Market.readBytes ByteArray.empty with status := UInt8.ofNat status.toNat, oiLong := u ol, oiShort := u os, rawBasisLong := u rl, rawBasisShort := u rs, markPrice := u mark, minMm := u minMm, insurance := u ins, insFronted := u lent, realizedPool := u pool, totalPosPnl := u owed, maxFrontBps := UInt16.ofNat front.toNat, kLong := u kl, kShort := u ks, mmBps := u mm, imBps := u im }
  | _ => Rec.Market.readBytes ByteArray.empty
def legs : List Int → List Rec.Leg
  | m :: side :: raw :: k :: gain :: mm :: im :: lock :: rest => { Rec.Leg.readBytes ByteArray.empty with market := { LeanSVM.Verify.Pubkey.zero with w0 := u m }, side := UInt8.ofNat side.toNat, rawBasis := u raw, entryK := u k, posPnl := u gain, cachedMm := u mm, cachedIm := u im, lockedMm := u lock } :: legs rest
  | _ => []
def decided (r : String) : Bool :=
  match (r.splitOn " ").map String.toInt! with
  | capital :: missing :: ours :: rest =>
    let has (bits : Int) (key : String) := (bits.toNat >>> key.toNat!) % 2 == 1
    let ms := #[market (rest.take 16), market ((rest.drop 16).take 16), market ((rest.drop 32).take 16)]
    let P : PercolatorTs.Portfolio := { toPortfolio := { Rec.Portfolio.readBytes ByteArray.empty with capital := u capital }, legs := legs (rest.drop 48).dropLast }
    let answer := Keeper.isUpToDate (fun k => toString k.w0.toNat) P (fun key => if has missing key then none else ms[key.toNat!]?) (if ours < 0 then none else some (has ours))
    rest.getLast! == (match answer with | some false => 0 | some true => 1 | none => 2)
  | _ => false
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(decided.replace(/\\/g, '/'))})
  IO.println s!"decisions: {(rows.filter decided).size} of {rows.size} the same"
  for r in (rows.filter (!decided ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(data.replace(/\\/g, '/'))})
  IO.println s!"sums: {(rows.filter check).size} of {rows.size} the same"
  for r in (rows.filter (!check ·)).toList.take 3 do IO.println s!"DIFFERENT {r}"
`);
const out = execFileSync('lake', ['env', 'lean', lean], { cwd: here, encoding: 'utf8' }); console.log(out.trim()); process.exit(out.includes(`sums: ${rows.length} of ${rows.length} the same`) && out.includes(`decisions: ${lines.length} of ${lines.length} the same`) ? 0 : 1);
