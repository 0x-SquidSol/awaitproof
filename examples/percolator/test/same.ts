// The translation is trusted, not proved. So: the TypeScript in Node and the Lean made from it get the same inputs, and have to agree.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { inputs, load } from './run.ts';
const here = path.join(import.meta.dirname, '..'), k = await load(fs.readFileSync(path.join(here, 'source/src/next/keeper.ts'), 'utf8')), all = inputs(3000);
// also what `Sane` rules out, where the two formulas may differ but the translation may not: units that don't add up
const odd = inputs(1000).map((i) => ({ ...i, l: { ...i.l, side: 1 + (Number(i.bps) % 2), rawBasis: 7n }, m: { ...i.m, rawBasisLong: i.bps % 5n, oiLong: i.bps % 3n } }));
const rows = [...all, ...odd].map((i) => { const { l, m } = i; return [l.side, l.rawBasis, m.status, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.insurance, m.insFronted, m.realizedPool, m.totalPosPnl, m.maxFrontBps, i.bps, i.gain, k.marginNeeded(l, m, i.bps), k.payable(m, i.gain)].join(' '); });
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
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(data.replace(/\\/g, '/'))})
  IO.println s!"{(rows.filter check).size} of {rows.size} the same"
  for r in (rows.filter (!check ·)).toList.take 3 do IO.println s!"DIFFERENT {r}"
`);
const out = execFileSync('lake', ['env', 'lean', lean], { cwd: here, encoding: 'utf8' }); console.log(out.trim()); process.exit(out.includes(`${rows.length} of ${rows.length} the same`) ? 0 : 1);
