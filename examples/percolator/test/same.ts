// The translation is trusted, not proved. So: the TypeScript in Node and the Lean made from it get the same inputs, and have to agree.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { amounts, carries, crowds, dead, decides, inputs, lists, load, offers, parts, picks, portfolios, portions, refreshes, risks, sellers, sells } from './run.ts';
const here = path.join(import.meta.dirname, '..'), k = await load(fs.readFileSync(path.join(here, 'source/src/next/keeper.ts'), 'utf8')), all = inputs(3000);
// also what `Sane` rules out, where the two formulas may differ but the translation may not: units that don't add up
const odd = inputs(1000).map((i) => ({ ...i, l: { ...i.l, side: 1 + (Number(i.bps) % 2), rawBasis: 7n }, m: { ...i.m, rawBasisLong: i.bps % 5n, oiLong: i.bps % 3n } }));
const rows = [...all, ...odd].map((i) => { const { l, m } = i; return [l.side, l.rawBasis, m.status, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.insurance, m.insFronted, m.realizedPool, m.totalPosPnl, m.maxFrontBps, i.bps, i.gain, k.marginNeeded(l, m, i.bps), k.payable(m, i.gain)].join(' '); });
const cases = portfolios(4000, k), said = cases.map((c) => decides(k, c));
const marketLine = (m: Record<string, any>) => [m.status, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.insurance, m.insFronted, m.realizedPool, m.totalPosPnl, m.maxFrontBps, m.kLong, m.kShort, m.mmBps, m.imBps];
const legsLine = (p: { legs: Record<string, any>[] }) => p.legs.flatMap((l) => [l.at, l.side, l.rawBasis, l.entryK, l.posPnl, l.cachedMm, l.cachedIm, l.lockedMm]), portfolioLine = (p: { capital: bigint; legs: Record<string, any>[] }) => [p.capital, ...legsLine(p)].join(' ');
const lines = cases.map(({ p, list, missing, ours }, i) => [p.capital, missing, ours, ...list.flatMap(marketLine), ...legsLine(p)].join(' ') + ` ${['no', 'yes', 'throws'].indexOf(said[i])}`);
console.log(`isUpToDate says ${(['yes', 'no', 'throws'] as const).map((x) => `${x} ${said.filter((y) => y === x).length} times`).join(', ')}`);
const decided = path.join(here, '.lake/decided.txt'); fs.writeFileSync(decided, lines.join('\n'));
const near = risks(4000), listed = near.map((c) => lists(k, c)), cleared = near.map((c) => dead(k, c));
const takes = near.map(({ p, list, missing, slot }, i) => [slot, missing, p.capital, p.totalLockedMm, p.totalMm, ...list.flatMap((m) => [m.status, m.markPrice, m.lastOracleSlot, m.maxStaleness, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort]),
  ...p.legs.flatMap((l) => [l.at, l.side, l.rawBasis, l.posPnl, l.cachedMm, l.lockedMm])].join(' ') + `|${listed[i]}|${cleared[i]}`);
console.log(`takeable lists ${[0, 1, 2, 3, 4].map((n) => `${n}: ${listed.filter((x) => x !== 'throws' && (x === 'nobody' ? 0 : x.split(',').length) === n).length} times`).join(', ')}; it throws ${listed.filter((x) => x === 'throws').length} times`);
const taken = path.join(here, '.lake/taken.txt'); fs.writeFileSync(taken, takes.join('\n'));
console.log(`deadLegs lists none ${cleared.filter((x) => x === 'none').length} times, some ${cleared.filter((x) => /^\d/.test(x)).length} times; it throws ${cleared.filter((x) => x === 'throws').length} times`);
const many = crowds(4000, k), order = many.map((c) => refreshes(k, c)), refreshed = path.join(here, '.lake/refreshed.txt');
fs.writeFileSync(refreshed, many.map(({ all, list, missing, ours }, i) => [[missing, ours, ...list.flatMap(marketLine)].join(' '), ...all.map(portfolioLine)].join(';') + `|${order[i]}`).join('\n'));
console.log(`toRefresh lists ${[0, 1, 2, 3, 4, 5].map((n) => `${n}: ${order.filter((x) => x !== 'throws' && (x === 'nobody' ? 0 : x.split(',').length) === n).length} times`).join(', ')}, in another order than given ${order.filter((x) => x.includes(',') && x !== x.split(',').sort().join(',')).length} times; it throws ${order.filter((x) => x === 'throws').length} times`);
const money = amounts(4000), carried = money.map((c) => carries(k, c)), spent = path.join(here, '.lake/carried.txt'), count = (f: (x: string) => boolean) => carried.filter((x) => f(x.split(' ')[1])).length;
fs.writeFileSync(spent, money.map(({ p, money, m }, i) => [p.capital, p.totalLockedMm, p.totalIm, money, m.minMm, m.imBps, m.markPrice, carried[i].replace('throws', '-1')].join(' ')).join('\n'));
console.log(`affordable says 0 ${count((x) => x === '0')} times, more than 64 bits hold ${count((x) => x !== 'throws' && BigInt(x) >= 1n << 64n)} times; it throws ${count((x) => x === 'throws')} times`);
const pieces = parts(4000), shares = pieces.map((c) => portions(k, c)), parted = path.join(here, '.lake/parted.txt'), give = (n: number) => shares.filter((x) => x !== 'throws' && x.split(',').length === n).length;
fs.writeFileSync(parted, pieces.map(({ contracts, l, m }, i) => [contracts, l.side, l.rawBasis, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort, m.markPrice, m.minMm, m.mmBps, m.imBps, m.liqFeeBps].join(' ') + `|${shares[i]}`).join('\n'));
console.log(`portions gives one amount ${give(1)} times, two ${give(2)} times, three ${give(3)} times; it throws ${shares.filter((x) => x === 'throws').length} times`);
const asked = offers(4000), chosen = asked.map((c) => picks(k, c)), offered = path.join(here, '.lake/offered.txt');
fs.writeFileSync(offered, asked.map(({ takers, l, m }, i) => [[l.at, l.side, m.minMm, m.imBps, m.markPrice].join(' '), ...takers.map((p) => [p.capital, p.totalLockedMm, p.totalIm, ...p.legs.flatMap((l) => [l.at, l.side])].join(' '))].join(';') + `|${chosen[i]}`).join('\n'));
console.log(`takerFor picks the first ${chosen.filter((x) => x.startsWith('0 ')).length} times, another one ${chosen.filter((x) => /^[1-9]\d* /.test(x)).length} times, nobody ${chosen.filter((x) => x === 'nobody').length} times; it throws ${chosen.filter((x) => x === 'throws').length} times`);
const holders = sellers(4000), sold = holders.map((c) => sells(k, c)), orders = path.join(here, '.lake/sold.txt'), made = sold.map((x) => x.split('|')[0]), sizes = sold.map((x) => x.split('|')[1]);
fs.writeFileSync(orders, holders.map(({ p, list, missing, slot, worst, qty }, i) => [slot, missing, worst, qty, ...list.flatMap((m) => [m.status, m.markPrice, m.lastOracleSlot, m.maxStaleness, m.oiLong, m.oiShort, m.rawBasisLong, m.rawBasisShort]),
  ...p.legs.flatMap((l) => [l.at, l.side, l.rawBasis, l.posPnl, l.cachedMm, l.lockedMm])].join(' ') + `|${sold[i]}`).join('\n'));
console.log(`sales gives ${[0, 1, 2, 3, 4].map((n) => `${n}: ${made.filter((x) => x !== 'throws' && (x === 'nothing' ? 0 : x.split(',').length) === n).length} times`).join(', ')}; it throws ${made.filter((x) => x === 'throws').length} times. smaller gives ${[0, 1, 2, 3].map((n) => `${n}: ${sizes.filter((x) => (x === 'none' ? 0 : x.split(',').length) === n).length} times`).join(', ')}`);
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
def riskMarket : List Int → Rec.Market
  | [status, mark, last, stale, ol, os, rl, rs] => { Rec.Market.readBytes ByteArray.empty with status := UInt8.ofNat status.toNat, markPrice := u mark, lastOracleSlot := u last, maxStaleness := u stale, oiLong := u ol, oiShort := u os, rawBasisLong := u rl, rawBasisShort := u rs }
  | _ => Rec.Market.readBytes ByteArray.empty
-- the place of a position is kept in \`marketId\`, which \`takeable\` doesn't read
def riskLegs (n : Nat) : List Int → List Rec.Leg
  | m :: side :: raw :: gain :: mm :: lock :: rest => { Rec.Leg.readBytes ByteArray.empty with marketId := UInt64.ofNat n, market := { LeanSVM.Verify.Pubkey.zero with w0 := u m }, side := UInt8.ofNat side.toNat, rawBasis := u raw, posPnl := u gain, cachedMm := u mm, lockedMm := u lock } :: riskLegs (n + 1) rest
  | _ => []
def taken (r : String) : Bool :=
  match r.splitOn "|" with
  | [given, said, cleared] => match (given.splitOn " ").map String.toInt! with
    | slot :: missing :: capital :: locked :: margins :: rest =>
      let ms := #[riskMarket (rest.take 8), riskMarket ((rest.drop 8).take 8), riskMarket ((rest.drop 16).take 8)]
      let P : PercolatorTs.Portfolio := { toPortfolio := { Rec.Portfolio.readBytes ByteArray.empty with capital := u capital, totalLockedMm := u locked, totalMm := u margins }, legs := riskLegs 0 (rest.drop 24) }
      let answer := Keeper.takeable (fun k => toString k.w0.toNat) Awaitproof.Js.insertion P (fun key => if key.toInt! = missing then none else ms[key.toNat!]?) slot
      let places (l : List Rec.Leg) := ",".intercalate (l.map fun x => toString x.marketId.toNat)
      let gone := Keeper.deadLegs (fun k => toString k.w0.toNat) P (fun key => if key.toInt! = missing then none else ms[key.toNat!]?)
      said == (match answer with | none => "throws" | some [] => "nobody" | some l => places l) &&
      cleared == (match gone with | none => "throws" | some [] => "none" | some l => places l)
    | _ => false
  | _ => false
def sold (r : String) : Bool :=
  match r.splitOn "|" with
  | [given, said, sizes] => match (given.splitOn " ").map String.toInt! with
    | slot :: missing :: worst :: qty :: rest =>
      let ms := #[riskMarket (rest.take 8), riskMarket ((rest.drop 8).take 8), riskMarket ((rest.drop 16).take 8)]
      let P : PercolatorTs.Portfolio := { toPortfolio := Rec.Portfolio.readBytes ByteArray.empty, legs := riskLegs 0 (rest.drop 24) }
      said == (match Keeper.sales (fun k => toString k.w0.toNat) P (fun key => if key.toInt! = missing then none else ms[key.toNat!]?) slot worst with
        | none => "throws" | some [] => "nothing"
        | some l => ",".intercalate (l.map fun (limit, market, id, most, buys) => s!"{limit} {market.w0.toNat} {id} {most} {buys}")) &&
      sizes == (match Keeper.smaller qty with | none => "throws" | some [] => "none" | some l => ",".intercalate (l.map toString))
    | _ => false
  | _ => false
def refreshed (r : String) : Bool :=
  let ints (s : String) := (s.splitOn " ").map String.toInt!
  match r.splitOn "|" with
  | [given, said] => match given.splitOn ";" with
    | head :: rest => match ints head with
      | missing :: ours :: ms =>
        let has (bits : Int) (key : String) := (bits.toNat >>> key.toNat!) % 2 == 1
        let ms := #[market (ms.take 16), market ((ms.drop 16).take 16), market ((ms.drop 32).take 16)]
        let all : List PercolatorTs.At := (List.range rest.length).zipWith (fun i s => match ints s with
          | capital :: ls => { key := { LeanSVM.Verify.Pubkey.zero with w0 := UInt64.ofNat i }, value := { toPortfolio := { Rec.Portfolio.readBytes ByteArray.empty with capital := u capital }, legs := legs ls } }
          | [] => { key := LeanSVM.Verify.Pubkey.zero, value := { toPortfolio := Rec.Portfolio.readBytes ByteArray.empty, legs := [] } }) rest
        let answer := Keeper.toRefresh (fun k => toString k.w0.toNat) Awaitproof.Js.insertion all (fun key => if has missing key then none else ms[key.toNat!]?) (if ours < 0 then none else some (has ours))
        said == (match answer with | none => "throws" | some [] => "nobody" | some l => ",".intercalate (l.map fun x => toString x.key.w0.toNat))
      | _ => false
    | _ => false
  | _ => false
def parted (r : String) : Bool :=
  match r.splitOn "|" with
  | [given, said] => match (given.splitOn " ").map String.toInt! with
    | [contracts, side, raw, ol, os, rl, rs, mark, least, mm, im, fee] =>
      let l := { Rec.Leg.readBytes ByteArray.empty with side := UInt8.ofNat side.toNat, rawBasis := u raw }
      let m := { Rec.Market.readBytes ByteArray.empty with oiLong := u ol, oiShort := u os, rawBasisLong := u rl, rawBasisShort := u rs, markPrice := u mark, minMm := u least, mmBps := u mm, imBps := u im, liqFeeBps := u fee }
      said == (match Keeper.portions contracts l m with | none => "throws" | some l => ",".intercalate (l.map toString))
    | _ => false
  | _ => false
def carried (r : String) : Bool :=
  match (r.splitOn " ").map String.toInt! with
  | [capital, locked, margins, money, minMm, rate, mark, spare, contracts] =>
    let P : PercolatorTs.Portfolio := { toPortfolio := { Rec.Portfolio.readBytes ByteArray.empty with capital := u capital, totalLockedMm := u locked, totalIm := u margins }, legs := [] }
    let m := { Rec.Market.readBytes ByteArray.empty with minMm := u minMm, imBps := u rate, markPrice := u mark }
    Keeper.spare P == spare && (Keeper.affordable money m).getD (-1) == contracts
  | _ => false
def places : List Int → List Rec.Leg
  | at_ :: side :: rest => { Rec.Leg.readBytes ByteArray.empty with market := { LeanSVM.Verify.Pubkey.zero with w0 := u at_ }, side := UInt8.ofNat side.toNat } :: places rest
  | _ => []
def offered (r : String) : Bool :=
  let ints (s : String) := (s.splitOn " ").map String.toInt!
  match r.splitOn "|" with
  | [given, said] => match given.splitOn ";" with
    | head :: rest => match ints head with
      | [at_, side, minMm, rate, mark] =>
        let takers : List PercolatorTs.At := (List.range rest.length).zipWith (fun i s => match ints s with
          | capital :: locked :: margins :: ls => { key := { LeanSVM.Verify.Pubkey.zero with w0 := UInt64.ofNat i }, value := { toPortfolio := { Rec.Portfolio.readBytes ByteArray.empty with capital := u capital, totalLockedMm := u locked, totalIm := u margins }, legs := places ls } }
          | _ => { key := LeanSVM.Verify.Pubkey.zero, value := { toPortfolio := Rec.Portfolio.readBytes ByteArray.empty, legs := [] } }) rest
        let m := { Rec.Market.readBytes ByteArray.empty with minMm := u minMm, imBps := u rate, markPrice := u mark }
        said == (match Keeper.takerFor Awaitproof.Js.insertion takers ((places [at_, side]).headD (Rec.Leg.readBytes ByteArray.empty)) m with
          | none => "throws" | some none => "nobody" | some (some (n, t)) => s!"{t.key.w0.toNat} {n}")
      | _ => false
    | _ => false
  | _ => false
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(orders.replace(/\\/g, '/'))})
  IO.println s!"sales: {(rows.filter sold).size} of {rows.size} the same"
  for r in (rows.filter (!sold ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(offered.replace(/\\/g, '/'))})
  IO.println s!"takers: {(rows.filter offered).size} of {rows.size} the same"
  for r in (rows.filter (!offered ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(parted.replace(/\\/g, '/'))})
  IO.println s!"portions: {(rows.filter parted).size} of {rows.size} the same"
  for r in (rows.filter (!parted ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
  let rows := (← IO.FS.lines ${JSON.stringify(spent.replace(/\\/g, '/'))})
  IO.println s!"amounts: {(rows.filter carried).size} of {rows.size} the same"
  for r in (rows.filter (!carried ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(refreshed.replace(/\\/g, '/'))})
  IO.println s!"refreshes: {(rows.filter refreshed).size} of {rows.size} the same"
  for r in (rows.filter (!refreshed ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(taken.replace(/\\/g, '/'))})
  IO.println s!"takeovers and dead positions: {(rows.filter taken).size} of {rows.size} the same"
  for r in (rows.filter (!taken ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(decided.replace(/\\/g, '/'))})
  IO.println s!"decisions: {(rows.filter decided).size} of {rows.size} the same"
  for r in (rows.filter (!decided ·)).toList.take 2 do IO.println s!"DIFFERENT {r}"
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(data.replace(/\\/g, '/'))})
  IO.println s!"sums: {(rows.filter check).size} of {rows.size} the same"
  for r in (rows.filter (!check ·)).toList.take 3 do IO.println s!"DIFFERENT {r}"
`);
const out = execFileSync('lake', ['env', 'lean', lean], { cwd: here, encoding: 'utf8' }); console.log(out.trim()); process.exit(out.includes(`sums: ${rows.length} of ${rows.length} the same`) && out.includes(`decisions: ${lines.length} of ${lines.length} the same`) && out.includes(`takeovers and dead positions: ${takes.length} of ${takes.length} the same`) && out.includes(`refreshes: ${many.length} of ${many.length} the same`) && out.includes(`amounts: ${money.length} of ${money.length} the same`) && out.includes(`takers: ${asked.length} of ${asked.length} the same`) && out.includes(`sales: ${holders.length} of ${holders.length} the same`) ? 0 : 1);
