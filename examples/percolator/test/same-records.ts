// The translation of records.ts is trusted, not proved. So: Node and Lean get the same accounts, and have to read the same.
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';
import { accounts, load, says } from './run-records.ts';
const here = path.join(import.meta.dirname, '..'), r = await load(fs.readFileSync(path.join(here, 'source/src/next/records.ts'), 'utf8')), all = accounts(4000), said = all.map((d) => says(r, d, r));
const threw = (at: number) => said.filter((x) => x.split('|')[at] === 'throws').length; console.log(`readMarket reads ${all.length - threw(0)} accounts and throws ${threw(0)} times; readPortfolio reads ${all.length - threw(1)} and throws ${threw(1)} times`);
const data = path.join(here, '.lake/accounts.txt'), lean = path.join(here, '.lake/SameRecords.lean'); fs.writeFileSync(data, all.map((d, i) => `${d.toString('hex')}|${said[i]}`).join('\n'));
const fields = (v: string, names: string[]) => `" ".intercalate [${names.map((n) => `word ${v}.${n}`).join(', ')}]`;
fs.writeFileSync(lean, `import PercolatorTs.GeneratedRecords
open LeanSVM.Verify
class Word (α : Type) where word : α → String
export Word (word)
instance : Word UInt8 := ⟨toString⟩
instance : Word UInt16 := ⟨toString⟩
instance : Word UInt32 := ⟨toString⟩
instance : Word UInt64 := ⟨toString⟩
instance : Word Nat := ⟨toString⟩
instance : Word Pubkey := ⟨fun k => s!"{k.w0}.{k.w1}.{k.w2}.{k.w3}"⟩
def digit (c : Char) : Nat := if c.toNat < 58 then c.toNat - 48 else c.toNat - 87
def bytes : List Char → ByteArray → ByteArray
  | a :: b :: rest, d => bytes rest (d.push (UInt8.ofNat (16 * digit a + digit b)))
  | _, d => d
def key (b : ByteArray) : Option Pubkey := if b.size = 32 then some (byteArrayReadPubkey b 0) else none
def market (m : Percolator.Rec.Market) : String := ${fields('m', Object.keys(r.MARKET))}
def leg (l : PercolatorTs.PlacedLeg) : String := ${fields('l', [...Object.keys(r.LEG), 'place'])}
def portfolio (p : PercolatorTs.ReadPortfolio) : String := ",".intercalate (${fields('p', Object.keys(r.PORTFOLIO))} :: p.legs.map leg)
def same (row : String) : Bool :=
  match row.splitOn "|" with
  | [hex, m, p] => let d := bytes hex.toList .empty; m == ((Records.readMarket key d).map market).getD "throws" && p == ((Records.readPortfolio key d).map portfolio).getD "throws"
  | _ => false
#eval show IO Unit from do
  let rows := (← IO.FS.lines ${JSON.stringify(data.replace(/\\/g, '/'))})
  IO.println s!"accounts: {(rows.filter same).size} of {rows.size} the same"
  for r in (rows.filter (!same ·)).toList.take 1 do IO.println s!"DIFFERENT {r}"
`);
const out = execFileSync('lake', ['env', 'lean', lean], { cwd: here, encoding: 'utf8' }); console.log(out.trim()); process.exit(out.includes(`accounts: ${all.length} of ${all.length} the same`) ? 0 : 1);
