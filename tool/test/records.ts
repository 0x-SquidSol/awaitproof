// What `tool/records.ts` makes of tables and bytes: small files, run in Node and in Lean, that have to agree, and files that it has
// to refuse.
//   node tool/test/records.ts
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { pathToFileURL } from 'node:url';
import { Refused } from '../formulas.ts';
import { records } from '../records.ts';
import { HEAD, KEY, REFUSED, SAME, inputs, type Fields } from './small.ts';

const lean = path.join(import.meta.dirname, '../../lean'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), config = path.join(dir, 'c.json');
execFileSync('lake', ['build'], { cwd: lean, stdio: 'ignore' }); // what the tests import
fs.writeFileSync(path.join(dir, 'k.ts'), KEY);
const translate = (text: string, as: string, gives = 'R', lists = {}) => {
  fs.writeFileSync(path.join(dir, as), text);
  fs.writeFileSync(config, JSON.stringify({ root: '.', file: as, functions: { f: { gives, lists } }, namespace: 'T', out: 'a.lean', imports: [], made: { class: 'Key', lean: 'ByteArray' }, from: 'a test', modules: { './k.ts': 'k.ts' } })); return records(config).lean;
};

let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const showJs = (o: any, fields: Fields, list?: Fields): string => [...Object.entries(fields).map(([k, t]) => (t === 'ByteArray' ? [...o[k].b].join('.') : String(o[k]))), ...(list ? o.l.map((x: any) => `[${showJs(x, list)}]`) : [])].join(' ');
const fieldsOf = (o: any) => Object.keys(o).sort().join();
const showLean = (v: string, fields: Fields) => Object.entries(fields).map(([k, t]) => (t === 'ByteArray' ? `".".intercalate (${v}.${k}.data.toList.map toString)` : `toString ${v}.${k}`)).join(', ');
try {
  const parts: string[] = [], want: string[] = [];
  for (const [i, [name, text, fields, list]] of SAME.entries()) {
    let t: string; try { t = translate(HEAD + text, `a${i}.ts`, `R${i}`, list ? { l: `E${i}` } : {}); } catch (e) { if (!(e instanceof Refused)) throw e; want.push(''); say(false, `${name}: it was refused: ${e.message}`); continue; }
    const js = await import(pathToFileURL(path.join(dir, `a${i}.ts`)).href), keys = fieldsOf(list ? { ...fields, l: 0 } : fields);
    want.push(inputs.map((b) => { let o; try { o = js.f(Buffer.from(b)); } catch { return 'throws'; } return fieldsOf(o) === keys ? showJs(o, fields, list) : 'other fields'; }).join(';'));
    const struct = (n: string, f: Fields, l = '') => `structure ${n} where\n${Object.entries(f).map(([k, t]) => `  ${k} : ${t}\n`).join('')}${l}\n`;
    parts.push((list ? struct(`E${i}`, list) : '') + struct(`R${i}`, fields, list ? `  l : List E${i}\n` : '') + t.replace(/^import .*$/gm, '').replace(/^(namespace|end) T$/gm, `$1 T${i}`)
      + `\n#eval IO.println ("case ${i} " ++ ";".intercalate (inputs.map fun b => match T${i}.f key b with | none => "throws" | some r => " ".intercalate ([${showLean('r', fields)}]${list ? ` ++ r.l.map fun e => "[" ++ " ".intercalate [${showLean('e', list)}] ++ "]"` : ''})))`);
  }
  // a number is a `Nat` in Lean, so in a field of another kind, where it would wrap, it is an error
  const wraps = path.join(dir, 'Wraps.lean'); fs.writeFileSync(wraps, translate("export const f = (d: Buffer) => ({ x: 300 });", 'w.ts').replace('import Awaitproof.Bytes', 'import Awaitproof.Bytes\nstructure R where\n  x : UInt8'));
  let wrapped = ''; try { execFileSync('lake', ['env', 'lean', wraps], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { wrapped = e.stdout; } say(/type mismatch|Type mismatch/.test(wrapped), 'a number in a field that is too small is an error in Lean');
  const at = path.join(dir, 'All.lean'); fs.writeFileSync(at, `import Awaitproof\nopen Awaitproof\ndef key (b : ByteArray) : Option ByteArray := if b.size = 2 then some b else none\ndef inputs : List ByteArray := [${inputs.map((b) => `⟨#[${b}]⟩`).join(', ')}]\n` + parts.join('\n'));
  let out = ''; try { out = execFileSync('lake', ['env', 'lean', at], { cwd: lean, encoding: 'utf8' }); } catch (e: any) { out = e.stdout; console.log(out.slice(0, 1500)); }
  SAME.forEach(([name], i) => { if (!want[i]) return; const got = out.split('\n').find((x) => x.startsWith(`case ${i} `))?.trimEnd().slice(`case ${i} `.length), n = new Set(want[i].split(';')).size; say(got === want[i] && n > 1, `the same in Node and Lean: ${name}${got === want[i] ? ` (${n} different answers)` : `\n    Node ${want[i]}\n    Lean ${got}`}`); });
  for (const [name, text, why, lists] of REFUSED) { try { translate(HEAD + text, 'r.ts', 'R', lists); say(false, `refused: ${name}: it was translated`); } catch (e) { if (!(e instanceof Refused)) { say(false, `refused: ${name}: it crashed: ${e}`); continue; } say(why.test(e.message), `refused: ${name}: ${e.message.split('\n')[0]}`); } }
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
console.log(bad ? `${bad} wrong` : `all ${SAME.length + REFUSED.length + 1} as they should be`); process.exit(bad ? 1 : 0);
