// Follows GUIDE.md in an empty folder: writes the files that it shows, runs what it says, and looks whether the answers are the same.
//   node tool/test/guide.ts
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';

const repo = path.resolve(import.meta.dirname, '../..'), dir = fs.mkdtempSync(path.join(os.tmpdir(), 'guide-')), project = path.join(dir, 'refunds');
const guide = fs.readFileSync(path.join(repo, 'GUIDE.md'), 'utf8').replace(/\r\n/g, '\n'), part = (n: number) => guide.split(/^## /m).find((p) => p.startsWith(`${n}. `)) ?? (() => { throw new Error(`no step ${n}`); })();
const blocks = (n: number, kind: string) => [...part(n).matchAll(/^```(\w*)\n([^]*?)^```$/gm)].filter((m) => m[1] === kind).map((m) => m[2]), only = (n: number, kind: string) => { const b = blocks(n, kind); if (b.length !== 1) throw new Error(`step ${n} has ${b.length} blocks of ${kind || 'plain text'}`); return b[0]; };
let bad = 0; const say = (ok: boolean, what: string) => { if (!ok) bad++; console.log(`${ok ? 'ok ' : 'BAD'} ${what}`); };
const put = (file: string, text: string) => { fs.mkdirSync(path.dirname(path.join(project, file)), { recursive: true }); fs.writeFileSync(path.join(project, file), text); };
/** Step 4, with this copy of awaitproof as the one next to the project. */
function check(): string {
  let out = ''; for (const line of only(4, 'sh').trim().split('\n')) { const [cmd, ...args] = line.replace('../../awaitproof', repo.replace(/\\/g, '/')).split(' '); const r = spawnSync(cmd, args, { cwd: path.join(project, 'proof'), encoding: 'utf8' }); out += (r.stdout ?? '') + (r.stderr ?? ''); }
  return out;
}
try {
  put('tsconfig.json', only(2, 'json')); put('src/refunds.ts', only(2, 'ts'));
  put('proof/settings.json', only(3, 'json')); put('proof/Proof.lean', only(3, 'lean')); put('proof/lean-toolchain', only(3, ''));
  put('proof/lakefile.toml', only(3, 'toml').replace('../../awaitproof', repo.replace(/\\/g, '/')));
  const first = check(); say(first.includes(only(4, 'text').trim()), 'step 4: the first version isn\'t proved'); if (bad) console.log(first);
  put('src/refunds.ts', only(5, 'ts')); put('proof/settings.json', only(5, 'json'));
  const then = check(); say(then.includes(only(5, 'text').trim()) && !/error|sorry/.test(then), 'step 5: the repaired one is'); if (bad) console.log(then);
  // the tables name exactly the calls and the claims that there are
  const tool = fs.readFileSync(path.join(repo, 'tool/overlapping.ts'), 'utf8'), named = new Set([...guide.slice(guide.indexOf('### Say what')).split('\n').filter((l) => l.startsWith('| ')).join('\n').matchAll(/`(\w+)`/g)].map((m) => m[1]));
  const calls = [...tool.slice(tool.indexOf('const LIMIT = {'), tool.indexOf('const WORD')).matchAll(/(\w+): call\(/g)].map((m) => m[1]); for (const c of calls) say(named.has(c), `the guide explains \`${c}\``);
} finally { fs.rmSync(dir, { recursive: true, force: true }); }
process.exit(bad ? 1 : 0);
