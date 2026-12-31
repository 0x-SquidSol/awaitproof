// Moves this folder to the newest versions, to see whether the proofs still hold there. It changes the commits in `get-source.ts`,
// `keeper.json` and `records.json`, and for `both` also in `lakefile.toml` and `lake-manifest.json`. `git restore .` goes back.
//   node latest.ts cli|both
import { execFileSync } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const move = process.argv[2]; if (move !== 'cli' && move !== 'both') throw new Error('node latest.ts cli|both');
const at = (f: string) => path.join(import.meta.dirname, f), read = (f: string) => fs.readFileSync(at(f), 'utf8');
const newest = (repo: string) => /^[0-9a-f]{40}/.exec(execFileSync('git', ['ls-remote', `https://github.com/aeyakovenko/${repo}.git`, 'HEAD'], { encoding: 'utf8' }))![0];
/** The commit that this file names, which has to be there. */
const named = (f: string, where: RegExp) => { const m = where.exec(read(f)); if (!m) throw new Error(`${f} names no commit`); return m[1]; };
const change = (f: string, from: string, to: string) => { const text = read(f); if (!text.includes(from)) throw new Error(`${f} doesn't name ${from}`); fs.writeFileSync(at(f), text.replaceAll(from, to)); };
const said = (repo: string, from: string, to: string) => console.log(`- ${repo}: ${from === to ? `still ${to.slice(0, 7)}` : `${to.slice(0, 7)} instead of ${from.slice(0, 7)}, https://github.com/aeyakovenko/${repo}/compare/${from.slice(0, 7)}...${to.slice(0, 7)}`}`);

const cli = named('get-source.ts', /COMMIT = '([0-9a-f]{40})'/), newCli = newest('percolator-cli');
for (const f of ['get-source.ts', 'keeper.json', 'records.json']) change(f, cli, newCli);
said('percolator-cli', cli, newCli);
if (move === 'both') {
  const lean = named('lakefile.toml', /^rev = "([0-9a-f]{40})"/m), newLean = newest('percolator-lean');
  change('lakefile.toml', lean, newLean);
  execFileSync('lake', ['update', 'percolator-lean'], { cwd: import.meta.dirname, stdio: ['ignore', 'ignore', 'inherit'] });
  said('percolator-lean', lean, newLean);
}
