// Runs the proofs that `awaitproof.json` names, and says what came out. All the Lean files are made here, so nobody has to write one.
import { spawn } from 'node:child_process';
import { createHash } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { CLAIMS, type Config, type Given, parse, Refused, translate } from './overlapping.ts';

export const FILE = 'awaitproof.json';
/** One proof in `awaitproof.json`. */
export type Proof = Required<Pick<Given, 'entry' | 'effects'>> & Partial<Pick<Config, 'claim' | 'limit' | 'effectArgs' | 'harmless' | 'ignoreFiles' | 'files' | 'wholeProgram'>>;
const KNOWN = ['claim', 'limit', 'entry', 'effects', 'effectArgs', 'harmless', 'ignoreFiles', 'files', 'wholeProgram'];
/** `proved`: Lean checked the proof. `open`: there is none, and `after` are the calls after which it was lost, or none if that was at the start. `refused`: the tool can't read the
 *  code or the settings. `failed`: something else went wrong, so nothing is known: with Lean, or with the tool itself. */
export type Result = { name: string; proof: Proof } & ({ is: 'proved'; inMemory: string[] } | { is: 'open'; after: { call: string; at: string }[] } | { is: 'refused'; why: string } | { is: 'failed'; of: 'Lean' | 'awaitproof'; why: string });
/** Something that the person has to do before anything can be checked. */
export class NotReady extends Error {}
/** An error that the tool didn't expect: what it is, and where that was in the code of the tool, without the folders of this computer. */
export const unexpected = (e: unknown): string => (e instanceof Error ? [`${e.name}: ${e.message}`, ...(e.stack ?? '').split('\n').filter((l) => /^\s+at /.test(l)).slice(0, 6).map((l) => `  ${l.trim().replace(/(at |\()(?:file:\/\/|[A-Za-z]:|\/).*[\\/]/, '$1')}`)].join('\n') : String(e));

/** The proofs that stand in the settings of this project. */
export function read(project: string): Map<string, Proof> {
  let all: any; const file = path.join(project, FILE), bad = (what: string): never => { throw new NotReady(`${FILE}: ${what}`); };
  try { all = parse(fs.readFileSync(file, 'utf8').replace(/^\uFEFF/, '')); } catch (e) { return bad((e as Error).message); }
  if (!all?.proofs || typeof all.proofs !== 'object' || Array.isArray(all.proofs) || !Object.keys(all.proofs).length) return bad('"proofs" has to name at least one proof');
  for (const k of Object.keys(all)) if (k !== 'proofs') bad(`there is no setting "${k}", only "proofs"`);
  return new Map(Object.entries(all.proofs));
}

/** What is wrong with the settings of one proof. The translator looks at the rest. */
function wrong(p: any): string | undefined {
  const texts = (x: unknown) => Array.isArray(x) && x.every((t) => typeof t === 'string'), record = (x: unknown, ok: (v: unknown) => boolean) => !!x && typeof x === 'object' && !Array.isArray(x) && Object.values(x).every(ok);
  if (!p || typeof p !== 'object' || Array.isArray(p)) return 'this has to be {"claim": …, "entry": …, "effects": …}';
  for (const k of Object.keys(p)) if (!KNOWN.includes(k)) return `there is no setting "${k}", only ${KNOWN.join(', ')}`;
  if (typeof p.claim !== 'string') return `"claim" has to be one of ${Object.keys(CLAIMS).join(', ')}`;
  if (!record(p.entry, (x) => typeof x === 'string')) return '"entry" has to say the file and the function, such as {"file": "src/refunds.ts", "function": "makeRefunds"}, or the route, such as {"file": "src/app.ts", "route": "POST /refund"}';
  for (const k of Object.keys(p.entry)) if (!['file', 'function', 'route'].includes(k)) return `there is no setting "${k}" in "entry", only file, function and route`;
  if (!record(p.effects, (x) => typeof x === 'string')) return '"effects" has to say which calls matter, such as {"bank.refund": "pay"}';
  if (p.effectArgs !== undefined && !record(p.effectArgs, (x) => Array.isArray(x) && x.every((n) => Number.isInteger(n) && n >= 0))) return '"effectArgs" has to say which arguments count, from 0, such as {"bank.refund": [1]}';
  for (const k of ['harmless', 'ignoreFiles', 'files', 'wholeProgram']) if (p[k] !== undefined && !texts(p[k])) return `"${k}" has to be a list of texts`;
  if (p.claim === 'limit' && p.limit === undefined) return '"limit" has to say what the limit is: the name of a constant or a parameter, such as "LIMIT", or a number';
  if (p.claim !== 'limit' && p.limit !== undefined) return `"limit" is only for the claim "limit", and this is "${p.claim}"`;
  return undefined;
}

type Ran = { code: number | null; out: string };
/** Runs a program without a shell. `undefined`: there is no such program. */
const run = (cmd: string, args: string[], cwd: string): Promise<Ran | undefined> => new Promise((done, fail) => {
  const p = spawn(cmd, args, { cwd, stdio: ['ignore', 'pipe', 'pipe'], windowsHide: true }); let out = ''; p.stdout.setEncoding('utf8').on('data', (t) => { out += t; }); p.stderr.setEncoding('utf8').on('data', (t) => { out += t; });
  p.on('error', (e: NodeJS.ErrnoException) => (e.code === 'ENOENT' ? done(undefined) : fail(e))); p.on('close', (code) => done({ code, out }));
});

const INSTALL = process.platform === 'win32'
  ? '    curl.exe -O --location https://elan.lean-lang.org/elan-init.ps1\n    powershell -ExecutionPolicy Bypass -f elan-init.ps1\n    del elan-init.ps1'
  : '    curl https://elan.lean-lang.org/elan-init.sh -sSf | sh';
/** `lake`, which comes with Lean. Right after it was installed, a terminal doesn't know it yet. */
async function findLake(at: string): Promise<string> {
  const own = path.join(process.env.ELAN_HOME ?? path.join(os.homedir(), '.elan'), 'bin', process.platform === 'win32' ? 'lake.exe' : 'lake');
  for (const lake of ['lake', own]) { const r = await run(lake, ['--version'], at); if (r?.code === 0) return lake; if (r) throw new NotReady(`Lean doesn't start:\n${r.out.trim()}`); }
  throw new NotReady(`awaitproof needs Lean, which checks the proofs. It is free, and this gets it:\n\n${INSTALL}\n\nThen run this again. More about it: https://github.com/leanprover/elan`);
}

/** Where the Lean side of awaitproof is kept, ready to use. Each version of it is built once, for all projects of this person. */
export async function prepare(say: (text: string) => void): Promise<{ lake: string; lean: string }> {
  const from = path.join(import.meta.dirname, '../lean'), files = ['lakefile.toml', 'lake-manifest.json', 'lean-toolchain', 'Awaitproof.lean', ...fs.readdirSync(path.join(from, 'Awaitproof')).sort().map((f) => `Awaitproof/${f}`)];
  const hash = createHash('sha256'); for (const f of files) hash.update(`${f}\0${fs.readFileSync(path.join(from, f), 'utf8').replace(/\r\n/g, '\n')}\0`);
  const base = process.env.AWAITPROOF_CACHE ?? (process.platform === 'win32' ? path.join(process.env.LOCALAPPDATA ?? path.join(os.homedir(), 'AppData/Local'), 'awaitproof') : path.join(process.env.XDG_CACHE_HOME ?? path.join(os.homedir(), '.cache'), 'awaitproof'));
  const lean = path.join(base, hash.digest('hex').slice(0, 16)); if (fs.existsSync(lean)) return { lake: await findLake(lean), lean };
  // Made under another name first, so that a half-made one is never used, also if two of these run at the same time.
  fs.mkdirSync(base, { recursive: true }); const made = fs.mkdtempSync(path.join(base, 'new-'));
  try {
    for (const f of files) { fs.mkdirSync(path.dirname(path.join(made, f)), { recursive: true }); fs.copyFileSync(path.join(from, f), path.join(made, f)); }
    say('Getting Lean ready. This happens once, and can take a few minutes.');
    const lake = await findLake(made), build = () => run(lake, ['build', 'Awaitproof.ProveClaim'], made); let r = await build();
    for (let i = 0; i < 3 && r?.code !== 0 && /permission denied|access is denied|resource busy/i.test(r?.out ?? ''); i++) { await new Promise((r) => setTimeout(r, 1000)); r = await build(); } // the same as below, for a file that Lean writes
    if (r?.code !== 0) throw new NotReady(`Lean couldn't build its side of awaitproof:\n${r?.out.trim()}`);
    for (let i = 0; ; i++) try { fs.renameSync(made, lean); break; } catch (e) { if (fs.existsSync(lean)) break; if (i === 20) throw e; await new Promise((r) => setTimeout(r, 250)); } // on Windows, a virus scanner can still hold a new file
    return { lake, lean };
  } finally { try { fs.rmSync(made, { recursive: true, force: true, maxRetries: 5 }); } catch { /* still held: nobody uses what is left, and what went wrong is said above */ } }
}

/** Checks one proof. `keep`: a folder that gets the Lean file, for whoever wants to read it. */
async function one(project: string, name: string, proof: Proof, tools: () => Promise<{ lake: string; lean: string }>, dir: string, keep?: string): Promise<Result> {
  const no = wrong(proof); if (no) return { name, proof, is: 'refused', why: `${FILE}, "${name}": ${no}` };
  let text: string, places: { call: string; at: string }[], inMemory: string[]; try { const t = translate(path.join(project, FILE), undefined, proof); places = t.places; inMemory = t.inMemory; text = `${t.lean}\n${t.theorem}\n\n#print axioms holds\n`; } catch (e) { if (!(e instanceof Refused)) throw e; return { name, proof, is: 'refused', why: e.message.replace(`${FILE}: `, `${FILE}, "${name}": `) }; }
  const file = path.join(dir, `${createHash('sha256').update(name).digest('hex').slice(0, 16)}.lean`); fs.writeFileSync(file, text);
  if (keep) { fs.mkdirSync(keep, { recursive: true }); fs.writeFileSync(path.join(keep, `${name.replace(/[^\w-]+/g, '-')}.lean`), text); }
  const { lake, lean } = await tools(), r = await run(lake, ['env', 'lean', file], lean), out = r?.out ?? '';
  const lost = /This claim isn't proved\. (?:After `(\w+)`|At the start), it may not hold/.exec(out); if (lost && r?.code === 1) return { name, proof, is: 'open', after: places.filter((x) => proof.effects[x.call] === lost[1]) };
  // Only if Lean says that there is a proof, and that nothing was taken for granted in it but the three axioms that all of Lean has.
  const used = /^'holds' depends on axioms: \[([^\]]*)\]/m.exec(out)?.[1]?.split(',').map((a) => a.trim());
  if (r?.code === 0 && used?.every((a) => ['propext', 'Classical.choice', 'Quot.sound'].includes(a))) return { name, proof, is: 'proved', inMemory };
  return { name, proof, is: 'failed', of: 'Lean', why: out.replaceAll(file, `${name}.lean`).trim() || `Lean stopped with ${r?.code}` };
}

/** Checks all of these, a few at the same time, and tells `done` about each one as soon as it is known. */
export async function check(project: string, proofs: ReadonlyMap<string, Proof>, say: (text: string) => void, done: (r: Result) => void, keep?: string): Promise<Result[]> {
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'awaitproof-')), all: Result[] = [], left = [...proofs]; let ready: Promise<{ lake: string; lean: string }> | undefined;
  const work = async () => { for (let next; (next = left.shift());) { 
    // An error that nobody expected is about this proof only: the others still get their answer.
    const [name, proof] = next, r = await one(project, name, proof, () => (ready ??= prepare(say)), dir, keep).catch((e): Result => { if (e instanceof NotReady) throw e; return { name, proof, is: 'failed', of: 'awaitproof', why: unexpected(e) }; }); all.push(r); done(r);
  } };
  try { await Promise.all(Array.from({ length: Math.max(1, Math.min(3, Math.floor(os.availableParallelism() / 4))) }, work)); } finally { fs.rmSync(dir, { recursive: true, force: true }); }
  return all;
}
