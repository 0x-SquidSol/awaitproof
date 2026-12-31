// Runs Lean on a page of its own, for the tests that change the TypeScript, and says all that went wrong and where.
// Not every error means that a proof doesn't hold. A name that is gone, a page that can't be read and a search that was given up say
// nothing about it. They are told apart here, and `lean-errors.ts` tests that. What is left is a step of the proof that doesn't work any
// more. That alone doesn't show that the claim is wrong, so the tests also see to it that a wrong change gives another answer in Node.
//   LEAN_JOBS=1 node test/break.ts          how many Leans may run at once. It is 3 if nothing is said
import { execFile } from 'node:child_process';
import fs from 'node:fs';
import path from 'node:path';

const here = path.join(import.meta.dirname, '..'), JOBS = Number(process.env.LEAN_JOBS || 3);
if (!Number.isInteger(JOBS) || JOBS < 1) throw new Error(`LEAN_JOBS has to be a whole number from 1 on, not ${process.env.LEAN_JOBS}`);

/** An error: in which declaration, whether that is a theorem, and whether it is a step of a proof that doesn't work. */
export type Wrong = { at: string; theorem: boolean; fails: boolean; said: string };
/** All errors, and the theorems that stand on nothing but the usual axioms. */
export type Page = { wrong: Wrong[]; clean: string[] };

const DECLARES = /^(?:@\[[^\]]*\] )?(?:private |noncomputable )*(theorem|def|abbrev|structure|instance|loaded|#print) ?(\S*)/;
const GAVE_UP = /unknown (identifier|constant)|maximum (number of heartbeats|recursion depth)|\(deterministic\) timeout/i; // also inside of another error
const FAILS = /^(unsolved goals|Tactic `\w+` failed|Tactic `decide` proved that the proposition|omega could not prove the goal|`?simp(_all)?`? made no progress|Type mismatch|\(kernel\) .*type mismatch)/;
const IDLE = /^No goals to be solved/; // a step that has nothing to do any more, because of what failed before it. Alone it isn't a failure: without that step the proof might hold

let running = 0; const waiting: (() => void)[] = [];
async function inTurn<T>(work: () => Promise<T>): Promise<T> {
  if (running < JOBS) running++; else await new Promise<void>((go) => waiting.push(go));
  try { return await work(); } finally { const next = waiting.shift(); if (next) next(); else running--; }
}

export const lean = (text: string, heartbeats?: number): Promise<Page> => inTurn(async () => {
  const dir = fs.mkdtempSync(path.join(here, '.break-')), at = path.join(dir, 'Case.lean'), more = heartbeats ? [`-DmaxHeartbeats=${heartbeats}`] : [];
  try {
    fs.writeFileSync(at, text);
    const { code, out } = await new Promise<{ code: unknown; out: string }>((go) => execFile('lake', ['env', 'lean', '--json', ...more, at], { cwd: here, timeout: 600_000, maxBuffer: 1e8 }, (e, a, b) => go({ code: e ? e.code : 0, out: a + b })));
    const lines = text.split('\n'), said = out.split('\n').filter((l) => l.startsWith('{"')).map((l) => JSON.parse(l) as { severity: string; data: string; pos: { line: number } });
    const wrong = said.filter((m) => m.severity === 'error').map((m): Wrong => {
      const [, kind, name = ''] = lines.slice(0, m.pos.line).map((l) => DECLARES.exec(l)).findLast((x) => x) ?? [];
      return { at: name, theorem: kind === 'theorem', fails: FAILS.test(m.data) && !GAVE_UP.test(m.data), said: m.data.split('\n')[0] };
    });
    const counts = wrong.filter((w) => !(IDLE.test(w.said) && wrong.some((o) => o.at === w.at && o.fails)));
    // Lean ends with 1 if there are errors. With anything else it didn't get to the end
    if (code !== (wrong.length ? 1 : 0)) counts.push({ at: '', theorem: false, fails: false, said: `Lean itself failed (${code}): ${out.slice(-300)}` });
    return { wrong: counts, clean: said.flatMap((m) => /^'PercolatorTs\.(\w+)' depends on axioms: \[(?:propext|Classical\.choice|Quot\.sound|[,\s])*\]/.exec(m.data)?.[1] ?? []) };
  } finally { fs.rmSync(dir, { recursive: true, force: true }); }
});

/** Whether this page lost its proof as it should: in each of these places, and nothing went wrong that isn't a step of a proof. */
export function judge({ wrong, clean }: Page, theorems: string[], loses?: string[]): { ok: boolean; said: string } {
  const other = wrong.find((w) => !w.fails || !(w.theorem || loses?.includes(w.at))); if (other) return { ok: false, said: `another error at ${other.at || 'no declaration'}: ${other.said}` };
  if (wrong.length) { const lost = [...new Set(wrong.map((w) => w.at))]; return { ok: !!loses?.length && loses.every((t) => lost.includes(t)), said: `no proof: ${lost.join(', ')}: ${wrong[0].said.slice(0, 90)}` }; }
  return theorems.every((t) => clean.includes(t)) ? { ok: !loses, said: 'proved' } : { ok: false, said: 'proved, but with other axioms' };
}

/** Goes through all of them. How many Leans run at once is `lean`'s business. */
export async function all<T extends { name: string; want: string }>(jobs: T[], run: (job: T) => Promise<{ ok: boolean; said: string }>): Promise<never> {
  const only = process.argv[2] ?? '', mine = jobs.filter((j) => j.name.includes(only)), left = [...mine]; let good = 0;
  await Promise.all(Array.from({ length: JOBS }, async () => { for (let j = left.shift(); j; j = left.shift()) { const t = Date.now(), r = await run(j); if (r.ok) good++; console.log(`${r.ok ? 'ok ' : 'BAD'} (${j.want}) ${j.name}: ${r.said} [${Math.round((Date.now() - t) / 1000)} s]`); } }));
  console.log(`${good} of ${mine.length} as they should be`); process.exit(good === mine.length && good > 0 ? 0 : 1);
}
