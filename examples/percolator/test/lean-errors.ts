// The other tests count a proof as lost only if a step of it doesn't work. Is that so? Here are pages with one error each, of every kind.
//   node test/lean-errors.ts          (a few seconds)
import { judge, lean } from './lean.ts';

const T = 'theorem t (a b : Nat) : ', LOOP = 'theorem t (f : Nat → Nat) (h : ∀ n, f n = f (n + 1)) : f 0 = 1 := by simp [h]';
const PAGES: [name: string, page: string, lost: boolean, loses?: string[], heartbeats?: number][] = [
  ['a goal that is left', T + 'a + b = a := by\n  simp only [Nat.add_comm]', true],
  ['a false sum', T + 'a + b = a := by omega', true],
  ['not the same', T + 'a + b = a := by rfl', true],
  ['an example that is false', 'theorem t : 2 + 2 = 5 := by decide', true],
  ['another type', T + 'a + b = a := Nat.add_comm a b', true],
  ['nothing to rewrite', T + 'a + b = a := by rw [Nat.mul_comm]', true],
  ['nothing to simplify', 'theorem t (p q : Prop) (h : p) : q := by simp_all only [Nat.add_zero]', true],
  ['a step too many', T + 'a + b = b + a := by\n  omega\n  omega', false],
  ['a step too many after a failure', T + 'a + b = a ∧ a + b = b + a := by\n  constructor\n  · omega\n  · omega\n    omega', true],
  ['a step too many, and a failure in another theorem', 'theorem u : 1 = 1 := by\n  rfl\n  rfl\n' + T + 'a + b = a := by omega', false],
  ['in another theorem', T + 'a + b = a := by omega', false, ['u']],
  ['in one of two theorems', T + 'a + b = a := by omega', false, ['t', 'u']],
  ['in no theorem', 'def t (a b : Nat) : a + b = a := by omega', false, ['u']],
  ['a name that is gone', T + 'a + b = b + a := by simp [gone]', false],
  ['a name that is gone in what is claimed', 'theorem t : Gone.x = 1 := by rfl', false],
  ['a name that is gone, and a proof that fails', 'theorem u : 1 = 1 := by exact gone\n' + T + 'a + b = a := by omega', false],
  ['a page that can\'t be read', T + 'a + b = b + := by omega', false],
  ['a module that isn\'t there', 'import Gone\n' + T + 'a + b = a := by omega', false],
  ['given up', 'set_option maxRecDepth 100000 in\n' + LOOP, false, ['t'], 100],
  ['too deep, inside of a tactic', LOOP, false],
  ['a proof that holds', T + 'a + b = b + a := by omega', false],
];
const said = await Promise.all(PAGES.map(async ([name, page, lost, loses = ['t'], beats]) => {
  const p = await lean(page + '\n', beats), r = judge(p, [], loses), ok = r.ok === lost && (name === 'a proof that holds') === !p.wrong.length;
  console.log(`${ok ? 'ok ' : 'BAD'} ${name}: ${r.said}`); return ok;
}));
console.log(`${said.filter(Boolean).length} of ${said.length} as they should be`); process.exit(said.every(Boolean) ? 0 : 1);
