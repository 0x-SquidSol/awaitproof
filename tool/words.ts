// The ready-made claims, and what their calls do, in plain words. `lean/Awaitproof/Claims.lean` says the same in Lean.
type Role = { does: string; told: string[] };
const KEY = 'who or what it is counted for', AMOUNT = 'the amount', LIMIT = 'the limit', ID = 'what tells one from another, such as the order number', WHOSE = 'whose balance it is';

const COUNTS: Record<string, Role> = {
  count: { does: 'says how much was counted so far', told: [] },
  add: { does: 'counts more, whatever the limit is', told: [AMOUNT] },
  tryAdd: { does: 'counts more only if that stays within the limit, and answers whether it did, all in one step', told: [AMOUNT, LIMIT] },
  send: { does: 'sends it out: this is what has to stay within the limit', told: [AMOUNT] },
};
export const ROLES: Record<string, Record<string, Role>> = {
  limit: { ...COUNTS, ...Object.fromEntries(Object.entries(COUNTS).map(([name, r]) => [`${name}For`, { does: r.does, told: [KEY, ...r.told] }])) },
  once: {
    has: { does: 'answers whether it is remembered', told: [ID] },
    mark: { does: 'remembers it, whether it was there or not', told: [ID] },
    take: { does: 'remembers it, and answers whether it was new, all in one step', told: [ID] },
    release: { does: 'forgets it', told: [ID] },
    pay: { does: 'pays, sends or uses it: this must not happen twice', told: [ID] },
  },
  balance: {
    balance: { does: 'says how much there is', told: [WHOSE] },
    putIn: { does: 'adds to a balance', told: [WHOSE, AMOUNT] },
    takeOut: { does: 'takes away, whether there is enough or not', told: [WHOSE, AMOUNT] },
    tryTakeOut: { does: 'takes away only if there is enough, and answers whether it did, all in one step', told: [WHOSE, AMOUNT] },
  },
};

/** What a proof says. */
export function says(p: { claim?: string; limit?: string | number; effects: Record<string, string> }): string {
  if (p.claim === 'once') return 'Nothing is paid, sent or used twice';
  if (p.claim === 'balance') return 'No balance goes below zero';
  return `Never more than ${typeof p.limit === 'number' ? p.limit : `\`${p.limit}\``} leaves${Object.values(p.effects).some((e) => e.endsWith('For')) ? ', for each one it is counted for' : ' in all'}`;
}
/** Calls that look, and calls that change something after that. If there is an `await` in between, another request can come in. */
export const TWO_STEPS: Record<string, [looks: string, changes: string][]> = { limit: [['count', 'add'], ['countFor', 'addFor']], once: [['has', 'mark']], balance: [['balance', 'takeOut']] };
