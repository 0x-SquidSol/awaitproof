/** How much each person was given so far. `reserve` counts `amount` only if that stays within `limit`, and says whether it did: one statement in the database. */
export interface Budget { reserve(person: string, amount: number, limit: number): Promise<boolean> }
export interface Bank { send(person: string, amount: number): Promise<void> }

const LIMIT = 100;

/** Gives money away, but never more than LIMIT to one person. */
export function makeGifts({ budget, bank }: { budget: Budget; bank: Bank }) {
  return async (person: string, amount: number): Promise<string> => {
    if (!(amount > 0)) return 'ask for more than nothing';
    if (!(await budget.reserve(person, amount, LIMIT))) return 'that is too much';
    await bank.send(person, amount);
    return 'sent';
  };
}
