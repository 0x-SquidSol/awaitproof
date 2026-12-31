/** What each person has, in memory. */
export interface Balances { of(person: string): number; add(person: string, amount: number): void; subtract(person: string, amount: number): void }

/** Moves money from one person to another. Nobody can go below zero. */
export function makeWallet({ balances, log }: { balances: Balances; log: (text: string) => Promise<void> }) {
  return async (from: string, to: string, amount: number): Promise<string> => {
    await log(`${from} pays ${to}`);
    if (!(amount > 0)) return 'pay more than nothing';
    if (balances.of(from) < amount) return 'not enough';
    balances.subtract(from, amount);
    balances.add(to, amount);
    return 'paid';
  };
}
