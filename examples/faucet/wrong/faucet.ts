const LIMIT = 100, DROP = 60;

/** How much was given away so far. */
export interface Store { given(): number; add(amount: number): void }
export interface Bank { send(to: string, amount: number): Promise<void> }

/** The same faucet, but it counts after it has sent. While one call waits for the bank, another one still sees the old number. */
export function makeFaucet(o: { store: Store; bank: Bank }) {
  return async (to: string): Promise<void> => {
    if (o.store.given() + DROP > LIMIT) throw new Error('the faucet is empty');
    await o.bank.send(to, DROP);
    o.store.add(DROP);
  };
}
