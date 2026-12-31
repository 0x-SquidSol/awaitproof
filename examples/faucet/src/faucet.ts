const LIMIT = 100, DROP = 60;

/** How much was given away so far. */
export interface Store { given(): number; add(amount: number): void }
export interface Bank { send(to: string, amount: number): Promise<void> }

/** A faucet that never gives away more than LIMIT. */
export function makeFaucet(o: { store: Store; bank: Bank }) {
  return async (to: string): Promise<void> => {
    if (o.store.given() + DROP > LIMIT) throw new Error('the faucet is empty');
    o.store.add(DROP);
    await o.bank.send(to, DROP);
  };
}
