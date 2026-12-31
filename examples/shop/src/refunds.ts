/** Which orders were paid back. `claim` remembers the order, and says whether it is new: an insert that does nothing if the row is there. */
export interface Refunds { claim(order: string): Promise<boolean> }
export interface Bank { refund(order: string, amount: number): Promise<void> }
export interface Orders { priceOf(order: string): Promise<number> }

/** Pays an order back, but never twice. */
export function makeRefunds({ refunds, bank, orders }: { refunds: Refunds; bank: Bank; orders: Orders }) {
  return async (order: string): Promise<string> => {
    const price = await orders.priceOf(order);
    if (!(await refunds.claim(order))) return 'already paid back';
    await bank.refund(order, price);
    return 'paid back';
  };
}
