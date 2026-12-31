/** 0.3% of the amount, rounded up. */
export function fee(amount: bigint): bigint {
  return (amount * 3n + 999n) / 1000n;
}
