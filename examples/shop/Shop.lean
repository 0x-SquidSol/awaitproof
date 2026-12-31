import Shop.Gifts
import Shop.Refunds
import Shop.Wallet
open Awaitproof.Claims

/-- `src/gifts.ts` never gives one person more than `LIMIT`. -/
theorem gifts_stay_within_the_limit (o : Gifts.Options) : Limit.NeverMoreThan Gifts.LIMIT (Gifts.request o) := by prove_claim

/-- `src/refunds.ts` never pays an order back twice. -/
theorem refunds_happen_once (o : Refunds.Options) : Once.NeverTwice (Refunds.request o) := by prove_claim

/-- `src/wallet.ts` never lets anybody go below zero. -/
theorem nobody_goes_below_zero (o : Wallet.Options) : Balance.NeverBelowZero (Wallet.request o) := by prove_claim

#print axioms gifts_stay_within_the_limit
#print axioms refunds_happen_once
#print axioms nobody_goes_below_zero
