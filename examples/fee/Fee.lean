import Fee.Generated
open Awaitproof

/-- For every amount above 0, `fee` answers: with at least 1, and never with more than the amount. -/
theorem fee_is_fair (amount : Int) (paid : 0 < amount) :
    ∃ fee, Fee.fee amount = some fee ∧ 1 ≤ fee ∧ fee ≤ amount := by
  refine ⟨(amount * 3 + 999) / 1000, ?_, by omega, by omega⟩
  simp [Fee.fee, Big.div, Int.tdiv_eq_ediv_of_nonneg (show 0 ≤ amount * 3 + 999 by omega)]

#print axioms fee_is_fair
