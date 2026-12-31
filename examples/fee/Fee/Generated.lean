/-
Made by awaitproof from src/fee.ts, examples/fee. Don't change it by hand.
-/
import Awaitproof.Big
import Awaitproof.Js
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Fee
open Awaitproof

/-- src/fee.ts:2 -/
def fee (amount : Int) : Option Int := do
  let v₁ ← Big.div ((amount * (3 : Int)) + (999 : Int)) (1000 : Int)
  some v₁

end Fee
