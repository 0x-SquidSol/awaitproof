/-
Made by awaitproof from src/refunds.ts. Don't change it by hand.
`Prog.run`, `Prog.awaitAny` and `Prog.anyOf` stand for code that doesn't touch guarded state: they can give back anything.
-/
import Awaitproof.ProveClaim
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Refunds
open Awaitproof Awaitproof.Claims Awaitproof.Claims.Once

/-- What is set once, and stays the same. -/
structure Options where

/-- src/refunds.ts:8: one request, of any kind, from anyone -/
def request (o : Options) : P Unit := do
  let _ ← (do
      let order ← Prog.anyOf String
      let _ ← Prog.awaitAny Unit
      let v₂ ← later (take order)
      if (¬ (v₂ = true)) then Prog.anyOf Val
      else (do
        let _ ← later (pay order)
        Prog.anyOf Val) : P Val)
  .ret ()

end Refunds
