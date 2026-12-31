/-
Made by awaitproof from src/gifts.ts. Don't change it by hand.
`Prog.run`, `Prog.awaitAny` and `Prog.anyOf` stand for code that doesn't touch guarded state: they can give back anything.
-/
import Awaitproof.ProveClaim
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Gifts
open Awaitproof Awaitproof.Claims Awaitproof.Claims.Limit

/-- What is set once, and stays the same. -/
structure Options where

/-- src/gifts.ts:5 -/
def LIMIT : Rat := (100 : Rat)

/-- src/gifts.ts:9: one request, of any kind, from anyone -/
def request (o : Options) : P Unit := do
  let _ ← (do
      let person ← Prog.anyOf String
      let amount ← Prog.anyOf Rat
      let v₁ ← Prog.anyOf Bool
      if (¬ ((amount > (0 : Rat)) ∧ v₁ = true)) then Prog.anyOf Val
      else (do
        let v₃ ← later (tryAddFor person amount LIMIT)
        if (¬ (v₃ = true)) then Prog.anyOf Val
        else (do
          let _ ← later (sendFor person amount)
          Prog.anyOf Val)) : P Val)
  .ret ()

end Gifts
