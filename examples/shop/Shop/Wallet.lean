/-
Made by awaitproof from src/wallet.ts. Don't change it by hand.
`Prog.run`, `Prog.awaitAny` and `Prog.anyOf` stand for code that doesn't touch guarded state: they can give back anything.
-/
import Awaitproof.ProveClaim
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Wallet
open Awaitproof Awaitproof.Claims Awaitproof.Claims.Balance

/-- What is set once, and stays the same. -/
structure Options where

/-- src/wallet.ts:6: one request, of any kind, from anyone -/
def request (o : Options) : P Unit := do
  let _ ← (do
      let from_ ← Prog.anyOf String
      let to ← Prog.anyOf String
      let amount ← Prog.anyOf Rat
      let _ ← Prog.awaitAny Unit
      let v₁ ← Prog.anyOf Bool
      if (¬ ((amount > (0 : Rat)) ∧ v₁ = true)) then Prog.anyOf Val
      else (do
        let v₃ ← now (balance from_)
        if (v₃ < amount) then Prog.anyOf Val
        else (do
          let _ ← now (takeOut from_ amount)
          let _ ← now (putIn to amount)
          Prog.anyOf Val)) : P Val)
  .ret ()

end Wallet
