/-
Made by awaitproof from wrong/faucet.ts. Don't change it by hand.
`Prog.run`, `Prog.awaitAny` and `Prog.anyOf` stand for code that doesn't touch guarded state: they can give back anything.
-/
import Faucet.World
set_option autoImplicit false
set_option linter.unusedVariables false
namespace Wrong
open Awaitproof

/-- wrong/faucet.ts:1 -/
def DROP : Rat := (60 : Rat)

/-- wrong/faucet.ts:1 -/
def LIMIT : Rat := (100 : Rat)

/-- wrong/faucet.ts:9: one request, of any kind, from anyone -/
def request (o : Options) : P Unit := do
  let _ ← (do
      let v₁ ← given
      if ((v₁ + DROP) > LIMIT) then (Prog.anyOf Err).bind .throw
      else (do
        let _ ← send DROP
        let _ ← add DROP
        .ret Val.undefined) : P Val)
  .ret ()

end Wrong
