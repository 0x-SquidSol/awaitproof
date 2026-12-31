import Awaitproof
/-! What the faucet's surroundings do. The proofs trust this page. -/
open Awaitproof

structure State where
  /-- what `store` has counted -/
  given : Rat
  /-- what has really left the bank -/
  sent : Rat

structure Options where
inductive Val where | undefined
abbrev Err := Unit
abbrev P (α : Type) := Prog State Err α

/-- `o.store.given()` -/
def given : P Rat := .act (fun s => (s, s.given)) .ret

/-- `o.store.add(amount)` -/
def add (amount : Rat) : P Unit := .act (fun s => ({ s with given := s.given + amount }, ())) .ret

/-- `await o.bank.send(to, amount)`: the money leaves the bank, or there is an error. After an error the money may have left or not.
    While this call waits, any other calls can run. -/
def send (amount : Rat) : P Unit :=
  .await (Res Err Unit) (fun s answer s' => s' = { s with sent := s.sent + amount } ∨ (s' = s ∧ ∃ e, answer = .err e))
    fun | .ok a => .ret a | .err e => .throw e
