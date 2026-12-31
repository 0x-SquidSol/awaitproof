import Awaitproof.Core

/-!
# Ready-made claims

Three rules that many programs have to keep, for any number of requests at once:

* `Limit`: never more than a limit leaves, also for each person or each day.
* `Once`: nothing is paid twice.
* `Balance`: no balance goes below zero.

Each says what the calls to your store and your bank do, and what the claim is. `by prove_claim` proves it, if the code is right and simple
enough. In the settings, `"claim": "limit"` picks one. **What stands here about the calls is an assumption about your store and your bank.**
-/
set_option autoImplicit false
namespace Awaitproof.Claims

/-! ## What the claims share -/

/-- A value that isn't followed. -/
inductive Val where
  | undefined
  | other (truthy : Bool) (which : Nat)
  deriving DecidableEq
def Val.truthy : Val → Bool
  | undefined => false
  | other b _ => b
/-- An error. Which one isn't followed. -/
abbrev Err := Unit

section
variable {S α : Type}
/-- A call that answers at once, such as one to a `Map` in memory. It does everything or nothing. It can throw, and then it may have done it or not. -/
def now (f : S → S × α) : Prog S Err α :=
  .any (Option Bool) (fun _ => True) fun
    | none => .act f .ret
    | some true => .act f fun _ => .throw ()
    | some false => .throw ()
/-- A call that is waited for, such as one to a database. It does everything in one go, or nothing, at some moment while it is waited for.
    It can fail, and then it may have done it or not. While it is waited for, any other requests can run. -/
def later (f : S → S × α) : Prog S Err α := Prog.tick.bind fun _ => (now f).join
end

/-! ## `Limit`: never more than a limit leaves

`count`, `add` and `tryAdd` are the calls to what counts, and `send` is what must not pass the limit. With `For`, there is a count for each
key, such as a person, a day or both in one text, and the claim is about each of them. -/
namespace Limit
structure State where
  /-- what the store has counted, for each key -/
  counted : String → Rat
  /-- what has really left, for each key -/
  sent : String → Rat
abbrev P (α : Type) := Prog State Err α
def start : State := ⟨fun _ => 0, fun _ => 0⟩

/-- how much was counted so far -/
def countFor (key : String) (s : State) : State × Rat := (s, s.counted key)
/-- count `n` more. With a negative `n`, it gives back. -/
def addFor (key : String) (n : Rat) (s : State) : State × Unit := ({ s with counted := fun k => if k = key then s.counted k + n else s.counted k }, ())
/-- count `n` more if that stays within `limit`, and say whether it did, all in one go -/
def tryAddFor (key : String) (n limit : Rat) (s : State) : State × Bool :=
  if s.counted key + n ≤ limit then ((addFor key n s).1, true) else (s, false)
/-- `n` leaves -/
def sendFor (key : String) (n : Rat) (s : State) : State × Unit := ({ s with sent := fun k => if k = key then s.sent k + n else s.sent k }, ())
/-! The same, for one count in all. -/
def count := countFor ""
def add := addFor ""
def tryAdd := tryAddFor ""
def send := sendFor ""

/-- **The claim.** Whatever requests come, in any order and at the same time, and however they end: for each key, never more than `limit` has left. -/
def NeverMoreThan (limit : Rat) (request : P Unit) : Prop :=
  0 ≤ limit → ∀ w, Reach request ⟨start, []⟩ w → ∀ key, w.state.sent key ≤ limit
end Limit

/-! ## `Once`: nothing is paid twice

`has`, `mark`, `take` and `release` are the calls to what remembers which ones are done, and `pay` is what must not happen twice. -/
namespace Once
structure State where
  /-- which ones the store remembers -/
  taken : String → Bool
  /-- how often each was really paid -/
  paid : String → Rat
abbrev P (α : Type) := Prog State Err α
def start : State := ⟨fun _ => false, fun _ => 0⟩

/-- whether the store remembers `id` -/
def has (id : String) (s : State) : State × Bool := (s, s.taken id)
/-- remember `id`, also if it was there -/
def mark (id : String) (s : State) : State × Unit := ({ s with taken := fun k => if k = id then true else s.taken k }, ())
/-- remember `id`, and say whether it is new, all in one go -/
def take (id : String) (s : State) : State × Bool := if s.taken id = true then (s, false) else ((mark id s).1, true)
/-- forget `id` -/
def release (id : String) (s : State) : State × Unit := ({ s with taken := fun k => if k = id then false else s.taken k }, ())
/-- pay for `id` -/
def pay (id : String) (s : State) : State × Unit := ({ s with paid := fun k => if k = id then s.paid k + 1 else s.paid k }, ())

/-- **The claim.** Whatever requests come, in any order and at the same time, and however they end: nothing is paid more than once. -/
def NeverTwice (request : P Unit) : Prop := ∀ w, Reach request ⟨start, []⟩ w → ∀ id, w.state.paid id ≤ 1
end Once

/-! ## `Balance`: no balance goes below zero -/
namespace Balance
structure State where
  /-- what the store says each one has -/
  has : String → Rat
abbrev P (α : Type) := Prog State Err α

/-- what `id` has -/
def balance (id : String) (s : State) : State × Rat := (s, s.has id)
/-- `n` more for `id` -/
def putIn (id : String) (n : Rat) (s : State) : State × Unit := ({ s with has := fun k => if k = id then s.has k + n else s.has k }, ())
/-- `n` less for `id`, whether it is there or not -/
def takeOut (id : String) (n : Rat) (s : State) : State × Unit := ({ s with has := fun k => if k = id then s.has k - n else s.has k }, ())
/-- `n` less for `id` if it has that much, and say whether it did, all in one go -/
def tryTakeOut (id : String) (n : Rat) (s : State) : State × Bool := if n ≤ s.has id then ((takeOut id n s).1, true) else (s, false)

/-- **The claim.** If no balance is below zero at first, then none ever is, whatever requests come, in any order and at the same time, and however they end. -/
def NeverBelowZero (request : P Unit) : Prop :=
  ∀ first : State, (∀ id, 0 ≤ first.has id) → ∀ w, Reach request ⟨first, []⟩ w → ∀ id, 0 ≤ w.state.has id
end Balance

end Awaitproof.Claims
