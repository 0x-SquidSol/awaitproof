/-! What Node does with a `Buffer`. -/
namespace Awaitproof.Bytes

/-- The number that `n` bytes stand for, from the place `at_` on: the first byte counts 1, the next one 256, and so on. -/
def number (b : ByteArray) (at_ : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (b.get! at_).toNat + 256 * number b (at_ + 1) n

/-- `readUInt8(at)`, `readUInt16LE(at)`, `readUInt32LE(at)`, `readBigUInt64LE(at)`: they throw (`none`) if a byte is missing. -/
def read8 (b : ByteArray) (at_ : Nat) : Option UInt8 := if at_ + 1 ≤ b.size then some (.ofNat (number b at_ 1)) else none
def read16 (b : ByteArray) (at_ : Nat) : Option UInt16 := if at_ + 2 ≤ b.size then some (.ofNat (number b at_ 2)) else none
def read32 (b : ByteArray) (at_ : Nat) : Option UInt32 := if at_ + 4 ≤ b.size then some (.ofNat (number b at_ 4)) else none
def read64 (b : ByteArray) (at_ : Nat) : Option UInt64 := if at_ + 8 ≤ b.size then some (.ofNat (number b at_ 8)) else none

/-- `toString("latin1", from, to)`: a character for each byte. -/
def latin1 (b : ByteArray) (start stop : Nat) : String := .ofList ((b.extract start stop).data.toList.map fun x => .ofNat x.toNat)

/-- `if (…) throw …` -/
def stopIf (p : Prop) [Decidable p] : Option Unit := if p then none else some ()

/-- `list.filter(…)`, for a list whose length is known: each element, and whether it is kept. -/
def kept {α : Type} : List (Bool × α) → List α
  | [] => []
  | (keep, a) :: rest => if keep then a :: kept rest else kept rest

end Awaitproof.Bytes
