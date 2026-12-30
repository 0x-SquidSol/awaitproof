/-! What JavaScript does with `bigint`. -/
namespace Awaitproof.Big

/-- `a / b`: rounded toward 0. It throws (`none`) when `b` is 0. -/
def div (a b : Int) : Option Int := if b = 0 then none else some (a.tdiv b)

theorem div_pos {a b : Nat} (h : b ≠ 0) : div a b = some ((a / b : Nat) : Int) := by
  unfold div
  rw [ite_eq_right (by omega), Int.ofNat_tdiv]

end Awaitproof.Big
