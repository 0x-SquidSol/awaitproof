/-! What JavaScript does with lists. -/
namespace Awaitproof.Js
variable {α : Type}

/-- `list.every(f)`: from the first to the last, and it stops at the first that gives `false`. If `f` throws before that,
    so does this (`none`). -/
def every (f : α → Option Bool) : List α → Option Bool
  | [] => some true
  | a :: rest => do if ← f a then every f rest else some false

/-- When `f` never throws here, and says whether `P`, then `every` says whether all of them are `P`. -/
theorem every_iff {f : α → Option Bool} {P : α → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b ∧ (b = true ↔ P a)) →
    ∃ b, every f l = some b ∧ (b = true ↔ ∀ a ∈ l, P a)
  | [], _ => ⟨true, rfl, by simp⟩
  | a :: rest, h => by
    have ⟨b, e, i⟩ := h a (by simp)
    have ⟨t, et, it⟩ := every_iff (l := rest) (fun x hx => h x (by simp [hx]))
    cases b with
    | true => exact ⟨t, by simp [every, e, et], by rw [it]; simp [i.mp rfl]⟩
    | false => exact ⟨false, by simp [every, e], by simp; intro p; exact absurd (i.mpr p) (by simp)⟩

end Awaitproof.Js
