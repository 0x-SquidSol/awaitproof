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

/-- `list.find(f)`: the first element for which `f` gives `true`, if there is one. Behind it `f` isn't asked. If `f` throws before that,
    so does this. -/
def find (f : α → Option Bool) : List α → Option (Option α)
  | [] => some none
  | a :: rest => do if ← f a then some (some a) else find f rest

/-- When `f` never throws here, and says whether `P`, then `find` gives the first that is `P`. -/
theorem find_eq {f : α → Option Bool} {P : α → Prop} [DecidablePred P] : ∀ {l : List α},
    (∀ a ∈ l, ∃ b, f a = some b ∧ (b = true ↔ P a)) → find f l = some (l.find? fun a => decide (P a))
  | [], _ => rfl
  | a :: rest, h => by
    have ⟨b, e, i⟩ := h a (by simp)
    have more := find_eq (l := rest) (fun x hx => h x (by simp [hx]))
    by_cases p : P a
    · have : b = true := i.mpr p
      simp [find, e, p, this]
    · have : b = false := by cases b with | false => rfl | true => exact absurd (i.mp rfl) p
      simp [find, e, more, p, this]

/-- `list.filter(f)`: the elements for which `f` gives `true`, in the same order. If `f` throws, so does this. -/
def filter (f : α → Option Bool) : List α → Option (List α)
  | [] => some []
  | a :: rest => do
    let keep ← f a
    let more ← filter f rest
    some (if keep then a :: more else more)

/-- When `f` never throws here, and says whether `P`, then `filter` keeps those that are `P`. -/
theorem filter_eq {f : α → Option Bool} {P : α → Prop} [DecidablePred P] : ∀ {l : List α},
    (∀ a ∈ l, ∃ b, f a = some b ∧ (b = true ↔ P a)) → filter f l = some (l.filter fun a => decide (P a))
  | [], _ => rfl
  | a :: rest, h => by
    have ⟨b, e, i⟩ := h a (by simp)
    have more := filter_eq (l := rest) (fun x hx => h x (by simp [hx]))
    by_cases p : P a
    · have : b = true := i.mpr p
      simp [filter, e, more, p, this]
    · have : b = false := by cases b with | false => rfl | true => exact absurd (i.mp rfl) p
      simp [filter, e, more, p, this]

/-- `list.map(f)`: what `f` gives for each element, in the same order. If `f` throws, so does this. -/
def map {β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | a :: rest => do
    let b ← f a
    let more ← map f rest
    some (b :: more)

/-- All that `map` gives, it made of something in the list. -/
theorem mem_map {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, map f l = some r → ∀ y ∈ r, ∃ x ∈ l, f x = some y
  | [], r, h, y, hy => by cases h; cases hy
  | x :: l, r, h, y, hy => by
    simp only [map] at h
    have ⟨b, e, h⟩ := Option.bind_eq_some_iff.mp h
    have ⟨r', i, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    cases hy with
    | head => exact ⟨x, by simp, e⟩
    | tail _ hy => have ⟨z, hz, j⟩ := mem_map i y hy; exact ⟨z, by simp [hz], j⟩

/-- When `f` never throws here, `map` is the usual one. -/
theorem map_eq {β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → map f l = some (l.map g)
  | [], _ => rfl
  | a :: rest, h => by simp [map, h a (by simp), map_eq (l := rest) fun x hx => h x (by simp [hx])]

/-- `list.flatMap(f)`, where `f` gives lists: all their elements, one list after the other. If `f` throws, so does this. -/
def flatMap {β : Type} (f : α → Option (List β)) (l : List α) : Option (List β) := (map f l).map List.flatten

/-- When `f` never throws here, `flatMap` is the usual one. -/
theorem flatMap_eq {β : Type} {f : α → Option (List β)} {g : α → List β} {l : List α} (h : ∀ a ∈ l, f a = some (g a)) :
    flatMap f l = some (l.flatMap g) := by
  unfold flatMap; rw [map_eq h, List.flatMap_def]; rfl

/-- `list.reduce(f, start)`: from the first to the last. If `f` throws, so does this. -/
def reduce {β : Type} (f : β → α → Option β) (start : β) : List α → Option β
  | [] => some start
  | a :: rest => do reduce f (← f start a) rest

/-- When each step adds `g a`, then `reduce` gives the sum. -/
theorem reduce_sum {f : Int → α → Option Int} {g : α → Nat} : ∀ {l : List α} {start : Int},
    (∀ a ∈ l, ∀ sum, f sum a = some (sum + g a)) → reduce f start l = some (start + ((l.map g).sum : Nat))
  | [], start, _ => by simp [reduce]
  | a :: rest, start, h => by
    simp only [reduce, h a (by simp), Option.bind_eq_bind, Option.bind_some, List.map_cons, List.sum_cons]
    rw [reduce_sum fun x hx => h x (by simp [hx])]
    simp only [Option.some.injEq]; omega

/-- The same for steps that may add less than nothing. -/
theorem reduce_sum_int {f : Int → α → Option Int} {g : α → Int} : ∀ {l : List α} {start : Int},
    (∀ a ∈ l, ∀ sum, f sum a = some (sum + g a)) → reduce f start l = some (start + (l.map g).sum)
  | [], start, _ => by simp [reduce]
  | a :: rest, start, h => by
    simp only [reduce, h a (by simp), Option.bind_eq_bind, Option.bind_some, List.map_cons, List.sum_cons]
    rw [reduce_sum_int fun x hx => h x (by simp [hx])]
    simp only [Option.some.injEq]; omega

/-! ### Sorting

What `list.sort(cmp)` gives is up to the engine, unless `cmp` is consistent for the elements of the list. So a sort is
something unknown here, and all that is known of it is this part of what the standard promises (ECMA-262, `SortCompare`).
The standard also promises that equal elements keep their order, which is left out. Whoever wants to know the order has to
prove first that `cmp` is consistent. -/

/-- `cmp` puts these elements in an order, where some may be equal. -/
structure Consistent (cmp : α → α → Int) (l : List α) : Prop where
  self : ∀ a ∈ l, cmp a a = 0
  turned : ∀ a ∈ l, ∀ b ∈ l, cmp a b < 0 ↔ 0 < cmp b a
  trans : ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0

instance (cmp : α → α → Int) (l : List α) : Decidable (Consistent cmp l) :=
  decidable_of_iff ((∀ a ∈ l, cmp a a = 0) ∧ (∀ a ∈ l, ∀ b ∈ l, cmp a b < 0 ↔ 0 < cmp b a) ∧
      ∀ a ∈ l, ∀ b ∈ l, ∀ c ∈ l, cmp a b ≤ 0 → cmp b c ≤ 0 → cmp a c ≤ 0)
    ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun ⟨a, b, c⟩ => ⟨a, b, c⟩⟩

/-- An engine's `sort`. -/
structure Engine where
  sort : {α : Type} → (α → α → Int) → List α → List α
  sorts : ∀ {α : Type} (cmp : α → α → Int) (l : List α), Consistent cmp l →
    (sort cmp l).Perm l ∧ (sort cmp l).Pairwise fun a b => cmp a b ≤ 0

/-! There is such a sort, so what is assumed of an engine doesn't contradict itself. Tests run with this one. -/

def put (cmp : α → α → Int) (a : α) : List α → List α
  | [] => [a]
  | b :: rest => if cmp a b ≤ 0 then a :: b :: rest else b :: put cmp a rest

theorem put_perm (cmp : α → α → Int) (a : α) : ∀ l, (put cmp a l).Perm (a :: l)
  | [] => .refl _
  | b :: rest => by
    unfold put; split
    · exact .refl _
    · exact ((put_perm cmp a rest).cons b).trans (.swap a b rest)

theorem put_sorted {cmp : α → α → Int} {a : α} : ∀ {l : List α}, Consistent cmp (a :: l) →
    l.Pairwise (fun a b => cmp a b ≤ 0) → (put cmp a l).Pairwise fun a b => cmp a b ≤ 0
  | [], _, _ => by simp [put]
  | b :: rest, c, h => by
    have ⟨first, more⟩ := List.pairwise_cons.mp h
    unfold put; split
    · rename_i le
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      cases hx with
      | head => exact le
      | tail _ hx => exact c.trans a (by simp) b (by simp) x (.tail _ (.tail _ hx)) le (first x hx)
    · rename_i gt
      have sub : ∀ x, x ∈ a :: rest → x ∈ a :: b :: rest := fun x hx => by
        cases hx with | head => simp | tail _ hx => exact .tail _ (.tail _ hx)
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, put_sorted ⟨fun x hx => c.self x (sub x hx),
        fun x hx y hy => c.turned x (sub x hx) y (sub y hy),
        fun x hx y hy z hz => c.trans x (sub x hx) y (sub y hy) z (sub z hz)⟩ more⟩
      cases (put_perm cmp a rest).mem_iff.mp hx with
      | head => have := (c.turned b (by simp) a (by simp)).mpr (by omega); omega
      | tail _ hx => exact first x hx

def insertion : Engine where
  sort cmp l := l.foldr (put cmp) []
  sorts cmp l := by
    induction l with
    | nil => intro _; exact ⟨.refl _, .nil⟩
    | cons a rest ih =>
      intro c
      have ⟨perm, sorted⟩ := ih ⟨fun x hx => c.self x (by simp [hx]), fun x hx y hy => c.turned x (by simp [hx]) y (by simp [hy]),
        fun x hx y hy z hz => c.trans x (by simp [hx]) y (by simp [hy]) z (by simp [hz])⟩
      have sub : ∀ x, x ∈ a :: rest.foldr (put cmp) [] → x ∈ a :: rest := fun x hx => ((perm.cons a).mem_iff).mp hx
      exact ⟨(put_perm cmp a _).trans (perm.cons a), put_sorted ⟨fun x hx => c.self x (sub x hx),
        fun x hx y hy => c.turned x (sub x hx) y (sub y hy),
        fun x hx y hy z hz => c.trans x (sub x hx) y (sub y hy) z (sub z hz)⟩ sorted⟩

end Awaitproof.Js
