import Awaitproof.Source

/-!
# Lists of any length

`Source.lean` says how `every`, `filter`, `map`, `reduce` and `sort` go through a list, and `Js.lean` has the same for a translation. When
the two functions that are given do the same for each element, so do the loops. Nothing here has to be trusted.

`xs` are the elements. `js` is how one looks in the source, and `pr` is what the translation has of it. `P` relates what is left of the
source to what is left of the translation.
-/
set_option autoImplicit false
namespace Awaitproof.Source
variable {K α β γ T : Type} {go : Ask K → (V K → Out K) → Out K} {f : V K} {js : α → V K} {pr : α → β} {P : Out K → Option T → Prop}

theorem every_agrees {g : β → Option Bool} {F : Bool → Option T} {k : V K → Out K} (throws : P .throws none)
    (same : ∀ x i k, go (.call f [js x, .num i, .notYet]) k = orThrow (g (pr x)) fun b => k (.bool b))
    (rest : ∀ b, P (k (.bool b)) (F b)) : ∀ (xs : List α) (i : Nat), P (every go f (xs.map js) i k) (Js.every g (xs.map pr) >>= F)
  | [], _ => rest true
  | x :: xs, i => by
    simp only [List.map_cons, every, Js.every, same]
    cases g (pr x) with
    | none => exact throws
    | some b => cases b with
      | false => exact rest false
      | true => exact every_agrees throws same rest xs (i + 1)

/-- `o` is the element that was found, if there is one. -/
theorem find_agrees {g : β → Option Bool} {F : Option β → Option T} {k : V K → Out K} (throws : P .throws none)
    (same : ∀ x i k, go (.call f [js x, .num i, .notYet]) k = orThrow (g (pr x)) fun b => k (.bool b)) :
    ∀ (xs : List α) (i : Nat), (∀ o : Option α, (∀ x, o = some x → x ∈ xs) → P (k ((o.map js).getD .undefined)) (F (o.map pr))) →
      P (findIn go f (xs.map js) i k) (Js.find g (xs.map pr) >>= F)
  | [], _, rest => rest none (by simp)
  | x :: xs, i, rest => by
    simp only [List.map_cons, findIn, Js.find, same]
    cases g (pr x) with
    | none => exact throws
    | some b => cases b with
      | true => exact rest (some x) (by simp)
      | false => exact find_agrees throws same xs (i + 1) fun o h => rest o fun y e => .tail _ (h y e)

theorem reduce_agrees {out : γ → V K} {g : γ → β → Option γ} {F : γ → Option T} {k : V K → Out K} (throws : P .throws none)
    (same : ∀ s x i k, go (.call f [out s, js x, .num i, .notYet]) k = orThrow (g s (pr x)) fun s => k (out s))
    (rest : ∀ s, P (k (out s)) (F s)) : ∀ (xs : List α) (i : Nat) (s : γ), P (reduce go f (xs.map js) i (out s) k) (Js.reduce g s (xs.map pr) >>= F)
  | [], _, s => rest s
  | x :: xs, i, s => by
    simp only [List.map_cons, reduce, Js.reduce, same]
    cases g s (pr x) with
    | none => exact throws
    | some s => exact reduce_agrees throws same rest xs (i + 1) s

/-- `ys` are what the function gives: `out` in the source, and `pr'` in the translation. -/
theorem map_agrees {δ : Type} {out : δ → V K} {pr' : δ → γ} {g : β → Option γ} (g' : α → Option δ) {F : List γ → Option T}
    {k : List (V K) → Out K} (throws : P .throws none)
    (same : ∀ x i k, go (.call f [js x, .num i, .notYet]) k = orThrow (g' x) fun y => k (out y)) (as : ∀ x, g (pr x) = (g' x).map pr') :
    ∀ (xs : List α) (i : Nat), (∀ ys, Js.map g' xs = some ys → P (k (ys.map out)) (F (ys.map pr'))) →
      P (each go f (xs.map js) i k) (Js.map g (xs.map pr) >>= F)
  | [], _, rest => rest [] rfl
  | x :: xs, i, rest => by
    simp only [List.map_cons, each, Js.map, same, as]
    cases e : g' x with
    | none => exact throws
    | some y =>
      have h := map_agrees (F := fun l => F (pr' y :: l)) (k := fun l => k (out y :: l)) g' throws same as xs (i + 1) fun ys h =>
        rest (y :: ys) (by simp [Js.map, e, h])
      cases m : Js.map g (xs.map pr) with
      | none => rw [m] at h; exact h
      | some l => rw [m] at h; exact h

theorem flat_lists {δ : Type} {out : δ → V K} : ∀ l : List (List δ), flat (l.map fun ys => .list (ys.map out)) = some (l.flatten.map out)
  | [] => rfl
  | ys :: l => by simp [flat, flat_lists l]

/-- For `flatMap`, where the function gives lists. Their elements lose nothing in the translation. -/
theorem flatMap_agrees {out : γ → V K} {g : β → Option (List γ)} {F : List γ → Option T} {k : List (V K) → Out K} (throws : P .throws none)
    (same : ∀ x i k, go (.call f [js x, .num i, .notYet]) k = orThrow (g (pr x)) fun ys => k (.list (ys.map out)))
    (rest : ∀ ys, P (k (ys.map out)) (F ys)) (xs : List α) (i : Nat) :
    P (each go f (xs.map js) i fun ls => orStuck (flat ls) k) (Js.flatMap g (xs.map pr) >>= F) := by
  have h := map_agrees (P := P) (pr := pr) (g := g) (out := fun ys : List γ => .list (ys.map out)) (pr' := id) (F := fun l => F l.flatten)
    (k := fun ls => orStuck (flat ls) k) (fun x => g (pr x)) throws same (fun x => by simp) xs i fun l _ => by
      rw [flat_lists, List.map_id]; exact rest _
  unfold Js.flatMap
  cases m : Js.map g (xs.map pr) with
  | none => rw [m] at h; exact h
  | some l => rw [m] at h; exact h

theorem kept_filter {g : β → Option Bool} : ∀ (xs : List α) (bs : List Bool), Js.map (fun x => g (pr x)) xs = some bs →
    ∃ ys, kept (xs.map js) (bs.map .bool) = some ys ∧ ∃ zs : List α, (Bytes.kept ys = zs.map js) ∧ Js.filter g (xs.map pr) = some (zs.map pr) ∧
      ∀ z ∈ zs, z ∈ xs ∧ g (pr z) = some true
  | [], bs, h => by cases h; exact ⟨[], rfl, [], rfl, rfl, by simp⟩
  | x :: xs, bs, h => by
    simp only [Js.map] at h
    cases e : g (pr x) with
    | none => simp [e] at h
    | some b =>
      cases m : Js.map (fun x => g (pr x)) xs with
      | none => simp [e, m] at h
      | some cs =>
        simp [e, m] at h; subst h
        have ⟨ys, h1, zs, h2, h3, h4⟩ := kept_filter xs cs m
        refine ⟨(b, js x) :: ys, by simp [kept, truth, h1], ?_⟩
        cases b with
        | false => exact ⟨zs, by simpa [Bytes.kept] using h2, by simp [Js.filter, e, h3], fun z hz => ⟨.tail _ (h4 z hz).1, (h4 z hz).2⟩⟩
        | true =>
          refine ⟨x :: zs, by simpa [Bytes.kept] using h2, by simp [Js.filter, e, h3], fun z hz => ?_⟩
          cases hz with
          | head => exact ⟨.head _, e⟩
          | tail _ hz => exact ⟨.tail _ (h4 z hz).1, (h4 z hz).2⟩

/-- `rest`: `r` is what `filter` has for each element, and `ys` are those that it keeps. -/
theorem filter_agrees {g : β → Option Bool} {F : List β → Option T} {k : List (Bool × V K) → Out K} (throws : P .throws none)
    (same : ∀ x i k, go (.call f [js x, .num i, .notYet]) k = orThrow (g (pr x)) fun b => k (.bool b)) (xs : List α)
    (rest : ∀ (ys : List α) (r : List (Bool × V K)), Bytes.kept r = ys.map js → (∀ y ∈ ys, y ∈ xs ∧ g (pr y) = some true) → P (k r) (F (ys.map pr)))
    (i : Nat) :
    P (each go f (xs.map js) i fun tests => orStuck (kept (xs.map js) tests) k) (Js.filter g (xs.map pr) >>= F) := by
  have none_ : ∀ xs : List α, Js.map (fun x => g (pr x)) xs = none → Js.filter g (xs.map pr) = none := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro h
      simp only [Js.map] at h
      simp only [List.map_cons, Js.filter]
      cases e : g (pr x) with
      | none => rfl
      | some b => cases m : Js.map (fun x => g (pr x)) xs with
        | none => rw [ih m]; rfl
        | some l => simp [e, m] at h
  have h := map_agrees (P := fun o (x : Option (List Bool)) => o = orThrow x fun bs => orStuck (kept (xs.map js) (bs.map .bool)) k)
    (pr := id) (pr' := id) (out := .bool) (g := fun x => g (pr x)) (F := some) (fun x => g (pr x))
    (k := fun tests => orStuck (kept (xs.map js) tests) k) rfl same (fun x => by simp) xs i
    (fun ys _ => by simp [orThrow])
  rw [h]
  simp only [List.map_id_fun, id_eq]
  cases m : Js.map (fun x => g (pr x)) xs with
  | none => rw [none_ xs m]; exact throws
  | some bs =>
    have ⟨ys, h1, zs, h2, h3, h4⟩ := kept_filter (js := js) xs bs m
    simp only [Option.bind_eq_bind, Option.bind_some, orThrow, h1, orStuck, h3]
    exact rest zs ys h2 h4

/-! ### Sorting -/

theorem put_map {cmp : V K → V K → Int} {cmp' : β → β → Int} (a : α) : ∀ l : List α, (∀ b ∈ l, cmp (js a) (js b) = cmp' (pr a) (pr b)) →
    ∃ ys : List α, Js.put cmp (js a) (l.map js) = ys.map js ∧ Js.put cmp' (pr a) (l.map pr) = ys.map pr ∧ ys.Perm (a :: l)
  | [], _ => ⟨[a], rfl, rfl, .refl _⟩
  | b :: l, h => by
    simp only [List.map_cons, Js.put, h b (by simp)]
    by_cases c : cmp' (pr a) (pr b) ≤ 0
    · exact ⟨a :: b :: l, by simp [c], by simp [c], .refl _⟩
    · have ⟨ys, h1, h2, h3⟩ := put_map a l fun x hx => h x (by simp [hx])
      exact ⟨b :: ys, by simp [c, h1], by simp [c, h2], (h3.cons b).trans (.swap a b l)⟩

theorem foldr_put_map {cmp : V K → V K → Int} {cmp' : β → β → Int} : ∀ l : List α, (∀ a ∈ l, ∀ b ∈ l, cmp (js a) (js b) = cmp' (pr a) (pr b)) →
    ∃ ys : List α, (l.map js).foldr (Js.put cmp) [] = ys.map js ∧ (l.map pr).foldr (Js.put cmp') [] = ys.map pr ∧ ys.Perm l
  | [], _ => ⟨[], rfl, rfl, .refl _⟩
  | a :: l, h => by
    have ⟨ys, h1, h2, h3⟩ := foldr_put_map l fun x hx y hy => h x (by simp [hx]) y (by simp [hy])
    have ⟨zs, i1, i2, i3⟩ := put_map (js := js) (pr := pr) (cmp := cmp) (cmp' := cmp') a ys fun b hb => h a (by simp) b (by simp [h3.mem_iff.mp hb])
    exact ⟨zs, by simp [h1, i1], by simp [h2, i2], i3.trans (h3.cons a)⟩

/-- `insertion` is the sort of `Js.lean` that keeps equal elements in their places, as the standard says. -/
theorem sort_agrees {cmp : β → β → Int} {F : List β → Option T} {k : List (V K) → Out K} (xs : List α) (defined : ∀ x, isDefined (js x) = true)
    (same : ∀ x ∈ xs, ∀ y ∈ xs, go (.call f [js x, js y]) .ok = .ok (.num (cmp (pr x) (pr y)))) (consistent : Js.Consistent cmp (xs.map pr))
    (rest : ∀ ys : List α, ys.Perm xs → P (k (ys.map js)) (F (ys.map pr))) :
    P (orStuck (sorted (compared go f) (xs.map js)) k) (F (Js.insertion.sort cmp (xs.map pr))) := by
  have number : ∀ x ∈ xs, ∀ y ∈ xs, compared go f (js x) (js y) = some (cmp (pr x) (pr y)) := fun x hx y hy => by simp [compared, same x hx y hy]
  have ⟨ys, h1, h2, h3⟩ := foldr_put_map (js := js) (pr := pr) (cmp := fun a b => (compared go f a b).getD 0) (cmp' := cmp) xs
    fun a ha b hb => by simp [number a ha b hb]
  have c : Js.Consistent (fun a b => (compared go f a b).getD 0) (xs.map js) := by
    constructor
    · intro a ha; have ⟨x, hx, e⟩ := List.mem_map.mp ha; subst e
      simpa [number x hx x hx] using consistent.self _ (List.mem_map_of_mem hx)
    · intro a ha b hb; have ⟨x, hx, e⟩ := List.mem_map.mp ha; have ⟨y, hy, i⟩ := List.mem_map.mp hb; subst e; subst i
      simpa [number x hx y hy, number y hy x hx] using consistent.turned _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
    · intro a ha b hb c hc
      have ⟨x, hx, e⟩ := List.mem_map.mp ha; have ⟨y, hy, i⟩ := List.mem_map.mp hb; have ⟨z, hz, j⟩ := List.mem_map.mp hc; subst e; subst i; subst j
      simpa [number x hx y hy, number y hy z hz, number x hx z hz] using
        consistent.trans _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem hz)
  have all : (xs.map js).all isDefined = true := by simp [List.all_eq_true, defined]
  have some_ : ((xs.map js).all fun a => (xs.map js).all fun b => (compared go f a b).isSome) = true := by
    simp only [List.all_eq_true, List.mem_map]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simp [number x hx y hy]
  have s : sorted (compared go f) (xs.map js) = some (ys.map js) := by
    unfold sorted
    rw [ite_eq_left ⟨by rw [all, some_]; rfl, c⟩, h1]
  rw [s]
  have i : Js.insertion.sort cmp (xs.map pr) = ys.map pr := h2
  rw [i]
  exact rest ys h3

end Awaitproof.Source
