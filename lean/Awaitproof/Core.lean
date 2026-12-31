/-
What an async TypeScript function means, and one rule for proving things about any number of them at once.
There are no axioms and no `sorry`.
-/
set_option autoImplicit false
namespace Awaitproof

/-- How a call ends: with a value, or by throwing. -/
inductive Res (ε α : Type) where
  | ok (a : α)
  | err (e : ε)

/-- An async function, as a tree. `S` is the shared state, `ε` is what can be thrown.
    Everything between two `await`s runs without a break. Only at an `await` can other calls run. -/
inductive Prog (S ε : Type) : Type → Type 1 where
  /-- finish with a value -/
  | ret {α} (a : α) : Prog S ε α
  | throw {α} (e : ε) : Prog S ε α
  /-- read or change the shared state -/
  | act {α β} (f : S → S × β) (k : β → Prog S ε α) : Prog S ε α
  /-- code the tool doesn't look into gives back any value at all that satisfies `P` -/
  | any {α} (β : Type) (P : β → Prop) (k : β → Prog S ε α) : Prog S ε α
  /-- start another call without waiting for it -/
  | fork {α} (p : Prog S ε Unit) (k : Prog S ε α) : Prog S ε α
  /-- `await`: the world picks an answer and may change the state, as `env` allows. Then others may run, for as long as they like. -/
  | await {α} (β : Type) (env : S → β → S → Prop) (k : β → Prog S ε α) : Prog S ε α

variable {S ε α β K : Type}

namespace Prog

def bind : Prog S ε α → (α → Prog S ε β) → Prog S ε β
  | ret a, f => f a
  | throw e, _ => throw e
  | act g k, f => act g fun b => (k b).bind f
  | any γ P k, f => any γ P fun b => (k b).bind f
  | fork p k, f => fork p (k.bind f)
  | await γ env k, f => await γ env fun b => (k b).bind f

/-- `try { p } catch (e) { h(e) }` -/
def catch_ : Prog S ε α → (ε → Prog S ε α) → Prog S ε α
  | ret a, _ => ret a
  | throw e, h => h e
  | act g k, h => act g fun b => (k b).catch_ h
  | any γ P k, h => any γ P fun b => (k b).catch_ h
  | fork p k, h => fork p (k.catch_ h)
  | await γ env k, h => await γ env fun b => (k b).catch_ h

/-- let others run, and change nothing -/
def tick : Prog S ε Unit := await Unit (fun s _ s' => s' = s) ret

/-- `await f(...)`, for a function the tool did translate. JavaScript always lets others run before going on, also after an error. -/
def join (p : Prog S ε α) : Prog S ε α :=
  (p.catch_ fun e => tick.bind fun _ => throw e).bind fun a => tick.bind fun _ => ret a

/-- `await` on something the tool doesn't look into: any answer or any error, after any time -/
def awaitAny (β : Type) : Prog S ε β :=
  await (Res ε β) (fun s _ s' => s' = s) fun | .ok b => ret b | .err e => throw e

/-- code the tool doesn't look into, that doesn't wait: any value, or any error -/
def run (β : Type) : Prog S ε β :=
  any (Res ε β) (fun _ => True) fun | .ok b => ret b | .err e => throw e

/-- `n` copies started at once, as in `Promise.all(list.map(async ...))` -/
def forkN (p : Prog S ε Unit) : Nat → Prog S ε Unit
  | 0 => ret ()
  | n + 1 => fork p (forkN p n)

end Prog

/-- Where a block of statements ended: it returned a value, or it ran to its end. -/
inductive Flow (α : Type) where
  | done (a : α)
  | next

namespace Prog
/-- one block after another. The second runs only if the first didn't return. -/
def seq (p q : Prog S ε (Flow α)) : Prog S ε (Flow α) :=
  p.bind fun | .done a => ret (.done a) | .next => q
/-- the same, when the second gives back the function's value itself -/
def orElse (p : Prog S ε (Flow α)) (q : Prog S ε α) : Prog S ε α :=
  p.bind fun | .done a => ret a | .next => q
/-- any value at all, from code that can't throw -/
def anyOf (β : Type) : Prog S ε β := any β (fun _ => True) ret

/-- a loop whose body runs `n` times, one after the other, and stops earlier if it returned a value -/
def times (p : Prog S ε (Flow α)) : Nat → Prog S ε (Flow α)
  | 0 => ret .next
  | n + 1 => p.seq (times p n)
/-- a loop around `p`. How often it runs isn't followed: any number of times, also never. An endless loop is in that too, as everything it does,
    it has done after some number of rounds. -/
def loop (p : Prog S ε (Flow α)) : Prog S ε (Flow α) := (anyOf Nat).bind p.times
end Prog

instance : Monad (Prog S ε) where
  pure := Prog.ret
  bind := Prog.bind

/-! ## Running many at once -/

/-- `Run p s s' new rest`: `p` starts in state `s` and runs until it next waits or ends, leaving `s'`.
    `new` are the calls it started, and `rest` is what is left of it. -/
inductive Run : {T : Type} → Prog S ε T → S → S → List (Prog S ε Unit) → Option (Prog S ε T) → Prop where
  | ret {T : Type} (a : T) (s) : Run (.ret a) s s [] none
  | throw {T : Type} (e) (s) : Run (T := T) (.throw e) s s [] none
  | act {T U : Type} (f : S → S × U) (k : U → Prog S ε T) (s s' new rest) : Run (k (f s).2) (f s).1 s' new rest → Run (.act f k) s s' new rest
  | any {T : Type} (β : Type) (P : β → Prop) (k : β → Prog S ε T) (b s s' new rest) : P b → Run (k b) s s' new rest → Run (.any β P k) s s' new rest
  | fork {T : Type} (p) (k : Prog S ε T) (s s' new rest) : Run k s s' new rest → Run (.fork p k) s s' (p :: new) rest
  | await {T : Type} (β : Type) (env : S → β → S → Prop) (k : β → Prog S ε T) (b s s') : env s b s' → Run (.await β env k) s s' [] (some (k b))

/-- The server: its state, and every call that is still going. -/
structure World (S ε : Type) where
  state : S
  calls : List (Prog S ε Unit)

/-- What can happen next, in any order and any number of times. -/
inductive Step (entry : Prog S ε Unit) : World S ε → World S ε → Prop where
  /-- another request comes in -/
  | arrive (s calls) : Step entry ⟨s, calls⟩ ⟨s, entry :: calls⟩
  /-- any one of the calls runs until it next waits, or ends -/
  | go (s s' l r p new rest) : Run p s s' new rest → Step entry ⟨s, l ++ p :: r⟩ ⟨s', l ++ (rest.toList ++ new) ++ r⟩
  /-- a call is lost: it never gets an answer, or the server stops. A restart loses all of them. -/
  | lose (s l r p) : Step entry ⟨s, l ++ p :: r⟩ ⟨s, l ++ r⟩

/-- Everything that can ever come about from `w`. -/
inductive Reach (entry : Prog S ε Unit) (w : World S ε) : World S ε → Prop where
  | start : Reach entry w w
  | step {a b} : Reach entry w a → Step entry a b → Reach entry w b

/-! ## The rule

`G s h` is what must hold whenever a call waits: `h` is what the open calls hold between them, for each `k : K`.
`wp p Q s r` says: started in `s` while the others hold `r`, `p` keeps `G`, and `Q` holds when it ends. -/

abbrev Hold (K : Type) := K → Rat
def Hold.add (a b : Hold K) : Hold K := fun k => a k + b k
def Hold.none : Hold K := fun _ => 0
def Hold.nonneg (h : Hold K) : Prop := ∀ k, 0 ≤ h k
infixl:65 " ⊎ " => Hold.add

variable (G : S → Hold K → Prop)

def wp : {α : Type} → Prog S ε α → (Res ε α → S → Hold K → Prop) → S → Hold K → Prop
  | _, .ret a, Q, s, r => Q (.ok a) s r
  | _, .throw e, Q, s, r => Q (.err e) s r
  | _, .act f k, Q, s, r => wp (k (f s).2) Q (f s).1 r
  | _, .any _ P k, Q, s, r => ∀ b, P b → wp (k b) Q s r
  | _, .fork p k, Q, s, r => (∀ s r, G s r → wp p (fun _ => G) s r) ∧ wp k Q s r
  | _, .await _ env k, Q, s, r => ∀ b s', env s b s' →
      ∃ h : Hold K, h.nonneg ∧ G s' (r ⊎ h) ∧ ∀ s₂ r₂, G s₂ (r₂ ⊎ h) → wp (k b) Q s₂ r₂

/-- A call that holds `h` can go on at any time, whatever the others did meanwhile. -/
def Safe {T : Type} (p : Prog S ε T) (h : Hold K) : Prop := h.nonneg ∧ ∀ s r, G s (r ⊎ h) → wp G p (fun _ => G) s r

theorem wp_mono {p : Prog S ε α} {Q Q' : Res ε α → S → Hold K → Prop} (hq : ∀ x s r, Q x s r → Q' x s r) :
    ∀ {s r}, wp G p Q s r → wp G p Q' s r := by
  induction p with
  | ret a => intro s r h; exact hq _ _ _ h
  | throw e => intro s r h; exact hq _ _ _ h
  | act f k ih => intro s r h; exact ih _ hq h
  | any β P k ih => intro s r h b hb; exact ih b hq (h b hb)
  | fork p k _ ih => intro s r h; exact ⟨h.1, ih hq h.2⟩
  | await β env k ih =>
    intro s r h b s' hb
    obtain ⟨h', hn, hg, hk⟩ := h b s' hb
    exact ⟨h', hn, hg, fun s₂ r₂ g => ih b hq (hk s₂ r₂ g)⟩

theorem wp_bind {p : Prog S ε α} {f : α → Prog S ε β} {Q : Res ε β → S → Hold K → Prop} :
    ∀ {s r}, wp G p (fun x s r => match x with | .ok a => wp G (f a) Q s r | .err e => Q (.err e) s r) s r → wp G (p.bind f) Q s r := by
  induction p with
  | ret a => intro s r h; exact h
  | throw e => intro s r h; exact h
  | act g k ih => intro s r h; exact ih _ h
  | any γ P k ih => intro s r h b hb; exact ih b (h b hb)
  | fork p k _ ih => intro s r h; exact ⟨h.1, ih h.2⟩
  | await γ env k ih =>
    intro s r h b s' hb
    obtain ⟨h', hn, hg, hk⟩ := h b s' hb
    exact ⟨h', hn, hg, fun s₂ r₂ g => ih b (hk s₂ r₂ g)⟩

theorem wp_catch {p : Prog S ε α} {f : ε → Prog S ε α} {Q : Res ε α → S → Hold K → Prop} :
    ∀ {s r}, wp G p (fun x s r => match x with | .ok a => Q (.ok a) s r | .err e => wp G (f e) Q s r) s r → wp G (p.catch_ f) Q s r := by
  induction p with
  | ret a => intro s r h; exact h
  | throw e => intro s r h; exact h
  | act g k ih => intro s r h; exact ih _ h
  | any γ P k ih => intro s r h b hb; exact ih b (h b hb)
  | fork p k _ ih => intro s r h; exact ⟨h.1, ih h.2⟩
  | await γ env k ih =>
    intro s r h b s' hb
    obtain ⟨h', hn, hg, hk⟩ := h b s' hb
    exact ⟨h', hn, hg, fun s₂ r₂ g => ih b (hk s₂ r₂ g)⟩

/-- **A loop.** What holds before each round (`I`) holds after any number of them. A round that returns or throws has to give `Q`. -/
theorem wp_loop {p : Prog S ε (Flow α)} {Q : Res ε (Flow α) → S → Hold K → Prop} (I : S → Hold K → Prop)
    (round : ∀ s r, I s r → wp G p (fun x s r => match x with | .ok .next => I s r | x => Q x s r) s r) (after : ∀ s r, I s r → Q (.ok .next) s r) :
    ∀ {s r}, I s r → wp G p.loop Q s r := by
  intro s r i n _
  show wp G (p.times n) Q s r
  induction n generalizing s r with
  | zero => exact after s r i
  | succ n ih =>
    refine wp_bind G (wp_mono G ?_ (round s r i))
    intro x s r h
    match x with
    | .ok .next => exact ih h
    | .ok (.done a) => exact h
    | .err e => exact h

/-! ### The rule is right -/

theorem Hold.add_none (r : Hold K) : r ⊎ Hold.none = r := by funext k; simp [Hold.add, Hold.none, Rat.add_zero]
theorem Hold.none_nonneg : (Hold.none : Hold K).nonneg := fun _ => Rat.le_refl

theorem run_safe {T : Type} {p : Prog S ε T} {s s' new rest} (h : Run p s s' new rest) :
    ∀ {r}, wp G p (fun _ => G) s r →
      ∃ h', G s' (r ⊎ h') ∧ h'.nonneg ∧ (∀ q, rest = some q → Safe G q h') ∧ (rest = none → h' = Hold.none) ∧ ∀ q ∈ new, Safe G q Hold.none := by
  induction h with
  | ret a s => intro r w; exact ⟨Hold.none, by rw [Hold.add_none]; exact w, Hold.none_nonneg, by simp, by simp, by simp⟩
  | throw e s => intro r w; exact ⟨Hold.none, by rw [Hold.add_none]; exact w, Hold.none_nonneg, by simp, by simp, by simp⟩
  | act f k s s' new rest _ ih => intro r w; exact ih w
  | any β P k b s s' new rest hb _ ih => intro r w; exact ih (w b hb)
  | fork q k s s' new rest _ ih =>
    intro r w
    obtain ⟨h', a, b, c, d, e⟩ := ih w.2
    refine ⟨h', a, b, c, d, ?_⟩
    intro q' hq
    cases hq with
    | head => exact ⟨Hold.none_nonneg, fun s r g => w.1 s r (by rwa [Hold.add_none] at g)⟩
    | tail _ hq => exact e q' hq
  | await β env k b s s' hb =>
    intro r w
    obtain ⟨h', hn, hg, hk⟩ := w b s' hb
    exact ⟨h', hg, hn, by intro q hq; cases hq; exact ⟨hn, hk⟩, by simp, by simp⟩

def total : List (Hold K) → Hold K
  | [] => Hold.none
  | h :: t => h ⊎ total t

theorem total_append (a b : List (Hold K)) : total (a ++ b) = total a ⊎ total b := by
  induction a with
  | nil => funext k; simp [total, Hold.add, Hold.none, Rat.zero_add]
  | cons h t ih => funext k; simp [total, ih, Hold.add, Rat.add_assoc]

theorem total_nonneg {l : List (Hold K)} (h : ∀ x ∈ l, x.nonneg) : (total l).nonneg := by
  induction l with
  | nil => exact Hold.none_nonneg
  | cons a t ih =>
    intro k
    have h1 := h a (by simp) k
    have h2 := ih (fun x hx => h x (by simp [hx])) k
    simp only [total, Hold.add]; grind

/-- every open call has its own share, and together with the state they keep `G` -/
inductive Shares : List (Prog S ε Unit) → List (Hold K) → Prop where
  | nil : Shares [] []
  | cons {p h ps hs} : Safe G p h → Shares ps hs → Shares (p :: ps) (h :: hs)

theorem Shares.append {a b : List (Prog S ε Unit)} {x y : List (Hold K)} (h : Shares G a x) (h' : Shares G b y) : Shares G (a ++ b) (x ++ y) := by
  induction h with
  | nil => exact h'
  | cons hp _ ih => exact .cons hp ih

theorem Shares.split {l r : List (Prog S ε Unit)} {p} : ∀ {hs : List (Hold K)}, Shares G (l ++ p :: r) hs →
    ∃ a h b, hs = a ++ h :: b ∧ Shares G l a ∧ Safe G p h ∧ Shares G r b := by
  induction l with
  | nil => intro hs h; cases h with | cons hp t => exact ⟨[], _, _, rfl, .nil, hp, t⟩
  | cons q l ih =>
    intro hs h
    cases h with
    | cons hq t => obtain ⟨a, h, b, e, x, y, z⟩ := ih t; exact ⟨_ :: a, h, b, by simp [e], .cons hq x, y, z⟩

theorem Shares.nonneg {l : List (Prog S ε Unit)} {hs : List (Hold K)} (h : Shares G l hs) : ∀ x ∈ hs, x.nonneg := by
  induction h with
  | nil => simp
  | cons hp _ ih => intro x hx; cases hx with | head => exact hp.1 | tail _ hx => exact ih x hx

theorem Shares.fresh {l : List (Prog S ε Unit)} (h : ∀ q ∈ l, Safe G q Hold.none) : ∃ hs : List (Hold K), Shares G l hs ∧ total hs = Hold.none := by
  induction l with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons p l ih =>
    obtain ⟨hs, a, b⟩ := ih fun q hq => h q (by simp [hq])
    exact ⟨Hold.none :: hs, .cons (h p (by simp)) a, by simp [total, b, Hold.add_none]⟩

/-- **The rule.** If one request keeps `G` on its own, whatever the others hold, then any number of them keep it together,
    in any order, however each one ends. `less` says that `G` still holds when a call is lost with what it held. -/
theorem always {entry : Prog S ε Unit} (less : ∀ s a b, Hold.nonneg b → G s (a ⊎ b) → G s a)
    (one : ∀ s r, G s r → wp G entry (fun _ => G) s r) {s₀ : S} (start : G s₀ Hold.none) {w : World S ε}
    (h : Reach entry ⟨s₀, []⟩ w) : ∃ held : Hold K, held.nonneg ∧ G w.state held := by
  suffices ∃ hs, Shares G w.calls hs ∧ G w.state (total hs) by
    obtain ⟨hs, a, b⟩ := this; exact ⟨total hs, total_nonneg (Shares.nonneg G a), b⟩
  induction h with
  | start => exact ⟨[], .nil, start⟩
  | step _ st ih =>
    obtain ⟨hs, sh, g⟩ := ih
    cases st with
    | arrive s calls =>
      refine ⟨Hold.none :: hs, .cons ⟨Hold.none_nonneg, fun s r g => one s r (by rwa [Hold.add_none] at g)⟩ sh, ?_⟩
      have : total (Hold.none :: hs) = total hs := by funext k; simp [total, Hold.add, Hold.none, Rat.zero_add]
      rw [this]; exact g
    | go s s' l r p new rest run =>
      obtain ⟨a, h, b, e, sl, sp, sr⟩ := Shares.split G sh
      subst e
      have e1 : total (a ++ h :: b) = (total a ⊎ total b) ⊎ h := by
        funext k; simp only [total_append, total, Hold.add]; grind
      simp only [] at g
      rw [e1] at g
      obtain ⟨h', g', hn, hq, hz, hnew⟩ := run_safe G run (sp.2 _ _ g)
      obtain ⟨ns, sn, tn⟩ := Shares.fresh G hnew
      cases rest with
      | none =>
        refine ⟨a ++ ([] ++ ns) ++ b, (sl.append G (Shares.append G .nil sn)).append G sr, ?_⟩
        have : total (a ++ ([] ++ ns) ++ b) = (total a ⊎ total b) ⊎ h' := by
          rw [hz rfl]; funext k; simp only [List.nil_append, total_append, tn, Hold.add, Hold.none]; grind
        simp only []; rw [this]; exact g'
      | some q =>
        refine ⟨a ++ ([h'] ++ ns) ++ b, (sl.append G (Shares.append G (.cons (hq q rfl) .nil) sn)).append G sr, ?_⟩
        have : total (a ++ ([h'] ++ ns) ++ b) = (total a ⊎ total b) ⊎ h' := by
          funext k; simp only [total_append, total, tn, Hold.add, Hold.none]; grind
        simp only []; rw [this]; exact g'
    | lose s l r p =>
      obtain ⟨a, h, b, e, sl, sp, sr⟩ := Shares.split G sh
      subst e
      refine ⟨a ++ b, sl.append G sr, less _ _ h sp.1 ?_⟩
      have : total (a ++ b) ⊎ h = total (a ++ h :: b) := by
        funext k; simp only [total_append, total, Hold.add]; grind
      simp only []; rw [this]; exact g

end Awaitproof
