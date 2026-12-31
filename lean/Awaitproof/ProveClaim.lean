import Awaitproof.Claims
import Lean

/-!
# Proving the ready-made claims

What the claims say stands in `Claims.lean`. Nothing here has to be trusted: it finds a proof, and Lean checks it.
-/
set_option autoImplicit false
namespace Awaitproof.Claims

/-- What holds whenever a request waits, and what a request keeps for itself meanwhile. -/
structure Rule (S K : Type) where
  G : S → Hold K → Prop
  keep : S → Hold K → Hold K
  keeps : ∀ s r, G s r → (keep s r).nonneg ∧ G s (r ⊎ keep s r)
  less : ∀ s a b, Hold.nonneg b → G s (a ⊎ b) → G s a

namespace Rule
variable {S K α β : Type} (R : Rule S K) {Q : Res Err α → S → Hold K → Prop} {s : S} {r h : Hold K}

/-- Before a request waits for the first time, or after it changed something: it keeps all that isn't spoken for. -/
theorem wait {p : Prog S Err α} (g : R.G s r) (next : (R.keep s r).nonneg → R.G s (r ⊎ R.keep s r) → wp R.G p Q s r) : wp R.G p Q s r :=
  next (R.keeps _ _ g).1 (R.keeps _ _ g).2
/-- It waits, and keeps `h`. -/
theorem tick {Q : Res Err Unit → S → Hold K → Prop} (g : R.G s (r ⊎ h)) (n : h.nonneg) (next : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → Q (.ok ()) s₂ r₂) : wp R.G Prog.tick Q s r := by
  intro b s' e; cases e; exact ⟨h, n, g, next⟩
theorem awaitAny (g : R.G s (r ⊎ h)) (n : h.nonneg) (next : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → (∀ a, Q (.ok a) s₂ r₂) ∧ ∀ e, Q (.err e) s₂ r₂) : wp R.G (Prog.awaitAny α) Q s r := by
  intro b s' e; cases e; refine ⟨h, n, g, fun s₂ r₂ g₂ => ?_⟩
  cases b with | ok a => exact (next s₂ r₂ g₂).1 a | err e => exact (next s₂ r₂ g₂).2 e
theorem run (h : ∀ a, Q (.ok a) s r) (e : ∀ e, Q (.err e) s r) : wp R.G (Prog.run α) Q s r := by
  intro b _; cases b with | ok a => exact h a | err x => exact e x
theorem anyOf (h : ∀ a, Q (.ok a) s r) : wp R.G (Prog.anyOf α) Q s r := fun a _ => h a
theorem now {f : S → S × α} (ok : Q (.ok (f s).2) (f s).1 r) (done : Q (.err ()) (f s).1 r) (not : Q (.err ()) s r) : wp R.G (Claims.now f) Q s r := by
  intro b _; match b with | none => exact ok | some true => exact done | some false => exact not
/-- Others can run before it, and after it. Then this request keeps what is right for the new state. -/
theorem later {f : S → S × α} (g : R.G s (r ⊎ h)) (n : h.nonneg)
    (next : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → R.G (f s₂).1 r₂ ∧
      ((R.keep (f s₂).1 r₂).nonneg → ∀ s₃ r₃, R.G s₃ (r₃ ⊎ R.keep (f s₂).1 r₂) → Q (.ok (f s₂).2) s₃ r₃ ∧ Q (.err ()) s₃ r₃) ∧
      ∀ s₃ r₃, R.G s₃ (r₃ ⊎ h) → Q (.err ()) s₃ r₃) :
    wp R.G (Claims.later f) Q s r := by
  refine wp_bind _ (R.tick g n fun s₂ r₂ g₂ => ?_)
  obtain ⟨a, b, c⟩ := next s₂ r₂ g₂
  have b := b (R.keeps _ _ a).1
  refine wp_bind _ (wp_catch _ (R.now ?_ ?_ ?_))
  · exact wp_bind _ (R.tick (R.keeps _ _ a).2 (R.keeps _ _ a).1 fun s₃ r₃ g₃ => (b s₃ r₃ g₃).1)
  · exact wp_bind _ (R.tick (R.keeps _ _ a).2 (R.keeps _ _ a).1 fun s₃ r₃ g₃ => (b s₃ r₃ g₃).2)
  · exact wp_bind _ (R.tick g₂ n fun s₃ r₃ g₃ => c s₃ r₃ g₃)
/-- The same for a call that only looks: this request keeps what it had. -/
theorem looks {f : S → S × α} (same : ∀ s, (f s).1 = s) (g : R.G s (r ⊎ h)) (n : h.nonneg)
    (next : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → ∀ s₃ r₃, R.G s₃ (r₃ ⊎ h) → Q (.ok (f s₂).2) s₃ r₃ ∧ Q (.err ()) s₃ r₃) :
    wp R.G (Claims.later f) Q s r := by
  refine wp_bind _ (R.tick g n fun s₂ r₂ g₂ => wp_bind _ (wp_catch _ (R.now ?_ ?_ ?_)))
  · exact wp_bind _ (R.tick (by rw [same]; exact g₂) n fun s₃ r₃ g₃ => (next s₂ r₂ g₂ s₃ r₃ g₃).1)
  · exact wp_bind _ (R.tick (by rw [same]; exact g₂) n fun s₃ r₃ g₃ => (next s₂ r₂ g₂ s₃ r₃ g₃).2)
  · exact wp_bind _ (R.tick g₂ n fun s₃ r₃ g₃ => (next s₂ r₂ g₂ s₃ r₃ g₃).2)
/-- A loop has to leave what was kept when it began. -/
theorem loop {p : Prog S Err (Flow α)} {Q : Res Err (Flow α) → S → Hold K → Prop} (g : R.G s (r ⊎ h)) (_ : h.nonneg)
    (round : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → wp R.G p (fun x s₂ r₂ => match x with | .ok .next => R.G s₂ (r₂ ⊎ h) | x => Q x s₂ r₂) s₂ r₂)
    (after : ∀ s₂ r₂, R.G s₂ (r₂ ⊎ h) → Q (.ok .next) s₂ r₂) : wp R.G p.loop Q s r := by
  refine wp_loop _ (fun s₂ r₂ => R.G s₂ (r₂ ⊎ h)) (fun s₂ r₂ i => wp_mono _ (fun x s r h => ?_) (round s₂ r₂ i)) after g
  match x with | .ok .next => exact h | .ok (.done a) => exact h | .err e => exact h
/-- Requests that are started without waiting for them. -/
theorem forkN {p : Prog S Err Unit} {n : Nat} {Q : Res Err Unit → S → Hold K → Prop} (each : ∀ s r, R.G s r → wp R.G p (fun _ => R.G) s r)
    (h : Q (.ok ()) s r) : wp R.G (p.forkN n) Q s r := by
  induction n with | zero => exact h | succ n ih => exact ⟨each, ih⟩
end Rule

namespace Limit
/-- What left, and what the open requests have counted and not sent yet, is within what was counted. -/
def rule (limit : Rat) : Rule State String where
  G s r := ∀ k, s.sent k + r k ≤ s.counted k ∧ s.counted k ≤ limit
  keep s r := fun k => s.counted k - s.sent k - r k
  keeps s r g := ⟨fun k => by have := g k; grind, fun k => by have := g k; simp only [Hold.add]; grind⟩
  less s a b n g k := by have := g k; have := n k; simp only [Hold.add] at *; grind
theorem proved {limit : Rat} {request : P Unit} (one : ∀ s r, 0 ≤ limit → (rule limit).G s r → wp (rule limit).G request (fun _ => (rule limit).G) s r) :
    NeverMoreThan limit request := by
  intro pos w h key
  obtain ⟨held, n, g⟩ := always _ (rule limit).less (fun s r => one s r pos) (fun k => by simp [start, Hold.none]; grind) h
  have := g key; have := n key; grind
end Limit

namespace Once
/-- How often it was paid, and what the open requests may still pay, is at most once, and only if the store remembers it. -/
def rule : Rule State String where
  G s r := ∀ k, s.paid k + r k ≤ if s.taken k = true then 1 else 0
  keep s r := fun k => (if s.taken k = true then 1 else 0) - s.paid k - r k
  keeps s r g := ⟨fun k => by have := g k; grind, fun k => by have := g k; simp only [Hold.add]; grind⟩
  less s a b n g k := by have := g k; have := n k; simp only [Hold.add] at *; grind
theorem proved {request : P Unit} (one : ∀ s r, rule.G s r → wp rule.G request (fun _ => rule.G) s r) : NeverTwice request := by
  intro w h key
  obtain ⟨held, n, g⟩ := always _ rule.less one (fun k => by simp [start, Hold.none]; grind) h
  have := g key; have := n key; grind
end Once

namespace Balance
def rule : Rule State Unit where
  G s _ := ∀ k, 0 ≤ s.has k
  keep _ _ := Hold.none
  keeps _ _ g := ⟨Hold.none_nonneg, g⟩
  less _ _ _ _ g := g
theorem proved {request : P Unit} (one : ∀ s r, rule.G s r → wp rule.G request (fun _ => rule.G) s r) : NeverBelowZero request := by
  intro first pos w h
  obtain ⟨_, _, g⟩ := always _ rule.less one pos h
  exact g
end Balance

/-! ## The tactic

It walks through the request, from one call to the next, and uses the rule for each. What is left is arithmetic, for `grind`. -/
section
open Lean Meta Elab Tactic

private def tac (g : MVarId) (t : TSyntax `tactic) : TacticM (List MVarId) := do
  let gs ← getGoals; setGoals [g]; withoutRecover (evalTactic t); let r ← getUnsolvedGoals; setGoals gs; return r

/-- `code`: the definitions that were made from the TypeScript. `at_`: the call before this point, for the message. -/
private partial def walk (code : Array Name) (at_ : String) (g : MVarId) : TacticM Unit := g.withContext do
  let goal := (← instantiateMVars (← g.getType)).consumeMData
  if goal.isForall then
    let (_, g) ← g.intro1; return ← walk code at_ g
  if goal.isAppOfArity ``And 2 then
    for g in ← g.constructor do walk code at_ g
    return
  let next (g : MVarId) (t : TSyntax `tactic) (last := at_) : TacticM Unit := do for g in ← tac g t do walk code last g
  let set (g : MVarId) (e : Expr) : TacticM Unit := do walk code at_ (← g.replaceTargetDefEq e)
  unless goal.isAppOf ``wp do
    -- a `match` on something known, or what has to hold here
    if let .reduced e ← reduceMatcher? goal then return ← set g e
    if goal.isHeadBetaTarget then return ← set g goal.headBeta
    if let some e := (← matchMatcherApp? goal).bind (·.discrs[0]?) then
      for x in (collectFVars {} e).fvarIds do -- how something ended that isn't known yet
        if (← x.getType).isAppOf ``Flow || (← x.getType).isAppOf ``Res then
          for s in ← g.cases x do walk code at_ s.mvarId
          return
    let some names := (← code.mapM fun n => do return if (← getConstInfo n).type.getForallBody.isAppOf ``Prog then none else some (mkIdent n)) |>.filterMap id |> some | return
    let lemmas ← names.mapM fun n => `(Parser.Tactic.simpLemma| $n:ident)
    let left ← try tac g (← `(tactic| (simp only [Limit.rule, Once.rule, Balance.rule, Hold.add, Hold.none, Hold.nonneg, Limit.countFor, Limit.addFor, Limit.tryAddFor, Limit.sendFor, Limit.count, Limit.add,
        Limit.tryAdd, Limit.send, Once.has, Once.mark, Once.take, Once.release, Once.pay, Balance.balance, Balance.putIn, Balance.takeOut, Balance.tryTakeOut, $lemmas,*] at *; grind)))
      catch _ => pure [g]
    unless left.isEmpty do
      throwError "This claim isn't proved. {at_}, it may not hold any more.\n\nEither the code can break the claim, or it is right in a way that `prove_claim` doesn't see. Look for these first:\n  • an `await` between looking and changing: another request can come in between\n  • something that is done before it is counted or remembered\n  • something that is given back after an error, although it may have worked\n  • an amount from outside that can be negative\n  • a value that the tool doesn't follow, such as `amount / 2`, or a setting `o.limit` that isn't under \"options\": the Lean text then has `Prog.anyOf` for it"
    return
  let args := goal.getAppArgs; let p := args[5]!.consumeMData
  let again (p : Expr) : TacticM Unit := set g (mkAppN goal.getAppFn (args.set! 5 p))
  if p.isHeadBetaTarget then return ← again p.headBeta
  if let .letE _ _ v b _ := p then return ← again (b.instantiate1 v)
  if let .reduced p ← reduceMatcher? p then return ← again p
  let .const n _ := p.getAppFn | throwError "`prove_claim` doesn't know this: {p}"
  if n == ``ite || n == ``dite then return ← next g (← `(tactic| split))
  if (← matchMatcherApp? p).isSome then return ← next g (← `(tactic| split))
  -- What this request keeps while it waits: the same as at the last wait, if nothing changed since. If something did, it has to hold first.
  let waits (t : TSyntax `tactic) (last := at_) : TacticM Unit := do
    if let some gs ← try some <$> tac g t catch _ => pure none then
      for g in gs do walk code last g
      return
    let [holds, after] ← tac g (← `(tactic| refine Rule.wait _ ?_ ?_)) | throwError "`prove_claim` got lost"
    walk code at_ holds
    let (_, after) ← after.introN 2
    for g in ← tac after t do walk code last g
  let called (p : Expr) := match p.appArg!.getAppFn.constName? with | some c => s!"After `{c.getString!}`" | none => at_
  match n with
  | ``Prog.ret => set g (mkAppN args[6]! #[← mkAppOptM ``Res.ok #[mkConst ``Err, none, p.appArg!], args[7]!, args[8]!]).headBeta
  | ``Prog.throw => set g (mkAppN args[6]! #[← mkAppOptM ``Res.err #[none, args[4]!, p.appArg!], args[7]!, args[8]!]).headBeta
  | ``Bind.bind => next g (← `(tactic| change wp _ (Prog.bind _ _) _ _ _))
  | ``Prog.bind => next g (← `(tactic| refine wp_bind _ ?_))
  | ``Prog.catch_ => next g (← `(tactic| refine wp_catch _ ?_))
  | ``Prog.tick => waits (← `(tactic| refine Rule.tick _ (by assumption) (by assumption) ?_))
  | ``Prog.awaitAny => waits (← `(tactic| refine Rule.awaitAny _ (by assumption) (by assumption) ?_))
  | ``Prog.run => next g (← `(tactic| refine Rule.run _ ?_ ?_))
  | ``Prog.anyOf => next g (← `(tactic| refine Rule.anyOf _ ?_))
  | ``Prog.loop => waits (← `(tactic| refine Rule.loop _ (by assumption) (by assumption) ?_ ?_))
  | ``Prog.forkN => next g (← `(tactic| refine Rule.forkN _ ?_ ?_))
  | ``now => next g (← `(tactic| refine Rule.now _ ?_ ?_ ?_)) (called p)
  | ``later => waits (← `(tactic| first | refine Rule.looks _ (fun _ => rfl) (by assumption) (by assumption) ?_ | refine Rule.later _ (by assumption) (by assumption) ?_)) (called p)
  | _ =>
    let some p' ← unfoldDefinition? p | throwError "`prove_claim` doesn't know this: {p}"
    walk code at_ (← g.replaceTargetDefEq (mkAppN goal.getAppFn (args.set! 5 p')))

/-- Proves a claim of `Awaitproof/Claims.lean` about a request that `tool/overlapping.ts` wrote down. -/
elab "prove_claim" : tactic => do
  evalTactic (← `(tactic| first | refine Limit.proved ?_ | refine Once.proved ?_ | refine Balance.proved ?_))
  let g ← getMainGoal
  g.withContext do
    let some request := (← instantiateMVars (← g.getType)).getForallBody.getAppArgs[5]? | throwError "not a claim about a request"
    let .const n _ := request.getAppFn | throwError "`prove_claim` needs the request that the tool wrote down, such as `Code.request o`"
    let code := (← getEnv).constants.fold (init := #[]) fun all m c => if m.getPrefix == n.getPrefix && c.isDefinition then all.push m else all
    walk code "At the start" g
  replaceMainGoal []
end

end Awaitproof.Claims
