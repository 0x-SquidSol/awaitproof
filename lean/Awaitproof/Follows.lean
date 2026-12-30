import Awaitproof.Source
import Lean

/-!
# Proving that a translation does what the source does

`tool/records.ts` translates a function, and `Source.lean` says what the TypeScript does. Nothing here has to be trusted: it only
helps to write proofs, and Lean checks these.
-/
set_option autoImplicit false
namespace Awaitproof.Source
variable {K R α : Type}

theorem result_some (r : R) (js : R → V K) : result (some r) js = .ok (js r) := rfl
theorem result_bind (x : Option α) (f : α → Option R) (js : R → V K) : result (x.bind f) js = orThrow x fun a => result (f a) js := by
  cases x <;> rfl

/-! A test in the source runs from left to right, and stops as soon as it is known. `Says p` is a test that comes to `p`. -/

inductive Test where
  | is (b : Bool) | not (t : Test) | and (a b : Test) | or (a b : Test)
def Test.val : Test → Bool
  | is b => b
  | not t => !t.val
  | and a b => a.val && b.val
  | or a b => a.val || b.val
def Test.run : Test → (Bool → Out K) → Out K
  | is b, k => k b
  | not t, k => t.run fun b => k !b
  | and a b, k => a.run fun x => match x with | true => b.run k | false => k x
  | or a b, k => a.run fun x => match x with | true => k x | false => b.run k
theorem Test.run_val (t : Test) (k : Bool → Out K) : t.run k = k t.val := by
  induction t generalizing k with
  | is b => rfl
  | not t ih => simp only [run, val, ih]
  | and a b iha ihb => simp only [run, val, iha, ihb]; cases a.val <;> rfl
  | or a b iha ihb => simp only [run, val, iha, ihb]; cases a.val <;> rfl

class Says (p : Prop) where
  test : Test
  right : test.val = true ↔ p
instance (n m : Nat) : Says (n = m) := ⟨.is (decide ((n : Int) = m)), by simp only [Test.val, decide_eq_true_eq]; omega⟩
instance (n m : Nat) : Says (n ≠ m) := ⟨.is (!decide ((n : Int) = m)), by simp only [Test.val, Bool.not_eq_true', decide_eq_false_iff_not]; omega⟩
instance (s t : String) : Says (s = t) := ⟨.is (decide (s = t)), by simp only [Test.val, decide_eq_true_eq]⟩
instance (s t : String) : Says (s ≠ t) := ⟨.is (!decide (s = t)), by simp only [Test.val, Bool.not_eq_true', decide_eq_false_iff_not, ne_eq]⟩
instance (p : Prop) [Says p] : Says (¬ p) := ⟨.not (Says.test p), by
  have h := Says.right (p := p)
  cases e : (Says.test p).val <;> simp_all [Test.val]⟩
instance (p q : Prop) [Says p] [Says q] : Says (p ∧ q) := ⟨.and (Says.test p) (Says.test q), by rw [Test.val, Bool.and_eq_true, Says.right, Says.right]⟩
instance (p q : Prop) [Says p] [Says q] : Says (p ∨ q) := ⟨.or (Says.test p) (Says.test q), by rw [Test.val, Bool.or_eq_true, Says.right, Says.right]⟩

theorem decide_says (p : Prop) [Decidable p] [Says p] : decide p = (Says.test p).val := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, Says.right]

/-- Throws if the test in the source comes to `true`. -/
def stopOr (p : Prop) [Says p] (k : Unit → Out K) : Out K := (Says.test p).run fun | true => .throws | false => k ()
theorem result_stop (p : Prop) [Decidable p] [Says p] (f : Unit → Option R) (js : R → V K) :
    result ((Bytes.stopIf p).bind f) js = stopOr p fun a => result (f a) js := by
  rw [stopOr, Test.run_val, ← decide_says]
  by_cases h : p
  · simp only [Bytes.stopIf, h, ite_true, decide_true]; rfl
  · simp only [Bytes.stopIf, h, ite_false, decide_false]; rfl

theorem kept_map {β : Type} (f : α → β) (l : List (Bool × α)) : (Bytes.kept l).map f = Bytes.kept (l.map fun (b, a) => (b, f a)) := by
  induction l with
  | nil => rfl
  | cons x l ih => obtain ⟨b, a⟩ := x; cases b <;> simp [Bytes.kept, ih]

section
open Lean Elab Tactic Meta

/-- `result x js = …`, read by read, and `last` looks at what is given at the end. -/
partial def follow (last : Expr → MetaM Simp.Result) (js x : Expr) : MetaM (Expr × Expr) := do
  let start ← mkAppM ``result #[x, js]
  let go (f step : Expr) (wrap : Expr → MetaM Expr) (type : Expr) : MetaM (Expr × Expr) :=
    withLocalDeclD `a type fun a => do
      let (r, h) ← follow last js (f.beta #[a])
      let k ← mkLambdaFVars #[a] r
      let before ← mkLambdaFVars #[a] (← mkAppM ``result #[f.beta #[a], js])
      let same ← mkAppM ``funext #[← mkLambdaFVars #[a] h]
      let motive ← withLocalDeclD `k (← inferType before) fun k => do mkLambdaFVars #[k] (← wrap k)
      return (← wrap k, ← mkEqTrans step (← mkCongrArg motive same))
  match x.getAppFnArgs with
  | (``Bind.bind, #[_, _, _, _, first, f]) | (``Option.bind, #[_, _, first, f]) =>
    let type := (← whnfR (← inferType first)).appArg!
    match first.getAppFnArgs with
    | (``Bytes.stopIf, #[p, _]) =>
      let step ← mkAppM ``result_stop #[p, f, js]
      go f step (fun k => mkAppM ``stopOr #[p, k]) type
    | _ => go f (← mkAppM ``result_bind #[first, f, js]) (fun k => mkAppM ``orThrow #[first, k]) type
  | (``Option.some, #[_, r]) =>
    let r ← last (js.beta #[r])
    let out ← mkAppOptM ``Out.ok #[none, r.expr]
    let h ← match r.proof? with
      | some h => mkCongrArg (← withLocalDeclD `v (← inferType r.expr) fun v => do mkLambdaFVars #[v] (← mkAppM ``Out.ok #[v])) h
      | none => mkEqRefl out
    return (out, ← mkExpectedTypeHint h (← mkEq start out))
  | _ => throwError "not a read: {x}"

/-- Proves `the source = result translation js`. It writes down how the translation runs, and then only Lean's kernel looks
whether the source runs like that. `js` and the translation are unfolded where they are named between the brackets. -/
elab "follows" "[" names:ident,* "]" : tactic => withMainContext do
  let g ← getMainGoal
  let some (type, source, right) := (← instantiateMVars (← g.getType)).eq? | throwError "not an equation"
  let (``result, #[_, _, x, js]) := right.getAppFnArgs | throwError "no `result` on the right"
  let names ← names.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let some x ← unfoldDefinition? x | throwError "the translation has no definition"
  let mut lemmas : SimpTheorems := {}
  for n in names do lemmas ← lemmas.addDeclToUnfold n
  for n in [``kept_map, ``List.map_cons, ``List.map_nil, ``decide_says] do lemmas ← lemmas.addConst n
  let context ← Simp.mkContext (simpTheorems := #[lemmas]) (congrTheorems := ← getSimpCongrTheorems)
  let (after, h) ← follow (fun e => do return (← simp e context).1) js x.headBeta
  let level ← getLevel type
  let runs := mkApp2 (mkConst ``Eq.refl [level]) type source
  g.assign (mkApp6 (mkConst ``Eq.trans [level]) type source after right runs (← mkEqSymm h))
end

end Awaitproof.Source
