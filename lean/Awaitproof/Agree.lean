import Awaitproof.Source
import Lean

/-!
# Running a source and its translation side by side

`agree` proves `a = b`, where `a` runs a source by the rules in `Source.lean` and `b` is what a translation gives. It runs both, and
when one of them comes to a test or to something that may throw, it looks at both cases. Calls of functions about which there is a
theorem already aren't run again. Nothing here has to be trusted: it builds a proof, and Lean checks that.
-/
set_option autoImplicit false
namespace Awaitproof.Source
open Lean Meta Elab Tactic

theorem bool_or (b : Bool) : b = true ∨ b = false := by cases b <;> simp
theorem option_or {α : Type} (x : Option α) : x = none ∨ ∃ a, x = some a := by cases x <;> simp
theorem not_true_of_false {b : Bool} (h : b = false) : ¬ b = true := by simp [h]
theorem not_and_left {p q : Prop} (h : ¬ p) : ¬ (p ∧ q) := fun x => h x.1
theorem not_and_right {p q : Prop} (h : ¬ q) : ¬ (p ∧ q) := fun x => h x.2
theorem not_or_both {p q : Prop} (h : ¬ p) (i : ¬ q) : ¬ (p ∨ q) := fun x => x.elim h i
theorem run_step {K : Type} (world : World K) (file : File) (top : Env K) (n : Nat) (ask : Ask K) (k : V K → Out K) :
    run world file top (n + 1) ask k = step world file top (run world file top n) ask k := rfl
theorem not_not_of {p : Prop} (h : p) : ¬ ¬ p := fun x => x h

namespace Agree

/-- A part of an expression, and the expression with something else in that place. -/
structure Place where
  what : Expr
  around : Expr → Expr
def Place.inside (p : Place) (around : Expr → Expr) : Place := ⟨p.what, fun e => around (p.around e)⟩
/-- What `what` is equal to, and a proof. Without a proof, both come to the same. -/
structure Fact where
  value : Expr
  proof : Option Expr
/-- `h : a = b`, where Lean only has to compute. -/
def same (a b : Expr) : MetaM Expr := do mkExpectedTypeHint (← mkEqRefl b) (← mkEq a b)
def Fact.get (f : Fact) (what : Expr) : MetaM Expr := match f.proof with
  | some h => return h
  | none => same what f.value
/-- `what = v` gives `around what = around v`. -/
def Place.congr (p : Place) (f : Fact) : MetaM Fact := do
  let h ← f.proof.mapM fun h => do mkCongrArg (.lam `x (← inferType p.what) (p.around (.bvar 0)) .default) h
  return ⟨p.around f.value, h⟩

/-- The proof `h`, where each `run … n` is a variable, and what `hidden` lists. Otherwise Lean's kernel may start to run something
    while it checks `h`, all the way to the end. -/
def withoutRunning (h : Expr) (hidden : Array Expr := #[]) : MetaM Expr := do
  let isRun (e : Expr) : Bool := e.isAppOfArity ``run 5 && !e.hasLooseBVars
  let found ← IO.mkRef hidden
  h.forEach fun x => do if isRun x then found.modify fun l => if l.contains x then l else l.push x
  let all ← found.get
  let index : Std.HashMap Expr Nat := Std.HashMap.ofList (all.toList.zip (List.range all.size))
  let rec go (i : Nat) (vars : Array Expr) : MetaM Expr := do
    if _ : i < all.size then withLocalDeclD `x (← inferType all[i]) fun v => go (i + 1) (vars.push v)
    else mkLambdaFVars vars (h.replace fun x => if x.isApp || x.isConst then index[x]?.bind (vars[·]?) else none)
  return mkAppN (← go 0 #[]) all
/-- `h : a = b`, because `b` is what `a` comes to. It never matters here how large a sum is, so each is a variable too. -/
def comesTo (a b : Expr) : MetaM Expr := do
  let isSum (e : Expr) : Bool := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Int.tdiv, ``HPow.hPow, ``Neg.neg].any e.isAppOf && !e.hasLooseBVars
  -- the goal as it was given may have `run` under a name of its own
  unless (a.find? (·.isConstOf ``run)).isSome do return ← same a b
  let found ← IO.mkRef (#[] : Array Expr)
  a.forEach' fun x => do
    if isSum x then if (← inferType x).isConstOf ``Int then
      found.modify fun l => if l.contains x then l else l.push x
      return false
    return true
  withoutRunning (← same a b) (← found.get)

/-- One side of the goal. The `steps` lead from its start to `since`, and `now` is what `since` comes to. -/
structure Side where
  start : Expr
  steps : Array Expr := #[]
  since : Expr := start
  now : Expr := start
deriving Inhabited

/-- With `now` proved. -/
def Side.settled (s : Side) : MetaM Side := do
  if s.now == s.since then return s
  return { s with steps := s.steps.push (← comesTo s.since s.now), since := s.now }
/-- `h : now = e` -/
def Side.step (s : Side) (e h : Expr) : MetaM Side := do
  let s ← s.settled
  return { s with steps := s.steps.push h, since := e, now := e }
/-- With `p.what` replaced by what it is equal to. -/
def Side.put (s : Side) (p : Place) (f : Fact) : MetaM Side := do
  let f ← p.congr f
  match f.proof with
  | some h =>
    let s ← s.settled
    s.step f.value (← withoutRunning (← mkExpectedTypeHint h (← mkEq s.now f.value)))
  | none => return { s with now := f.value }
/-- `start = now`, put together so that the proof doesn't get deep. -/
def Side.proof (s : Side) : MetaM Expr := do
  let s ← s.settled
  let rec all (i n fuel : Nat) : MetaM Expr := match fuel, n with
    | 0, _ | _, 0 => mkEqRefl s.start
    | _, 1 => pure s.steps[i]!
    | fuel + 1, n => do mkEqTrans (← all i (n / 2) fuel) (← all (i + n / 2) (n - n / 2) fuel)
  all 0 s.steps.size 64

/-- These aren't looked into: sums and comparisons, loops, and what is in `keep`. -/
def isClosed (keep : Name → Bool) (n : Name) : Bool :=
  [``find, ``run, ``each, ``every, ``findIn, ``reduce, ``sorted, ``Js.every, ``Js.find, ``Js.filter, ``Js.map, ``Js.flatMap, ``Js.reduce, ``flat, ``Js.Engine.sort, ``Decidable.decide, ``ite, ``dite].contains n || keep n ||
  [`Int, `Nat, `UInt8, `UInt16, `UInt32, `UInt64, `String, `ByteArray].any (·.isPrefixOf n) || (n.isStr && n.getString!.startsWith "instDecidable")

/-- Can a `match` look at this? -/
def isMade (env : Environment) (e : Expr) : Bool := e.isRawNatLit || e.isStringLit || match e.getAppFn with
  | .const n _ => env.isConstructor n
  | _ => false

/-- Sums, comparisons and numbers are left as they are written. -/
def isPlain (n : Name) : Bool :=
  [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HPow.hPow, ``Neg.neg, ``Nat.cast, ``OfNat.ofNat, ``LT.lt, ``LE.le, ``GT.gt, ``GE.ge, ``Eq, ``Ne, ``Not,
    ``And, ``Or].contains n

section
variable (keep : Name → Bool) (theorems : Array Expr)

/-- Unfolds everything but what is closed. -/
def looking {α : Type} (x : MetaM α) : MetaM α :=
  -- a `match` that can't go on stays as it is
  withCanUnfoldPred (fun _ info => return !isClosed keep info.name && !(← isMatcher info.name)) <| withTransparency .default x
/-- `e`, until its outermost part is known. -/
def reduced (e : Expr) : MetaM Expr := looking keep (whnf e)
/-- Do they come to the same? -/
def alike (a b : Expr) : MetaM Bool := looking keep (withNewMCtxDepth (isDefEq a b))

/-- Whether `p` is so, and a proof of that, when nothing in it is unknown. -/
def truthOf (p inst : Expr) : MetaM (Option (Bool × Expr)) := do
  if inst.hasFVar || inst.hasMVar then return none
  let r ← match p.getAppFnArgs with
    | (``Eq, #[_, .lit (.strVal a), .lit (.strVal b)]) => pure (mkConst (if a == b then ``true else ``false))
    | _ =>
      let .ok r := Kernel.whnf (← getEnv) (← getLCtx) (mkApp2 (mkConst ``Decidable.decide) p inst) | return none
      pure r
  let proof (rule : Name) (b : Expr) := mkApp3 (mkConst rule) p inst (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) b)
  return if r.isConstOf ``true then some (true, proof ``of_decide_eq_true r)
    else if r.isConstOf ``false then some (false, proof ``of_decide_eq_false r) else none

/-- `h : what = v` for a `v` that a `match` can look at, from what is known here. -/
def knownValue? (what : Expr) : MetaM (Option Fact) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (_, a, b) := (← instantiateMVars d.type).eq? then
      if isMade (← getEnv) b then if ← alike keep a what then return some ⟨b, ← mkExpectedTypeHint d.toExpr (← mkEq what b)⟩
  return none

/-- `e` reduced as far as a `match` in it can go on, and the part that has to be known then. -/
partial def stuckOn (e : Expr) : MetaM (Expr × Option Place) := do
  if [``ite, ``dite, ``Decidable.decide, ``find].any e.isAppOf then return (e, some ⟨e, id⟩)
  let env ← getEnv
  let into (d : Expr) (around : Expr → Expr) : MetaM (Expr × Option Place) := do
    let (d, place) ← stuckOn d
    if let some p := place then return (around d, some (p.inside around))
    let type ← whnf (← inferType d)
    return (around d, if type.isConstOf ``Bool || type.isAppOf ``Option then some ⟨d, around⟩ else none)
  match e.getAppFn with
  | .const n us =>
    let matcher ← getMatcherInfo? n
    let places : List Nat := if let some info := matcher then (List.range info.numDiscrs).map (info.getFirstDiscrPos + ·)
      else if let some (.recInfo info) := env.find? n then [info.getMajorIdx] else []
    let mut args := e.getAppArgs
    for i in places do
      let some a := args[i]? | return (e, none)
      let d ← reduced keep a
      args := args.set! i d
      unless isMade env d do let now := args; return ← into d fun d => mkAppN (.const n us) (now.set! i d)
    if matcher.isNone then return (e, none)
    -- a `match` may look at what is inside: `some v`, or a list of values
    for i in places do
      if let some (d, p) ← inside args[i]! 4 then
        let now := args
        let around (d : Expr) := mkAppN (.const n us) (now.set! i d)
        return (around d, some (p.inside around))
    -- a `match` on a text: whether it is the same as another has to be decided
    let some e ← withTransparency .all (delta? (mkAppN (.const n us) args)) | return (e, none)
    stuckOn (← reduced keep e.headBeta)
  | .proj s i b =>
    let d ← reduced keep b
    if isMade env d then return ← stuckOn (← reduced keep (mkAppN (.proj s i d) e.getAppArgs))
    into d fun d => mkAppN (.proj s i d) e.getAppArgs
  | _ => return (e, none)
where
  /-- The same for a part of what a `match` looks at. -/
  inside (e : Expr) (depth : Nat) : MetaM (Option (Expr × Place)) := do
    let .const n _ := e.getAppFn | return none
    unless depth > 0 && [``Option.some, ``List.cons, ``V.list].contains n do return none
    let mut args := e.getAppArgs
    for i in [1:args.size] do
      let type ← whnf (← inferType args[i]!)
      unless type.isAppOf ``V || type.isAppOf ``List && type.appArg!.isAppOf ``V do continue
      let d ← reduced keep args[i]!
      args := args.set! i d
      let now := args
      let around (d : Expr) := mkAppN e.getAppFn (now.set! i d)
      let (d, p) ← if isMade (← getEnv) d then
          let some (d, p) ← inside d (depth - 1) | continue
          pure (d, p)
        else
          let (d, some p) ← stuckOn d | continue
          pure (d, p)
      return some (around d, p.inside around)
    return none

/-- `e` with its parts reduced, up to the first part that has to be known: a test, or what a `match` waits for. -/
partial def opened (e : Expr) : MetaM (Expr × Option Place) := do
  if e.hasLooseBVars || !(e.isApp || e.isConst || e.isProj) then return (e, none)
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 || e.isAppOfArity ``Decidable.decide 2 || e.isAppOfArity ``find 3 then return (e, some ⟨e, id⟩)
  let parts (e : Expr) : MetaM (Expr × Option Place) := do
    let mut args := e.getAppArgs
    let info ← getFunInfoNArgs e.getAppFn args.size
    for i in [0:args.size] do
      unless info.paramInfo[i]?.all (·.isExplicit) do continue
      let (a, place) ← opened args[i]!
      args := args.set! i a
      if let some p := place then
        let now := args
        return (mkAppN e.getAppFn args, some (p.inside fun a => mkAppN e.getAppFn (now.set! i a)))
    return (mkAppN e.getAppFn args, none)
  match e.getAppFn with
  | .fvar _ => parts e
  | .const n _ => if (← getEnv).isConstructor n || isClosed keep n || isPlain n || (← isProp e) then parts e else reduce parts
  | _ => reduce parts
where
  /-- `e` goes on, or else its parts do. -/
  reduce (parts : Expr → MetaM (Expr × Option Place)) : MetaM (Expr × Option Place) := do
    let r ← reduced keep e
    let (r', place) ← stuckOn keep r
    if place.isSome then return (r', place)
    if r' == e then parts r' else opened r'

/-- What `find env x` comes to. -/
partial def lookUp (k env x : Expr) : MetaM Expr := do
  let v := mkApp (mkConst ``V) k
  let .lit (.strVal name) ← reduced keep x | throwError "this isn't known:{indentExpr x}"
  let rec go (env : Expr) : MetaM Expr := do
    match (← reduced keep env).getAppFnArgs with
    | (``List.nil, _) => return mkApp (mkConst ``Option.none [0]) v
    | (``List.cons, #[_, item, rest]) =>
      let (``Prod.mk, #[_, _, y, value]) := (← reduced keep item).getAppFnArgs | throwError "this isn't known:{indentExpr item}"
      let .lit (.strVal y) ← reduced keep y | throwError "this isn't known:{indentExpr y}"
      if y == name then return mkApp2 (mkConst ``Option.some [0]) v value else go rest
    | _ => throwError "this isn't known:{indentExpr env}"
  go env

mutual
/-- A proof of `p` or of `¬ p` (then it says `false`), or what has to be known for that. -/
partial def settle (p : Expr) : MetaM (Except Expr (Bool × Expr)) := do
  let p ← instantiateMVars p
  match p.getAppFnArgs with
  | (``Not, #[q]) => negated q
  | (``Ne, #[_, a, b]) => negated (← mkEq a b)
  | (``And, #[a, b]) =>
    match ← settle a with
    | .error e => return .error e
    | .ok (false, h) => return .ok (false, ← mkAppOptM ``not_and_left #[a, b, h])
    | .ok (true, h) => match ← settle b with
      | .error e => return .error e
      | .ok (false, i) => return .ok (false, ← mkAppOptM ``not_and_right #[a, b, i])
      | .ok (true, i) => return .ok (true, ← mkAppM ``And.intro #[h, i])
  | (``Or, #[a, b]) =>
    match ← settle a with
    | .error e => return .error e
    | .ok (true, h) => return .ok (true, ← mkAppOptM ``Or.inl #[a, b, h])
    | .ok (false, h) => match ← settle b with
      | .error e => return .error e
      | .ok (true, i) => return .ok (true, ← mkAppOptM ``Or.inr #[a, b, i])
      | .ok (false, i) => return .ok (false, ← mkAppM ``not_or_both #[h, i])
  | (``Eq, #[.const ``Bool _, a, .const ``Bool.true _]) =>
    match ← boolean a with
    | .error e => return .error e
    | .ok (true, h) => return .ok (true, h)
    | .ok (false, h) => return .ok (false, ← mkAppM ``not_true_of_false #[h])
  | _ =>
    let as (r : Bool × Expr) : MetaM (Except Expr (Bool × Expr)) := return .ok (r.1, ← mkExpectedTypeHint r.2 (if r.1 then p else mkNot p))
    let (q, place) ← opened keep p
    if let some place := place then
      match ← further place.what with
      | .error e => return .error e
      | .ok f =>
        let f ← place.congr f
        match ← settle f.value, f.proof with
        | .error e, _ => return .error e
        | .ok r, none => return ← as r
        | .ok (true, i), some h => return ← as (true, ← mkEqMPR h i)
        | .ok (false, i), some h => return ← as (false, ← mkEqMPR (← mkCongrArg (mkConst ``Not) h) i)
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless ← isProp t do continue
      if ← alike keep t q then return ← as (true, d.toExpr)
      if let some n := t.not? then if ← alike keep n q then return ← as (false, d.toExpr)
    return .error q
/-- The same for `¬ q`. -/
partial def negated (q : Expr) : MetaM (Except Expr (Bool × Expr)) := do
  match ← settle q with
  | .error e => return .error e
  | .ok (true, h) => return .ok (false, ← mkAppM ``not_not_of #[h])
  | .ok (false, h) => return .ok (true, h)
/-- `h : b = true` or `h : b = false` -/
partial def boolean (b : Expr) : MetaM (Except Expr (Bool × Expr)) := do
  let r ← reduced keep b
  if r.isConstOf ``true || r.isConstOf ``false then return .ok (r.isConstOf ``true, ← same b r)
  let (r, place) ← stuckOn keep r
  let place := place.getD ⟨r, id⟩
  match ← further place.what with
  | .error e => return .error e
  | .ok f =>
    let s ← Side.put { start := r } place f
    match ← boolean s.now with
    | .error e => return .error e
    | .ok (v, i) => return .ok (v, ← mkExpectedTypeHint (← mkEqTrans (← s.proof) i) (← mkEq b (mkConst (if v then ``true else ``false))))
/-- `what`, one step further, or what has to be known for that. -/
partial def further (what : Expr) : MetaM (Except Expr Fact) := do
  let args := what.getAppArgs
  if what.isAppOfArity ``find 3 then return .ok ⟨← lookUp keep args[0]! args[1]! args[2]!, none⟩
  let isIte := what.isAppOfArity ``ite 5 || what.isAppOfArity ``dite 5
  unless isIte || what.isAppOfArity ``Decidable.decide 2 do
    -- both sides may have the same call with its arguments written differently
    let (q, place) ← opened keep what
    let as (f : Fact) : MetaM (Except Expr Fact) := return .ok ⟨f.value, ← f.proof.mapM fun h => do mkExpectedTypeHint h (← mkEq what f.value)⟩
    if let some place := place then
      if place.what == what then return .error what
      match ← further place.what with
      | .error e => return .error e
      | .ok f =>
        let f ← place.congr f
        match ← further f.value with
        | .error e => return .error e
        | .ok g => match f.proof with
          | none => return ← as g
          | some h => return ← as ⟨g.value, ← mkEqTrans h (← g.get f.value)⟩
    match ← knownValue? keep q with
    | some f => return ← as f
    | none => return .error q
  let p := args[if isIte then 1 else 0]!
  let inst := args[if isIte then 2 else 1]!
  if let some (t, h) ← truthOf p inst then
    let v := if !isIte then mkConst (if t then ``true else ``false) else
      let v := args[if t then 3 else 4]!; if what.isAppOf ``dite then v.beta #[h] else v
    return .ok ⟨v, none⟩
  match ← settle p with
  | .error e => return .error e
  | .ok (t, h) =>
    if what.isAppOf ``dite then throwError "this isn't known:{indentExpr what}"
    if isIte then
      let rule := mkConst (if t then ``ite_eq_left else ``ite_eq_right) what.getAppFn.constLevels!
      return .ok ⟨args[if t then 3 else 4]!, mkAppN rule #[p, inst, h, args[0]!, args[3]!, args[4]!]⟩
    else return .ok ⟨mkConst (if t then ``true else ``false), mkApp3 (mkConst (if t then ``decide_eq_true else ``decide_eq_false)) p inst h⟩
end

/-- `n + k`, or a number. -/
partial def fuelLess (fuel : Expr) : MetaM (Option Expr) := do
  let fuel ← instantiateMVars fuel
  if let some n ← getNatValue? fuel then return if n = 0 then none else some (mkNatLit (n - 1))
  match fuel.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, n, k]) =>
    let some k ← getNatValue? k | return none
    if k = 0 then fuelLess n else return some (if k = 1 then n else mkNatAdd n (mkNatLit (k - 1)))
  | _ => return none

/-- Is it a call of the same function? This is quick, and then the two have to be unified. -/
def sameCode (a b : Expr) : MetaM Bool := do
  let code (ask : Expr) : MetaM (Option (Expr × Expr)) := do
    let_expr Ask.call _ f _ := ask | return none
    let_expr V.fn _ ps body _ := ← reduced keep f | return none
    return some (ps, body)
  match ← code a, ← code b with
  | some a, some b => return a == b
  | _, _ => return false

/-- Runs until it comes to something that isn't known, or to the end. -/
partial def go (s : Side) : MetaM (Side × Option Expr) := do
  let e ← reduced keep s.now
  let s := { s with now := e }
  let fn := e.getAppFn
  if fn.isConstOf ``run then
    let args := e.getAppArgs
    if h : args.size = 7 then
      let ask ← reduced keep args[5]
      let e := mkAppN fn (args.set! 5 ask)
      -- a call that there is a theorem about, or one more step
      if ask.isAppOf ``Ask.call then
        for t in theorems do
          let rule ← inferType t
          let (ms, _, type) ← forallMetaTelescope rule
          let some (_, l, _) := type.eq? | continue
          let l ← reduced keep l
          unless l.isAppOfArity ``run 7 do continue
          unless ← sameCode keep l.getAppArgs[5]! ask do continue
          if ← looking keep (isDefEq l e) then
            for m in ms do
              if (← instantiateMVars m).isMVar then if ← isProp (← inferType m) then m.mvarId!.assumption
            let h ← instantiateMVars (mkAppN t ms)
            if h.hasExprMVar then continue
            let l ← instantiateMVars l
            let s ← s.step l (← same (← s.settled).now l)
            -- what the theorem says, with nothing done to it yet
            let r := ((rule.getForallBodyMaxDepth ms.size).instantiateRev (← ms.mapM instantiateMVars)).appArg!
            return ← go { ← s.step r (← mkExpectedTypeHint h (← mkEq l r)) with now := r.headBeta }
      let some less ← fuelLess args[4] | return (s, none)
      let l := mkAppN fn #[args[0], args[1], args[2], args[3], mkNatAdd less (mkNatLit 1), ask, args[6]]
      let s ← s.step l (← same (← s.settled).now l)
      return ← go (← s.step (mkAppN (mkConst ``step) #[args[0], args[1], args[2], args[3], mkAppN fn #[args[0], args[1], args[2], args[3], less], ask, args[6]])
        (mkAppN (mkConst ``run_step) #[args[0], args[1], args[2], args[3], less, ask, args[6]]))
    return (s, none)
  let (e, some place) ← stuckOn keep e | return (s, none)
  let s := { s with now := e }
  match ← further keep place.what with
  | .ok f => go (← s.put place f)
  | .error e => return (s, some e)

/-- Settles what is left to test inside of an answer. -/
partial def tidy (s : Side) : MetaM (Side × Option Expr) := do
  let s ← s.settled
  let (e, place) ← opened keep s.now
  -- here the sums themselves may be written differently
  let s ← if e == s.now then pure s else s.step e (← withoutRunning (← same s.now e))
  let some place := place | return (s, none)
  match ← further keep place.what with
  | .ok f => tidy (← s.put place f)
  | .error e => return (s, some e)

/-- Both cases of something unknown. -/
def bothCases (g : MVarId) (what : Expr) : MetaM (List MVarId) := g.withContext do
  if ← isProp what then
    let (yes, no) ← g.byCases what `h
    return [yes.mvarId, no.mvarId]
  let type ← whnf (← inferType what)
  let h ← if type.isConstOf ``Bool then mkAppM ``bool_or #[what] else if type.isAppOf ``Option then mkAppM ``option_or #[what]
    else throwError "this isn't known:{indentExpr what}"
  let (h, g) ← (← g.assert `h (← inferType h) h).intro1P
  (← g.cases h).toList.flatMapM fun s => s.mvarId.withContext do
    let some (Expr.fvar x) := s.fields[0]? | throwError "no case"
    if (← x.getType).isAppOf ``Exists then return (← s.mvarId.cases x).toList.map (·.mvarId) else return [s.mvarId]

/-- Proves the goal. It leaves the cases where the source comes to a loop, and those where the two differ. -/
partial def solve (g : MVarId) (depth : Nat := 200) : MetaM (List MVarId) := g.withContext do
  if depth = 0 then throwError "too many cases"
  let some (_, a, b) := (← instantiateMVars (← g.getType)).consumeMData.eq? | throwError "not an equation"
  let rest (l r : Side) : MetaM MVarId := do
    let new ← mkFreshExprSyntheticOpaqueMVar (← mkEq l.now r.now)
    g.assign (← mkEqTrans (← l.proof) (← mkEqTrans new (← mkEqSymm (← r.proof)))); return new.mvarId!
  let more (l r : Side) (what : Expr) : MetaM (List MVarId) := do (← bothCases (← rest l r) what).flatMapM fun g => solve g (depth - 1)
  let r : Side := { start := b }
  let (l, u) ← go keep theorems { start := a }
  if let some what := u then return ← more l r what
  if [``each, ``every, ``findIn, ``reduce].any l.now.isAppOf then return [← rest l r]
  let (r, u) ← go keep theorems r
  if let some what := u then return ← more l r what
  if l.now == r.now then (← rest l r).assign (← mkEqRefl l.now); return []
  -- the answers in full, so that they are written in the same way
  let (l, u) ← tidy keep l
  if let some what := u then return ← more l r what
  let (r, u) ← tidy keep r
  if let some what := u then return ← more l r what
  let g ← rest l r
  if ← alike keep l.now r.now then g.assign (← mkEqRefl l.now); return []
  return [g]
end
end Agree

/-- `agree [theorems] keeping [names]`: see the top of this file. What is translated and has a theorem has to be under `keeping`. -/
elab "agree" "[" ts:term,* "]" "keeping" "[" ns:ident,* "]" : tactic => withMainContext do
  let ts ← ts.getElems.mapM fun t => Term.withSynthesize (elabTerm t none)
  let ns ← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let g ← getMainGoal
  let type ← instantiateMVars (← g.getType)
  let proof ← mkFreshExprSyntheticOpaqueMVar type
  let rest ← Agree.solve ns.contains ts proof.mvarId!
  -- a proof that is done goes to Lean's kernel as it is
  let proof ← instantiateMVars proof
  g.assign (← if rest.isEmpty then mkAuxTheorem type proof else pure proof)
  replaceMainGoal rest

/-- The same for the left side alone, in a goal `P a …`: it is run as far as it goes, or to a loop. -/
elab "ahead" "[" ts:term,* "]" "keeping" "[" ns:ident,* "]" : tactic => withMainContext do
  let ts ← ts.getElems.mapM fun t => Term.withSynthesize (elabTerm t none)
  let ns ← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n
  let g ← getMainGoal
  let type := (← instantiateMVars (← g.getType)).consumeMData
  let args := type.getAppArgs
  let some i ← args.findIdxM? fun a => return (← whnfR (← inferType a)).isAppOf ``Out | throwError "nothing to run"
  let (s, _) ← Agree.go ns.contains ts { start := args[i]! }
  let around (e : Expr) := mkAppN type.getAppFn (args.set! i e)
  let new ← mkFreshExprSyntheticOpaqueMVar (around s.now)
  let proof ← s.proof
  let h ← mkAuxTheorem (← mkEq args[i]! s.now) proof
  g.assign (← mkEqMPR (← mkCongrArg (.lam `x (← inferType args[i]!) (around (.bvar 0)) .default) h) new)
  replaceMainGoal [new.mvarId!]

/-- `loaded top : K := file` says what `file` has at its top once it is loaded, when its functions are the only thing that has to be
    made: `top.f` is the function `f`, and `top` is all of it. That this is so, has to be proved. -/
elab "loaded " top:ident " : " k:term " := " file:ident : command => Command.liftTermElabM do
  let file ← realizeGlobalConstNoOverloadWithInfo file
  let k ← Term.withSynthesize (Term.elabType k)
  let v := mkApp (mkConst ``V) k
  let add (name : Name) (type value : Expr) : TermElabM Expr := do
    addAndCompile (.defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe }); return mkConst name
  let whnfAll (e : Expr) := withTransparency .default (whnf e)
  let mut rest ← whnfAll (mkApp (mkConst ``File.body) (mkConst file))
  let mut all := #[]
  while rest.isAppOfArity ``List.cons 3 do
    let item ← whnfAll rest.appFn!.appArg!
    let x := item.getAppArgs[0]!
    let .lit (.strVal name) ← whnfAll x | throwError "no name"
    let made ← match item.getAppFnArgs with
      | (``Top.func, #[_, ps, b]) => add (top.getId ++ .mkSimple name) v (mkApp4 (mkConst ``V.fn) k ps b (mkApp (mkConst ``List.nil [0]) (← mkAppM ``Prod #[mkConst ``String, v])))
      | (_, #[_, e]) => match (← whnfAll e).getAppFnArgs with
        | (``Exp.fn, #[ps, b]) => add (top.getId ++ .mkSimple name) v (mkApp4 (mkConst ``V.fn) k ps b (mkApp (mkConst ``List.nil [0]) (← mkAppM ``Prod #[mkConst ``String, v])))
        | (``Exp.num, #[n]) => pure (mkApp2 (mkConst ``V.num) k n)
        | (``Exp.big, #[n]) => pure (mkApp2 (mkConst ``V.big) k n)
        | _ => throwError "{name} isn't a function or a number"
      | _ => throwError "{name} isn't a function or a number"
    all := all.push (← mkAppM ``Prod.mk #[x, made])
    rest ← whnfAll rest.appArg!
  discard <| add top.getId (mkApp (mkConst ``Env) k) (← mkListLit (← mkAppM ``Prod #[mkConst ``String, v]) all.toList)

end Awaitproof.Source
