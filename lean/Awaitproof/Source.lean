import Awaitproof.Bytes
import Awaitproof.Js

/-!
# What a small part of TypeScript means

`tool/source.ts` writes a TypeScript file down as a `File`: its syntax, without the types. This page says what running it does.
So it is a page to read and to trust, and `tool/test/source.ts` compares it with Node.

There is no `=`, no loop and no object that changes, because none of these can be written down: they become `other`. (`sort` does
change a list, and may only be used on one that was just made, see `fresh`.) What isn't
known here gives `stuck`, which is never the same as an answer. So whoever proves that a function gives an answer has also
proved that it stays inside this page.
-/
set_option autoImplicit false
namespace Awaitproof.Source

/-- What stands on the left of a `const`, or for a parameter: a name, `[a, , b]`, or `{ a, b: c }`. -/
inductive Pat where
  | name (x : String)
  | list (parts : List (Option Pat))
  | obj (parts : List (String × Pat))
deriving Inhabited

mutual
inductive Exp where
  | num (n : Int) | big (n : Int) | str (s : String) | bool (b : Bool) | null
  | var (x : String)
  | list (items : List Item)
  | obj (parts : List Part)
  | fn (params : List Param) (body : List Stmt)
  | get (e : Exp) (field : String)
  | at_ (e i : Exp)
  | call (f : Exp) (args : List Item)
  | method (on : Exp) (name : String) (args : List Item)
  | new_ (cls : String) (args : List Item)
  | not (e : Exp) | neg (e : Exp)
  | and (a b : Exp) | or (a b : Exp)
  /-- `a ?? b` -/
  | orElse (a b : Exp)
  /-- `c ? a : b` -/
  | cond (c a b : Exp)
  | op (sign : String) (a b : Exp)
  | other (text : String)
/-- In a list, or between the brackets of a call: `e` or `...e`. -/
inductive Item where
  | one (e : Exp) | spread (e : Exp)
/-- In an object: `x: e` or `...e`. -/
inductive Part where
  | field (x : String) (e : Exp) | spread (e : Exp)
inductive Param where
  | mk (p : Pat) (default : Option Exp)
inductive Stmt where
  | const (p : Pat) (e : Exp)
  | ret (e : Option Exp)
  | exp (e : Exp)
  | if_ (c : Exp) (yes no : List Stmt)
  | block (body : List Stmt)
  | switch (e : Exp) (cases : List Case)
  /-- `throw new Error(…)`: what is worked out for the text. The text itself is left out. -/
  | throw (parts : List Item)
  | other (text : String)
/-- `case "x": …` -/
inductive Case where
  | mk (is : String) (body : List Stmt)
end

/-- What stands at the top of a file. -/
inductive Top where
  | const (x : String) (e : Exp)
  | func (x : String) (params : List Param) (body : List Stmt)

/-- `import { theirs as here } from "file"`. For `import * as here`, `theirs` is `*`. -/
structure Import where
  here : String
  file : String
  theirs : String

/-- `exports`: the name for other files, and the name in this one. `imports`: what comes from other files, but not types. -/
structure File where
  imports : List Import
  exports : List (String × String)
  body : List Top

/-- A value. `K` is what imported classes make. -/
inductive V (K : Type) where
  | num (n : Int) | big (n : Int) | str (s : String) | bool (b : Bool) | undefined | null
  | list (l : List (V K))
  | obj (fields : List (String × V K))
  | fn (params : List Param) (body : List Stmt) (env : List (String × V K))
  | bytes (b : ByteArray)
  | made (k : K)
  /-- A `Map` and a `Set` that somebody else made. The keys are texts. `get` gives `undefined` for a key that isn't there. -/
  | map (get : String → V K) | set (has : String → Bool)
  /-- A `const` whose line wasn't reached yet. -/
  | notYet
  /-- Not a value: a statement was run, and it didn't `return`. -/
  | next

inductive Out (K : Type) where
  | ok (v : V K) | throws | stuck

/-- What other files do. That is assumed, or proved from these files, by whoever uses this page. All three are functions here, so
    what they do depends on nothing else and changes nothing. `none` means that it isn't known, and `some none` that it throws. -/
structure World (K : Type) where
  /-- `new theirs(…)` for a class of `file`. -/
  new_ (file theirs : String) (args : List (V K)) : Option (Option K) := none
  /-- `k.name(…)`. An object or a list that it gives is made anew each time. -/
  method (k : K) (name : String) (args : List (V K)) : Option (Option (V K)) := none
  /-- A value that `file` exports as `theirs`. -/
  value (file theirs : String) : Option (V K) := none

variable {K : Type}
abbrev Env (K : Type) := List (String × V K)

def find : Env K → String → Option (V K)
  | [], _ => none
  | (y, v) :: rest, x => if y = x then some v else find rest x

/-- Another value for a name that is there keeps its place, and a new name goes to the end. -/
def put : Env K → String → V K → Env K
  | [], x, v => [(x, v)]
  | (y, w) :: rest, x, v => if y = x then (y, v) :: rest else (y, w) :: put rest x v

/-- Names of fields for which this is so. Not for `2`, which JavaScript puts first, and not for `__proto__`. -/
def plainName (x : String) : Bool := match x.toByteArray.data.toList with
  | [] => false
  | c :: _ => !(48 ≤ c.toNat && c.toNat ≤ 57) && !decide (x = "__proto__")

/-- Whole numbers that a `number` holds exactly. -/
def exact (n : Int) : Bool := -9007199254740991 ≤ n && n ≤ 9007199254740991

mutual
def Pat.names : Pat → List String
  | .name x => [x]
  | .list ps => namesIn ps
  | .obj ps => namesInFields ps
def namesIn : List (Option Pat) → List String
  | [] => []
  | none :: r => namesIn r
  | some p :: r => p.names ++ namesIn r
def namesInFields : List (String × Pat) → List String
  | [] => []
  | (_, p) :: r => p.names ++ namesInFields r
end

mutual
/-- `none`: there is no such element or field, or it isn't a list or an object. -/
def Pat.bind : Pat → V K → Env K → Option (Env K)
  | .name x, v, env => some ((x, v) :: env)
  | .list ps, .list l, env => bindAll ps l env
  | .obj ps, .obj o, env => bindFields ps o env
  | _, _, _ => none
def bindAll : List (Option Pat) → List (V K) → Env K → Option (Env K)
  | [], _, env => some env
  | _ :: _, [], _ => none
  | none :: ps, _ :: l, env => bindAll ps l env
  | some p :: ps, v :: l, env => match p.bind v env with
    | some env => bindAll ps l env
    | none => none
def bindFields : List (String × Pat) → Env K → Env K → Option (Env K)
  | [], _, env => some env
  | (x, p) :: ps, o, env => match find o x with
    | some v => match p.bind v env with
      | some env => bindFields ps o env
      | none => none
    | none => none
end

/-- The names of a block hide those outside from its first line on. -/
def hide (env : Env K) : List String → Env K
  | [] => env
  | x :: r => (x, .notYet) :: hide env r
def declared : List Stmt → List String
  | [] => []
  | .const p _ :: r => p.names ++ declared r
  | _ :: r => declared r

/-- Is it taken for `true` or for `false` in an `if`, and by `&&`, `||`, `!` and `? :`? -/
def truth : V K → Option Bool
  | .bool b => some b
  | .undefined | .null => some false
  | .num n | .big n => some (!decide (n = 0))
  | .str s => some (!decide (s = ""))
  | .list _ | .obj _ | .fn .. | .bytes _ | .made _ | .map _ | .set _ => some true
  | .notYet | .next => none

/-- `v === null` -/
def isNull : V K → Option Bool
  | .null => some true
  | .notYet | .next => none
  | _ => some false

/-- `a sign b`. `/` for `bigint`s stands in `step`, because it can throw. -/
def operate : String → V K → V K → Option (V K)
  | "+", .num a, .num b => if exact (a + b) then some (.num (a + b)) else none
  | "-", .num a, .num b => if exact (a - b) then some (.num (a - b)) else none
  -- `0 * -1` is `-0`, which isn't quite the same as `0`
  | "*", .num a, .num b => if exact (a * b) && !(decide (a * b = 0) && (decide (a < 0) || decide (b < 0))) then some (.num (a * b)) else none
  -- a `bigint` has no largest value, but for the memory
  | "+", .big a, .big b => some (.big (a + b))
  | "-", .big a, .big b => some (.big (a - b))
  | "*", .big a, .big b => some (.big (a * b))
  | "<<", .big a, .big (.ofNat n) => if n ≤ 1024 then some (.big (a * 2 ^ n)) else none
  | "<", .num a, .num b | "<", .big a, .big b => some (.bool (decide (a < b)))
  | "<=", .num a, .num b | "<=", .big a, .big b => some (.bool (decide (a ≤ b)))
  | ">", .num a, .num b | ">", .big a, .big b => some (.bool (decide (b < a)))
  | ">=", .num a, .num b | ">=", .big a, .big b => some (.bool (decide (b ≤ a)))
  | "===", .num a, .num b | "===", .big a, .big b => some (.bool (decide (a = b)))
  | "!==", .num a, .num b | "!==", .big a, .big b => some (.bool (!decide (a = b)))
  | "===", .str a, .str b => some (.bool (decide (a = b)))
  | "!==", .str a, .str b => some (.bool (!decide (a = b)))
  | "===", a, .null => (isNull a).map .bool
  | "!==", a, .null => (isNull a).map fun b => .bool (!b)
  | _, _, _ => none

/-- `Object.fromEntries` -/
def fromEntries : List (V K) → Env K → Option (Env K)
  | [], o => some o
  | .list [.str x, v] :: r, o => if plainName x then fromEntries r (put o x v) else none
  | _, _ => none
def putAll : Env K → Env K → Env K
  | o, [] => o
  | o, (x, v) :: r => putAll (put o x v) r
def largest : Int → List (V K) → Option Int
  | m, [] => some m
  | m, .num n :: r => largest (if m < n then n else m) r
  | _, _ => none

/-- What is asked of the machine below. Its answer goes to the function that is given with it. -/
inductive Ask (K : Type) where
  | exp (env : Env K) (e : Exp)
  /-- The answer is a `V.list`. -/
  | items (env : Env K) (l : List Item)
  /-- The answer is a `V.obj`: `sofar` and what follows. -/
  | parts (env : Env K) (l : List Part) (sofar : Env K)
  /-- The answer is what is returned, or `V.next`. -/
  | stmts (env : Env K) (l : List Stmt)
  | call (f : V K) (args : List (V K))
  /-- Binds the parameters in `env`, and runs the body. -/
  | enter (env : Env K) (params : List Param) (args : List (V K)) (body : List Stmt)

section
variable (world : World K) (file : File) (top : Env K)

/-- A name leads to the nearest place where it is made. -/
def look (env : Env K) (x : String) : Option (V K) := match find env x with
  | some v => some v
  | none => find top x
/-- The import of this name, if nothing in the file hides it. -/
def imported (env : Env K) (x : String) : Option Import := match look top env x with
  | some _ => none
  | none => file.imports.find? (·.here = x)
/-- `x` is what JavaScript itself has under this name. -/
def builtIn (env : Env K) (x : String) : Bool := (look top env x).isNone && (imported file top env x).isNone

/-- A method of `Object`, `Math` or `Array` that needs no function. -/
def library : String → String → List (V K) → Option (V K)
  | "Object", "entries", [.obj o] => some (.list (o.map fun (x, v) => .list [.str x, v]))
  | "Object", "values", [.obj o] => some (.list (o.map (·.2)))
  | "Object", "fromEntries", [.list l] => match fromEntries l [] with
    | some o => some (.obj o)
    | none => none
  | "Math", "max", .num n :: r => match largest n r with
    | some m => some (.num m)
    | none => none
  | _, _, _ => none

def orThrow {α : Type} (x : Option α) (k : α → Out K) : Out K := match x with
  | some a => k a
  | none => .throws
def orStuck {α : Type} (x : Option α) (k : α → Out K) : Out K := match x with
  | some a => k a
  | none => .stuck

/-- A method of a value. -/
def method (v : V K) (name : String) (args : List (V K)) (k : V K → Out K) : Out K := match v, name, args with
  | .bytes b, "readUInt8", [.num (.ofNat n)] => orThrow (Bytes.read8 b n) fun x => k (.num x.toNat)
  | .bytes b, "readUInt16LE", [.num (.ofNat n)] => orThrow (Bytes.read16 b n) fun x => k (.num x.toNat)
  | .bytes b, "readUInt32LE", [.num (.ofNat n)] => orThrow (Bytes.read32 b n) fun x => k (.num x.toNat)
  | .bytes b, "readBigUInt64LE", [.num (.ofNat n)] => orThrow (Bytes.read64 b n) fun x => k (.big x.toNat)
  | .bytes b, "subarray", [.num (.ofNat i), .num (.ofNat j)] => k (.bytes (b.extract i j))
  | .bytes b, "toString", [.str "latin1", .num (.ofNat i), .num (.ofNat j)] => k (.str (Bytes.latin1 b i j))
  | .map get, "get", [.str x] => k (get x)
  | .set has, "has", [.str x] => k (.bool (has x))
  | .made a, _, _ => orStuck (world.method a name args) fun r => orThrow r k
  | _, _, _ => .stuck

/-- Which elements `filter` keeps. -/
def kept (l : List (V K)) (tests : List (V K)) : Option (List (Bool × V K)) := match l, tests with
  | [], [] => some []
  | x :: l, t :: tests => match truth t, kept l tests with
    | some b, some r => some ((b, x) :: r)
    | _, _ => none
  | _, _ => none

/-- What `flatMap` makes of the lists that its function gave. JavaScript takes anything else as one element; that is stuck here. -/
def flat : List (V K) → Option (List (V K))
  | [] => some []
  | .list l :: r => (flat r).map (l ++ ·)
  | _ => none

/-! Going through a list. `f` gets an element and its number. JavaScript also gives it the list, and that can't be used here. -/
section
variable (go : Ask K → (V K → Out K) → Out K) (f : V K)
/-- `f(x, i)` for each `x`. -/
def each : List (V K) → Nat → (List (V K) → Out K) → Out K
  | [], _, k => k []
  | x :: r, i, k => go (.call f [x, .num i, .notYet]) fun v => each r (i + 1) fun l => k (v :: l)
/-- `every`: stops at the first `x` for which `f` says no. -/
def every : List (V K) → Nat → (V K → Out K) → Out K
  | [], _, k => k (.bool true)
  | x :: r, i, k => go (.call f [x, .num i, .notYet]) fun v => orStuck (truth v) fun
    | true => every r (i + 1) k
    | false => k (.bool false)
/-- `find`: the first `x` for which `f` says yes, or `undefined`. `f` isn't asked about those behind it. -/
def findIn : List (V K) → Nat → (V K → Out K) → Out K
  | [], _, k => k .undefined
  | x :: r, i, k => go (.call f [x, .num i, .notYet]) fun v => orStuck (truth v) fun
    | true => k x
    | false => findIn r (i + 1) k
/-- `reduce` -/
def reduce : List (V K) → Nat → V K → (V K → Out K) → Out K
  | [], _, sum, k => k sum
  | x :: r, i, sum, k => go (.call f [sum, x, .num i, .notYet]) fun sum => reduce r (i + 1) sum k
/-- `f(a, b)`, when it is a number. -/
def compared (a b : V K) : Option Int := match go (.call f [a, b]) .ok with
  | .ok (.num n) => some n
  | _ => none
end

def isDefined : V K → Bool
  | .undefined => false
  | _ => true
def isFn : V K → Bool
  | .fn .. => true
  | _ => false

/-- `l.sort(f)`. The standard says what comes out only when `f` is consistent, that is when it puts these elements in an order
    (`Js.Consistent`). It says too that elements that `f` calls equal keep their places. Then there is only one possible answer,
    and `Js.put` finds it: it puts an element before the first that isn't smaller. In all other cases this is stuck, also when an
    element is `undefined`: `f` isn't asked about these. -/
def sorted (cmp : V K → V K → Option Int) (l : List (V K)) : Option (List (V K)) :=
  let number a b := (cmp a b).getD 0
  if (l.all isDefined && l.all fun a => l.all fun b => (cmp a b).isSome) = true ∧ Js.Consistent number l then some (l.foldr (Js.put number) []) else none

/-- A list that was made just here, so nobody else has it. -/
def fresh : Exp → Bool
  | .method _ name _ => name = "map" || name = "filter"
  | _ => false

/-- `BigInt`, `Object`, `Math` and `Array` are those of JavaScript, unless something in the file has this name. -/
def isBigInt (env : Env K) : Exp → Bool
  | .var x => x = "BigInt" && builtIn file top env x
  | _ => false
def isLibrary (env : Env K) : Exp → Bool
  | .var x => (x = "Object" || x = "Math" || x = "Array") && builtIn file top env x
  | _ => false

/-- One step of running. `go` runs what is left. -/
def step (go : Ask K → (V K → Out K) → Out K) : Ask K → (V K → Out K) → Out K
  | .exp env e, k => match e with
    | .num n => if exact n then k (.num n) else .stuck
    | .big n => k (.big n)
    | .str s => k (.str s)
    | .bool b => k (.bool b)
    | .null => k .null
    | .var x => match look top env x with
      | some .notYet => .stuck
      | some v => k v
      | none => match imported file top env x with
        | some i => orStuck (world.value i.file i.theirs) k
        | none => .stuck
    | .list l => go (.items env l) k
    | .obj l => go (.parts env l []) k
    | .fn ps body => k (.fn ps body env)
    | .get e x => go (.exp env e) fun
      | .obj o => orStuck (find o x) k
      | .list l => if x = "length" then k (.num l.length) else .stuck
      | .bytes b => if x = "length" then k (.num b.size) else .stuck
      | _ => .stuck
    | .at_ e i => go (.exp env e) fun v => go (.exp env i) fun i => match v, i with
      | .obj o, .str x => orStuck (find o x) k
      | .list l, .num (.ofNat n) => k (l[n]?.getD .undefined)
      | _, _ => .stuck
    | .call f args => match f, isBigInt file top env f with
      | _, true => go (.items env args) fun
        | .list [.num n] => k (.big n)
        | _ => .stuck
      | f, false => go (.exp env f) fun f => go (.items env args) fun
        | .list args => go (.call f args) k
        | _ => .stuck
    | .method on name args => match on, isLibrary file top env on with
      | .var o, true => go (.items env args) fun args => match o, name, args with
        | "Array", "from", .list [.obj [("length", .num (.ofNat n))], f] =>
          if isFn f then each go f (List.replicate n .undefined) 0 fun l => k (.list l) else .stuck
        | _, _, .list args => orStuck (library o name args) k
        | _, _, _ => .stuck
      | on, _ => go (.exp env on) fun v => go (.items env args) fun args => match v, name, args with
        | .list l, "map", .list [f] => if isFn f then each go f l 0 fun l => k (.list l) else .stuck
        | .list l, "flatMap", .list [f] => if isFn f then each go f l 0 fun ls => orStuck (flat ls) fun l => k (.list l) else .stuck
        | .list l, "filter", .list [f] =>
          if isFn f then each go f l 0 fun tests => orStuck (kept l tests) fun r => k (.list (Bytes.kept r)) else .stuck
        | .list l, "every", .list [f] => if isFn f then every go f l 0 k else .stuck
        | .list l, "find", .list [f] => if isFn f then findIn go f l 0 k else .stuck
        | .list l, "reduce", .list [f, start] => if isFn f then reduce go f l 0 start k else .stuck
        | .list l, "sort", .list [f] =>
          if isFn f && fresh on then orStuck (sorted (compared go f) l) fun l => k (.list l) else .stuck
        | _, _, .list args => method world v name args k
        | _, _, _ => .stuck
    | .new_ c args => orStuck (imported file top env c) fun i => go (.items env args) fun
      | .list args => orStuck (world.new_ i.file i.theirs args) fun r => orThrow r fun a => k (.made a)
      | _ => .stuck
    | .not e => go (.exp env e) fun v => orStuck (truth v) fun b => k (.bool !b)
    | .neg e => go (.exp env e) fun
      | .num n => if n = 0 then .stuck else k (.num (-n))
      | .big n => k (.big (-n))
      | _ => .stuck
    | .and a b => go (.exp env a) fun v => orStuck (truth v) fun
      | true => go (.exp env b) k
      | false => k v
    | .or a b => go (.exp env a) fun v => orStuck (truth v) fun
      | true => k v
      | false => go (.exp env b) k
    | .orElse a b => go (.exp env a) fun
      | .undefined | .null => go (.exp env b) k
      | v => k v
    | .cond c a b => go (.exp env c) fun v => orStuck (truth v) fun
      | true => go (.exp env a) k
      | false => go (.exp env b) k
    | .op s a b => go (.exp env a) fun a => go (.exp env b) fun b => match s, a, b with
      -- towards zero, and dividing by zero throws
      | "/", .big a, .big b => if b = 0 then .throws else k (.big (a.tdiv b))
      | s, a, b => orStuck (operate s a b) k
    | .other _ => .stuck
  | .items env l, k => match l with
    | [] => k (.list [])
    | .one e :: r => go (.exp env e) fun v => go (.items env r) fun
      | .list l => k (.list (v :: l))
      | _ => .stuck
    | .spread e :: r => go (.exp env e) fun
      | .list l => go (.items env r) fun
        | .list m => k (.list (l ++ m))
        | _ => .stuck
      | _ => .stuck
  | .parts env l o, k => match l with
    | [] => k (.obj o)
    | .field x e :: r => go (.exp env e) fun v => if plainName x then go (.parts env r (put o x v)) k else .stuck
    | .spread e :: r => go (.exp env e) fun
      | .obj p => go (.parts env r (putAll o p)) k
      | _ => .stuck
  | .stmts env l, k => match l with
    | [] => k .next
    | .const p e :: r => go (.exp env e) fun v => orStuck (p.bind v env) fun env => go (.stmts env r) k
    | .ret none :: _ => k .undefined
    | .ret (some e) :: _ => go (.exp env e) k
    | .exp e :: r => go (.exp env e) fun _ => go (.stmts env r) k
    | .if_ c yes no :: r => go (.exp env c) fun v => orStuck (truth v) fun
      | true => go (.stmts env (.block yes :: r)) k
      | false => go (.stmts env (.block no :: r)) k
    | .block b :: r => go (.stmts (hide env (declared b)) b) fun
      | .next => go (.stmts env r) k
      | v => k v
    | .switch e cases :: r => go (.exp env e) fun
      | .str s => match cases.find? (fun | .mk is _ => is = s) with
        -- a case has to end in a `return`: `next` would go on in the case below
        | some (.mk _ b) => go (.stmts (hide env (cases.flatMap fun | .mk _ b => declared b)) [.block b]) fun
          | .next => .stuck
          | v => k v
        | none => go (.stmts env r) k
      | _ => .stuck
    | .throw l :: _ => go (.items env l) fun _ => .throws
    | .other _ :: _ => .stuck
  | .call f args, k => match f with
    | .fn ps body env => go (.enter (hide env (ps.flatMap fun | .mk p _ => p.names)) ps args body) fun
      | .next => k .undefined
      | v => k v
    | _ => .stuck
  | .enter env ps args body, k => match ps with
    | [] => go (.stmts env [.block body]) k
    | .mk p d :: ps =>
      let rest := args.tail
      let bound (v : V K) := orStuck (p.bind v env) fun env => go (.enter env ps rest body) k
      match args.head?.getD .undefined, d with
      | .undefined, some d => go (.exp env d) bound
      | v, _ => bound v

/-- Runs, for at most so many steps inside each other. -/
def run : Nat → Ask K → (V K → Out K) → Out K
  | 0 => fun _ _ => .stuck
  | n + 1 => step world file top (run n)
end

/-- More than enough: what isn't done then is `stuck`. -/
def STEPS : Nat := 1000

/-- Node loads a file from the top to the bottom. Its functions are there from the start, and each `const` from its line on. -/
def load (world : World K) (file : File) (k : Env K → Out K) : Out K :=
  go file.body (file.body.map fun
    | .const x _ => (x, .notYet)
    | .func x ps b => (x, .fn ps b []))
where
  go : List Top → Env K → Out K
    | [], top => k top
    | .const x e :: r, top => run world file top STEPS (.exp [] e) fun v => go r (put top x v)
    | .func .. :: r, top => go r top

/-- What another file gets for the name `name`. -/
def File.value (file : File) (world : World K) (name : String) : Out K :=
  load world file fun top => orStuck (file.exports.find? (·.1 = name)) fun (_, x) => orStuck (find top x) .ok

/-- What another file gets when it calls what this one exports as `name`. -/
def File.call (file : File) (world : World K) (name : String) (args : List (V K)) : Out K :=
  load world file fun top => orStuck (file.exports.find? (·.1 = name)) fun (_, x) =>
    orStuck (find top x) fun f => run world file top STEPS (.call f args) .ok

/-- Another way for the later calls: when nothing that is made at the top of the file is an object that could change, there is nothing
    to remember from one call to the next. (A function made there may only use what is made there too.) What the file does to what
    JavaScript comes with, or to objects of others, this doesn't see. -/
def File.keepsNothing (file : File) (world : World K) : Bool :=
  match load world file fun top => .ok (.bool (top.all fun
    | (_, .num _) | (_, .big _) | (_, .str _) | (_, .bool _) | (_, .undefined) | (_, .null) | (_, .fn _ _ []) => true
    | _ => false)) with
  | .ok (.bool b) => b
  | _ => false

/-- A world where the class `name` of `file` makes a `K` of bytes, or throws (`none`), and nothing else is known. -/
def World.ofBytes (file name : String) (make : ByteArray → Option K) : World K where
  new_ f n args := match args with
    | [.bytes b] => if f = file ∧ n = name then some (make b) else none
    | _ => none

/-- What a translated function gives, said as an answer of the source: `none` is a throw, and `js` is how what it gives looks in
    JavaScript. -/
def result {R : Type} (x : Option R) (js : R → V K) : Out K := match x with
  | some r => .ok (js r)
  | none => .throws

/-!
## A file that changes nothing

`File.call` is about a file that was just loaded. `changesNothing` is there for the later calls: it looks at the text of the whole
file, also at functions that are never called, for anything that could change an object. This is a check and no proof. There is
no theorem about it, because the rules above don't know objects that change.

The idea: of the methods that JavaScript comes with, only some that look are called, and every other function that is called or
handed on is one of the file, or was given to it. A
function that JavaScript comes with could only be got out of an object by its name, as in `o.x` or `o[x]`, and what comes out of that may
only be compared and reckoned with. What other files do with an object that they get from this one, also in a function that they
give to it, isn't in the file, so this says nothing about it.
-/

/-- Methods of `Object`, `Math` and `Array` that only look, and with how many arguments: `from` would hand on a third one as `this`. -/
def libraryLooks (name : String) (args : Nat) : Bool :=
  if name = "from" then args = 2 else ["entries", "values", "fromEntries", "max"].contains name
/-- The same for methods of a value. Not `values` and `entries`: those of a list give something that is used up by looking. -/
def looks (name : String) (args : Nat) : Bool :=
  if ["map", "flatMap", "filter", "every", "find"].contains name then args = 1 else if name = "reduce" then args = 2 else
  ["toString", "subarray", "readUInt8", "readUInt16LE", "readUInt32LE", "readBigUInt64LE"].contains name

def Param.names : Param → List String
  | .mk p _ => p.names
/-- `{ a }` takes a field out, and so it could take out a function that JavaScript comes with. -/
def Pat.quiet : Pat → Bool
  | .name _ => true
  | .list ps => ps.all fun
    | none | some (.name _) => true
    | _ => false
  | .obj _ => false

section
variable (imports : List Import)
def isImport (x : String) : Bool := imports.any (·.here = x)
/-! `names` are those that are made in the file and can be seen from here. `side`: this stands on a side of `+`, `===` and so on, which
gives a number, a text or a yes or no. There a field or an element may stand too. -/
mutual
def Exp.quiet (side : Bool) (names : List String) : Exp → Bool
  | .num _ | .big _ | .str _ | .bool _ | .null => true
  | .var x => names.contains x
  | .list l => itemsQuiet names l
  | .obj l => partsQuiet names l
  | .fn ps b => let names := ps.flatMap Param.names ++ names; paramsQuiet names ps && stmtsQuiet (declared b ++ names) b
  | .get e x => (side || x = "length") && e.quiet false names
  | .at_ e i => (side || match i with | .num _ => true | _ => false) && e.quiet false names && i.quiet false names
  | .and a b | .or a b | .orElse a b => a.quiet false names && b.quiet false names
  | .cond c a b => c.quiet false names && a.quiet false names && b.quiet false names
  | .op _ a b => a.quiet true names && b.quiet true names
  | .call f l => f.quiet false names && itemsQuiet names l
  | .method e name l => itemsQuiet names l && match e with
    | .var x => if names.contains x then looks name l.length
      else ["Object", "Math", "Array"].contains x && !isImport imports x && libraryLooks name l.length
    | e => looks name l.length && e.quiet false names
  | .new_ c l => isImport imports c && !names.contains c && itemsQuiet names l
  | .not e | .neg e => e.quiet false names
  | .other _ => false
def itemsQuiet (names : List String) : List Item → Bool
  | [] => true
  | .one e :: r | .spread e :: r => e.quiet false names && itemsQuiet names r
def partsQuiet (names : List String) : List Part → Bool
  | [] => true
  | .field _ e :: r | .spread e :: r => e.quiet false names && partsQuiet names r
def paramsQuiet (names : List String) : List Param → Bool
  | [] => true
  | .mk p none :: r => p.quiet && paramsQuiet names r
  | .mk p (some e) :: r => p.quiet && e.quiet false names && paramsQuiet names r
def stmtsQuiet (names : List String) : List Stmt → Bool
  | [] => true
  | .const p e :: r => p.quiet && e.quiet false names && stmtsQuiet names r
  | .exp e :: r | .ret (some e) :: r => e.quiet false names && stmtsQuiet names r
  | .throw l :: r => itemsQuiet names l && stmtsQuiet names r
  | .ret none :: r => stmtsQuiet names r
  | .if_ c a b :: r => c.quiet false names && stmtsQuiet (declared a ++ names) a && stmtsQuiet (declared b ++ names) b && stmtsQuiet names r
  | .block b :: r => stmtsQuiet (declared b ++ names) b && stmtsQuiet names r
  | .switch e l :: r => e.quiet false names && casesQuiet (l.flatMap (fun | .mk _ b => declared b) ++ names) l && stmtsQuiet names r
  | .other _ :: _ => false
def casesQuiet (names : List String) : List Case → Bool
  | [] => true
  | .mk _ b :: r => stmtsQuiet names b && casesQuiet names r
end
end

def File.changesNothing (file : File) : Bool :=
  let names := file.body.map fun
    | .const x _ | .func x _ _ => x
  file.body.all fun
    | .const _ e => e.quiet file.imports false names
    | .func _ ps b => (Exp.fn ps b).quiet file.imports false names

end Awaitproof.Source
