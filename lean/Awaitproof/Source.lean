import Awaitproof.Bytes

/-!
# What a small part of TypeScript means

`tool/source.ts` writes a TypeScript file down as a `File`: its syntax, without the types. This page says what running it does.
So it is a page to read and to trust, and `tool/test/source.ts` compares it with Node.

There is no `=`, no loop and no object that changes, because none of these can be written down: they become `other`. What isn't
known here gives `stuck`, which is never the same as an answer. So whoever proves that a function gives an answer has also
proved that it stays inside this page.
-/
set_option autoImplicit false
namespace Awaitproof.Source

/-- What stands on the left of a `const`, or for a parameter: a name, or `[a, , b]`. -/
inductive Pat where
  | name (x : String)
  | list (parts : List (Option Pat))
deriving Inhabited

mutual
inductive Exp where
  | num (n : Nat) | big (n : Nat) | str (s : String) | bool (b : Bool)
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
  | throw
  | other (text : String)
/-- `case "x": …` -/
inductive Case where
  | mk (is : String) (body : List Stmt)
end

/-- What stands at the top of a file. -/
inductive Top where
  | const (x : String) (e : Exp)
  | func (x : String) (params : List Param) (body : List Stmt)

/-- `exports`: the name for other files, and the name in this one. `imports`: what comes from other files, but not types. -/
structure File where
  imports : List String
  exports : List (String × String)
  body : List Top

/-- A value. `K` is what the imported class makes. -/
inductive V (K : Type) where
  | num (n : Int) | big (n : Int) | str (s : String) | bool (b : Bool) | undefined
  | list (l : List (V K))
  | obj (fields : List (String × V K))
  | fn (params : List Param) (body : List Stmt) (env : List (String × V K))
  | bytes (b : ByteArray)
  | made (k : K)
  /-- A `const` whose line wasn't reached yet. -/
  | notYet
  /-- Not a value: a statement was run, and it didn't `return`. -/
  | next

inductive Out (K : Type) where
  | ok (v : V K) | throws | stuck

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
def namesIn : List (Option Pat) → List String
  | [] => []
  | none :: r => namesIn r
  | some p :: r => p.names ++ namesIn r
end

mutual
/-- `none`: there is no such element, or it isn't a list. -/
def Pat.bind : Pat → V K → Env K → Option (Env K)
  | .name x, v, env => some ((x, v) :: env)
  | .list ps, .list l, env => bindAll ps l env
  | .list _, _, _ => none
def bindAll : List (Option Pat) → List (V K) → Env K → Option (Env K)
  | [], _, env => some env
  | _ :: _, [], _ => none
  | none :: ps, _ :: l, env => bindAll ps l env
  | some p :: ps, v :: l, env => match p.bind v env with
    | some env => bindAll ps l env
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

/-- `a sign b` -/
def operate : String → V K → V K → Option (V K)
  | "+", .num a, .num b => if exact (a + b) then some (.num (a + b)) else none
  | "-", .num a, .num b => if exact (a - b) then some (.num (a - b)) else none
  -- `0 * -1` is `-0`, which isn't quite the same as `0`
  | "*", .num a, .num b => if exact (a * b) && !(decide (a * b = 0) && (decide (a < 0) || decide (b < 0))) then some (.num (a * b)) else none
  | "<", .num a, .num b => some (.bool (decide (a < b)))
  | "<=", .num a, .num b => some (.bool (decide (a ≤ b)))
  | ">", .num a, .num b => some (.bool (decide (b < a)))
  | ">=", .num a, .num b => some (.bool (decide (b ≤ a)))
  | "===", .num a, .num b => some (.bool (decide (a = b)))
  | "!==", .num a, .num b => some (.bool (!decide (a = b)))
  | "===", .str a, .str b => some (.bool (decide (a = b)))
  | "!==", .str a, .str b => some (.bool (!decide (a = b)))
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
  /-- The answer is a `V.list`: `f(x, i)` for each `x`. What `map` gives as a third argument, the list, can't be used here. -/
  | each (f : V K) (l : List (V K)) (i : Nat)

section
variable (make : ByteArray → Option K) (file : File) (top : Env K)

/-- A name leads to the nearest place where it is made. -/
def look (env : Env K) (x : String) : Option (V K) := match find env x with
  | some v => some v
  | none => find top x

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
  | _, _, _ => .stuck

/-- Which elements `filter` keeps. -/
def kept (l : List (V K)) (tests : List (V K)) : Option (List (Bool × V K)) := match l, tests with
  | [], [] => some []
  | x :: l, .bool b :: tests => match kept l tests with
    | some r => some ((b, x) :: r)
    | none => none
  | _, _ => none

/-- One step of running. `go` runs what is left. -/
def step (go : Ask K → (V K → Out K) → Out K) : Ask K → (V K → Out K) → Out K
  | .exp env e, k => match e with
    | .num n => if exact n then k (.num n) else .stuck
    | .big n => k (.big n)
    | .str s => k (.str s)
    | .bool b => k (.bool b)
    | .var x => match look top env x with
      | some .notYet => .stuck
      | some v => k v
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
      | .list l, .num (.ofNat n) => orStuck l[n]? k
      | _, _ => .stuck
    | .call f args => go (.exp env f) fun f => go (.items env args) fun
      | .list args => go (.call f args) k
      | _ => .stuck
    | .method (.var o) name args => match look top env o with
      | some .notYet => .stuck
      | some v => go (.items env args) (onValue v name k)
      | none => if file.imports.contains o then .stuck else go (.items env args) fun args => match o, name, args with
        | "Array", "from", .list [.obj [("length", .num (.ofNat n))], f] => go (.each f (List.replicate n .undefined) 0) k
        | _, _, .list args => orStuck (library o name args) k
        | _, _, _ => .stuck
    | .method on name args => go (.exp env on) fun v => go (.items env args) (onValue v name k)
    -- there may be only one import: `make` is about that one
    | .new_ c args => match look top env c, decide (file.imports = [c]) with
      | none, true => go (.items env args) fun
        | .list [.bytes b] => orThrow (make b) fun x => k (.made x)
        | _ => .stuck
      | _, _ => .stuck
    | .not e => go (.exp env e) fun
      | .bool b => k (.bool !b)
      | _ => .stuck
    | .neg e => go (.exp env e) fun
      | .num n => if n = 0 then .stuck else k (.num (-n))
      | .big n => k (.big (-n))
      | _ => .stuck
    | .and a b => go (.exp env a) fun
      | .bool true => go (.exp env b) k
      | .bool false => k (.bool false)
      | _ => .stuck
    | .or a b => go (.exp env a) fun
      | .bool true => k (.bool true)
      | .bool false => go (.exp env b) k
      | _ => .stuck
    | .op s a b => go (.exp env a) fun a => go (.exp env b) fun b => orStuck (operate s a b) k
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
    | .if_ c yes no :: r => go (.exp env c) fun
      | .bool true => go (.stmts env (.block yes :: r)) k
      | .bool false => go (.stmts env (.block no :: r)) k
      | _ => .stuck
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
    | .throw :: _ => .throws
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
  | .each f l i, k => match l with
    | [] => match f with
      | .fn .. => k (.list [])
      | _ => .stuck
    | x :: r => go (.call f [x, .num i, .notYet]) fun v => go (.each f r (i + 1)) fun
      | .list l => k (.list (v :: l))
      | _ => .stuck
where
  onValue (v : V K) (name : String) (k : V K → Out K) : V K → Out K
    | .list args => match v, name, args with
      | .list l, "map", [f] => go (.each f l 0) k
      | .list l, "filter", [f] => go (.each f l 0) fun
        | .list tests => orStuck (kept l tests) fun r => k (.list (Bytes.kept r))
        | _ => .stuck
      | _, _, _ => method v name args k
    | _ => .stuck

/-- Runs, for at most so many steps inside each other. -/
def run : Nat → Ask K → (V K → Out K) → Out K
  | 0 => fun _ _ => .stuck
  | n + 1 => step make file top (run n)
end

/-- More than enough: what isn't done then is `stuck`. -/
def STEPS : Nat := 1000

/-- Node loads a file from the top to the bottom. Its functions are there from the start, and each `const` from its line on. -/
def load (make : ByteArray → Option K) (file : File) (k : Env K → Out K) : Out K :=
  go file.body (file.body.map fun
    | .const x _ => (x, .notYet)
    | .func x ps b => (x, .fn ps b []))
where
  go : List Top → Env K → Out K
    | [], top => k top
    | .const x e :: r, top => run make file top STEPS (.exp [] e) fun v => go r (put top x v)
    | .func .. :: r, top => go r top

/-- What another file gets when it calls what this one exports as `name`. -/
def File.call (file : File) (make : ByteArray → Option K) (name : String) (args : List (V K)) : Out K :=
  load make file fun top => match file.exports.find? (·.1 = name) with
    | some (_, x) => orStuck (find top x) fun f => run make file top STEPS (.call f args) .ok
    | none => .stuck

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
  if name = "map" || name = "filter" then args = 1 else
  ["toString", "subarray", "readUInt8", "readUInt16LE", "readUInt32LE", "readBigUInt64LE"].contains name

def Param.names : Param → List String
  | .mk p _ => p.names

section
variable (imports : List String)
/-! `names` are those that are made in the file and can be seen from here. `side`: this stands on a side of `+`, `===` and so on, which
gives a number, a text or a yes or no. There a field or an element may stand too. -/
mutual
def Exp.quiet (side : Bool) (names : List String) : Exp → Bool
  | .num _ | .big _ | .str _ | .bool _ => true
  | .var x => names.contains x
  | .list l => itemsQuiet names l
  | .obj l => partsQuiet names l
  | .fn ps b => let names := ps.flatMap Param.names ++ names; paramsQuiet names ps && stmtsQuiet (declared b ++ names) b
  | .get e x => (side || x = "length") && e.quiet false names
  | .at_ e i => (side || match i with | .num _ => true | _ => false) && e.quiet false names && i.quiet false names
  | .and a b | .or a b => a.quiet false names && b.quiet false names
  | .op _ a b => a.quiet true names && b.quiet true names
  | .call f l => f.quiet false names && itemsQuiet names l
  | .method e name l => itemsQuiet names l && match e with
    | .var x => if names.contains x then looks name l.length
      else ["Object", "Math", "Array"].contains x && !imports.contains x && libraryLooks name l.length
    | e => looks name l.length && e.quiet false names
  | .new_ c l => imports.contains c && !names.contains c && itemsQuiet names l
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
  | .mk _ none :: r => paramsQuiet names r
  | .mk _ (some e) :: r => e.quiet false names && paramsQuiet names r
def stmtsQuiet (names : List String) : List Stmt → Bool
  | [] => true
  | .const _ e :: r | .exp e :: r | .ret (some e) :: r => e.quiet false names && stmtsQuiet names r
  | .ret none :: r | .throw :: r => stmtsQuiet names r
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
