import PercolatorTs.SourceClaim
import PercolatorTs.GeneratedKeeperSource
import PercolatorTs.GeneratedWireSource

/-!
# What `keeper.ts` gets and gives, as JavaScript has it

`marketJs`, `legJs` and `portfolioJs` stand in `SourceClaim.lean`: they are what the `readMarket` and `readPortfolio` in `records.ts` give.
-/
namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM.Verify Percolator

/-- `Markets`: a `Map` from the text of a key to a market. -/
def marketsJs (markets : String → Option Rec.Market) : V Pubkey := .map fun x => match markets x with
  | some m => marketJs m
  | none => .undefined
/-- `ours`: a `Set`, or nothing. -/
def oursJs : Option (String → Bool) → V Pubkey
  | some has => .set has
  | none => .undefined
/-- `At<Portfolio>` -/
structure ReadAt where
  key : Pubkey
  value : ReadPortfolio
def atJs (a : ReadAt) : V Pubkey := .obj [("key", .made a.key), ("value", portfolioJs a.value)]
/-- The same, as the translation has it. -/
def ReadAt.seen (a : ReadAt) : At := { key := a.key, value := a.value.seen }
/-- What `takerFor` gives: somebody with a number of contracts, or `null`. -/
def pickedJs : Option (ReadAt × Int) → V Pubkey
  | some (t, n) => .obj [("taker", atJs t), ("contracts", .big n)]
  | none => .null

/-- What `smallestPiece` gives: a number, or `null`. -/
def orNullJs : Option Int → V Pubkey
  | some n => .big n
  | none => .null

/-- What a function of the source gives, and what its translation gives, when these are the same elements, and all of them are from
    `xs`: `js` is how one looks in JavaScript, and `pr` is what the translation has of it. -/
def SameList {α β : Type} (js : α → V Pubkey) (pr : α → β) (xs : List α) (o : Out Pubkey) (x : Option (List β)) : Prop :=
  ∃ ys : Option (List α), o = result ys (fun ys => .list (ys.map js)) ∧ x = ys.map (·.map pr) ∧ ∀ zs, ys = some zs → ∀ z ∈ zs, z ∈ xs

/-- The same for `takerFor`: the one that is picked is from `takers`. -/
def SamePick (takers : List ReadAt) (o : Out Pubkey) (x : Option (Option (Int × At))) : Prop :=
  ∃ y : Option (Option (ReadAt × Int)), o = result y pickedJs ∧ x = y.map (·.map fun (t, n) => (n, t.seen)) ∧ ∀ t n, y = some (some (t, n)) → t ∈ takers

/-- What `sales` gives for a position. Here nothing is lost: the translation has the same five values. -/
def saleJs : Int × Pubkey × Int × Int × Bool → V Pubkey := fun (limit, market, marketId, maxQty, takerBuys) =>
  .obj [("market", .made market), ("marketId", .big marketId), ("takerBuys", .bool takerBuys), ("maxQty", .big maxQty), ("limit", .big limit)]

/-- What `wire.ts` imports, as far as it matters here: `new PublicKey(text)` does what `ofText` says. -/
def web3Text (ofText : String → Option Pubkey) : World Pubkey where
  new_ file name args := match args with
    | [.str x] => if file = "@solana/web3.js" ∧ name = "PublicKey" then some (ofText x) else none
    | _ => none

/-- What `keeper.ts` imports: the values of `wire.ts`, which are worked out from that file, and keys with `toBase58()`
    and `equals(…)`, which says whether two are the same. Nothing is known of `core.ts`, so whatever uses that is stuck. -/
def keeperImports (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) : World Pubkey where
  method k name args := match args with
    | [] => if name = "toBase58" then some (some (.str (toBase58 k))) else none
    | [.made other] => if name = "equals" then some (some (.bool (decide (k = other)))) else none
    | _ => none
  value file name := if file = "./wire.js" then match Wire.source.value (web3Text ofText) name with
    | .ok v => some v
    | _ => none
    else none

end PercolatorTs
