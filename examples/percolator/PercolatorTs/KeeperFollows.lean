import PercolatorTs.KeeperJs
import PercolatorTs.Generated
import Awaitproof.Agree

/-!
# The functions of `keeper.ts` that go through no list

For each: whoever calls it in the source gets what the translation gives. `n + 100` is how many steps may be left: at least 100. They
need fewer, so that there is room for a change.
-/
namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM.Verify Percolator

loaded Keeper.top : Pubkey := Keeper.source

/-- Calls a function of `keeper.ts`, with at least `n` steps left. -/
abbrev inKeeper (world : World Pubkey) (n : Nat) (f : V Pubkey) (args : List (V Pubkey)) (k : V Pubkey → Out Pubkey) : Out Pubkey :=
  run world Keeper.source Keeper.top n (.call f args) k

section
variable (w : World Pubkey) (n : Nat) (l : PlacedLeg) (m : Rec.Market) (a b : Int) (k : V Pubkey → Out Pubkey)

theorem divUp_follows : inKeeper w (n + 40) Keeper.top.divUp [.big a, .big b] k = orThrow (Keeper.divUp a b) fun r => k (.big r) := by
  agree [] keeping []
theorem max_follows : inKeeper w (n + 40) Keeper.top.max [.big a, .big b] k = k (.big (Keeper.max a b)) := by agree [] keeping []
theorem min_follows : inKeeper w (n + 40) Keeper.top.min [.big a, .big b] k = k (.big (Keeper.min a b)) := by agree [] keeping []

theorem isYoung_follows : inKeeper w (n + 40) Keeper.top.isYoung [marketJs m, .big a] k = k (.bool (Keeper.isYoung m a)) := by
  agree [] keeping []
theorem indexOf_follows : inKeeper w (n + 40) Keeper.top.indexOf [legJs l, marketJs m] k = k (.big (Keeper.indexOf l.toLeg m)) := by
  agree [] keeping []
theorem contractsOf_follows :
    inKeeper w (n + 100) Keeper.top.contractsOf [legJs l, marketJs m] k = orThrow (Keeper.contractsOf l.toLeg m) fun r => k (.big r) := by
  agree [] keeping []
theorem marginNeeded_follows : inKeeper w (n + 100) Keeper.top.marginNeeded [legJs l, marketJs m, .big a] k =
    orThrow (Keeper.marginNeeded l.toLeg m a) fun r => k (.big r) := by
  agree [divUp_follows w, max_follows w] keeping [Keeper.divUp, Keeper.max]
theorem payable_follows (limit : w.value "./wire.js" "U64_MAX" = some (.big Keeper.U64_MAX)) :
    inKeeper w (n + 100) Keeper.top.payable [marketJs m, .big a] k = orThrow (Keeper.payable m a) fun r => k (.big r) := by
  agree [min_follows w, max_follows w] keeping [Keeper.min, Keeper.max, Keeper.U64_MAX]
theorem spare_follows (p : ReadPortfolio) : inKeeper w (n + 100) Keeper.top.spare [portfolioJs p] k = k (.big (Keeper.spare p.seen)) := by
  agree [max_follows w] keeping [Keeper.max]
theorem affordable_follows :
    inKeeper w (n + 100) Keeper.top.affordable [.big a, marketJs m] k = orThrow (Keeper.affordable a m) fun r => k (.big r) := by
  agree [] keeping []
theorem marketOf_follows (toBase58 : Pubkey → String) (markets : String → Option Rec.Market)
    (text : ∀ key, w.method key "toBase58" [] = some (some (.str (toBase58 key)))) :
    inKeeper w (n + 100) Keeper.top.marketOf [marketsJs markets, legJs l] k = orThrow (Keeper.marketOf toBase58 markets l.toLeg) fun m => k (marketJs m) := by
  have := text l.market
  agree [] keeping []
theorem smallestPiece_follows (isCut : Bool) : inKeeper w (n + 100) Keeper.top.smallestPiece [marketJs m, .bool isCut] k =
    orThrow (Keeper.smallestPiece m isCut) fun r => k (orNullJs r) := by
  agree [divUp_follows w, max_follows w] keeping [Keeper.divUp, Keeper.max]
theorem portions_follows (limit : w.value "./wire.js" "U64_MAX" = some (.big Keeper.U64_MAX)) :
    inKeeper w (n + 200) Keeper.top.portions [.big a, legJs l, marketJs m] k = orThrow (Keeper.portions a l.toLeg m) fun r => k (.list (r.map .big)) := by
  agree [divUp_follows w, min_follows w, contractsOf_follows w, smallestPiece_follows w]
    keeping [Keeper.min, Keeper.divUp, Keeper.contractsOf, Keeper.smallestPiece, Keeper.U64_MAX]
end

end PercolatorTs
