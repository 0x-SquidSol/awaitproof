import Percolator.Core.Proofs.ClearPositionWorks
import PercolatorTs.TakeoverProof
import PercolatorTs.ClearClaim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.ClearPosition (Call)

open Classical in
/-- The list, for any portfolio that was read right. -/
theorem dead_list {toBase58 : Pubkey → String} {c : Chain} {p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market}
    (read : HasRead toBase58 c p P markets) :
    Keeper.deadLegs toBase58 P markets = some ((positions c p).filter fun l => decide (Dead c l)) := by
  unfold Keeper.deadLegs
  rw [read.legs, Awaitproof.Js.filter_eq (P := Dead c)]
  · rfl
  · intro l hl
    have none_left : ((contracts l (marketAt c l.market) : Nat) : Int) = 0 ↔ contracts l (marketAt c l.market) = 0 := by omega
    simp only [counted read hl, status, side_flat, ne_eq, contracts_match l, none_left, Option.bind_eq_bind, Option.bind_some]
    unfold Dead
    by_cases h1 : l.side = SIDE_FLAT <;> by_cases h2 : (marketAt c l.market).status = STATUS_ACTIVE <;> simp [h1, h2]

theorem dead_matches : DeadMatches := by
  intro toBase58 c pid dex p P markets sane own read
  exact ⟨_, dead_list read, fun l => by simp, (List.filter_sublist.map _).nodup (one_each sane own)⟩

theorem clearing_works : ClearingWorks := by
  intro toBase58 r vault P markets sane covers own two w0 w1 long fresh read
  refine ⟨_, dead_list read, fun ⟨l, here, at_⟩ => ?_⟩
  have ⟨mine, open_, active, none_left⟩ : l ∈ positions r.c r.pfl.key ∧ Dead r.c l := by simpa using here
  have m : r.m = marketAt r.c l.market := by rw [at_]; rfl
  have market : MarketOf r.c r.pid r.dex r.mkt.key := at_ ▸ ((sane.2.1 r.pfl.key own).2.2.2 l mine).1
  refine Percolator.Core.Proofs.ClearPosition.itWorks r l vault two w0 w1 sane covers own ⟨long, market, mine, at_, open_, ?_, .inr ?_⟩
  · rw [m]; exact (fresh.1 l mine open_).1
  · rw [m]; exact ⟨active, none_left⟩

theorem no_dead_is_missed : NoDeadIsMissed := by
  intro toBase58 r P markets done active read
  have ⟨⟨l, ⟨_, _, mine, at_, open_, _, which⟩, _⟩, _⟩ := Percolator.Core.Proofs.ClearPosition.closesOnePosition r done
  have m : r.m = marketAt r.c l.market := by rw [at_]; rfl
  refine ⟨_, dead_list read, l, ?_, at_⟩
  have none_left : contracts l r.m = 0 := by
    rcases which with down | ⟨_, none_left⟩
    · rw [active] at down; exact absurd down (by decide)
    · exact none_left
  rw [m] at active none_left
  simpa using (⟨mine, open_, active, none_left⟩ : l ∈ positions r.c r.pfl.key ∧ Dead r.c l)

end PercolatorTs
