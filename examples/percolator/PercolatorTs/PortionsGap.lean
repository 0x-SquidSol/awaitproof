import PercolatorTs.PortionsClaim
import PercolatorTs.RefusedProof

/-! # The proof of `StillRefused` in `PortionsClaim.lean`: a chain as in `RefusedProof.lean`, and what the program does on it -/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call)
open Percolator.Core.Proofs.TakeoverExample

namespace Gap
abbrev accounts : List ChainAcct := three 35000004 70000004 0 40000000 (hundred 7000000 10000000)
abbrev chain : Chain := chainOf accounts

theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := here) ⟨by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts,
    by kernel_facts, by kernel_facts [Limits], by decide +kernel⟩
theorem fits (a : UInt64) (is : a ∈ [18446744073709551615, 4000000, 3999999, 3999998]) : AgaveTxBounds chain (metas here) signers (data a here) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at is
  rcases is with rfl | rfl | rfl | rfl <;> exact ⟨by decide, by decide +kernel, by decide +kernel⟩
def ask (a : UInt64) (is : a ∈ [18446744073709551615, 4000000, 3999999, 3999998]) : Call := callOf chain a here (fits a is)
def less : Call := ask 3999998 (by decide)

theorem works : less.ok := by
  have ⟨o, is⟩ := Option.isSome_iff_exists.mp (show (written chain 3999998 here).isSome = true by decide +kernel)
  exact runs _ is
end Gap

theorem still_refused : StillRefused := by
  have read : OwnRead Gap.chain (key 1) (key 10) [ownAt Gap.chain (key 21)] := own_read (by kernel_facts)
  have none_ : positions Gap.chain (key 21) = [] := List.length_eq_zero_iff.mp (by decide +kernel)
  refine ⟨Gap.less, ownAt Gap.chain (key 21), 4000000, 18446744073709551615, 4000000, 3999999, ⟨Gap.works, Gap.sane⟩, read, rfl,
    only_one Gap.sane read none_ (by decide +kernel) (by decide) (by unfold Carries; decide +kernel), by decide +kernel, by decide, by decide,
    by decide +kernel, fun x hx => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨Gap.ask 18446744073709551615 (by decide), ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, fails _ (Option.isNone_iff_eq_none.mp (by decide +kernel))⟩
  · exact ⟨Gap.ask 4000000 (by decide), ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, fails _ (Option.isNone_iff_eq_none.mp (by decide +kernel))⟩
  · exact ⟨Gap.ask 3999999 (by decide), ⟨rfl, rfl, rfl, rfl⟩, by decide +kernel, fails _ (Option.isNone_iff_eq_none.mp (by decide +kernel))⟩

end PercolatorTs
