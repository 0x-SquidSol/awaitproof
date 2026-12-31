import Percolator.Core.Proofs.TakeoverExampleFloor
import PercolatorTs.RefusedClaim
import PercolatorTs.TakerProof

/-!
# The proof of `RefusedClaim.lean`

The two chains are made as in percolator-lean's own examples of takeovers (`Core/Proofs/TakeoverExample.lean`), and the kernel works out what the
program does with each call.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call)
open Percolator.Core.Proofs.TakeoverExample

theorem wrong_size_fails : WrongSizeFails := by
  intro r sane less wrong ok
  have allowed := Percolator.Core.Proofs.TakeoverCalls.onlyIf r ⟨ok, sane⟩
  have size := allowed.2.2.2.2.2.2.2.2.2.2.2.2.2
  have qty : r.hit.qty = r.hit.asks.toNat := Nat.min_eq_left (Nat.le_of_lt less)
  rw [qty] at size
  omega

/-- When the program's calculation gives no answer, the call fails. The other way round is `runs`. -/
theorem fails {c : Chain} {a : UInt64} {mk : List Pubkey} (fits : AgaveTxBounds c (metas mk) signers (data a mk)) (h : written c a mk = none) :
    ¬ (callOf c a mk fits).ok := by
  intro ok
  let r := callOf c a mk fits
  have ⟨st, post, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_, made⟩ :=
    r.ran_routed Percolator.Core.routes_takeover ok
  have ⟨_, b, out, did, _, did', _⟩ :=
    Percolator.Core.Impl.TakeoverProgram.ran r.c r.committed r.metas r.sg r.ix r.pid r.calls st.cpiHandler r.fits
      (by decide) ⟨st, post, rfl, same, stack, now, time, calls_, caller, privileges, lens, rent, policy, unlinked, run, done_, made⟩
  have did : Impl.TakeoverProgram.call.before (inputs c a mk) c.slot = Except.ok b := did
  have did' : Impl.TakeoverProgram.call.after (inputs c a mk) (inputs c a mk) b () = Except.ok out := did'
  unfold written at h
  rw [← beforeFast.2, did] at h
  dsimp only at h
  rw [← afterFast.2, did'] at h
  cases h

/-- What the keeper has of the portfolio `p`. -/
def ownAt (c : Chain) (p : Pubkey) : At := { key := p, value := { toPortfolio := portfolioAt c p, legs := positions c p } }

theorem own_read {c : Chain} {pid dex p : Pubkey} (own : PortfolioOf c pid dex p) : OwnRead c pid dex [ownAt c p] := fun x hx => by
  rw [List.mem_singleton.mp hx]
  exact ⟨own, by dsimp only [ownAt], by dsimp only [ownAt]⟩

/-- The only portfolio is the one that is picked, when it holds nothing and can carry something. -/
theorem only_one {c : Chain} {pid dex : Pubkey} {t : At} {l : Rec.Leg} {m : Rec.Market} {n : Nat} (sane : Sane c pid dex) (read : OwnRead c pid dex [t])
    (none_ : positions c t.key = []) (rate : m.imBps ≠ 0) (some_ : 0 < n) (carries : Carries m t n) (engine : Awaitproof.Js.Engine) :
    Keeper.takerFor engine [t] l m = some (some (↑n, t)) := by
  have suits : Suits c t.key l := .inr ⟨by simp [none_], by simp [none_]⟩
  have ⟨answer, e, nobody, picked⟩ := taker_matches engine c pid dex [t] l m sane read rate
  cases answer with
  | none =>
    have := carries.same (nobody.mp rfl t (by simp) suits)
    omega
  | some x =>
    have ⟨mem, _, most, is, _, carried, _⟩ := picked x.1 x.2 rfl
    have same : x.2 = t := List.mem_singleton.mp mem
    rw [same] at carried
    have := carries.same carried
    rw [e]
    exact congrArg (fun y => some (some y)) (Prod.ext (by show x.1 = _; omega) same)

/-- A market at 100 dollars, with margins of 10% and 5%, at least 1 dollar, and a takeover fee of 1%. Each side has `open_` contracts in `units` units. -/
def hundred (open_ units : UInt64) : ChainAcct :=
  ⟨key 11, key 1, 1, ⟨⟨[0x4D, 0x4B, 0x54, 0x50, 0, 0, 0, 0] ++ u64 1 ++ pk 10 ++ blank 32 ++ pk 32 ++ blank 96 ++
    u64 1000 ++ u64 500 ++ u64 100 ++ u64 10 ++ u64 75 ++ u64 1000000000000 ++ u64 1000000 ++ u64 200 ++ u64 0 ++
    u64 100000000 ++ u64 1 ++ u64 PREM_ZERO ++ u64 Percolator.K_ZERO ++ u64 Percolator.K_ZERO ++ u64 open_ ++ u64 open_ ++ u64 units ++
    u64 units ++ u64 2 ++ u64 0 ++ u64 0 ++ u64 0 ++ blank 56 ++ u64 0 ++ u64 PREM_ZERO⟩⟩, false⟩

/-- A loser with 10,000,000 units and the lock `lock`, a taker with `money`, and somebody on the other side. -/
def three (mm im lock money : UInt64) (m : ChainAcct) : List ChainAcct :=
  [dex, portfolio 20 30 0 lock mm im (leg SIDE_LONG 1 11 10000000 0 mm im lock), portfolio 21 31 money 0 0 0 [],
    portfolio 22 32 100000000 mm mm im (leg SIDE_SHORT 1 11 10000000 0 mm im mm), m]
def here : List Pubkey := [key 11]

/-! ### The size -/
namespace Size
abbrev accounts : List ChainAcct := three 50000000 100000000 10000000 98000000 (hundred 10000000 10000000)
abbrev chain : Chain := chainOf accounts

theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := here) ⟨by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts,
    by kernel_facts, by kernel_facts [Limits], by decide +kernel⟩
theorem fits (a : UInt64) (is : a = 9800000 ∨ a = 9500000) : AgaveTxBounds chain (metas here) signers (data a here) := by
  rcases is with rfl | rfl <;> exact ⟨by decide, by decide +kernel, by decide +kernel⟩
def more : Call := callOf chain 9800000 here (fits _ (.inl rfl))
def less : Call := callOf chain 9500000 here (fits _ (.inr rfl))

theorem refused : ¬ more.ok := fails _ (Option.isNone_iff_eq_none.mp (by decide +kernel))
theorem works : less.ok := by
  have ⟨o, is⟩ := Option.isSome_iff_exists.mp (show (written chain 9500000 here).isSome = true by decide +kernel)
  exact runs _ is

theorem for_more : RefusedForMore more less (ownAt chain (key 21)) 9800000 := by
  have read : OwnRead chain (key 1) (key 10) [ownAt chain (key 21)] := own_read (by kernel_facts)
  have none_ : positions chain (key 21) = [] := List.length_eq_zero_iff.mp (by decide +kernel)
  refine ⟨sane, read, rfl, only_one sane read none_ (by decide +kernel) (by decide) (by unfold Carries; decide +kernel), by decide +kernel, refused, rfl, rfl,
    rfl, rfl, by decide +kernel, works, sane⟩
end Size

theorem size_refused : SizeRefused :=
  ⟨Size.more, Size.less, _, _, Size.for_more, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-! ### The cushion -/
namespace Cushion
abbrev accounts : List ChainAcct := three 25000003 50000003 0 40000000 (hundred 5000000 10000000)
abbrev chain : Chain := chainOf accounts

theorem sane : Sane chain (key 1) (key 10) :=
  Fine.sane (l := accounts) (markets := here) ⟨by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts, by kernel_facts,
    by kernel_facts, by kernel_facts [Limits], by decide +kernel⟩
theorem fits (a : UInt64) (is : a = 4000000 ∨ a = 3990000) : AgaveTxBounds chain (metas here) signers (data a here) := by
  rcases is with rfl | rfl <;> exact ⟨by decide, by decide +kernel, by decide +kernel⟩
def more : Call := callOf chain 4000000 here (fits _ (.inl rfl))
def less : Call := callOf chain 3990000 here (fits _ (.inr rfl))

theorem refused : ¬ more.ok := fails _ (Option.isNone_iff_eq_none.mp (by decide +kernel))
theorem works : less.ok := by
  have ⟨o, is⟩ := Option.isSome_iff_exists.mp (show (written chain 3990000 here).isSome = true by decide +kernel)
  exact runs _ is

theorem for_more : RefusedForMore more less (ownAt chain (key 21)) 4000000 := by
  have read : OwnRead chain (key 1) (key 10) [ownAt chain (key 21)] := own_read (by kernel_facts)
  have none_ : positions chain (key 21) = [] := List.length_eq_zero_iff.mp (by decide +kernel)
  refine ⟨sane, read, rfl, only_one sane read none_ (by decide +kernel) (by decide) (by unfold Carries; decide +kernel), by decide +kernel, refused, rfl, rfl,
    rfl, rfl, by decide +kernel, works, sane⟩

open Percolator.Core.Proofs.KernelPut Percolator.Core.Proofs.KernelRecords Percolator.Core.Proofs.TakeoverExample.Floor in
theorem allowed : more.Allowed := by
  have all : ∀ t ∈ more.metas.drop 4, metaIsWritable more.metas t.key = true := by decide +kernel
  have writable : ∀ m ∈ more.markets, m.writable := fun m mem => by
    have ⟨t, there, e⟩ := List.mem_map.mp mem
    subst e; exact all t there
  have dex : DexOf more.c more.pid more.dex.key := by unfold DexOf; decide +kernel
  have these : more.TheseAccounts := ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    show metaIsWritable more.metas more.loser.key = true by decide +kernel,
    show metaIsWritable more.metas more.taker.key = true by decide +kernel, writable, dex,
    by takeover_facts, by takeover_facts, by takeover_facts, by takeover_facts, by takeover_facts⟩
  exact ⟨these, by takeover_facts, by decide +kernel, show more.owner.key ∈ more.sg by decide +kernel, by takeover_facts, by takeover_facts,
    by takeover_facts, by takeover_facts, by takeover_facts, by takeover_facts, ⟨by takeover_facts, by takeover_facts, .inr (by takeover_facts)⟩,
    by takeover_facts, by takeover_facts, .inr (by takeover_facts)⟩
end Cushion

theorem cushion_refused : CushionRefused :=
  ⟨Cushion.more, Cushion.less, _, _, Cushion.for_more, by decide +kernel, by decide +kernel, Cushion.allowed⟩

end PercolatorTs
