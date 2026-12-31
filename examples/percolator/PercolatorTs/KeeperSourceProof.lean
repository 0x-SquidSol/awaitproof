import PercolatorTs.KeeperSourceClaim
import PercolatorTs.KeeperLists
import PercolatorTs.Proof
import PercolatorTs.ClearProof
import PercolatorTs.AffordProof
import PercolatorTs.SourceProof

namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- `keeper.ts` can be loaded, and has at its top what `Keeper.top` says. -/
theorem keeper_loads (w : World Pubkey) (k : Env Pubkey → Out Pubkey) : load w Keeper.source k = k Keeper.top := rfl

/-- The same for `wire.ts`, when its key can be made. -/
theorem limit_from (ofText : String → Option Pubkey) : Wire.source.value (web3Text ofText) "U64_MAX" =
    orThrow (ofText "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA") fun _ => .ok (.big Keeper.U64_MAX) := by
  rfl
theorem limit_is {ofText : String → Option Pubkey} (toBase58 : Pubkey → String) (loads : WireLoads ofText) :
    (keeperImports ofText toBase58).value "./wire.js" "U64_MAX" = some (.big Keeper.U64_MAX) := by
  have ⟨key, e⟩ := Option.isSome_iff_exists.mp loads
  show (match Wire.source.value (web3Text ofText) "U64_MAX" with | .ok v => some v | _ => none) = _
  rw [limit_from, e]; rfl
theorem text_is (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (key : Pubkey) :
    (keeperImports ofText toBase58).method key "toBase58" [] = some (some (.str (toBase58 key))) := rfl

/-- A call from another file, as a call inside. -/
theorem called (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) {f : String} {v : V Pubkey} (args : List (V Pubkey))
    (exported : Keeper.source.exports.find? (·.1 = f) = some (f, f)) (found : find Keeper.top f = some v) :
    keeper ofText toBase58 f args = inKeeper (keeperImports ofText toBase58) 1000 v args .ok := by
  unfold keeper File.call
  rw [keeper_loads, exported]
  simp only [orStuck, found]
  rfl

theorem ok_or_throws {R : Type} (x : Option R) (js : R → V Pubkey) : orThrow x (fun r => .ok (js r)) = result x js := by cases x <;> rfl

theorem keeper_follows : KeeperFollows := by
  intro ofText toBase58 loads
  have limit := limit_is toBase58 loads
  have text := text_is ofText toBase58
  refine ⟨fun l m bps => ?_, fun m gain => ?_, fun l m => ?_, fun P => ?_, fun money m => ?_, fun markets => ⟨fun P ours => ?_, fun P slot => ?_, fun P => ?_, fun ps ours => ?_⟩⟩
  · exact (called _ _ _ rfl rfl).trans ((marginNeeded_follows _ 900 l m bps .ok).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((payable_follows _ 900 m gain .ok limit).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((contractsOf_follows _ 900 l m .ok).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans (spare_follows _ 900 .ok P)
  · exact (called _ _ _ rfl rfl).trans ((affordable_follows _ 900 m money .ok).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((isUpToDate_follows _ toBase58 markets text limit 800 P ours .ok).trans (ok_or_throws ..))
  · rw [called _ _ _ rfl rfl]; exact takeable_follows _ toBase58 markets text 800 P slot
  · rw [called _ _ _ rfl rfl]; exact deadLegs_follows _ toBase58 markets text 800 P
  · rw [called _ _ _ rfl rfl]; exact toRefresh_follows _ toBase58 markets text limit 600 ps ours

theorem source_keeps_nothing : SourceKeepsNothing := fun _ _ => rfl

/-! ### The promises -/

theorem source_up_to_date : SourceUpToDate := by
  intro ofText toBase58 c pid dex p P markets ours loads sane own read
  have ⟨b, e, i⟩ := behind_is ours sane own read
  exact ⟨b, by rw [((keeper_follows ofText toBase58 loads).2.2.2.2.2 markets).1, e]; rfl, i⟩

/-- When both lists have each market once, elements that look the same are the same. -/
theorem same_leg {xs : List PlacedLeg} (once : (xs.map (·.market)).Nodup) : ∀ x ∈ xs, ∀ y ∈ xs, x.toLeg = y.toLeg → x = y := by
  induction xs with
  | nil => intro x hx; cases hx
  | cons a xs ih =>
    have ⟨new, once⟩ := List.nodup_cons.mp once
    intro x hx y hy e
    have m : x.market = y.market := congrArg Rec.Leg.market e
    cases hx with
    | head => cases hy with
      | head => rfl
      | tail _ hy => exact absurd (List.mem_map.mpr ⟨y, hy, m.symm⟩) new
    | tail _ hx => cases hy with
      | head => exact absurd (List.mem_map.mpr ⟨x, hx, m⟩) new
      | tail _ hy => exact ih once x hx y hy e

theorem listed {toBase58 : Pubkey → String} {c : Chain} {pid dex p : Pubkey} {P : ReadPortfolio} {markets : String → Option Rec.Market}
    (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) (read : HasRead toBase58 c p P.seen markets) {Q : Rec.Leg → Prop} {ys : List PlacedLeg}
    (is : ∀ l, l ∈ ys.map (·.toLeg) ↔ l ∈ positions c p ∧ Q l) (from_ : ∀ y ∈ ys, y ∈ P.legs) (l : PlacedLeg) : l ∈ ys ↔ l ∈ P.legs ∧ Q l.toLeg := by
  have legs : P.legs.map (·.toLeg) = positions c p := read.legs
  constructor
  · intro h; exact ⟨from_ l h, ((is l.toLeg).mp (List.mem_map_of_mem h)).2⟩
  · intro ⟨h, q⟩
    have ⟨y, hy, e⟩ := List.mem_map.mp ((is l.toLeg).mpr ⟨by rw [← legs]; exact List.mem_map_of_mem h, q⟩)
    have once : (P.legs.map (·.market)).Nodup := by have := one_each sane own; rw [← legs, List.map_map] at this; exact this
    exact same_leg once y (from_ y hy) l h e ▸ hy

theorem source_takeable : SourceTakeable := by
  intro ofText toBase58 c pid dex p P markets loads sane own read
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2 markets).2.1 P c.slot.toNat
  have ⟨answer, e', is, once, sorted⟩ := takeable_matches toBase58 Js.insertion c pid dex p P.seen markets sane own read
  rw [e'] at e
  have ⟨ys, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  rw [List.map_map] at once
  exact ⟨ys, runs, listed sane own read is (from_ ys rfl), once, List.pairwise_map.mp sorted⟩

theorem source_dead : SourceDead := by
  intro ofText toBase58 c pid dex p P markets loads sane own read
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2 markets).2.2.1 P
  have ⟨answer, e', is, once⟩ := dead_matches toBase58 c pid dex p P.seen markets sane own read
  rw [e'] at e
  have ⟨ys, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  rw [List.map_map] at once
  exact ⟨ys, runs, listed sane own read is (from_ ys rfl), once⟩

theorem source_refresh : SourceRefresh := by
  intro ofText toBase58 c pid dex ps markets ours loads sane read
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2 markets).2.2.2 ps ours
  have ⟨answer, e', is, once, sorted⟩ := refresh_matches toBase58 Js.insertion c pid dex (ps.map ReadAt.seen) markets ours sane read
  rw [e'] at e
  have ⟨ys, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  have keys : ∀ l : List ReadAt, (l.map ReadAt.seen).map (·.key) = l.map (·.key) := fun l => by rw [List.map_map]; rfl
  rw [keys, keys] at once
  have key : ∀ x : ReadAt, x.seen.key = x.key := fun _ => rfl
  refine ⟨ys, runs, fun x hx => ⟨fun h => ?_, fun h => ?_⟩, from_ ys rfl, once, ?_⟩
  rotate_right
  · refine (List.pairwise_map.mp sorted).imp fun {a b} h => ?_
    rw [key, key] at h
    exact h
  · have ⟨y, hy, same⟩ := List.mem_map.mp h
    have behind := ((is y.seen).mp (List.mem_map_of_mem hy)).2
    rw [key, same] at behind
    exact behind
  · have ⟨y, hy, same⟩ := List.mem_map.mp ((is x.seen).mpr ⟨List.mem_map_of_mem hx, by rw [key]; exact h⟩)
    exact List.mem_map.mpr ⟨y, hy, by rw [← key y, ← key x, same]⟩

theorem source_taker : SourceTaker := by
  intro ofText toBase58 r vault P loads sane covers distinct own current allowed ready few reads rate more
  have ⟨a, e, works⟩ := ready_taker_succeeds r vault P.seen sane covers distinct own current allowed ready few reads rate more
  have ⟨_, _, _, spare, affordable, _⟩ := keeper_follows ofText toBase58 loads
  exact ⟨_, a, spare P, by rw [affordable, e]; rfl, works⟩

theorem marketJs_inj {a b : Rec.Market} (h : marketJs a = marketJs b) : a = b := by
  cases a; cases b
  simp only [marketJs, V.obj.injEq, List.cons.injEq, Prod.mk.injEq, V.num.injEq, V.big.injEq, V.made.injEq, Int.ofNat_inj, UInt64.toNat_inj,
    UInt8.toNat_inj, UInt16.toNat_inj, true_and, and_true] at h
  simp only [Rec.Market.mk.injEq]
  simp only [h, and_self]

theorem source_from_bytes : SourceFromBytes := by
  intro make ofText toBase58 c pid dex p markets keeps loads sane own filled
  have filled : Filled make toBase58 c p markets := by
    intro l hl
    have ⟨m, e, i⟩ := filled l hl
    rw [market_follows] at i
    rw [e]
    cases r : Records.readMarket make (c.acctOrEmpty l.market).data with
    | none => rw [r] at i; cases i
    | some m' => rw [r] at i; rw [marketJs_inj (Out.ok.inj i)]
  have ⟨R, e, read⟩ := reads_right make toBase58 c pid dex p markets keeps sane own filled
  have ⟨answer, i, j⟩ := source_up_to_date ofText toBase58 c pid dex p R markets none loads sane own read
  exact ⟨portfolioJs R, answer, by rw [portfolio_follows, e]; rfl, i, j.trans Classical.not_not⟩

end PercolatorTs
