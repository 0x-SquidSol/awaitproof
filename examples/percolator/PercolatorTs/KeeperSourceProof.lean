import PercolatorTs.KeeperSourceClaim
import PercolatorTs.KeeperLists
import PercolatorTs.Proof
import PercolatorTs.ClearProof
import PercolatorTs.TakerProof
import PercolatorTs.SalesProof
import PercolatorTs.RefusedProof
import PercolatorTs.PortionsProof
import PercolatorTs.PortionsGap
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
theorem equal_is (ofText : String → Option Pubkey) (toBase58 : Pubkey → String) (a b : Pubkey) :
    (keeperImports ofText toBase58).method a "equals" [.made b] = some (some (.bool (decide (a = b)))) := rfl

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
  refine ⟨fun l m bps => ?_, fun m gain => ?_, fun l m => ?_, fun P => ?_, fun money m => ?_, fun takers l m => ?_, fun qty => ?_, fun n l m => ?_,
    fun markets => ⟨fun P ours => ?_, fun P slot => ?_, fun P => ?_, fun ps ours => ?_, fun P slot worst => ?_⟩⟩
  · exact (called _ _ _ rfl rfl).trans ((marginNeeded_follows _ 900 l m bps .ok).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((payable_follows _ 900 m gain .ok limit).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((contractsOf_follows _ 900 l m .ok).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans (spare_follows _ 900 .ok P)
  · exact (called _ _ _ rfl rfl).trans ((affordable_follows _ 900 m money .ok).trans (ok_or_throws ..))
  · rw [called _ _ _ rfl rfl]; exact takerFor_follows _ (equal_is ofText toBase58) 700 takers l m
  · rw [called _ _ _ rfl rfl]; exact smaller_follows _ 700 qty
  · exact (called _ _ _ rfl rfl).trans ((portions_follows _ 800 l m n .ok limit).trans (ok_or_throws ..))
  · exact (called _ _ _ rfl rfl).trans ((isUpToDate_follows _ toBase58 markets text limit 800 P ours .ok).trans (ok_or_throws ..))
  · rw [called _ _ _ rfl rfl]; exact takeable_follows _ toBase58 markets text 800 P slot
  · rw [called _ _ _ rfl rfl]; exact deadLegs_follows _ toBase58 markets text 800 P
  · rw [called _ _ _ rfl rfl]; exact toRefresh_follows _ toBase58 markets text limit 600 ps ours
  · rw [called _ _ _ rfl rfl]; exact sales_follows _ toBase58 markets text 700 P slot worst

theorem source_keeps_nothing : SourceKeepsNothing := fun _ _ => rfl

/-! ### The promises -/

theorem source_up_to_date : SourceUpToDate := by
  intro ofText toBase58 c pid dex p P markets ours loads sane own read
  have ⟨b, e, i⟩ := behind_is ours sane own read
  exact ⟨b, by rw [((keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.2 markets).1, e]; rfl, i⟩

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
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.2 markets).2.1 P c.slot.toNat
  have ⟨answer, e', is, once, sorted⟩ := takeable_matches toBase58 Js.insertion c pid dex p P.seen markets sane own read
  rw [e'] at e
  have ⟨ys, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  rw [List.map_map] at once
  exact ⟨ys, runs, listed sane own read is (from_ ys rfl), once, List.pairwise_map.mp sorted⟩

theorem source_dead : SourceDead := by
  intro ofText toBase58 c pid dex p P markets loads sane own read
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.2 markets).2.2.1 P
  have ⟨answer, e', is, once⟩ := dead_matches toBase58 c pid dex p P.seen markets sane own read
  rw [e'] at e
  have ⟨ys, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  rw [List.map_map] at once
  exact ⟨ys, runs, listed sane own read is (from_ ys rfl), once⟩

theorem source_refresh : SourceRefresh := by
  intro ofText toBase58 c pid dex ps markets ours loads sane read
  have ⟨ys, runs, e, from_⟩ := ((keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.2 markets).2.2.2.1 ps ours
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

theorem source_pick : SourcePick := by
  intro ofText toBase58 c pid dex takers l m loads sane read rate
  have ⟨_, _, _, _, _, follows, _⟩ := keeper_follows ofText toBase58 loads
  have ⟨y, runs, e, from_⟩ := follows takers l m
  have ⟨answer, e', none_, picked⟩ := taker_matches Js.insertion c pid dex (takers.map ReadAt.seen) l.toLeg m sane read rate
  rw [e'] at e
  have ⟨y, i, j⟩ := Option.map_eq_some_iff.mp e.symm
  subst i; subst j
  have each : ∀ {P : At → Prop}, (∀ x ∈ takers.map ReadAt.seen, P x) ↔ ∀ x ∈ takers, P x.seen := by simp
  refine ⟨y, runs, ?_, fun t n h => ?_⟩
  · rw [each] at none_
    refine Iff.trans ?_ none_
    cases y <;> simp
  · subst h
    have ⟨_, suits, most, n_is, pos, carries, largest⟩ := picked n t.seen rfl
    exact ⟨from_ t n rfl, suits, most, n_is, pos, carries, each.mp largest⟩

theorem source_pick_succeeds : SourcePickSucceeds := by
  intro ofText toBase58 r vault takers l loads sane covers distinct own current same some_ allowed few rate uncut divides read rich
  have side : r.hit.x.side ≠ SIDE_FLAT := fun flat => by have := flat_has_none r sane own flat; omega
  have ⟨x, hx, can⟩ := rich
  have rich : ∃ x ∈ takers.map ReadAt.seen, Suits r.c x.key r.hit.x ∧ (r.hit.m.minMm.toNat : Int) < Keeper.spare x.value ∧
      (im r.hit.x r.hit.m : Int) ≤ Keeper.spare x.value := ⟨x.seen, List.mem_map_of_mem hx, can⟩
  have held : r.hit.held ≤ contractsUp r.hit.x r.hit.m := by
    have ⟨mem, e⟩ := hit_is r side
    have m : r.hit.m = marketAt r.c r.hit.x.market := by rw [e]; rfl
    exact contracts_le_up (by rw [m]; exact side_has sane own mem)
  have ⟨n, t, e, _⟩ := somebody_is_picked Js.insertion r.c r.pid r.dex.key _ r.hit.x r.hit.m sane read rate (by omega) rich
  have ⟨_, _, _, _, _, follows, _⟩ := keeper_follows ofText toBase58 loads
  have ⟨y, runs, e', from_⟩ := follows takers l r.hit.m
  rw [same, e] at e'
  have ⟨y, i, j⟩ := Option.map_eq_some_iff.mp e'.symm
  subst i
  have ⟨⟨t', n'⟩, i, j⟩ := Option.map_eq_some_iff.mp j
  subst i; cases j
  exact ⟨t', n, runs, from_ t' n rfl, fun key none_ asks => picked_succeeds Js.insertion r vault _ n t'.seen sane covers distinct own current side
    allowed few rate uncut divides read rich e key none_ (by omega)⟩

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

/-- Everything that the translation has of a portfolio is what `records.ts` can have made. -/
theorem seen_of (t : At) : ∃ R : ReadAt, R.seen = t := by
  refine ⟨{ key := t.key, value := { toPortfolio := t.value.toPortfolio, legs := t.value.legs.map fun l => { toLeg := l, place := 0 } } }, ?_⟩
  have legs : (t.value.legs.map fun l => ({ toLeg := l, place := 0 } : PlacedLeg)).map (·.toLeg) = t.value.legs := by
    rw [List.map_map]; exact List.map_id _
  unfold ReadAt.seen ReadPortfolio.seen
  rw [legs]

/-- What the translation gives for a single portfolio, the file gives too. -/
theorem picks_only {ofText : String → Option Pubkey} {toBase58 : Pubkey → String} (loads : WireLoads ofText) {t : ReadAt} {l : PlacedLeg}
    {m : Rec.Market} {n : Int} (h : Keeper.takerFor Js.insertion [t.seen] l.toLeg m = some (some (n, t.seen))) :
    keeper ofText toBase58 "takerFor" [.list [atJs t], legJs l, marketJs m] = .ok (pickedJs (some (t, n))) := by
  have ⟨_, _, _, _, _, follows, _⟩ := keeper_follows ofText toBase58 loads
  have ⟨y, runs, e, from_⟩ := follows [t] l m
  have ⟨y, i, j⟩ := Option.map_eq_some_iff.mp (e.symm.trans h)
  subst i
  have ⟨⟨t', n'⟩, i, j⟩ := Option.map_eq_some_iff.mp j
  subst i
  have : t' = t := List.mem_singleton.mp (from_ t' n' rfl)
  have : n' = n := (Prod.mk.inj (Option.some.inj j)).1
  subst t'; subst n'
  exact runs

theorem source_refused : SourceRefused := by
  intro ofText toBase58 loads
  have ⟨r, s, t, n, refused, uncut, less, _, small⟩ := size_refused
  have ⟨r', s', t', n', refused', cut, _, allowed⟩ := cushion_refused
  have ⟨R, e⟩ := seen_of t
  have ⟨R', e'⟩ := seen_of t'
  subst e; subst e'
  refine ⟨⟨r, s, R, n, fun l same => picks_only loads ?_, refused, uncut, less, small⟩,
    r', s', R', n', fun l same => picks_only loads ?_, refused', cut, allowed⟩
  · rw [same]; exact refused.2.2.2.1 _
  · rw [same]; exact refused'.2.2.2.1 _

/-- What the file gives is what the translation gives. -/
theorem of_result {α : Type} {x : Option α} {js : α → V Pubkey} {v : V Pubkey} (h : result x js = .ok v) : ∃ a, x = some a ∧ js a = v := by
  cases x with
  | none => cases h
  | some a => exact ⟨a, rfl, Out.ok.inj h⟩

theorem bigs_inj {xs ys : List Int} (h : xs.map (V.big (K := Pubkey)) = ys.map .big) : xs = ys :=
  (List.map_inj_right fun _ _ e => V.big.inj e).mp h

theorem source_last_amount : SourceLastAmount := by
  intro ofText toBase58 r vault P l money n amounts loads sane covers distinct allowed uncut empty few full legs reads rate same e1 e2 e3
  have ⟨_, _, _, spare, affordable, _, _, portions, _⟩ := keeper_follows ofText toBase58 loads
  have e1 : Keeper.spare P.seen = money := V.big.inj (Out.ok.inj ((spare P).symm.trans e1))
  have ⟨n', i2, j⟩ := of_result ((affordable money r.hit.m).symm.trans e2)
  cases j
  have ⟨as, i3, j⟩ := of_result ((portions n l r.hit.m).symm.trans e3)
  rw [bigs_inj (V.list.inj j), same] at i3
  exact last_amount_works r vault P.seen n amounts sane covers distinct allowed uncut empty few full legs reads rate (e1 ▸ i2) i3

theorem source_still_refused : SourceStillRefused := by
  intro ofText toBase58 loads
  have ⟨s, t, n, a, b, c, happened, read, key, picks, gives, rest⟩ := still_refused
  have ⟨T, e⟩ := seen_of t
  subst e
  refine ⟨s, T, n, a, b, c, happened, read, key, fun l same => ⟨picks_only loads (by rw [same]; exact picks _), ?_⟩, rest⟩
  rw [(keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.1 n l s.hit.m, same, gives]
  rfl

theorem source_sales : SourceSales := by
  intro ofText toBase58 c pid dex p P markets worst loads sane own read
  have ⟨answer, sells, right⟩ := sales_match toBase58 c pid dex p P.seen markets worst sane own read
  refine ⟨answer, ?_, right, fun t happened e same s hs o ho placed => ?_⟩
  · rw [((keeper_follows ofText toBase58 loads).2.2.2.2.2.2.2.2 markets).2.2.2.2 P c.slot.toNat worst, sells]
    show Out.ok (V.list _) = _
    rw [List.map_map]; rfl
  · subst e; subst same
    exact sale_kept toBase58 t P.seen markets worst answer happened read sells s hs o ho placed

theorem source_smaller : SourceSmaller := by
  intro ofText toBase58 qty loads
  have ⟨sizes, e, rest⟩ := smaller_matches qty
  refine ⟨sizes, ?_, rest⟩
  rw [(keeper_follows ofText toBase58 loads).2.2.2.2.2.2.1 qty, e]
  show Out.ok (V.list _) = _
  rw [List.map_map]; rfl

end PercolatorTs
