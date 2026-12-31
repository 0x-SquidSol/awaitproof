import PercolatorTs.KeeperFollows
import PercolatorTs.TakeoverProof
import PercolatorTs.RefreshProof
import Awaitproof.Loops

/-!
# The functions of `keeper.ts` that go through a list

The same as in `KeeperFollows.lean`, for lists of any length. The three that give a list of positions or portfolios give the
same elements in the same order, and all of them come from the list they were given.
-/
namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM.Verify Percolator

variable (w : World Pubkey) (toBase58 : Pubkey → String) (markets : String → Option Rec.Market)
  (text : ∀ key, w.method key "toBase58" [] = some (some (.str (toBase58 key))))
  (limit : w.value "./wire.js" "U64_MAX" = some (.big Keeper.U64_MAX))
include text

include limit in
theorem isUpToDate_follows (n : Nat) (p : ReadPortfolio) (ours : Option (String → Bool)) (k : V Pubkey → Out Pubkey) :
    inKeeper w (n + 200) Keeper.top.isUpToDate [portfolioJs p, marketsJs markets, oursJs ours] k =
      orThrow (Keeper.isUpToDate toBase58 p.seen markets ours) fun r => k (.bool r) := by
  cases ours
  all_goals
    agree [] keeping []
    refine every_agrees (P := fun o x => o = orThrow x fun r => k (.bool r)) (pr := PlacedLeg.toLeg) rfl ?_ ?_ _ _
    · intro l i k
      have := text l.market
      agree [marketOf_follows w (toBase58 := toBase58) (text := text), indexOf_follows w, marginNeeded_follows w, payable_follows w (limit := limit)]
        keeping [Keeper.marketOf, Keeper.indexOf, Keeper.marginNeeded, Keeper.payable]
    · intro b
      agree [] keeping []

theorem unsettled_follows (n : Nat) (p : ReadPortfolio) (k : V Pubkey → Out Pubkey) :
    inKeeper w (n + 200) Keeper.top.unsettled [portfolioJs p, marketsJs markets] k =
      orThrow (Keeper.unsettled toBase58 p.seen markets) fun r => k (.big r) := by
  agree [] keeping []
  refine reduce_agrees (P := fun o x => o = orThrow x fun r => k (.big r)) (pr := PlacedLeg.toLeg) (out := .big) rfl ?_ ?_ _ _ _
  · intro s l i k
    agree [marketOf_follows w (toBase58 := toBase58) (text := text), indexOf_follows w] keeping [Keeper.marketOf, Keeper.indexOf]
  · intro b
    agree [] keeping []

omit text in
theorem SameList.throws {α β : Type} {js : α → V Pubkey} {pr : α → β} {xs : List α} : SameList js pr xs .throws none :=
  ⟨none, rfl, rfl, by simp⟩
omit text in
theorem SameList.gives {α β : Type} {js : α → V Pubkey} {pr : α → β} {xs ys : List α} (h : ∀ y ∈ ys, y ∈ xs) :
    SameList js pr xs (.ok (.list (ys.map js))) (some (ys.map pr)) := ⟨some ys, rfl, rfl, by simpa using h⟩

theorem deadLegs_follows (n : Nat) (p : ReadPortfolio) :
    SameList legJs PlacedLeg.toLeg p.legs (inKeeper w (n + 200) Keeper.top.deadLegs [portfolioJs p, marketsJs markets] .ok)
      (Keeper.deadLegs toBase58 p.seen markets) := by
  ahead [] keeping []
  refine filter_agrees (pr := PlacedLeg.toLeg) (P := SameList legJs PlacedLeg.toLeg p.legs) SameList.throws ?_ _ ?_ _
  · intro l i k
    agree [marketOf_follows w (toBase58 := toBase58) (text := text), contractsOf_follows w] keeping [Keeper.marketOf, Keeper.contractsOf]
  · intro ys r e member
    ahead [] keeping []
    rw [e]
    exact SameList.gives fun y hy => (member y hy).1

theorem takeable_follows (n : Nat) (p : ReadPortfolio) (slot : Int) :
    SameList legJs PlacedLeg.toLeg p.legs (inKeeper w (n + 200) Keeper.top.takeable [portfolioJs p, marketsJs markets, .big slot] .ok)
      (Keeper.takeable toBase58 Js.insertion p.seen markets slot) := by
  ahead [] keeping []
  refine reduce_agrees (P := SameList legJs PlacedLeg.toLeg p.legs) (pr := PlacedLeg.toLeg) (out := .big) SameList.throws ?_ ?_ _ _ _
  · intro s l i k
    agree [marketOf_follows w (toBase58 := toBase58) (text := text), isYoung_follows w] keeping [Keeper.marketOf, Keeper.isYoung]
    all_goals simp_all
  · intro gains
    ahead [] keeping []
    refine filter_agrees (P := SameList legJs PlacedLeg.toLeg p.legs) (pr := PlacedLeg.toLeg) SameList.throws ?_ _ ?_ _
    · intro l i k
      agree [marketOf_follows w (toBase58 := toBase58) (text := text), isYoung_follows w, contractsOf_follows w]
        keeping [Keeper.marketOf, Keeper.isYoung, Keeper.contractsOf]
      all_goals simp_all
    · intro ys r e member
      ahead [] keeping []
      rw [e]
      refine sort_agrees (P := SameList legJs PlacedLeg.toLeg p.legs) (F := some) (pr := PlacedLeg.toLeg) ys (fun _ => rfl) ?_ ?_ ?_
      · intro x _ y _
        agree [] keeping []
        all_goals dsimp only
        · rw [ite_eq_left (by assumption)]
        · rw [ite_eq_right (by assumption), ite_eq_left (by assumption)]
        · rw [ite_eq_right (by assumption), ite_eq_right (by assumption)]
      · have short : ∀ l ∈ ys.map PlacedLeg.toLeg, l.lockedMm < l.cachedMm := by
          intro l hl
          have ⟨y, hy, e⟩ := List.mem_map.mp hl
          subst e
          have kept := (member y hy).2
          by_cases c : (y.lockedMm.toNat : Int) < y.cachedMm.toNat
          · exact UInt64.lt_iff_toNat_lt.mpr (by omega)
          · -- without that test the filter never says yes, in whichever order it asks the others
            exfalso; revert kept
            simp only [c, and_false, ite_false, Option.bind_eq_bind]
            repeat' first
              | (intro kept; cases kept; done)
              | split
              | (intro kept; have ⟨_, _, kept⟩ := Option.bind_eq_some_iff.mp kept; revert kept)
        have := compare_consistent short
        have same : ∀ cmp : Rec.Leg → Rec.Leg → Int, (∀ a b, cmp a b = compare a b) → Awaitproof.Js.Consistent cmp (ys.map PlacedLeg.toLeg) :=
          fun cmp h => by rw [show cmp = compare from funext fun a => funext (h a)]; exact this
        exact same _ fun a b => by unfold compare; dsimp only; repeat' split <;> try omega
      · intro zs perm
        ahead [] keeping []
        exact SameList.gives fun z hz => (member z (perm.mem_iff.mp hz)).1

include limit in
theorem toRefresh_follows (n : Nat) (ps : List ReadAt) (ours : Option (String → Bool)) :
    SameList atJs ReadAt.seen ps (inKeeper w (n + 400) Keeper.top.toRefresh [.list (ps.map atJs), marketsJs markets, oursJs ours] .ok)
      (Keeper.toRefresh toBase58 Js.insertion (ps.map ReadAt.seen) markets ours) := by
  have upToDate := fun n (p : ReadAt) => isUpToDate_follows w (toBase58 := toBase58) (markets := markets) (text := text) (limit := limit) n p.value ours
  cases ours
  all_goals
    ahead [] keeping []
    refine filter_agrees (P := SameList atJs ReadAt.seen ps) (pr := ReadAt.seen) SameList.throws ?_ _ ?_ _
    · intro p i k
      agree [upToDate] keeping [Keeper.isUpToDate]
    · intro ys r e member
      ahead [] keeping []
      rw [e]
      refine map_agrees (P := SameList atJs ReadAt.seen ps) (pr := ReadAt.seen) (pr' := fun y : ReadAt × Int => (y.1.seen, y.2))
        (out := fun y => .obj [("p", atJs y.1), ("result", .big y.2)]) (fun p => (Keeper.unsettled toBase58 p.value.seen markets).map fun r => (p, r))
        SameList.throws ?_ ?_ _ _ ?_
      · intro p i k
        agree [unsettled_follows w (toBase58 := toBase58) (text := text)] keeping [Keeper.unsettled]
      · intro p
        show (Keeper.unsettled toBase58 p.value.seen markets).bind _ = _
        cases Keeper.unsettled toBase58 p.value.seen markets <;> rfl
      · intro zs from_
        ahead [] keeping []
        refine sort_agrees (P := SameList atJs ReadAt.seen ps) (F := fun l => Js.map _ l >>= some) (pr := fun y : ReadAt × Int => (y.1.seen, y.2)) zs (fun _ => rfl) ?_ ?_ ?_
        · intro x _ y _
          agree [] keeping []
        · refine ⟨fun a _ => ?_, fun a _ b _ => ?_, fun a _ b _ d _ => ?_⟩ <;> repeat' split
          all_goals first | omega | (intros; omega)
        · intro us perm
          ahead [] keeping []
          refine map_agrees (P := SameList atJs ReadAt.seen ps) (pr := fun y : ReadAt × Int => (y.1.seen, y.2)) (pr' := ReadAt.seen) (out := atJs)
            (fun y => some y.1) SameList.throws ?_ (fun _ => rfl) _ _ ?_
          · intro y i k
            agree [] keeping []
          · intro vs taken
            ahead [] keeping []
            refine SameList.gives fun v hv => ?_
            have ⟨u, hu, e⟩ := Js.mem_map taken v hv
            have ⟨y, hy, i⟩ := Js.mem_map from_ u (perm.mem_iff.mp hu)
            cases e
            have ⟨_, _, i⟩ := Option.map_eq_some_iff.mp i
            cases i
            exact (member y hy).1

omit text in
theorem takerFor_follows (equal : ∀ a b, w.method a "equals" [.made b] = some (some (.bool (decide (a = b))))) (n : Nat) (takers : List ReadAt)
    (l : PlacedLeg) (m : Rec.Market) :
    SamePick takers (inKeeper w (n + 300) Keeper.top.takerFor [.list (takers.map atJs), legJs l, marketJs m] .ok)
      (Keeper.takerFor Js.insertion (takers.map ReadAt.seen) l.toLeg m) := by
  have throws : SamePick takers .throws none := ⟨none, rfl, rfl, by simp⟩
  ahead [] keeping []
  refine filter_agrees (P := SamePick takers) (pr := ReadAt.seen) throws ?_ _ ?_ _
  · intro t i k
    agree [] keeping []
    refine find_agrees (P := fun o x => o = orThrow x fun b => k (.bool b)) (pr := PlacedLeg.toLeg) rfl ?_ _ _ ?_
    · intro x i k
      have := equal x.market l.market
      have := equal l.market x.market
      agree [] keeping []
    · intro own _
      cases own
      all_goals agree [] keeping []
      -- both lists are as long as the one they were made from
      all_goals simp only [List.length_map] at *; contradiction
  · intro ys r e member
    ahead [] keeping []
    rw [e]
    refine map_agrees (P := SamePick takers) (pr := ReadAt.seen) (pr' := fun y : ReadAt × Int => (y.2, y.1.seen))
      (out := fun y => .obj [("taker", atJs y.1), ("contracts", .big y.2)])
      (fun t => (Keeper.affordable (Keeper.spare t.value.seen) m).map fun n => (t, n)) throws ?_ ?_ _ _ ?_
    · intro t i k
      agree [spare_follows w, affordable_follows w] keeping [Keeper.spare, Keeper.affordable]
    · intro t
      show (Keeper.affordable (Keeper.spare t.value.seen) m).bind _ = _
      cases Keeper.affordable (Keeper.spare t.value.seen) m <;> rfl
    · intro zs from_
      ahead [] keeping []
      refine filter_agrees (P := SamePick takers) (pr := fun y : ReadAt × Int => (y.2, y.1.seen)) throws ?_ _ ?_ _
      · intro y i k
        agree [] keeping []
      · intro us r e some_
        ahead [] keeping []
        rw [e]
        refine sort_agrees (P := SamePick takers) (F := fun l => some l[0]?) (pr := fun y : ReadAt × Int => (y.2, y.1.seen)) us (fun _ => rfl) ?_ ?_ ?_
        · intro x _ y _
          agree [] keeping []
        · refine ⟨fun a _ => ?_, fun a _ b _ => ?_, fun a _ b _ d _ => ?_⟩ <;> repeat' split
          all_goals first | omega | (intros; omega)
        · intro vs perm
          cases vs with
          | nil =>
            ahead [] keeping []
            exact ⟨some none, rfl, rfl, by simp⟩
          | cons v vs =>
            ahead [] keeping []
            refine ⟨some (some v), ?_, rfl, fun t n h => ?_⟩
            · rfl
            have ⟨x, hx, i⟩ := Js.mem_map from_ v (some_ v (perm.mem_iff.mp List.mem_cons_self)).1
            have ⟨_, _, i⟩ := Option.map_eq_some_iff.mp i
            cases Option.some.inj (Option.some.inj h); cases i
            exact (member t hx).1

theorem sales_follows (n : Nat) (p : ReadPortfolio) (slot worst : Int) :
    inKeeper w (n + 300) Keeper.top.sales [portfolioJs p, marketsJs markets, .big slot, .big worst] .ok =
      result (Keeper.sales toBase58 p.seen markets slot worst) fun l => .list (l.map saleJs) := by
  ahead [] keeping []
  refine flatMap_agrees (P := fun o x => o = result x fun l => .list (List.map saleJs l)) (pr := PlacedLeg.toLeg) (out := saleJs) rfl ?_ ?_ _ _
  · intro l i k
    agree [marketOf_follows w (toBase58 := toBase58) (text := text), contractsOf_follows w, isYoung_follows w, max_follows w]
      keeping [Keeper.marketOf, Keeper.contractsOf, Keeper.isYoung, Keeper.max]
    all_goals omega
  · intro ys
    agree [] keeping []

omit text in
theorem smaller_follows (n : Nat) (qty : Int) :
    inKeeper w (n + 300) Keeper.top.smaller [.big qty] .ok = result (Keeper.smaller qty) fun l => .list (l.map .big) := by
  ahead [] keeping []
  show _ = result (Js.filter (fun q : Int => some (decide (q > 0))) ([qty, qty.tdiv 4, qty.tdiv 16].map id) >>= some) _
  refine filter_agrees (P := fun o x => o = result x fun l => .list (List.map .big l)) (js := .big) (pr := id) rfl ?_ [qty, qty.tdiv 4, qty.tdiv 16] ?_ 0
  · intro q i k
    agree [] keeping []
  · intro ys r e _
    ahead [] keeping []
    rw [e, List.map_id]; rfl

end PercolatorTs
