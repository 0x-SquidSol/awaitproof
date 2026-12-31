import Percolator.Core.Proofs.TradeWithMatcherPage
import PercolatorTs.SalesClaim
import PercolatorTs.TakerProof

/-! # The proof of `SalesClaim.lean` -/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TradeText (position OrderLine legsIn)
open Percolator.Core.Audit.TradeOp23 (Call row)

/-- The order for the position `l`. -/
def saleOf (c : Chain) (worst : Nat) (l : Rec.Leg) : Sale :=
  let m := marketAt c l.market
  { limit := if l.side = SIDE_LONG then max (m.markPrice.toNat - room m worst) 1 else m.markPrice.toNat + room m worst
    market := l.market, marketId := l.marketId.toNat, maxQty := contracts l m, takerBuys := decide (l.side ≠ SIDE_LONG) }

theorem long_is (l : Rec.Leg) : ((l.side.toNat : Int) = Keeper.LONG) ↔ l.side = SIDE_LONG := by
  have : SIDE_LONG.toNat = 1 := rfl
  rw [← UInt8.toNat_inj, this]; unfold Keeper.LONG; omega

theorem sale_limit (c : Chain) (worst : Nat) (l : Rec.Leg) : (saleOf c worst l).limit =
    if (saleOf c worst l).takerBuys then (marketAt c l.market).markPrice.toNat + room (marketAt c l.market) worst
    else max ((marketAt c l.market).markPrice.toNat - room (marketAt c l.market) worst) 1 := by
  by_cases long : l.side = SIDE_LONG <;> simp [saleOf, long]

theorem contracts_le (l : Rec.Leg) (m : Rec.Market) : contracts l m ≤ l.rawBasis.toNat := by
  unfold contracts
  split
  · exact Nat.le_refl _
  · rename_i h
    have h : (sideContracts l m).toNat ≤ (sideUnits l m).toNat := Nat.le_of_lt (Nat.lt_of_not_le fun i => h (UInt64.le_iff_toNat_le.mpr i))
    exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ h)

theorem flatMap_filter {α β : Type} (P : α → Prop) [DecidablePred P] (g : α → β) : ∀ l : List α,
    (l.flatMap fun x => if P x then [g x] else []) = (l.filter fun x => decide (P x)).map g
  | [] => rfl
  | x :: l => by by_cases h : P x <;> simp [h, flatMap_filter P g l]

open Classical in
/-- What the orders are. -/
theorem orders_are {toBase58 : Pubkey → String} {c : Chain} {p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market} {worst : Nat}
    (read : HasRead toBase58 c p P markets) :
    Sells toBase58 c P markets worst (((positions c p).filter fun l => decide (CanSell c l)).map (saleOf c worst)) := by
  unfold Sells Keeper.sales
  rw [read.legs, Awaitproof.Js.flatMap_eq (g := fun l => if CanSell c l then [(saleOf c worst l).given] else []), flatMap_filter, List.map_map]
  · rfl
  · intro l hl
    have off : Awaitproof.Big.div (((marketAt c l.market).markPrice.toNat : Int) * worst) Keeper.BPS = some ↑(room (marketAt c l.market) worst) := by
      unfold Keeper.BPS room; rw [← Int.natCast_mul]; exact Awaitproof.Big.div_pos (b := 10000) (by decide)
    have none_ : ((contracts l (marketAt c l.market) : Nat) : Int) = 0 ↔ contracts l (marketAt c l.market) = 0 := by omega
    simp only [counted read hl, side_flat, long_is, status, young, contracts_match l, off, Option.bind_eq_bind, Option.bind_some, ne_eq]
    by_cases flat : l.side = SIDE_FLAT
    · simp [flat, CanSell]
    · simp only [flat, ite_false, none_]
      by_cases can : CanSell c l
      · have ⟨_, ⟨active, now⟩, some_⟩ := can
        have : contracts l (marketAt c l.market) ≠ 0 := by omega
        simp only [this, active, now, can, not_true_eq_false, or_self, ite_false, ite_true, saleOf, Sale.given]
        have least : ∀ a b : Nat, Keeper.max ((a : Int) - b) 1 = ↑(max (a - b) 1) := fun a b => by unfold Keeper.max; split <;> omega
        by_cases long : l.side = SIDE_LONG
        · simp [long, least]
        · simp [long]
      · rw [ite_eq_right can, ite_eq_left]
        apply Classical.byContradiction; intro no
        have active : (marketAt c l.market).status = STATUS_ACTIVE := Classical.byContradiction fun h => no (by simp [h])
        have now : Young c (marketAt c l.market) := Classical.byContradiction fun h => no (by simp [h])
        have some_ : contracts l (marketAt c l.market) ≠ 0 := fun h => no (by simp [h])
        exact can ⟨flat, ⟨active, now⟩, Nat.pos_of_ne_zero some_⟩

theorem given_inj : ∀ {a b : List Sale}, a.map Sale.given = b.map Sale.given → a = b := by
  intro a b h
  refine (List.map_inj_right ?_).mp h
  intro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ h
  simp only [Sale.given, Prod.mk.injEq] at h
  obtain ⟨a, b, c, d, e⟩ := h
  simp only [Sale.mk.injEq]; exact ⟨by omega, b, by omega, by omega, e⟩

/-- A sale is the order for a position of the seller. -/
theorem sale_is {toBase58 : Pubkey → String} {c : Chain} {p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market} {worst : Nat} {answer : List Sale}
    (read : HasRead toBase58 c p P markets) (sells : Sells toBase58 c P markets worst answer) {s : Sale} (hs : s ∈ answer) :
    ∃ l ∈ positions c p, CanSell c l ∧ s = saleOf c worst l := by
  classical
  have : answer = _ := given_inj (Option.some.inj (sells.symm.trans (orders_are read)))
  rw [this] at hs
  have ⟨l, hl, e⟩ := List.mem_map.mp hs
  have ⟨hl, can⟩ := List.mem_filter.mp hl
  exact ⟨l, hl, by simpa using can, e.symm⟩

theorem legs_here {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) {l : Rec.Leg} (hl : l ∈ positions c p) :
    legsIn c p l.market = [l] := by
  have once : ((legsIn c p l.market).map (·.market)).Nodup := (List.filter_sublist.map _).nodup (one_each sane own)
  have mine : ∀ x ∈ legsIn c p l.market, x = l := fun x hx => by
    have ⟨h, e⟩ := List.mem_filter.mp hx
    exact same_of_once (one_each sane own) h hl (by simpa using e)
  have mem : l ∈ legsIn c p l.market := List.mem_filter.mpr ⟨hl, by simp⟩
  match legsIn c p l.market, once, mine, mem with
  | [x], _, mine, _ => rw [mine x (by simp)]
  | x :: y :: r, once, mine, _ =>
    rw [mine x (by simp), mine y (by simp)] at once
    exact absurd once (by simp)

/-- What the seller holds in the market of a sale is the whole order. -/
theorem holds {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) {l : Rec.Leg} (hl : l ∈ positions c p)
    (some_ : l.side ≠ SIDE_FLAT) (worst : Nat) :
    position c p l.market = if (saleOf c worst l).takerBuys then -((saleOf c worst l).maxQty : Int) else (saleOf c worst l).maxQty := by
  have side := ((sane.2.1 p own).2.2.2 l hl).2.2.2.1
  unfold position; rw [legs_here sane own hl]
  by_cases long : l.side = SIDE_LONG
  · simp [saleOf, long]
  · have short : l.side = SIDE_SHORT := (side.resolve_left some_).resolve_left long
    have : SIDE_SHORT ≠ SIDE_LONG := by decide
    simp [saleOf, short, this]

theorem sales_match : SalesMatch := by
  classical
  intro toBase58 c pid dex p P markets worst sane own read
  refine ⟨_, orders_are read, ?_, fun k => ?_, fun s hs => ?_⟩
  · rw [List.map_map]
    exact (List.filter_sublist.map _).nodup (one_each sane own)
  · simp only [List.map_map, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun ⟨l, ⟨h, can⟩, e⟩ => ⟨l, h, e, can⟩, fun ⟨l, h, e, can⟩ => ⟨l, ⟨h, can⟩, e⟩⟩
  · have ⟨l, hl, ⟨some_, _, held⟩, e⟩ := sale_is read (orders_are read) hs
    subst e
    have each := (sane.2.1 p own).2.2.2 l hl
    have limits := (sane.2.2.1 _ each.1).1
    have most : (marketAt c l.market).markPrice.toNat ≤ 1000000000000 := by
      have := UInt64.le_iff_toNat_le.mp limits.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; exact this
    refine ⟨congrArg UInt64.toNat each.2.1, held, ?_, holds sane own hl some_ worst, ?_, fun small => ?_⟩
    · have := l.rawBasis.toNat_lt
      have := contracts_le l (marketAt c l.market)
      show contracts _ _ < _; omega
    · exact sale_limit c worst l
    · have : room (marketAt c l.market) worst ≤ (marketAt c l.market).markPrice.toNat := by
        unfold room
        exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ small)
      show (saleOf c worst l).limit < _
      unfold saleOf; dsimp only; split <;> omega

theorem old_is (c : Chain) (maker : Pubkey) (o : OrderLine) :
    (row c maker o).oldPrice = false ↔ (marketAt c o.market).status = STATUS_ACTIVE ∧ Young c (marketAt c o.market) := by
  show decide (¬ _) = false ↔ _
  rw [decide_eq_false_iff_not, Decidable.not_not]

theorem sale_stands : SaleStands := by
  intro toBase58 c pid dex p P markets worst answer sane own read sells s hs o ⟨market, _, buys, _, most, limit⟩
  have ⟨l, hl, ⟨some_, now, held⟩, e⟩ := sale_is read sells hs
  subst e
  have at_ : o.market = l.market := market
  rw [at_]
  refine ⟨fun zero => ?_, ?_, now.1, ?_, fun maker => (old_is c maker o).mpr (by rw [at_]; exact now)⟩
  · have : (saleOf c worst l).limit = 0 := by rw [← limit, zero]; rfl
    have price : (marketAt c l.market).markPrice.toNat ≠ 0 := fun h => now.2.1 (UInt64.toNat_inj.mp h)
    revert this; unfold saleOf; dsimp only; split <;> omega
  · have : (marketAt c l.market).markPrice.toNat ≠ 0 := fun h => now.2.1 (UInt64.toNat_inj.mp h)
    exact UInt64.lt_iff_toNat_lt.mpr (by show 0 < _; omega)
  · rw [holds sane own hl some_ worst, buys]
    cases (saleOf c worst l).takerBuys <;> simp <;> omega

theorem only_old_is_left : OnlyOldIsLeft := by
  classical
  intro toBase58 c pid dex p P markets worst answer sane own read sells l hl some_ held maker o at_
  have : answer = _ := given_inj (Option.some.inj (sells.symm.trans (orders_are read)))
  rw [old_is, at_, this]
  simp only [List.map_map, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro ⟨x, ⟨hx, can⟩, e⟩
    have := same_of_once (one_each sane own) hx hl e
    exact this ▸ can.2.1
  · intro now
    exact ⟨l, ⟨hl, some_, now, held⟩, rfl⟩

theorem sale_kept : SaleKept := by
  intro toBase58 t P markets worst answer happened read sells s hs o ho placed
  have ⟨market, only, buys, _, most, limit⟩ := placed
  have own : PortfolioOf t.c t.pid t.dex.key t.taker.key := (Percolator.Core.Proofs.TradeWithMatcherPage.onlyIf t happened).1.2.2.2.2.2.2.2.2.1
  have ⟨sentences, asked, _⟩ := Percolator.Core.Proofs.TradeWithMatcherPage.whatItDoes t happened
  have ⟨l, hl, ⟨some_, _, held⟩, e⟩ := sale_is read sells hs
  have holds_ := holds happened.2 own hl some_ worst
  rw [← e] at holds_
  have at_ : s.market = l.market := by rw [e]; rfl
  rw [← at_] at holds_
  -- the fill for this order
  have ⟨j, hj⟩ : ∃ j, (o, j) ∈ t.orders.zipIdx := by
    have ⟨j, lt, h⟩ := List.mem_iff_getElem.mp ho
    exact ⟨j, List.mk_mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem lt, h])⟩
  have ⟨f, hf, market_, buyer_, seller_, flagB, flagS⟩ : ∃ f ∈ t.fills, f.market = o.market ∧ f.buyer = (if o.flag2 then t.taker.key else t.maker.key) ∧
      f.seller = (if o.flag2 then t.maker.key else t.taker.key) ∧ f.buyerOnlyReduces = (o.flag2 && o.flag1) ∧
      f.sellerOnlyReduces = (!o.flag2 && o.flag1) := ⟨_, List.mem_map.mpr ⟨(o, j), hj, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  have ⟨r, hr, here, _, some_filled, no_more, _, _, price, _⟩ := asked.each f hf
  have : r = ⟨o.market, o.flag2, o.flag1, o.qty.toNat, o.price.toNat⟩ := same_of_once asked.once hr (List.mem_map.mpr ⟨o, ho, rfl⟩) (here.trans market_)
  subst this
  have ⟨_, buyer, seller⟩ := sentences.1 f hf
  have ⟨slackB, slackS, moveB, moveS, smallB, smallS, exact_⟩ := sentences.2.1 f hf
  have limit : o.price.toNat = _ := limit.trans (e ▸ sale_limit t.c worst l)
  rw [← at_] at limit
  have here : f.market = s.market := market_.trans market
  refine ⟨f, hf, here, some_filled, no_more, ?_⟩
  have positive : 0 < s.maxQty := e ▸ held
  dsimp only at price
  rw [limit] at price
  have uncut := fun u : f.Uncut t.c => exact_ u
  cases side : s.takerBuys with
  | true =>
    have side' : o.flag2 = true := buys.trans side
    have b : f.buyer = t.taker.key := by rw [buyer_, side']; rfl
    have flags : f.buyerOnlyReduces = true := by rw [flagB, side', only]; rfl
    have still := buyer flags
    have moved := moveB
    rw [b, here] at still moved
    simp only [side, side', ite_true] at price holds_ ⊢
    change position t.after t.taker.key s.market = position t.c t.taker.key s.market + f.qty + slackB at moved
    change position t.after t.taker.key s.market ≤ 0 at still
    exact ⟨price, ⟨by omega, still⟩, by omega, by omega, fun u => by have := (uncut u).1; omega⟩
  | false =>
    have side' : o.flag2 = false := buys.trans side
    have b : f.seller = t.taker.key := by rw [seller_, side']; rfl
    have flags : f.sellerOnlyReduces = true := by rw [flagS, side', only]; rfl
    have still := seller flags
    have moved := moveS
    rw [b, here] at still moved
    simp only [side, side', Bool.false_eq_true, ite_false] at price holds_ ⊢
    change position t.after t.taker.key s.market = position t.c t.taker.key s.market - f.qty + slackS at moved
    change 0 ≤ position t.after t.taker.key s.market at still
    exact ⟨by omega, ⟨by omega, still⟩, by omega, by omega, fun u => by have := (uncut u).2; omega⟩

theorem smaller_matches : SmallerMatches := by
  intro qty
  have four : Awaitproof.Big.div (qty : Int) 4 = some ↑(qty / 4) := Awaitproof.Big.div_pos (b := 4) (by decide)
  have sixteen : Awaitproof.Big.div (qty : Int) 16 = some ↑(qty / 16) := Awaitproof.Big.div_pos (b := 16) (by decide)
  refine ⟨[qty, qty / 4, qty / 16].filter fun q => decide (0 < q), ?_, ?_, ?_, ?_⟩
  · unfold Keeper.smaller
    rw [four, sixteen]
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Awaitproof.Js.filter_eq (P := fun q : Int => 0 < q) fun q _ => ⟨_, rfl, by simp⟩]
    have same : List.filter (fun q : Int => decide (0 < q)) (([qty, qty / 4, qty / 16] : List Nat).map Nat.cast) =
        (List.filter (fun q => decide (0 < q)) [qty, qty / 4, qty / 16]).map Nat.cast := by
      rw [List.filter_map]
      exact congrArg (List.map Nat.cast) (List.filter_congr fun q _ => decide_eq_decide.mpr Int.natCast_pos)
    have := congrArg some same
    exact this
  · intro h; simp [List.filter, h]
  · intro q hq
    simp only [List.mem_filter, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hq
    omega
  · by_cases a : 0 < qty <;> by_cases b : 0 < qty / 4 <;> by_cases c : 0 < qty / 16 <;> simp [List.filter, a, b, c] <;> omega

end PercolatorTs
