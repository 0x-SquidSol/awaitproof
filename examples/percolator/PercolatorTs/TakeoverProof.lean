import PercolatorTs.Proof
import PercolatorTs.TakeoverClaim
set_option autoImplicit false
namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call cash lacks)

/-! ### One position -/

theorem sides (l : Rec.Leg) (m : Rec.Market) : (if ((l.side.toNat : Int) = Keeper.LONG) then ((m.oiLong.toNat : Int), (m.rawBasisLong.toNat : Int))
      else ((m.oiShort.toNat : Int), (m.rawBasisShort.toNat : Int))) = (((sideContracts l m).toNat : Int), ((sideUnits l m).toNat : Int)) := by
  unfold sideContracts sideUnits; by_cases s : (l.side == SIDE_LONG) = true
  · rw [ite_eq_left ((side_long l).mpr s), ite_eq_left s, ite_eq_left s]
  · rw [ite_eq_right (fun x => s ((side_long l).mp x)), ite_eq_right s, ite_eq_right s]

theorem contracts_match : ContractsMatch := by
  intro l m
  unfold Keeper.contractsOf contracts
  simp only [sides, UInt64.le_iff_toNat_le]
  by_cases k : (sideUnits l m).toNat ≤ (sideContracts l m).toNat
  · rw [ite_eq_left (by omega), ite_eq_left k]; rfl
  · rw [ite_eq_right (by omega), ite_eq_right k, ← Int.natCast_mul, Awaitproof.Big.div_pos (by omega)]; rfl

theorem young (c : Chain) (m : Rec.Market) : Keeper.isYoung m c.slot.toNat = true ↔ Young c m := by
  unfold Keeper.isYoung Young
  rw [decide_eq_true_iff, Ne, zero64]
  exact and_congr Iff.rfl (by omega)

theorem status (m : Rec.Market) : ((m.status.toNat : Int) = Keeper.ACTIVE) ↔ m.status = STATUS_ACTIVE := by
  by_cases h : m.status = STATUS_ACTIVE
  · exact ⟨fun _ => h, fun _ => Decidable.not_not.mp fun n => (active m).mp n h⟩
  · exact ⟨fun e => absurd e ((active m).mpr h), fun e => absurd e h⟩

theorem lt64 (a b : UInt64) : ((a.toNat : Int) < b.toNat) ↔ a < b := by rw [UInt64.lt_iff_toNat_lt]; omega

theorem fifths (a : UInt64) : Awaitproof.Big.div ((a.toNat : Int) * 3) 5 = some ↑(a.toNat * 3 / 5) := by
  have := Awaitproof.Big.div_pos (a := a.toNat * 3) (b := 5) (by omega)
  simpa using this

/-! ### The order

Two positions are compared by `lacks / cachedMm`, without a division. With margins above 0 that is an order. -/

def compare (a b : Rec.Leg) : Int :=
  let x := ((a.cachedMm.toNat : Int) - a.lockedMm.toNat) * b.cachedMm.toNat
  let y := ((b.cachedMm.toNat : Int) - b.lockedMm.toNat) * a.cachedMm.toNat
  if x > y then -1 else if x < y then 1 else 0

theorem lacks_int {l : Rec.Leg} (h : l.lockedMm < l.cachedMm) : (l.cachedMm.toNat : Int) - l.lockedMm.toNat = (lacks l : Nat) := by
  have := UInt64.lt_iff_toNat_lt.mp h; unfold lacks; omega

theorem compare_le {a b : Rec.Leg} (ha : a.lockedMm < a.cachedMm) (hb : b.lockedMm < b.cachedMm) :
    compare a b ≤ 0 ↔ lacks b * a.cachedMm.toNat ≤ lacks a * b.cachedMm.toNat := by
  unfold compare; simp only [lacks_int ha, lacks_int hb, ← Int.natCast_mul]
  split
  · omega
  · split <;> omega

theorem compare_consistent {l : List Rec.Leg} (short : ∀ a ∈ l, a.lockedMm < a.cachedMm) : Awaitproof.Js.Consistent compare l where
  self a _ := by unfold compare; simp
  turned a _ b _ := by
    unfold compare; dsimp only
    split <;> split <;> (try split) <;> omega
  trans a ha b hb d hd ab bd := by
    have pos : 0 < b.cachedMm.toNat := by have := UInt64.lt_iff_toNat_lt.mp (short b hb); omega
    rw [compare_le (short _ ha) (short _ hb)] at ab
    rw [compare_le (short _ hb) (short _ hd)] at bd
    rw [compare_le (short _ ha) (short _ hd)]
    refine Nat.le_of_mul_le_mul_left ?_ pos
    calc b.cachedMm.toNat * (lacks d * a.cachedMm.toNat)
        = (lacks d * b.cachedMm.toNat) * a.cachedMm.toNat := by ac_rfl
      _ ≤ (lacks b * d.cachedMm.toNat) * a.cachedMm.toNat := Nat.mul_le_mul_right _ bd
      _ = (lacks b * a.cachedMm.toNat) * d.cachedMm.toNat := by ac_rfl
      _ ≤ (lacks a * b.cachedMm.toNat) * d.cachedMm.toNat := Nat.mul_le_mul_right _ ab
      _ = b.cachedMm.toNat * (lacks a * d.cachedMm.toNat) := by ac_rfl

/-! ### The list -/

/-- In a sane DEX a portfolio holds each market once. -/
theorem one_each {c : Chain} {pid dex p : Pubkey} (sane : Sane c pid dex) (own : PortfolioOf c pid dex p) :
    ((positions c p).map (·.market)).Nodup := by
  have ⟨_, _, ids, each⟩ := sane.2.1 p own
  have same : (positions c p).map (·.marketId) = ((positions c p).map (·.market)).map fun k => (marketAt c k).marketId := by
    rw [List.map_map]; exact List.map_congr_left fun l hl => (each l hl).2.1
  rw [same] at ids
  exact List.Pairwise.of_map _ (fun a b ne eq => ne (by rw [eq])) ids

theorem counted {toBase58 : Pubkey → String} {c : Chain} {p : Pubkey} {P : Portfolio} {markets : String → Option Rec.Market} (read : HasRead toBase58 c p P markets)
    {l : Rec.Leg} (hl : l ∈ positions c p) : Keeper.marketOf toBase58 markets l = some (marketAt c l.market) := by
  unfold Keeper.marketOf; rw [read.markets l hl]

open Classical in
theorem takeable_matches : TakeableMatches := by
  intro toBase58 engine c pid dex p P markets sane own read
  have capital : P.capital = (portfolioAt c p).capital := congrArg Rec.Portfolio.capital read.header
  have locked : P.totalLockedMm = (portfolioAt c p).totalLockedMm := congrArg Rec.Portfolio.totalLockedMm read.header
  have margins : P.totalMm = (portfolioAt c p).totalMm := congrArg Rec.Portfolio.totalMm read.header
  unfold Keeper.takeable
  rw [read.legs, capital, locked, margins]
  dsimp only
  -- the sum
  rw [Awaitproof.Js.reduce_sum (g := fun l => if Counts c l then l.posPnl.toNat else 0)]
  rotate_left
  · intro l hl sum
    simp only [counted read hl, status, young, Option.bind_eq_bind, Option.bind_some]
    by_cases h : Counts c l
    · have := h; unfold Counts at this; simp [h, this]
    · have := h; unfold Counts at this; simp [h, this]
  simp only [Option.bind_eq_bind, Option.bind_some]
  -- the test
  rw [Awaitproof.Js.filter_eq (P := Takeable c p)]
  rotate_left
  · intro l hl
    have sum : ((portfolioAt c p).capital.toNat : Int) + (portfolioAt c p).totalLockedMm.toNat + (0 + ((((positions c p).map fun l => if Counts c l then l.posPnl.toNat else 0).sum : Nat) : Int)) < (portfolioAt c p).totalMm.toNat ↔
        cash (portfolioAt c p) + gains c p < (portfolioAt c p).totalMm.toNat := by unfold cash gains; omega
    have own : ((portfolioAt c p).capital.toNat : Int) + l.lockedMm.toNat + l.posPnl.toNat < ((l.cachedMm.toNat * 3 / 5 : Nat) : Int) ↔
        (portfolioAt c p).capital.toNat + l.lockedMm.toNat + l.posPnl.toNat < l.cachedMm.toNat * 3 / 5 := by omega
    have some_left : ((contracts l (marketAt c l.market) : Nat) : Int) > 0 ↔ 0 < contracts l (marketAt c l.market) := by omega
    simp only [counted read hl, status, young, Option.bind_some, side_flat, ne_eq, contracts_match l, some_left, lt64, fifths, sum, own]
    unfold Takeable Counts
    by_cases h1 : (marketAt c l.market).status = STATUS_ACTIVE ∧ Young c (marketAt c l.market) <;> by_cases h2 : l.side = SIDE_FLAT <;>
      by_cases h3 : 0 < contracts l (marketAt c l.market) <;> by_cases h4 : l.lockedMm < l.cachedMm <;>
      by_cases h5 : cash (portfolioAt c p) + gains c p < (portfolioAt c p).totalMm.toNat <;> simp [h1, h2, h3, h4, h5]
  simp only [Option.bind_some]
  refine ⟨_, rfl, ?_⟩
  -- the order
  have short : ∀ a ∈ (positions c p).filter (fun a => decide (Takeable c p a)), a.lockedMm < a.cachedMm := fun a ha =>
    (of_decide_eq_true (List.mem_filter.mp ha).2).2.2.2.1
  have same : ∀ cmp : Rec.Leg → Rec.Leg → Int, (∀ a b, cmp a b = compare a b) → engine.sort cmp = engine.sort compare := fun cmp h => by
    rw [show cmp = compare from funext fun a => funext (h a)]
  rw [same _ fun a b => by unfold compare; dsimp only; repeat' split <;> try omega]
  have ⟨perm, sorted⟩ := engine.sorts compare _ (compare_consistent short)
  refine ⟨fun l => ?_, ?_, ?_⟩
  · exact perm.mem_iff.trans (by simp)
  · exact (perm.map _).nodup_iff.mpr ((List.filter_sublist.map _).nodup (one_each sane own))
  · refine List.Pairwise.imp_of_mem (fun ha hb le => ?_) sorted
    exact (compare_le (short _ (perm.mem_iff.mp ha)) (short _ (perm.mem_iff.mp hb))).mp le

/-! ### The program's own words -/

/-- The position that a call asks for, if there is one: it is one of the loser's, in that market. -/
theorem hit_is (r : Call) (some_ : r.hit.x.side ≠ SIDE_FLAT) : r.hit.x ∈ positions r.c r.loser.key ∧ r.hit.x.market = r.hit.market := by
  have e : r.hit.x = ((positions r.c r.loser.key).filter (·.market = r.hit.market)).headD noPosition := rfl
  rw [e] at some_ ⊢
  cases h : (positions r.c r.loser.key).filter (·.market = r.hit.market) with
  | nil => rw [h] at some_; exact absurd rfl some_
  | cons l rest =>
    have := List.mem_filter.mp (h ▸ List.mem_cons_self : l ∈ (positions r.c r.loser.key).filter (·.market = r.hit.market))
    exact ⟨this.1, by simpa using this.2⟩

theorem gains_is (r : Call) : r.hit.gains r.loser.key = gains r.c r.loser.key := by
  have before : r.hit.before = r.c := rfl
  unfold TakeoverText.Hit.gains gains Counts
  rw [before]
  exact congrArg List.sum (List.map_congr_left fun l _ => by dsimp only; split <;> simp_all)

/-- What this page asks of a position is what that page asks. -/
theorem takeable_is (r : Call) (some_ : r.hit.x.side ≠ SIDE_FLAT) : Takeable r.c r.loser.key r.hit.x ↔
    r.hit.m.status = STATUS_ACTIVE ∧ Young r.c r.hit.m ∧ r.CanBeTaken ∧ 0 < r.hit.held := by
  have m : r.hit.m = marketAt r.c r.hit.x.market := by rw [(hit_is r some_).2]; rfl
  have held : r.hit.held = contracts r.hit.x r.hit.m := rfl
  have before : r.loser.before = portfolioAt r.c r.loser.key := rfl
  unfold Takeable Counts Call.CanBeTaken
  simp only [gains_is, held, m, before]
  constructor
  · intro ⟨⟨a, b⟩, d, e, f, g⟩; exact ⟨a, b, ⟨d, f, g⟩, e⟩
  · intro ⟨a, b, ⟨d, f, g⟩, e⟩; exact ⟨⟨a, b⟩, d, e, f, g⟩

theorem program_agrees : ProgramAgrees := by
  intro toBase58 engine r P markets sane own read
  have ⟨answer, e, all, _⟩ := takeable_matches toBase58 engine r.c r.pid r.dex.key r.loser.key P markets sane own read
  refine ⟨answer, e, ?_⟩
  rw [all]
  constructor
  · intro ⟨_, t⟩; exact (takeable_is r t.2.1).mp t
  · intro h; have side := h.2.2.1.1; exact ⟨(hit_is r side).1, (takeable_is r side).mpr h⟩

theorem nobody_is_missed : NobodyIsMissed := by
  intro toBase58 engine r P markets sane read allowed
  have ⟨accounts, _, _, _, _, _, _, active, young, _, can, held, _⟩ := allowed
  have ⟨_, _, _, _, _, _, _, own, _⟩ := accounts
  have ⟨answer, e, i⟩ := program_agrees toBase58 engine r P markets sane own read
  exact ⟨answer, e, i.mpr ⟨active, young, can, held⟩⟩

end PercolatorTs
