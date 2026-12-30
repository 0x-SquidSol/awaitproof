import PercolatorTs.ReadClaim
import PercolatorTs.Proof
set_option autoImplicit false
namespace PercolatorTs.Read
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Awaitproof

/-! ### Node and percolator-lean make the same number of the same bytes -/

theorem get_read (b : ByteArray) (o : Nat) : b.get! o = byteArrayRead b o := by
  obtain ⟨a⟩ := b
  change a[o]! = if h : o < a.size then a[o] else 0
  by_cases h : o < a.size
  · rw [dite_eq_left h, getElem!_pos a o h]
  · rw [dite_eq_right h, getElem!_neg a o h]; rfl

theorem or_shl (a b k : Nat) (h : a < 2 ^ k) : a ||| b <<< k = a + 2 ^ k * b := by
  rw [Nat.shiftLeft_eq, Nat.mul_comm b, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt h]; omega

theorem read16_nat (b : ByteArray) (o : Nat) : (byteArrayReadU16 b o).toNat = Bytes.number b o 2 := by
  have h0 := (byteArrayRead b o).toNat_lt; have h1 := (byteArrayRead b (o+1)).toNat_lt
  simp only [byteArrayReadU16, Bytes.number, get_read, UInt16.toNat_or, UInt16.toNat_shiftLeft, UInt8.toNat_toUInt16]
  have : (8 : UInt16).toNat % 16 = 8 := rfl
  rw [this, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ _ (by omega)]; omega

/-- Four bytes put together with shifts, as he does. -/
theorem word_nat (a b c d : UInt8) : (a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)).toNat =
    a.toNat + 256 * b.toNat + 65536 * c.toNat + 16777216 * d.toNat := by
  have h0 := a.toNat_lt; have h1 := b.toNat_lt; have h2 := c.toNat_lt; have h3 := d.toNat_lt
  have e1 : (8 : UInt32).toNat % 32 = 8 := rfl
  have e2 : (16 : UInt32).toNat % 32 = 16 := rfl
  have e3 : (24 : UInt32).toNat % 32 = 24 := rfl
  have small {x k : Nat} (hx : x < 256) (hk : 256 * 2 ^ k ≤ 2 ^ 32) : x <<< k % 2 ^ 32 = x <<< k :=
    Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos k)) hk)
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, e1, e2, e3]
  rw [small h1 (by decide), small h2 (by decide), small h3 (by decide), or_shl a.toNat _ 8 h0, or_shl _ _ 16 (by omega),
    or_shl _ _ 24 (by omega)]

theorem read32_nat (b : ByteArray) (o : Nat) : (byteArrayReadU32 b o).toNat = Bytes.number b o 4 := by
  rw [byteArrayReadU32, word_nat]; simp only [Bytes.number, get_read, Nat.add_assoc, Nat.reduceAdd]; omega

theorem number_add (b : ByteArray) (o n m : Nat) : Bytes.number b o (n + m) = Bytes.number b o n + 256 ^ n * Bytes.number b (o + n) m := by
  induction n generalizing o with
  | zero => simp [Bytes.number]
  | succ n ih => rw [Nat.succ_add, Bytes.number, Bytes.number, ih, Nat.pow_succ, Nat.mul_add, show o + 1 + n = o + (n + 1) by omega, Nat.mul_comm (256 ^ n) 256, Nat.mul_assoc, Nat.add_assoc]

theorem read64_nat (b : ByteArray) (o : Nat) : (byteArrayReadU64 b o).toNat = Bytes.number b o 8 := by
  have h0 := (byteArrayReadU32 b o).toNat_lt; have h1 := (byteArrayReadU32 b (o+4)).toNat_lt
  rw [number_add b o 4 4, ← read32_nat, ← read32_nat]
  simp only [byteArrayReadU64, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt32.toNat_toUInt64]
  have e : (32 : UInt64).toNat % 64 = 32 := rfl
  rw [e, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), or_shl _ _ _ (by omega)]

/-! The same bytes at two places give the same number. -/

theorem number_same {a b : ByteArray} {p q n : Nat} (h : ∀ k, k < n → byteArrayRead a (p + k) = byteArrayRead b (q + k)) :
    Bytes.number a p n = Bytes.number b q n := by
  induction n generalizing p q with
  | zero => rfl
  | succ n ih =>
    have first := h 0 (by omega)
    have rest := ih (p := p + 1) (q := q + 1) fun k hk => by have := h (1 + k) (by omega); rwa [← Nat.add_assoc, ← Nat.add_assoc] at this
    rw [Bytes.number, Bytes.number, get_read, get_read, rest, show byteArrayRead a p = byteArrayRead b q from first]

section
variable {a b : ByteArray} {p q : Nat}
theorem same16 (h : ∀ k, k < 2 → byteArrayRead a (p + k) = byteArrayRead b (q + k)) : byteArrayReadU16 a p = byteArrayReadU16 b q :=
  UInt16.toNat_inj.1 (by rw [read16_nat, read16_nat, number_same h])
theorem same32 (h : ∀ k, k < 4 → byteArrayRead a (p + k) = byteArrayRead b (q + k)) : byteArrayReadU32 a p = byteArrayReadU32 b q :=
  UInt32.toNat_inj.1 (by rw [read32_nat, read32_nat, number_same h])
theorem same64 (h : ∀ k, k < 8 → byteArrayRead a (p + k) = byteArrayRead b (q + k)) : byteArrayReadU64 a p = byteArrayReadU64 b q :=
  UInt64.toNat_inj.1 (by rw [read64_nat, read64_nat, number_same h])
theorem sameKey (h : ∀ k, k < 32 → byteArrayRead a (p + k) = byteArrayRead b (q + k)) : byteArrayReadPubkey a p = byteArrayReadPubkey b q := by
  have w (i : Nat) (hi : i + 8 ≤ 32) : byteArrayReadU64 a (p + i) = byteArrayReadU64 b (q + i) :=
    same64 fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (i + k) (by omega)
  rw [byteArrayReadPubkey, byteArrayReadPubkey, w 8 (by omega), w 16 (by omega), w 24 (by omega), show byteArrayReadU64 a p = byteArrayReadU64 b q from w 0 (by omega)]
end

theorem r8 {b : ByteArray} {o : Nat} (h : o + 1 ≤ b.size) : Bytes.read8 b o = some (byteArrayRead b o) := by
  simp [Bytes.read8, h, Bytes.number, get_read]
theorem r16 {b : ByteArray} {o : Nat} (h : o + 2 ≤ b.size) : Bytes.read16 b o = some (byteArrayReadU16 b o) := by
  rw [Bytes.read16, ite_eq_left h, ← read16_nat, UInt16.ofNat_toNat]
theorem r32 {b : ByteArray} {o : Nat} (h : o + 4 ≤ b.size) : Bytes.read32 b o = some (byteArrayReadU32 b o) := by
  rw [Bytes.read32, ite_eq_left h, ← read32_nat, UInt32.ofNat_toNat]
theorem r64 {b : ByteArray} {o : Nat} (h : o + 8 ≤ b.size) : Bytes.read64 b o = some (byteArrayReadU64 b o) := by
  rw [Bytes.read64, ite_eq_left h, ← read64_nat, UInt64.ofNat_toNat]

theorem size_piece {b : ByteArray} {i j : Nat} (h : j ≤ b.size) : (b.extract i j).size = j - i := by
  rw [ByteArray.size_extract, Nat.min_eq_left h]
theorem read_piece {b : ByteArray} {i j k : Nat} (h : j ≤ b.size) (hk : i + k < j) : byteArrayRead (b.extract i j) k = byteArrayRead b (i + k) := by
  have a : k < (b.extract i j).size := by rw [size_piece h]; omega
  have c : i + k < b.size := by omega
  rw [byteArrayRead, byteArrayRead, dite_eq_left a, dite_eq_left c, ByteArray.getElem_extract]

/-- The first four letters are the marker exactly when the first number is. -/
theorem latin (b : ByteArray) (h : 4 ≤ b.size) (w x y z : UInt8) :
    Bytes.latin1 b 0 4 = String.ofList [.ofNat w.toNat, .ofNat x.toNat, .ofNat y.toNat, .ofNat z.toNat] ↔
    (byteArrayReadU32 b 0).toNat = w.toNat + 256 * x.toNat + 65536 * y.toNat + 16777216 * z.toNat := by
  have l : (b.extract 0 4).data.toList = [byteArrayRead b 0, byteArrayRead b 1, byteArrayRead b 2, byteArrayRead b 3] := by
    apply List.ext_getElem
    · rw [Array.length_toList]; exact size_piece h
    · intro k h1 h2
      have hk : k < 4 := h2
      have r := read_piece (b := b) (i := 0) (j := 4) (k := k) h (by omega)
      have a : k < (b.extract 0 4).size := by rw [size_piece h]; omega
      rw [byteArrayRead, dite_eq_left a, Nat.zero_add] at r
      rw [Array.getElem_toList]
      refine Eq.trans r ?_
      rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
  have v : ∀ t : UInt8, (Char.ofNat t.toNat).toNat = t.toNat := by
    intro t; have := t.toNat_lt
    rw [Char.ofNat, dite_eq_left (Or.inl (by omega))]; rfl
  have c : ∀ p q : UInt8, Char.ofNat p.toNat = Char.ofNat q.toNat ↔ p.toNat = q.toNat :=
    fun p q => ⟨fun e => by have := congrArg Char.toNat e; rwa [v, v] at this, fun e => by rw [e]⟩
  have r := fun i => (byteArrayRead b i).toNat_lt
  have := r 0; have := r 1; have := r 2; have := r 3
  have := w.toNat_lt; have := x.toNat_lt; have := y.toNat_lt; have := z.toNat_lt
  rw [Bytes.latin1, l, String.ofList_inj, byteArrayReadU32, word_nat]
  simp only [List.map_cons, List.map_nil, List.cons.injEq, c, and_true, Nat.zero_add]; omega

/-! ### One field -/

theorem key {make : ByteArray → Option Pubkey} (keeps : KeepsKeys make) {b : ByteArray} {i j : Nat} (e : j = i + 32) (h : j ≤ b.size) :
    make (b.extract i j) = some (byteArrayReadPubkey b i) := by
  rw [keeps _ (by rw [size_piece h]; omega)]
  refine congrArg some (sameKey fun k hk => ?_)
  rw [Nat.zero_add, read_piece h (by omega)]

/-- A position is read at its place in the account: `t` is the piece of 96 bytes that starts there. -/
theorem piece {b t : ByteArray} {o : Nat} (s : ∀ i, i < 96 → byteArrayRead t i = byteArrayRead b (o + i)) : Rec.Leg.readBytes t =
    ⟨byteArrayRead b (o + 0), byteArrayRead b (o + 1), byteArrayReadU16 b (o + 2), byteArrayReadU32 b (o + 4), byteArrayReadU64 b (o + 8),
      byteArrayReadPubkey b (o + 16), byteArrayReadU64 b (o + 48), byteArrayReadU64 b (o + 56), byteArrayReadU64 b (o + 64),
      byteArrayReadU64 b (o + 72), byteArrayReadU64 b (o + 80), byteArrayReadU64 b (o + 88)⟩ := by
  have d (i : Nat) (h : i + 8 ≤ 96) : byteArrayReadU64 t i = byteArrayReadU64 b (o + i) :=
    same64 fun k (hk : k < 8) => by rw [s (i + k) (by omega), Nat.add_assoc]
  have e2 : byteArrayReadU16 t 2 = byteArrayReadU16 b (o + 2) := same16 fun k (hk : k < 2) => by rw [s (2 + k) (by omega), Nat.add_assoc]
  have e4 : byteArrayReadU32 t 4 = byteArrayReadU32 b (o + 4) := same32 fun k (hk : k < 4) => by rw [s (4 + k) (by omega), Nat.add_assoc]
  have e16 : byteArrayReadPubkey t 16 = byteArrayReadPubkey b (o + 16) :=
    sameKey fun k (hk : k < 32) => by rw [s (16 + k) (by omega), Nat.add_assoc]
  rw [← s 0 (by omega), ← s 1 (by omega), ← e2, ← e4, ← e16, ← d 8 (by omega), ← d 48 (by omega), ← d 56 (by omega), ← d 64 (by omega),
    ← d 72 (by omega), ← d 80 (by omega), ← d 88 (by omega)]
  rfl

theorem place (b : ByteArray) (j : Nat) : positionIn b j = let o := 136 + j * 96
    ⟨byteArrayRead b (o + 0), byteArrayRead b (o + 1), byteArrayReadU16 b (o + 2), byteArrayReadU32 b (o + 4), byteArrayReadU64 b (o + 8),
      byteArrayReadPubkey b (o + 16), byteArrayReadU64 b (o + 48), byteArrayReadU64 b (o + 56), byteArrayReadU64 b (o + 64),
      byteArrayReadU64 b (o + 72), byteArrayReadU64 b (o + 80), byteArrayReadU64 b (o + 88)⟩ :=
  piece fun i hi => byteArrayRead_sliceBytes b (136 + j * 96) 96 i hi

theorem kept_same {α β : Type} (f : α → β) (t : β → Bool) (xs : List α) : Bytes.kept (xs.map fun x => (t (f x), f x)) = (xs.map f).filter t := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Bytes.kept, ih, List.filter_cons]

theorem market_marker {b : ByteArray} (h : b.size = 456) : Bytes.latin1 b 0 4 = "MKTP" ↔ byteArrayReadU32 b 0 = Rec.Market.marker := by
  rw [← UInt32.toNat_inj]; exact latin b (by omega) 77 75 84 80
theorem portfolio_marker {b : ByteArray} (h : b.size = 904) : Bytes.latin1 b 0 4 = "PFLO" ↔ byteArrayReadU32 b 0 = Rec.Portfolio.marker := by
  rw [← UInt32.toNat_inj]; exact latin b (by omega) 80 70 76 79

end PercolatorTs.Read

namespace PercolatorTs
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions Awaitproof Read

/-! ### The promises -/

theorem market_read : MarketRead := by
  intro make keeps data
  by_cases ok : LooksLikeMarket data
  · have size : data.size = 456 := ok.1
    have at_ {i j : Nat} (e : j = i + 32) (h : j ≤ 456) : make (data.extract i j) = some (byteArrayReadPubkey data i) := key keeps e (by omega)
    have go : ¬ ¬ (data.size = 456 ∧ Bytes.latin1 data 0 4 = "MKTP") := not_not_intro ⟨size, (market_marker size).2 ok.2⟩
    rw [ite_eq_left ok, Records.readMarket, Bytes.stopIf, ite_eq_right go]
    simp (discharger := omega) only [r8, r16, r64, at_, Option.bind_eq_bind, Option.bind_some]
    rfl
  · have stop : ¬ (data.size = 456 ∧ Bytes.latin1 data 0 4 = "MKTP") := fun h => ok ⟨h.1, (market_marker h.1).1 h.2⟩
    rw [ite_eq_right ok, Records.readMarket, Bytes.stopIf, ite_eq_left stop]; rfl

theorem portfolio_read : PortfolioRead := by
  intro make keeps data
  by_cases ok : LooksLikePortfolio data
  · have size : data.size = 904 := ok.1
    have at_ {i j : Nat} (e : j = i + 32) (h : j ≤ 904) : make (data.extract i j) = some (byteArrayReadPubkey data i) := key keeps e (by omega)
    have go : ¬ ¬ (data.size = 904 ∧ Bytes.latin1 data 0 4 = "PFLO") := not_not_intro ⟨size, (portfolio_marker size).2 ok.2⟩
    rw [ite_eq_left ok, Records.readPortfolio, Bytes.stopIf, ite_eq_right go]
    simp (discharger := omega) only [r8, r16, r32, r64, at_, Option.bind_eq_bind, Option.bind_some]
    rw [← kept_same (fun j => ({ toLeg := positionIn data j, place := j } : PlacedLeg)) (fun l => decide (l.active ≠ 0))]
    simp only [place]
    rfl
  · have stop : ¬ (data.size = 904 ∧ Bytes.latin1 data 0 4 = "PFLO") := fun h => ok ⟨h.1, (portfolio_marker h.1).1 h.2⟩
    rw [ite_eq_right ok, Records.readPortfolio, Bytes.stopIf, ite_eq_left stop]; rfl

theorem reads_right : ReadsRight := by
  intro make toBase58 c pid dex p markets keeps sane own filled
  have looks : LooksLikePortfolio (c.acctOrEmpty p).data := ⟨own.2.1, own.2.2.1⟩
  refine ⟨_, (portfolio_read make keeps _).trans (ite_eq_left looks), rfl, ?_, fun l mine => ?_⟩
  · simp only [ReadPortfolio.seen, positions, List.filter_map, List.map_map]; rfl
  · have market : MarketOf c pid dex l.market := ((sane.2.1 p own).2.2.2 l mine).1
    exact (filled l mine).trans ((market_read make keeps _).trans (ite_eq_left ⟨market.2.1, market.2.2.1⟩))

theorem up_to_date_from_bytes : UpToDateFromBytes := by
  intro make toBase58 c pid dex p markets keeps sane own filled
  obtain ⟨R, read, has⟩ := reads_right make toBase58 c pid dex p markets keeps sane own filled
  rw [read]; exact up_to_date_matches toBase58 c pid dex p R.seen markets sane own has

end PercolatorTs
