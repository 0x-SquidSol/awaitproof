import PercolatorTs.TakerClaim

/-!
# What is promised about `portions` in `src/next/keeper.ts`

When a takeover is refused, the keeper asks for another amount. `portions` gives the amounts, in this order: everything, then what
the money of its portfolio carries, then a little less.

- **On a side that wasn't cut, the last one always works**, if there is one (`LastAmountWorks`). There is one roughly when the money, less 6 of the
  smallest units for the rounding, carries the smallest piece that the program allows, and the position is at least three such pieces.
- **On a side that was cut, all of them can be refused although another amount works** (`StillRefused`).
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call)

/-- The same call, but for the amount: on the same chain, with the same accounts and signers. -/
def SameBut (r s : Call) : Prop := r.c = s.c ∧ r.pid = s.pid ∧ r.metas = s.metas ∧ r.sg = s.sg

/-- The program's rule for the amount: all that is needed, or neither the piece nor half of the rest is too small. -/
def KeepsSizes (r : Call) : Prop :=
  r.hit.qty = r.hit.needed ∨ (r.hit.smallest ≤ r.hit.qty ∧ r.hit.smallest ≤ (r.hit.held - r.hit.qty) / 2)

/-- **The careful amount always works on a side that wasn't cut.** `n` is what `affordable` gives for the money of the taker, and `amounts` is what
    `portions` makes of it. One of them is less than `n` and isn't "everything": the last one, if it's there. A call that asks for it
    succeeds. The rest is as the program wants it, whatever the amount (`KeepsSizes r → r.Allowed`: that the amount keeps the rule for sizes is
    proved here, not assumed), and the taker has nothing in this market, a free place, and full locks. -/
def LastAmountWorks : Prop :=
  ∀ (r : Call) (vault : Pubkey) (P : Portfolio) (n : Int) (amounts : List Int),
    Sane r.c r.pid r.dex.key → VaultCovers r.c r.pid r.dex.key vault → r.Distinct → (KeepsSizes r → r.Allowed) →
    sideUnits r.hit.x r.hit.m ≤ sideContracts r.hit.x r.hit.m →
    r.hit.y = noPosition → (positions r.c r.taker.key).length < 8 → r.taker.before.totalLockedMm = r.taker.before.totalMm →
    r.hit.m.activeLegs.toNat < 2 ^ 63 → P.toPortfolio = r.taker.before → HasRate r.hit.m →
    Keeper.affordable (Keeper.spare P) r.hit.m = some n → Keeper.portions n r.hit.x r.hit.m = some amounts →
    ∀ a ∈ amounts, a < n → a ≠ Keeper.U64_MAX → 0 < a ∧ a < 2 ^ 64 ∧ (r.hit.asks.toNat = a → r.ok)

/-- **All that the keeper asks for is refused, and another amount works.** `t` is the only portfolio that the keeper has. `takerFor` picks it for the
    position, with `n` contracts, and `portions` makes three amounts of that. The program refuses each of them. The call `s` asks for one
    contract less than the smallest of them (a millionth of a coin), and succeeds.

    A position of 7 coins at 100 dollars, on a side that was cut to 7 tenths, with an empty lock, and a taker with 40 dollars. The keeper asks for
    everything, for 4 coins, and for 3.999999. What works is 3.999998: on such a side the taker can get one contract more than
    was asked for, by the rounding, and `portions` doesn't count the margin of that one. -/
def StillRefused : Prop :=
  ∃ (s : Call) (t : At) (n a b c : Nat), s.Happened ∧ OwnRead s.c s.pid s.dex.key [t] ∧ t.key = s.taker.key ∧
    (∀ engine, Keeper.takerFor engine [t] s.hit.x s.hit.m = some (some (↑n, t))) ∧
    Keeper.portions n s.hit.x s.hit.m = some [↑a, ↑b, ↑c] ∧ c < b ∧ b < a ∧ s.hit.asks.toNat + 1 = c ∧
    ∀ x ∈ [a, b, c], ∃ r : Call, SameBut r s ∧ r.hit.asks.toNat = x ∧ ¬ r.ok

end PercolatorTs
