import PercolatorTs.TakerClaim

/-!
# Two takeovers that the keeper asks for and the program refuses

When the free money of the keeper's best portfolio doesn't cover the margin of a whole position, `takerFor` asks for as many contracts as that money carries
(`src/next/keeper.ts`). The program may refuse that although it would do the same call for fewer contracts:

- **The size is wrong** (`SizeRefused`). Who asks for less than needed may not take too small a piece, and not leave too small a rest
  (`Call.Allowed` in `Core/Audit/Takeover.lean`). `affordable` knows nothing about that.
- **The money doesn't reach** (`CushionRefused`). On a side that was cut the margin has a cushion on top, and `affordable` leaves it out
  (`HardlyTooMany`). The fee that the taker gets mostly pays for that, but an empty lock pays no fee.

Both are shown on a chain with real numbers: the call is refused, and the same call for less works. How often that comes up isn't said here.
Up to percolator-cli `5a4afcd`, the keeper asked for the same amount again as long as nothing changed. Since `6cd66cb` it asks for other amounts too, and
`PortionsClaim.lean` is about these.

The other pages stay true. What they promise is about a taker who can pay for the whole position.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions
open Percolator.Core.Audit.TakeoverText (Call)

/-- **A piece of the wrong size never works**: less than needed, and it or half of what it leaves is smaller than the smallest piece. -/
def WrongSizeFails : Prop :=
  ∀ r : Call, Sane r.c r.pid r.dex.key → r.hit.asks.toNat < r.hit.needed →
    r.hit.asks.toNat < r.hit.smallest ∨ (r.hit.held - r.hit.asks.toNat) / 2 < r.hit.smallest → ¬ r.ok

/-- **Refused, although less works.** `t` is the only portfolio that the keeper has, and `takerFor` picks it for the position, with `n` contracts. The
    call `r` asks for these, and the program refuses it. The call `s` is on the same chain, with the same accounts and signers, asks for
    less, and succeeds. -/
def RefusedForMore (r s : Call) (t : At) (n : Nat) : Prop :=
  Sane r.c r.pid r.dex.key ∧ OwnRead r.c r.pid r.dex.key [t] ∧ t.key = r.taker.key ∧
  (∀ engine, Keeper.takerFor engine [t] r.hit.x r.hit.m = some (some (↑n, t))) ∧ r.hit.asks.toNat = n ∧ ¬ r.ok ∧
  s.c = r.c ∧ s.pid = r.pid ∧ s.metas = r.metas ∧ s.sg = r.sg ∧ s.hit.asks < r.hit.asks ∧ s.Happened

/-- **It happens for the size**, on a side that was never cut: what would be left is too small. A position of 10 coins at 100 dollars needs 100
    dollars of initial margin. A taker with 98 asks for 9.8 coins and is refused, and 9.5 would work. -/
def SizeRefused : Prop :=
  ∃ (r s : Call) (t : At) (n : Nat), RefusedForMore r s t n ∧ cushion r.hit.x r.hit.m = 0 ∧
    n < r.hit.needed ∧ r.hit.smallest ≤ n ∧ (r.hit.held - n) / 2 < r.hit.smallest

/-- **It happens for the cushion**, on a side that was cut, when the lock is empty. The call is all that the program asks for (`Call.Allowed`, so the
    size is right too), and only the taker's money doesn't reach. A position of 5 coins at 100 dollars, and a taker with 40: asks for 4
    coins and is refused, and 3.99 would work. -/
def CushionRefused : Prop :=
  ∃ (r s : Call) (t : At) (n : Nat), RefusedForMore r s t n ∧ 0 < cushion r.hit.x r.hit.m ∧ r.hit.x.lockedMm = 0 ∧ r.Allowed

end PercolatorTs
