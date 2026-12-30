import Percolator.Core.Audit.Exit
import PercolatorTs.Claim

/-!
# What is promised about `toRefresh` in `src/next/keeper.ts`

`toRefresh` gets everybody's portfolios, and lists those that aren't up to date, the largest losers first: what they pay
is what the winners are paid from. The keeper (`tend.ts`) refreshes them in this order, reads the accounts again, and
asks for a new list, until it is empty, for at most four rounds.

How much somebody lost is only estimated there, as its comment says ("about"). The last part of `RefreshMatches` says how
good the estimate is: percolator-lean rounds a loss up, and JavaScript rounds it down, so for each position it can be 1 of
the smallest units of money too small. A portfolio has at most 8 positions.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- What all positions of `p` won or lost since they were settled, as percolator-lean has it for each of them, before it
    cuts off what doesn't fit into a field (`rawResult`). A loss is negative. -/
def results (c : Chain) (p : Pubkey) : Int :=
  ((positions c p).map fun l => Exit.rawResult (marketAt c l.market) l).sum

/-- `p` isn't up to date. With a list of our own markets: one of its positions in these markets isn't (`Current` is what
    `UpToDate` asks of one position). -/
def Behind (toBase58 : Pubkey → String) (c : Chain) (ours : Option (String → Bool)) (p : Pubkey) : Prop :=
  match ours with
  | none => ¬ UpToDate c p
  | some ours => ∃ l ∈ positions c p, ours (toBase58 l.market) = true ∧ ¬ Current c p l

/-- Every portfolio on this list is one of the DEX, and was read right, all at one moment. -/
def AllRead (toBase58 : Pubkey → String) (c : Chain) (pid dex : Pubkey) (portfolios : List At) (markets : String → Option Rec.Market) : Prop :=
  ∀ x ∈ portfolios, PortfolioOf c pid dex x.key ∧ HasRead toBase58 c x.key x.value markets

/-- **The keeper lists exactly the portfolios that aren't up to date**, each once if it was given once, and it doesn't
    throw. The largest losers come first: whoever stands before somebody else lost more, or as much, or less by at
    most 8 of the smallest units of money. `engine` is whatever the JavaScript engine does to sort (`Js.Engine`). -/
def RefreshMatches : Prop :=
  ∀ (toBase58 : Pubkey → String) (engine : Awaitproof.Js.Engine) (c : Chain) (pid dex : Pubkey) (portfolios : List At)
    (markets : String → Option Rec.Market) (ours : Option (String → Bool)),
    Sane c pid dex → AllRead toBase58 c pid dex portfolios markets →
    ∃ answer, Keeper.toRefresh toBase58 engine portfolios markets ours = some answer ∧
      (∀ x, x ∈ answer ↔ x ∈ portfolios ∧ Behind toBase58 c ours x.key) ∧
      ((portfolios.map (·.key)).Nodup → (answer.map (·.key)).Nodup) ∧
      answer.Pairwise fun a b => results c a.key ≤ results c b.key + 8

/-- **So an empty list means that everybody is up to date** (with a list of our own markets: in these), and as long as
    somebody isn't, the list isn't empty. -/
def EmptyWhenDone : Prop :=
  ∀ (toBase58 : Pubkey → String) (engine : Awaitproof.Js.Engine) (c : Chain) (pid dex : Pubkey) (portfolios : List At)
    (markets : String → Option Rec.Market) (ours : Option (String → Bool)),
    Sane c pid dex → AllRead toBase58 c pid dex portfolios markets →
    (Keeper.toRefresh toBase58 engine portfolios markets ours = some [] ↔ ∀ x ∈ portfolios, ¬ Behind toBase58 c ours x.key)

end PercolatorTs
