import PercolatorTs.Claim
import PercolatorTs.GeneratedRecords

/-!
# What is promised about `src/next/records.ts`

`readMarket` and `readPortfolio` turn the bytes of an account into a market or a portfolio. percolator-lean says what the bytes
mean (`Percolator/Records.lean`), and the promises say that both read the same out of the same bytes: every field of every market
and of every portfolio. The other eight readers in that file (`readDex`, `readPool` and so on) aren't covered.

The left side of each `=` is made from the TypeScript (`GeneratedRecords.lean`). `none` means that it throws.

`make` is what `new PublicKey(…)` makes of bytes. That is code of `@solana/web3.js`, not of this file. That it is a function here
says that it depends on these bytes alone and doesn't change them.
-/
namespace PercolatorTs
set_option autoImplicit false
open LeanSVM LeanSVM.Verify Percolator Percolator.Core.Audit Percolator.Core.Audit.Positions

/-- The key that is made from 32 bytes is these 32 bytes. This is assumed about `@solana/web3.js`. -/
def KeepsKeys (make : ByteArray → Option Pubkey) : Prop := ∀ b : ByteArray, b.size = 32 → make b = some (byteArrayReadPubkey b 0)

/-- The bytes are as long as a market and start with its marker, `MKTP`. The program asks for this too, and
    that the account is its own: `src/next/chain.ts` looks at that. -/
def LooksLikeMarket (data : ByteArray) : Prop := data.size = Rec.Market.size.toNat ∧ byteArrayReadU32 data 0 = Rec.Market.marker
/-- The bytes are as long as a portfolio and start with its marker, `PFLO`. The program asks for this too, and
    that the account is its own. -/
def LooksLikePortfolio (data : ByteArray) : Prop := data.size = Rec.Portfolio.accountSize.toNat ∧ byteArrayReadU32 data 0 = Rec.Portfolio.marker

instance (data : ByteArray) : Decidable (LooksLikeMarket data) := by unfold LooksLikeMarket; infer_instance
instance (data : ByteArray) : Decidable (LooksLikePortfolio data) := by unfold LooksLikePortfolio; infer_instance

/-- **`readMarket` reads what the program reads**, all 41 fields, and throws exactly when the bytes don't look like a market. -/
def MarketRead : Prop :=
  ∀ make, KeepsKeys make → ∀ data : ByteArray,
    Records.readMarket make data = if LooksLikeMarket data then some (Rec.Market.readBytes data) else none

/-- **`readPortfolio` reads what the program reads**: the header, and of the eight places those that are taken, in order, each with
    its number. It throws exactly when the bytes don't look like a portfolio. -/
def PortfolioRead : Prop :=
  ∀ make, KeepsKeys make → ∀ data : ByteArray,
    Records.readPortfolio make data =
      if LooksLikePortfolio data then some {
        toPortfolio := Rec.Portfolio.readBytes data
        legs := ((List.range 8).map fun j => { toLeg := positionIn data j, place := j }).filter (·.active ≠ 0) }
      else none

/-- A portfolio that was read, as the keeper sees it: it doesn't look at the number of a place. -/
def ReadPortfolio.seen (R : ReadPortfolio) : Portfolio := { toPortfolio := R.toPortfolio, legs := R.legs.map (·.toLeg) }

/-- A market is found under the text of its key, for each position of `p`: what `readMarket` made of the bytes at that key. Filling
    the map is the work of `src/next/chain.ts`, which isn't translated. -/
def Filled (make : ByteArray → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (p : Pubkey) (markets : String → Option Rec.Market) : Prop :=
  ∀ l ∈ positions c p, markets (toBase58 l.market) = Records.readMarket make (c.acctOrEmpty l.market).data

/-- **`HasRead` holds for what `records.ts` read.** The promises about the keeper assume `HasRead`. Instead of that it is
    enough that `records.ts` got the bytes of the accounts, all of one moment, and that the markets are in the map (`Filled`). `Sane`
    and `PortfolioOf` are still assumed. -/
def ReadsRight : Prop :=
  ∀ (make : ByteArray → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (markets : String → Option Rec.Market),
    KeepsKeys make → Sane c pid dex → PortfolioOf c pid dex p → Filled make toBase58 c p markets →
    ∃ R, Records.readPortfolio make (c.acctOrEmpty p).data = some R ∧ HasRead toBase58 c p R.seen markets

/-- **From the bytes to the answer**, for a keeper without a list of its own markets: the portfolio and its markets are read from their
    bytes, and then the keeper says that it is up to date exactly
    when it is. -/
def UpToDateFromBytes : Prop :=
  ∀ (make : ByteArray → Option Pubkey) (toBase58 : Pubkey → String) (c : Chain) (pid dex p : Pubkey) (markets : String → Option Rec.Market),
    KeepsKeys make → Sane c pid dex → PortfolioOf c pid dex p → Filled make toBase58 c p markets →
    ∃ answer, (do Keeper.isUpToDate toBase58 (← Records.readPortfolio make (c.acctOrEmpty p).data).seen markets none) = some answer ∧
      (answer = true ↔ UpToDate c p)

end PercolatorTs
