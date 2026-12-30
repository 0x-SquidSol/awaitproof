import PercolatorTs.SourceClaim
import PercolatorTs.ReadProof
import Awaitproof.Follows

namespace PercolatorTs
set_option autoImplicit false
open Awaitproof Awaitproof.Source LeanSVM.Verify

theorem market_follows (make : ByteArray → Option Pubkey) (data : ByteArray) :
    Records.source.call (web3 make) "readMarket" [.bytes data] = result (Records.readMarket make data) marketJs := by follows [marketJs]
theorem portfolio_follows (make : ByteArray → Option Pubkey) (data : ByteArray) :
    Records.source.call (web3 make) "readPortfolio" [.bytes data] = result (Records.readPortfolio make data) portfolioJs := by
  follows [portfolioJs, legJs]

theorem translation_follows : TranslationFollows := fun make data => ⟨market_follows make data, portfolio_follows make data⟩

theorem source_changes_nothing : SourceChangesNothing := by unfold SourceChangesNothing; decide +kernel

theorem source_reads_market : SourceReadsMarket := by
  intro make keeps data
  rw [market_follows, market_read make keeps]
  split <;> rfl

theorem source_reads_portfolio : SourceReadsPortfolio := by
  intro make keeps data
  rw [portfolio_follows, portfolio_read make keeps]
  split <;> rfl

end PercolatorTs
