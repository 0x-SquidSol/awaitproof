import PercolatorTs.Proof
import PercolatorTs.TakeoverProof
import PercolatorTs.ClearProof
import PercolatorTs.RefreshProof
import PercolatorTs.ReadProof
import PercolatorTs.SourceProof
import PercolatorTs.KeeperFollows
open PercolatorTs
#check (up_to_date_matches : UpToDateMatches)
#check (ours_matches : OursMatches)
#check (margin_matches : MarginMatches)
#check (payable_matches : PayableMatches)
#check (takeable_matches : TakeableMatches)
#check (program_agrees : ProgramAgrees)
#check (nobody_is_missed : NobodyIsMissed)
#check (contracts_match : ContractsMatch)
#check (refresh_matches : RefreshMatches)
#check (empty_when_done : EmptyWhenDone)
#check (dead_matches : DeadMatches)
#check (clearing_works : ClearingWorks)
#check (no_dead_is_missed : NoDeadIsMissed)
#check (market_read : MarketRead)
#check (portfolio_read : PortfolioRead)
#check (reads_right : ReadsRight)
#check (up_to_date_from_bytes : UpToDateFromBytes)
#check (source_reads_market : SourceReadsMarket)
#check (source_reads_portfolio : SourceReadsPortfolio)
#check (translation_follows : TranslationFollows)
#check (source_changes_nothing : SourceChangesNothing)
#print axioms up_to_date_matches
#print axioms ours_matches
#print axioms margin_matches
#print axioms payable_matches
#print axioms takeable_matches
#print axioms program_agrees
#print axioms nobody_is_missed
#print axioms contracts_match
#print axioms refresh_matches
#print axioms empty_when_done
#print axioms dead_matches
#print axioms clearing_works
#print axioms no_dead_is_missed
#print axioms market_read
#print axioms portfolio_read
#print axioms reads_right
#print axioms up_to_date_from_bytes
#print axioms source_reads_market
#print axioms source_reads_portfolio
#print axioms translation_follows
#print axioms source_changes_nothing
