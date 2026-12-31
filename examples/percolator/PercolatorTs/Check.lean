import PercolatorTs.Proof
import PercolatorTs.TakeoverProof
import PercolatorTs.ClearProof
import PercolatorTs.AffordProof
import PercolatorTs.TakerProof
import PercolatorTs.SalesProof
import PercolatorTs.RefusedProof
import PercolatorTs.PortionsProof
import PercolatorTs.PortionsGap
import PercolatorTs.RefreshProof
import PercolatorTs.ReadProof
import PercolatorTs.SourceProof
import PercolatorTs.KeeperSourceProof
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
#check (spare_matches : SpareMatches)
#check (nothing_without : NothingWithout)
#check (never_too_few : NeverTooFew)
#check (hardly_too_many : HardlyTooMany)
#check (ready_taker_succeeds : ReadyTakerSucceeds)
#check (fits : Fits)
#check (edges : Edges)
#check (taker_matches : TakerMatches)
#check (program_agrees_on_taker : ProgramAgreesOnTaker)
#check (somebody_is_picked : SomebodyIsPicked)
#check (picked_succeeds : PickedSucceeds)
#check (wrong_size_fails : WrongSizeFails)
#check (size_refused : SizeRefused)
#check (cushion_refused : CushionRefused)
#check (last_amount_works : LastAmountWorks)
#check (still_refused : StillRefused)
#check (sales_match : SalesMatch)
#check (sale_stands : SaleStands)
#check (sale_kept : SaleKept)
#check (only_old_is_left : OnlyOldIsLeft)
#check (smaller_matches : SmallerMatches)
#check (market_read : MarketRead)
#check (portfolio_read : PortfolioRead)
#check (reads_right : ReadsRight)
#check (up_to_date_from_bytes : UpToDateFromBytes)
#check (source_reads_market : SourceReadsMarket)
#check (source_reads_portfolio : SourceReadsPortfolio)
#check (translation_follows : TranslationFollows)
#check (source_changes_nothing : SourceChangesNothing)
#check (keeper_follows : KeeperFollows)
#check (source_up_to_date : SourceUpToDate)
#check (source_takeable : SourceTakeable)
#check (source_dead : SourceDead)
#check (source_refresh : SourceRefresh)
#check (source_taker : SourceTaker)
#check (source_pick : SourcePick)
#check (source_pick_succeeds : SourcePickSucceeds)
#check (source_refused : SourceRefused)
#check (source_last_amount : SourceLastAmount)
#check (source_still_refused : SourceStillRefused)
#check (source_sales : SourceSales)
#check (source_smaller : SourceSmaller)
#check (source_from_bytes : SourceFromBytes)
#check (source_keeps_nothing : SourceKeepsNothing)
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
#print axioms spare_matches
#print axioms nothing_without
#print axioms never_too_few
#print axioms hardly_too_many
#print axioms ready_taker_succeeds
#print axioms fits
#print axioms edges
#print axioms taker_matches
#print axioms program_agrees_on_taker
#print axioms somebody_is_picked
#print axioms picked_succeeds
#print axioms wrong_size_fails
#print axioms size_refused
#print axioms cushion_refused
#print axioms last_amount_works
#print axioms still_refused
#print axioms sales_match
#print axioms sale_stands
#print axioms sale_kept
#print axioms only_old_is_left
#print axioms smaller_matches
#print axioms market_read
#print axioms portfolio_read
#print axioms reads_right
#print axioms up_to_date_from_bytes
#print axioms source_reads_market
#print axioms source_reads_portfolio
#print axioms translation_follows
#print axioms source_changes_nothing
#print axioms keeper_follows
#print axioms source_up_to_date
#print axioms source_takeable
#print axioms source_dead
#print axioms source_refresh
#print axioms source_taker
#print axioms source_pick
#print axioms source_pick_succeeds
#print axioms source_refused
#print axioms source_last_amount
#print axioms source_still_refused
#print axioms source_sales
#print axioms source_smaller
#print axioms source_from_bytes
#print axioms source_keeps_nothing
