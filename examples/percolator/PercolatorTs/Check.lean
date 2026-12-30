import PercolatorTs.Proof
import PercolatorTs.TakeoverProof
import PercolatorTs.ClearProof
import PercolatorTs.RefreshProof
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
