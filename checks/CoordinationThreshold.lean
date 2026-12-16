import DistributedAlgorithms.CoordinationThreshold

open DistributedAlgorithms.CoordinationInformation
open DistributedAlgorithms.CoordinationThreshold
open DistributedAlgorithms.Omission

private def pairEdge (u v : Fin 2) : Bool := u != v
private def oneWay (u v : Fin 2) : Bool := u == 1 && v == 0
private def rootSignal (v : Fin 2) : Bool := v == 0
private def peerSignal (v : Fin 2) : Bool := v == 1

example : (execState pairEdge 0 3 peerSignal allOpen 0 1).key = none := by decide
example : (execState oneWay 0 3 peerSignal allOpen 1 1).key = none := by decide
example : (execState oneWay 0 3 peerSignal allOpen 1 0).height = 1 := by decide
example : (execState pairEdge 0 3 rootSignal allOpen 2 1).height = 2 := by decide

example : informationLevel pairEdge peerSignal allBlocked 0 1 = 1 := by decide
example : modLevel pairEdge peerSignal allBlocked 0 0 1 = 0 := by decide
example : modLevel oneWay peerSignal allOpen 0 1 0 = 1 := by decide

example : jointSuccessCount 5 pairEdge 0 (fun _ => false) allOpen 3 = 0 := by decide
example : jointSuccessCount 1 pairEdge 0 rootSignal allOpen 3 = 1 := by decide
example : jointSuccessCount 5 pairEdge 0 rootSignal allOpen 3 = 3 := by decide
example : jointSuccessCount 1 oneWay 0 peerSignal allOpen 1 = 0 := by decide
example : disagreementCount 1 oneWay 0 peerSignal allOpen 1 = 1 := by decide
example : disagreementCount 4 pairEdge 0 rootSignal allOpen 3 = 1 := by decide

#print axioms modLevel_sandwich
#print axioms modLevel_spread_le_one
#print axioms key_none_before_root_delivery
#print axioms execState_signal
#print axioms execState_table_iff
#print axioms execState_height_eq_modLevel
#print axioms thresholdVote_iff_lt_modLevel
#print axioms jointSuccessCount_eq
#print axioms disagreementCount_eq
#print axioms jointSuccessProb_eq
#print axioms disagreementProbRat_le
#print axioms jointSuccessCount_le_minInformationLevel
#print axioms minInformationLevel_le_jointSuccessCount_succ
#print axioms no_true_vote_of_no_true_input
#print axioms no_single_zero_veto
#print axioms rat_unit_interval_threshold_equiv
