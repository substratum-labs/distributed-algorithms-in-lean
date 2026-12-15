import DistributedAlgorithms.VariableStartElection

open DistributedAlgorithms.VariableStartElection

example : ((runState singletonUid singletonWake 3).nodes (0 : Fin 1)).elected = true := by
  decide

example : ((runState tieUid tieWake 2).nodes (2 : Fin 3)).isStarter = false ∧
    ((runState tieUid tieWake 7).nodes (1 : Fin 3)).elected = true ∧
    fastSendCount tieUid tieWake 7 = 3 ∧ totalSendCount tieUid tieWake 7 = 4 := by
  decide

def staggeredUid (i : Fin 4) : Nat :=
  if i = 0 then 4 else if i = 1 then 1 else if i = 2 then 3 else 2

def staggeredWake (t : Nat) (i : Fin 4) : Bool :=
  (t == 0 && i == 0) || (t == 2 && i == 1) || (t == 1 && i == 2) || (t == 3 && i == 3)

example : ((runState staggeredUid staggeredWake 20).nodes (2 : Fin 4)).elected = true ∧
    ((runState staggeredUid staggeredWake 20).nodes (1 : Fin 4)).isStarter = false ∧
    totalSendCount staggeredUid staggeredWake 20 = 6 := by
  decide

#print axioms same_boundary_msg_overrides_wake
#print axioms simultaneous_wake_both_starters
#print axioms no_slow_arrival_at_asleep
#print axioms fast_factoring_equiv
#print axioms sentFastMsg_eq_fastSlot
#print axioms fast_slow_slots_exclusive
#print axioms no_retroactive_start
#print axioms starter_iff_no_prior_msg
#print axioms Analysis.exact_fast_sends_by_firstWake_add_n
#print axioms Analysis.no_fast_send_after_firstWake_add_n
#print axioms Analysis.minStarter_final_min
#print axioms Analysis.minStarter_reaches_lap
#print axioms Analysis.election_unique_persistent_quiet
#print axioms Analysis.totalSendCount_lt_four_mul_n
#print axioms Analysis.variable_start_election_correct
