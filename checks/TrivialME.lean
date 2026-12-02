import DistributedAlgorithms.MutualExclusion.TrivialME

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion TrivialME

example {n : Nat} : Solves (machine n) := theorem_10_38

example : countAct isPeerGrant (repeatedPeerGrantPrefix 3) = 3 ∧
    countAct isWaiterTest (repeatedPeerGrantPrefix 3) = 3 ∧
    countAct isWaiterGrant (repeatedPeerGrantPrefix 3) = 0 :=
  repeatedPeerGrantPrefix_counts 3

#print axioms theorem_10_38
#print axioms fixture_separate_grant_from_acquisition
#print axioms fixture_failed_test_preserves_ownership
#print axioms repeatedPeerGrantPrefix_legal
#print axioms repeatedPeerGrantPrefix_counts

example (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    ¬ LockoutFree P :=
  trivialME_not_lockoutFree P

#print axioms starvationRun_fair
#print axioms starvationRun_holdersReturn
#print axioms exists_fair_starvation_execution
#print axioms trivialME_not_lockoutFree
