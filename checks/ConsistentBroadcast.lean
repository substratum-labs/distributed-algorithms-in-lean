import DistributedAlgorithms.ConsistentTraffic
import DistributedAlgorithms.DelayedBroadcast
open DistributedAlgorithms.ConsistentBroadcast

private def singleton : Execution 1 Nat where
  good := fun _ => true
  tag := ⟨0, 1, 42⟩
  initiated := true
  faulty := fun _ _ _ => []

example : (run singleton 0 1).accepted 0 = true := by decide
example : physicalEchoCost singleton 0 10 = 0 := by decide
example : initCost singleton 1 = 0 := by decide

private def partialRun : Execution 4 Nat where
  good := fun p => p.val != 0
  tag := ⟨0, 1, 7⟩
  initiated := false
  faulty := fun t p q =>
    if p.val == 0 && t == 1 && (q.val == 1 || q.val == 2) then [.init ⟨0, 1, 7⟩]
    else if p.val == 0 && t == 2 && q.val == 1 then [.echo ⟨0, 1, 7⟩, .echo ⟨0, 1, 7⟩]
    else []

example : ((run partialRun 1 1).accepted 1, (run partialRun 1 1).accepted 2,
    (run partialRun 1 1).accepted 3) = (true, false, false) := by decide
example : ((run partialRun 1 2).accepted 1, (run partialRun 1 2).accepted 2,
    (run partialRun 1 2).accepted 3) = (true, true, true) := by decide
example : (physicalEchoCost partialRun 1 1, physicalEchoCost partialRun 1 2,
    physicalEchoCost partialRun 1 10) = (6, 9, 9) := by decide
example : emissions partialRun 1 1 10 = 1 := by decide

private def late : Execution 4 Nat where
  good := fun p => p.val != 0
  tag := ⟨0, 1, 7⟩
  initiated := false
  faulty := fun t p q =>
    if p.val == 0 && t == 1 && q.val == 1 then [.init ⟨0, 1, 7⟩]
    else if p.val == 0 && t == 19 && q.val == 2 then [.echo ⟨0, 1, 7⟩]
    else []
example : (run late 1 18).accepted 2 = false := by decide
example : ((run late 1 19).accepted 2, (run late 1 20).accepted 1,
    (run late 1 20).accepted 3) = (true, true, true) := by decide

private def silent : Execution 4 Nat where
  good := fun p => p.val != 3
  tag := ⟨0, 3, 7⟩
  initiated := false
  faulty := fun _ _ _ => [.init ⟨0, 3, 7⟩, .echo ⟨0, 3, 7⟩]
example : (run silent 1 10).accepted 0 = false := by decide

private def wrong : Execution 4 Nat where
  good := fun p => p.val != 0 && p.val != 3
  tag := ⟨0, 1, 7⟩
  initiated := false
  faulty := fun _ p _ => if p.val == 3 then [.init ⟨0, 1, 7⟩, .echo ⟨0, 1, 8⟩, .echo ⟨0, 1, 8⟩] else []
example : gotInit wrong 1 = false := by decide
example : (run wrong 1 4).seen 1 3 = false := by decide

#print axioms correctness
#print axioms unforgeability
#print axioms relay
#print axioms physical_echo_cost_bound
example : firstAccept partialRun 1 0 1 = true := by decide
example : firstAccept partialRun 1 1 1 = false := by decide
example : firstAccept partialRun 1 1 3 = true := by decide

private def honestStart : Execution 4 Nat where
  good := fun p => p.val != 3
  tag := ⟨0, 3, 7⟩
  initiated := true
  faulty := fun _ _ _ => []
example : ((run honestStart 1 1).accepted 0, (run honestStart 1 1).accepted 2,
    initCost honestStart 3, physicalEchoCost honestStart 1 1) = (true, true, 3, 9) := by decide
#print axioms physical_echo_cost_by_faults
#print axioms seen_iff_packet
#print axioms first_accept_unique

example : (wireInits singleton 1, wireEchoes singleton 0 5) = (0,0) := by decide
example : (wireEchoes partialRun 1 1, wireEchoes partialRun 1 2) = (6,9) := by decide
example : (acceptedBy (postponed 0) 1 3 2, acceptedBy (postponed 0) 1 4 2,
    acceptedBy (postponed 0) 1 4 1, acceptedBy (postponed 0) 1 5 1) =
    (false,true,false,true) := by decide
#print axioms correctness_by
#print axioms unforgeable_at
#print axioms relay_by_next
#print axioms first_accept_iff
#print axioms first_accept_unique
#print axioms arbitrarily_late
#print axioms wire_inits_eq
#print axioms wire_echoes_eq

#print axioms consistent_broadcast
