import DistributedAlgorithms.IOA.EventualRoundLocking

open DistributedAlgorithms.IOA.EventualRoundLocking

namespace EventualRoundLockingChecks

private theorem positive : 0 < 3 := by decide

private def input (p : Fin 3) : Bool := p == 1

/-- The first owner stops after acknowledging its own proposal. A second
acknowledger survives. The missing round-2 delivery leaves another live peer
unlocked, so it can still approve the opposite bit on its own. -/
private def interrupted : Schedule 3 where
  alive := aliveOfCut fun p => if p == 1 then some 3 else none
  mask1 := fun _ _ _ => true
  mask2 := fun s _ q => (s != 0) || (q != 0)
  mask3 := fun _ _ _ => true
  mask4 := fun _ _ _ => true

private def interruptedState := runState 1 positive input interrupted

example : stageDecisionAt 1 positive input interrupted 0 = some true := by decide
example : interrupted.alive 3 1 = false := by decide
example : (interruptedState 3).decided 1 = some true := by decide
example : (interruptedState 1).locks 0 true = 0 := by decide
example : (interruptedState 1).locks 1 true = 1 := by decide
example : (approvalSenders positive interrupted (interruptedState 1).locks 1 false).card = 1 := by decide
example : stageProposalAt 1 positive input interrupted 1 = some true := by decide
example : (interruptedState 3).decided 0 = some true := by decide

/-- Interrupt the owner before the ACK round. Receiving a lock message did
not itself complete an output or authorize a post-crash decision. -/
private def noAckOwner : Schedule 3 :=
  { interrupted with alive := aliveOfCut fun p => if p == 1 then some 2 else none }

example : postLockAt 1 positive input noAckOwner 0 2 true = 1 := by decide
example : (ackSendersAt 1 positive input noAckOwner 0).card = 0 := by decide
example : stageDecisionAt 1 positive input noAckOwner 0 = none := by decide

/-- Directed omissions produce competing locks without a decision quorum.
At stage 1 gossip delivers the newer false lock to the true-lock holder. -/
private def competing : Schedule 3 where
  alive := fun _ _ => true
  mask1 := fun _ _ _ => true
  mask2 := fun s _ q => if s == 0 then q == 0 else if s == 1 then q == 2 else true
  mask3 := fun _ _ _ => true
  mask4 := fun s _ _ => s != 0

private def competingState := runState 1 positive input competing

example : stageDecisionAt 1 positive input competing 0 = none := by decide
example : stageDecisionAt 1 positive input competing 1 = none := by decide
example : postLockAt 1 positive input competing 1 0 true = 1 := by decide
example : postLockAt 1 positive input competing 1 2 false = 2 := by decide
example : (competingState 2).locks 0 true = 0 := by decide
example : (competingState 2).locks 2 false = 2 := by decide
example : stageDecisionAt 1 positive input competing 2 = some false := by decide

/-- Omitting just the newer lock's gossip to the old-lock holder keeps the
older lock. Delay the clean-round termination argument until a clean stage. -/
private def missNewer : Schedule 3 :=
  { competing with mask4 := fun s p q =>
      competing.mask4 s p q && !(s == 1 && p == 2 && q == 0) }

example : (runState 1 positive input missNewer 2).locks 0 true = 1 := by decide
example : (runState 1 positive input missNewer 2).locks 2 false = 2 := by decide

#print axioms lock_provenance
#print axioms decision_persistence_and_no_opp
#print axioms uniform_agreement
#print axioms unanimous_validity
#print axioms validity_some_initial_decided
#print axioms decided_is_first_completion
#print axioms uniform_agreement_decided
#print axioms unanimous_validity_decided
#print axioms two_holder_cleanup
#print axioms termination
#print axioms termination_decided
#print axioms eventual_delivery_consensus

end EventualRoundLockingChecks
