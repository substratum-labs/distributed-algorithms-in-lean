import DistributedAlgorithms.CoordinationProbability

open DistributedAlgorithms DistributedAlgorithms.CausalClipping
open DistributedAlgorithms.Synchronous DistributedAlgorithms.Omission

#check inCone_clipMask
#check run_clip
#check CoordinationProbability.voteEvent_clip
#check CoordinationProbability.voteProb_eq_zero_of_no_signal

#print axioms inCone
#print axioms clipMask
#print axioms clipInput
#print axioms inCone_step
#print axioms inCone_clipMask
#print axioms run_clip_inCone
#print axioms run_clip
#print axioms CoordinationProbability.voteEvent_clip
#print axioms CoordinationProbability.voteProb_eq_zero_of_no_signal

namespace CausalClippingChecks

def line (u v : Fin 4) : Bool := decide (u.val + 1 = v.val)
def schedule (t : Nat) (u v : Fin 4) : Bool :=
  decide (t = 0 ∧ u = 0 ∧ v = 1 ∨ t = 1 ∧ u = 1 ∧ v = 2 ∨ t = 1 ∧ u = 2 ∧ v = 3)

example : inCone line schedule 0 2 0 2 = true := by decide
example : inCone line schedule 0 2 0 1 = false := by decide
example : inCone line allBlocked 2 2 0 2 = true := by decide
example : clipMask line allOpen 1 2 0 0 2 = false := by decide
example : inCone line schedule 2 2 0 0 = true := by decide
example : inCone line schedule 2 2 0 3 = false := by decide
example : inCone line schedule 2 2 3 2 = false := by decide
example : clipMask line schedule 2 2 1 2 3 = false := by decide
example : clipMask line schedule 2 2 0 0 1 = true := by decide
example : clipInput line schedule 2 2 (fun _ => true) 3 = false := by decide

end CausalClippingChecks
