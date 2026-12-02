import DistributedAlgorithms.RandomCoordinationBounds
open DistributedAlgorithms DistributedAlgorithms.RandomCoordination

example : (Omission.run (machine 1) (fun _ => true) Omission.allOpen 0 1).key = none := rfl
example : decision (Omission.run (machine 1) (fun _ => true) Omission.allOpen 1 0) = true := by decide
example : decision (Omission.run (machine 1) (fun _ => true) Omission.allOpen 1 1) = true := by decide
example : decision (Omission.run (machine 1) (fun _ => true) Omission.allBlocked 1 0) = false := by decide

-- A mixed input never produces a local one in this concrete execution.
def mixed : Fin 2 → Bool := fun v => v == 0
example : decision (Omission.run (machine 2) mixed Omission.allOpen 2 0) = false := by decide
example : decision (Omission.run (machine 2) mixed Omission.allOpen 2 1) = false := by decide
example : (Omission.run (machine 2) (fun _ => true) Omission.allOpen 1 0).level = 1 := by decide
example : (Omission.run (machine 2) (fun _ => true) Omission.allOpen 1 1).level = 1 := by decide

-- Root-to-peer delivery in the second round transmits the initially private key.
def lateKey : Omission.Mask 2 := fun t u v => t == 1 && u == 0 && v == 1
example : (Omission.run (machine 2) (fun _ => true) lateKey 1 1).key = none := by decide
example : (Omission.run (machine 2) (fun _ => true) lateKey 2 1).key = some 2 := by decide

-- A schedule selected after seeing the key defeats the fixed-mask quantifier.
def keyAware (k : Nat) : Omission.Mask 2 := fun t u v =>
  if t < k - 1 then true else t == k - 1 && u == 0 && v == 1
example : decision (Omission.run (machine 1) (fun _ => true) (keyAware 1) 2 0) !=
    decision (Omission.run (machine 1) (fun _ => true) (keyAware 1) 2 1) := by decide
example : decision (Omission.run (machine 2) (fun _ => true) (keyAware 2) 2 0) !=
    decision (Omission.run (machine 2) (fun _ => true) (keyAware 2) 2 1) := by decide

example : disagreementCount 1 (fun _ => true) (keyAware 1) = 1 := by decide
example : disagreementCount 2 (fun _ => true) (keyAware 2) = 1 := by decide
#print axioms level_simulation
#print axioms levels_bounds
#print axioms level_independent
#print axioms observation_irrevocable

#print axioms positive_level_information
#print axioms exact_counts
#print axioms disagreement_probability_le
#print axioms tight_disagreement_probability
#print axioms reliable_joint_success
#print axioms zero_input_veto

-- Four possible private keys, with one last delivery missing.
example : jointCount 4 (fun _ => true) (lastOneWay 4) = 3 ∧
    disagreementProbability 4 (by decide) (fun _ => true) (lastOneWay 4) = (1 : Rat)/4 :=
  ⟨by decide, tight_disagreement_probability 4 (by decide)⟩
example (r : Nat) (hr : 0 < r) : disagreementProbability r hr (fun _ => true) (lastOneWay r) =
    1 / (r : Rat) := tight_disagreement_probability r hr

-- Varying the root's private key changes neither the peer's initialization
-- nor either node's send and update rules.
example (k k' : Nat) (bit : Bool) : (machine k).init 1 bit = (machine k').init 1 bit := rfl
example (k k' : Nat) : (machine k).send = (machine k').send ∧ (machine k).update = (machine k').update := ⟨rfl,rfl⟩
