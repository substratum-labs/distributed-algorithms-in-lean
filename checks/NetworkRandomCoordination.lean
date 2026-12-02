import DistributedAlgorithms.NetworkRandomProbability
open DistributedAlgorithms DistributedAlgorithms.NetworkRandomCoordination

def onePeer : Omission.Mask 3 := fun _ u v => u == 0 && v == 1
example : (Omission.run (machine 3 2) (fun _ => true) onePeer 1 1).level = 0 := by decide
example : (Omission.run (machine 3 2) (fun _ => true) Omission.allOpen 0 1).key = none := rfl
example : (Omission.run (machine 3 2) (fun _ => true) Omission.allOpen 2 1).level = 2 := by decide

-- A one-way two-hop path relays node 2's bit and the root's key.
def relay : Omission.Mask 3 := fun t u v =>
  (t == 0 && ((u == 2 && v == 0) || (u == 0 && v == 2))) ||
  (t == 1 && u == 0 && v == 1)
example : ((Omission.run (machine 3 2) (fun v => v != 2) relay 2 1).table 2).bit = false := by decide
example : ((Omission.run (machine 3 2) (fun v => v != 2) relay 2 1).table 2).height > 0 := by decide
example : (Omission.run (machine 3 2) (fun _ => true) relay 2 1).key = some 2 := by decide

def selfOnly : Omission.Mask 3 := fun _ u v => u == v
example : (Omission.run (machine 3 1) (fun _ => true) selfOnly 1 0).level = 0 := by decide
example : ((Omission.run (machine 3 1) (fun _ => true) selfOnly 1 0).table 1).height = 0 := by decide

def mixed3 : Fin 3 → Bool := fun v => v != 2
example : ∀ v : Fin 3, decision (Omission.run (machine 3 1) mixed3 Omission.allOpen 2 v) = false := by decide

def lastToOne (r : Nat) : Omission.Mask 3 := fun t _ v => t < r - 1 || (t == r - 1 && v == 1)
example : ∀ v : Fin 3, (Omission.run (machine 3 3) (fun _ => true) (lastToOne 3) 3 v).level =
    if v = 1 then 3 else 2 := by decide
example : decision (Omission.run (machine 3 3) (fun _ => true) (lastToOne 3) 3 1) = true := by decide
example : decision (Omission.run (machine 3 3) (fun _ => true) (lastToOne 3) 3 0) = false := by decide
#print axioms own_bit
#print axioms own_height
#print axioms level_monotone_step
#print axioms observation_irrevocable
example : decision (Omission.run (machine 3 1) (fun _ => true) onePeer 1 1) = false := by decide
example : decision (Omission.run (machine 3 1) (fun _ => true) (lastToOne 1) 1 1) = true := by decide
example : decision (Omission.run (machine 3 1) (fun _ => true) (lastToOne 1) 1 0) = false := by decide

#print axioms evidence_monotone
#print axioms heights_independent
#print axioms levels_spread
#print axioms positive_level_information
#print axioms exact_counts
#print axioms disagreement_probability_le
#print axioms tight_disagreement_probability
#print axioms zero_input_veto
#print axioms reliable_joint_success

-- One receiver advances alone in the last round; all others keep the preceding level.
example : jointCount 3 (fun _ : Fin 3 => true) (lastTo 3 2) = 2 ∧
    disagreementCount 3 (fun _ : Fin 3 => true) (lastTo 3 2) = 1 := by decide
example : disagreementCount 1 (fun _ : Fin 4 => true) (lastTo 1 3) = 1 := by decide
example (v : Fin 3) : vote (fun i => i != 1) Omission.allOpen (⟨1,by decide⟩ : Fin 3) v = false :=
  zero_input_veto (by decide) _ _ _ _ 1 (by decide)
