import DistributedAlgorithms
#print axioms DistributedAlgorithms.IOA.product_input_enabled
#print axioms DistributedAlgorithms.IOA.project_left
#print axioms DistributedAlgorithms.IOA.project_right
#print axioms DistributedAlgorithms.IOA.trace_project_left
#print axioms DistributedAlgorithms.IOA.trace_project_right

open DistributedAlgorithms.IOA

inductive Label where
  | send | local | silent | shared | ghost
  deriving DecidableEq

def producerRole : Label → Role
  | .send => .output | .local => .output | .silent => .internal
  | .shared => .input | .ghost => .absent

def consumerRole : Label → Role
  | .send => .input | .shared => .input | _ => .absent

def machine (r : Label → Role) : Automaton Nat Label where
  role := r
  initial s := s = 0
  step s a t := r a ≠ .absent ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled := fun h => h.1
  input_enabled := by intro s a h; exact ⟨s+1, by simp [h]⟩

def P := machine producerRole
def C := machine consumerRole

theorem compatible : Compatible P C := by
  intro a
  cases a <;> simp [P, C, machine, producerRole, consumerRole]

def PC := product P C compatible

-- A handshake is one global step with two actual local steps.
example : PC.step (0,0) .send (1,1) := by
  simp [PC, product, Participates, combinedRole, P, C, machine, producerRole, consumerRole]
-- Private actions leave the nonparticipant unchanged, without a local step.
example : PC.step (0,0) .local (1,0) ∧ ¬ C.step 0 .local 0 := by
  simp [PC, product, Participates, combinedRole, P, C, machine, producerRole, consumerRole]
example : trace PC [.silent, .send] = [.send] := by
  simp [trace, external, PC, product, combinedRole, P, C, machine, producerRole, consumerRole]
example : ¬ PC.step (0,0) .ghost (0,0) := by
  simp [PC, product, combinedRole, P, C, machine, producerRole, consumerRole]
example : PC.step (0,0) .shared (1,1) := by
  simp [PC, product, Participates, combinedRole, P, C, machine, producerRole, consumerRole]
example : ¬ Compatible P P := by
  intro h
  have bad := (h .send).1
  exact bad rfl rfl
example : ¬ Compatible (machine producerRole) (machine (fun _ => .input)) := by
  intro h
  have bad := (h .silent).2.1
  have impossible := bad rfl
  simp [machine] at impossible

#print axioms DistributedAlgorithms.IOA.project_initialized

-- One internal step at the producer followed by a shared handshake.
example : InitialExecution PC (0,0) [.silent,.send] (2,1) := by
  refine ⟨⟨rfl,rfl⟩, Execution.cons (t := (1,0)) ?_ (Execution.cons ?_ (.nil _))⟩ <;>
    simp [PC, product, combinedRole, Participates, P, C, machine, producerRole, consumerRole]

-- A valid fragment need not start in an initial state.
example : Execution P 4 [] 4 ∧ ¬ InitialExecution P 4 [] 4 :=
  ⟨.nil _, fun h => (by decide : (4 : Nat) ≠ 0) h.1⟩
