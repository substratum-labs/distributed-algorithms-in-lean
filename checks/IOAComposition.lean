import DistributedAlgorithms

open DistributedAlgorithms.IOA

#print axioms DistributedAlgorithms.IOA.execution_product_iff
#print axioms DistributedAlgorithms.IOA.initialExecution_product_iff
#print axioms DistributedAlgorithms.IOA.finiteTrace_product_forward
#print axioms DistributedAlgorithms.IOA.execution_hide_iff
#print axioms DistributedAlgorithms.IOA.trace_hide
#print axioms DistributedAlgorithms.IOA.finiteTrace_hide_iff

inductive Label where | send | shared | silent | silentC | ghost deriving DecidableEq

def roleP : Label → Role
  | .send => .output | .shared => .input | .silent => .internal | _ => .absent

def roleC : Label → Role
  | .send => .input | .shared => .output | .silentC => .internal | _ => .absent

def machine (r : Label → Role) : Automaton Nat Label where
  role := r
  initial s := s = 0
  step s a t := r a ≠ .absent ∧ t = s + 1
  initialized := ⟨0, rfl⟩
  step_labeled := fun h => h.1
  input_enabled := by intro s a h; exact ⟨s+1, by simp [h]⟩

def P := machine roleP
def C := machine roleC

theorem compat : Compatible P C := by
  intro a; cases a <;> simp [P, C, machine, roleP, roleC]

def PC := product P C compat

-- Both projected schedules are empty, but a label absent from both is illegal.
example : Execution P 0 ([Label.ghost].filter (signature P)) 0 ∧
    Execution C 0 ([Label.ghost].filter (signature C)) 0 ∧
    ¬ Execution PC (0,0) [.ghost] (0,0) := by
  refine ⟨by simpa [signature, P, machine, roleP] using (Execution.nil 0 : Execution P 0 [] 0),
    by simpa [signature, C, machine, roleC] using (Execution.nil 0 : Execution C 0 [] 0), ?_⟩
  intro run
  have hp := ((execution_product_iff P C compat _ _ _).mp run).1 .ghost (by simp)
  simp [signature, P, C, machine, roleP, roleC] at hp

-- Hidden output disappears from observation while the state transition remains.
def hideSend : Label → Bool | .send => true | _ => false
example : (hide P hideSend).step 0 .send 1 ∧ trace (hide P hideSend) [.send] = [] := by
  simp [hide, P, machine, roleP, trace, external, hideSend]
example : (hide C hideSend).role .ghost = .absent ∧
    (hide C hideSend).role .silent = .absent ∧
    (hide C hideSend).role .send = .internal := by
  simp [hide, C, machine, roleC, hideSend]

example : Execution PC (0,0) [.silent,.send] (2,1) := by
  apply (execution_product_iff P C compat _ _ _).mpr
  refine ⟨?_, ?_, ?_⟩
  · intro a ha; simp only [List.mem_cons, List.mem_nil_iff, or_false] at ha
    rcases ha with rfl | rfl <;> simp [signature, P, C, machine, roleP, roleC]
  · exact Execution.cons (t := 1) (by simp [P, machine, roleP])
      (Execution.cons (t := 2) (by simp [P, machine, roleP]) (.nil _))
  · exact Execution.cons (t := 1) (by simp [C, machine, roleC]) (.nil _)

-- Each local witness contains a private internal step before the handshake.
example : Execution PC (0,0) [.silent,.silentC,.send] (2,2) := by
  refine Execution.cons (t := (1,0)) ?_ (Execution.cons (t := (1,1)) ?_
    (Execution.cons (t := (2,2)) ?_ (.nil _))) <;>
    simp [PC, product, Participates, combinedRole, P, C, machine, roleP, roleC]
example : ¬ Execution PC (0,0) [.send] (2,2) := by
  intro run
  cases run with
  | cons st tail =>
    cases tail
    simp [PC, product, Participates, combinedRole, P, C, machine, roleP, roleC] at st

-- Shared events cannot be observed in opposite orders by the components.
example (s t : Nat × Nat) :
    ¬ (Execution PC s [.send,.shared] t ∧
      trace C ([Label.send, Label.shared].filter (signature C)) = [.shared,.send]) := by
  intro ⟨_, bad⟩
  simp [trace, signature, external, C, machine, roleC] at bad

#print axioms DistributedAlgorithms.IOA.finiteTrace_product_iff

-- Each projected word is locally executable, but the two different shared
-- orders cannot be the projections of any one global trace.
example : FiniteTrace P [.send, .shared] ∧ FiniteTrace C [.shared, .send] ∧
    ¬ ∃ w : List Label, w.filter (external P) = [.send, .shared] ∧
      w.filter (external C) = [.shared, .send] := by
  refine ⟨⟨0, 2, [.send, .shared], rfl, ?_, rfl⟩,
    ⟨0, 2, [.shared, .send], rfl, ?_, rfl⟩, ?_⟩
  · exact .cons (t := 1) (by simp [P, machine, roleP]) (.cons (t := 2) (by simp [P, machine, roleP]) (.nil _))
  · exact .cons (t := 1) (by simp [C, machine, roleC]) (.cons (t := 2) (by simp [C, machine, roleC]) (.nil _))
  · rintro ⟨w, left, right⟩
    have coincide : external P = external C := funext (fun a => by cases a <;> rfl)
    rw [coincide] at left
    simp [left] at right

-- The producer needs private preparation to send. An unprepared receiver
-- still accepts the input but can never acknowledge that handshake.
namespace PreparedHandshake

def producer : Automaton Nat Label where
  role := roleP
  initial s := s = 0
  step s a t := match a with
    | .silent => s = 0 ∧ t = 1
    | .send => s = 1 ∧ t = 2
    | .shared => t = s
    | _ => False
  initialized := ⟨0,rfl⟩
  step_labeled := by intro s a t st; cases a <;> simp_all [roleP]
  input_enabled := by intro s a h; cases a <;> simp_all [roleP]

def receiver : Automaton Nat Label where
  role := roleC
  initial s := s = 0
  step s a t := match a with
    | .silentC => s = 0 ∧ t = 1
    | .send => t = if s = 1 then 2 else 3
    | .shared => s = 2 ∧ t = 3
    | _ => False
  initialized := ⟨0,rfl⟩
  step_labeled := by intro s a t st; cases a <;> simp_all [roleC]
  input_enabled := by intro s a h; cases a <;> simp_all [roleC]

theorem compatible : Compatible producer receiver := by
  intro a; cases a <;> simp [producer,receiver,roleP,roleC]

def pairMachine := product producer receiver compatible

private theorem locals : FiniteTrace producer [.send,.shared] ∧ FiniteTrace receiver [.send,.shared] := by
  refine ⟨⟨0,2,[.silent,.send,.shared],rfl,?_,rfl⟩,⟨0,3,[.silentC,.send,.shared],rfl,?_,rfl⟩⟩
  · exact .cons (t := 1) (by simp [producer]) (.cons (t := 2) (by simp [producer]) (.cons (t := 2) (by simp [producer]) (.nil _)))
  · exact .cons (t := 1) (by simp [receiver]) (.cons (t := 2) (by simp [receiver]) (.cons (t := 3) (by simp [receiver]) (.nil _)))

example : FiniteTrace pairMachine [.send,.shared] := by
  apply (finiteTrace_product_iff producer receiver compatible _ (by decide)).mpr
  exact locals

-- No choice of endpoint permits the unexpanded schedule from the initial state.
example (t : Nat × Nat) : ¬ Execution pairMachine (0,0) [.send,.shared] t := by
  intro run
  cases run with
  | cons st _ => simpa [pairMachine, product, Participates, producer, roleP] using st.2.1

-- Preparing only the producer allows the send, but disables the subsequent receipt.
example (t : Nat × Nat) : ¬ Execution pairMachine (0,0) [.silent,.send,.shared] t := by
  intro run
  cases run with
  | cons stA rest =>
    cases rest with
    | cons stB rest =>
      cases rest with
      | cons stC _ =>
        have h₁ := stA.2.2
        have h₂ := stB.2.2
        have h₃ := stC.2.2
        simp_all [pairMachine, product, Participates, receiver, roleC]

end PreparedHandshake

-- Hide the handshake on the composed machine after synchronizing both sides.
example : (hide PC hideSend).step (0,0) .send (1,1) ∧
    trace (hide PC hideSend) [.send] = [] := by
  simp [hide, PC, trace, external, product, Participates, combinedRole, P, C, machine, roleP, roleC, hideSend]
