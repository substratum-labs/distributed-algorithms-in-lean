import DistributedAlgorithms.OptFloodSet

open DistributedAlgorithms
open OptFloodSet SparseStopping
open StoppingConsensus (Schedule PartialSends live emitted)

namespace OptFloodSetChecks

private def inputs {n : Nat} (v : Fin n) := v.val
private def never {n : Nat} : Schedule n := fun _ => none
private def emptyFragment {n : Nat} : PartialSends n := fun _ _ _ => false

-- The shared initial boundary and a one-round deadline (f = 0).
example : learned (inputs (n := 3)) never emptyFragment 0 0 2 = [2] ∧
    StoppingConsensus.run (inputs (n := 3)) never emptyFragment 0 2 = [2] ∧
    packet never emptyFragment 0 (payload (inputs (n := 3)) never emptyFragment 0 0) 2 2 = none ∧
    learned (inputs (n := 3)) never emptyFragment 0 1 2 = [2, 0, 1] ∧
    (run (inputs (n := 3)) never emptyFragment 0 1 2).witness = some 0 ∧
    observe (inputs (n := 3)) never emptyFragment 0 99 0 2 = none ∧
    observe (inputs (n := 3)) never emptyFragment 0 99 1 2 = some 99 := by decide

-- Processes 0 and 1 stop in round zero after sending only to 2. Process 2
-- stops during the next send, reaching 3. Process 3 stops one round later.
private def forkStop (v : Fin 4) : Option Nat :=
  if v.val < 2 then some 0 else if v = 2 then some 1 else some 2

private def forkPorts : PartialSends 4 := fun _ u v =>
  (u.val < 2 && v == 2) || (u == 2 && v == 3)

-- Process 2 receives three different values at once. Port 0 supplies the
-- selected witness. OW retains the receipts from ports 1 and 3 as well.
example : let ps := payload inputs forkStop forkPorts 1 0
    packet forkStop forkPorts 0 ps 0 2 = some 0 ∧
    packet forkStop forkPorts 0 ps 1 2 = some 1 ∧
    packet forkStop forkPorts 0 ps 3 2 = some 3 ∧
    (run inputs forkStop forkPorts 1 1 2) = ⟨some 0, some 0⟩ ∧
    learned inputs forkStop forkPorts 1 1 2 = [2, 0, 1, 3] := by decide

-- At f+1, process 3 learns a third value after already installing witness 2.
-- Full W also gets the unselected 1 forwarded by 2's full crash-round send.
example : let ow := learned inputs forkStop forkPorts 1
    ow 1 3 = [3, 2] ∧ ow 2 3 = [3, 2, 0] ∧
    (run inputs forkStop forkPorts 1 2 3) = ⟨some 2, some 0⟩ ∧
    emitted forkStop forkPorts 1 2 3 = true ∧ live forkStop 2 2 = false ∧
    1 ∈ StoppingConsensus.run inputs forkStop forkPorts 2 3 ∧ 1 ∉ ow 2 3 ∧
    observe inputs forkStop forkPorts 1 99 1 3 = none ∧
    observe inputs forkStop forkPorts 1 99 2 3 = some 99 ∧
    StoppingConsensus.observe inputs forkStop forkPorts 99 1 3 3 = some 99 := by decide

example : 1 ∈ StoppingConsensus.run inputs forkStop forkPorts 2 3 :=
  lemma_6_5_full_delivery inputs forkStop forkPorts 1 1 2 3 (by decide)
    (by decide) (by decide) (by decide)

-- At the later deadline f+1 = 3, process 3 is frozen with a diverse OW and W
-- and makes no decision. The earlier stop of 0 leaves a singleton in both.
example : learned inputs forkStop forkPorts 2 3 3 = [3, 2, 0] ∧
    1 ∈ StoppingConsensus.run inputs forkStop forkPorts 3 3 ∧
    observe inputs forkStop forkPorts 2 99 3 3 = none ∧
    StoppingConsensus.observe inputs forkStop forkPorts 99 2 3 3 = none ∧
    learned inputs forkStop forkPorts 2 3 0 = [0] ∧
    StoppingConsensus.run inputs forkStop forkPorts 3 0 = [0] := by decide

-- A due witness has two distinct crash-round port outcomes. Both receivers
-- process the transition, but only port 2 gets the witness. At port 3 treating
-- an empty port as scheduled silence would predict diversity in [0,0,0].
private def relayInput (v : Fin 4) := if v = 0 then 1 else 0
private def relayStop (v : Fin 4) : Option Nat :=
  if v = 0 then some 0 else if v = 1 then some 1 else none
private def relayPorts : PartialSends 4 := fun _ u v =>
  (u == 0 && v == 1) || (u == 1 && v == 2)

example : let ps := payload relayInput relayStop relayPorts 1 1
    let ow := learned relayInput relayStop relayPorts 1
    live relayStop 1 1 = true ∧ live relayStop 2 1 = false ∧ ps 1 = some 1 ∧
    packet relayStop relayPorts 1 ps 1 2 = some 1 ∧ packet relayStop relayPorts 1 ps 1 3 = none ∧
    live relayStop 2 2 = true ∧ live relayStop 2 3 = true ∧
    ow 1 1 = [0, 1, 0, 0] ∧ ow 2 2 = [0, 0, 0, 1] ∧ ow 2 3 = [0, 0, 0] := by decide

example : Diverse (learned relayInput relayStop relayPorts 1 2 2) :=
  (lemma_6_6_sparse_propagation relayInput relayStop relayPorts 1 1 1 2 (by decide)
    (by decide) (.inl ⟨1, by decide⟩)).2 ⟨0, by decide, 1, by decide, by decide⟩

-- Process 0 is active at boundary 2 and stops on transition 2. Its relay
-- went out on transition 1. Receiver 1 processes round 2 with an empty port
-- even though the full crash gate is closed. Receiver 2 stopped at zero.
private def quietStop (v : Fin 3) : Option Nat :=
  if v = 0 then some 2 else if v = 1 then some 3 else some 0

example : let ps := payload inputs quietStop emptyFragment 2 2
    live quietStop 2 0 = true ∧ live quietStop 3 0 = false ∧ ps 0 = none ∧
    live quietStop 3 1 = true ∧ emitted quietStop emptyFragment 2 0 1 = false ∧
    packet quietStop emptyFragment 2 ps 0 1 = none ∧
    learned inputs quietStop emptyFragment 2 2 0 = [0, 1, 0] ∧
    learned inputs quietStop emptyFragment 2 3 1 = [1, 0, 1] := by decide

example : Diverse (learned inputs quietStop emptyFragment 2 3 1) :=
  (lemma_6_6_sparse_propagation inputs quietStop emptyFragment 2 2 0 1 (by decide)
    (by decide) (.inr ⟨by decide, by decide⟩)).2 ⟨0, by decide, 1, by decide, by decide⟩

-- The same scheduled silence with singleton sender OW (two copies of 7).
example : let x := fun _ : Fin 3 => 7
    learned x quietStop emptyFragment 2 3 1 = [7, 7] ∧
    StoppingConsensus.run x quietStop emptyFragment 3 1 = [7] := by decide

example : let x := fun _ : Fin 3 => 7
    learned x quietStop emptyFragment 2 2 0 ⊆ learned x quietStop emptyFragment 2 3 1 := by
  intro x
  apply (lemma_6_6_sparse_propagation x quietStop emptyFragment 2 2 0 1 (by decide)
    (by decide) (.inr ⟨by decide, by decide⟩)).1
  have members : learned x quietStop emptyFragment 2 2 0 = [7, 7] := by decide
  exact ⟨7, by simp [members]⟩

-- Removing receiver processing from the silence clause fails even with the
-- full port open. Receiver 2 ignored an initial packet and still has only 2.
example : packet quietStop emptyFragment 0 (payload inputs quietStop emptyFragment 2 0) 1 2 = some 1 ∧
    live quietStop 1 2 = false ∧ live quietStop 3 2 = false ∧
    emitted quietStop emptyFragment 2 1 2 = true ∧ payload inputs quietStop emptyFragment 2 2 1 = none ∧
    0 ∈ learned inputs quietStop emptyFragment 2 2 1 ∧
    1 ∈ learned inputs quietStop emptyFragment 2 2 1 ∧
    learned inputs quietStop emptyFragment 2 3 2 = [2] ∧
    (run inputs quietStop emptyFragment 2 3 2).witness = none := by decide

-- The sender's old liveness also matters. After 2's stop, its empty payload
-- cannot transfer its singleton to a receiver that missed its initial send.
example : live quietStop 1 2 = false ∧ payload inputs quietStop emptyFragment 2 1 2 = none ∧
    learned inputs quietStop emptyFragment 2 1 2 = [2] ∧ live quietStop 2 0 = true ∧
    2 ∉ learned inputs quietStop emptyFragment 2 2 0 := by decide

-- Actual nonempty one-value emits and full sends through the same deadline.
example : messages (inputs (n := 3)) never emptyFragment 2 3 = 12 ∧
    StoppingConsensus.messages (never (n := 3)) emptyFragment 3 = 18 := by decide

end OptFloodSetChecks

#check lemma_6_5_full_delivery
#check lemma_6_6_sparse_propagation
#check lemma_6_7_learned_subset_full

#print axioms mem_learned_iff
#print axioms witness_processed
#print axioms diverse_iff_witness
#print axioms lemma_6_5_full_delivery
#print axioms lemma_6_6_sparse_propagation
#print axioms lemma_6_7_learned_subset_full
#print axioms diverse_of_full
