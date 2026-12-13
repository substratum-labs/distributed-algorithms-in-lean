import DistributedAlgorithms.IOA.AsyncCrashApproximation

open DistributedAlgorithms.IOA.CrashApproximation

#print axioms rank_shift
#print axioms lowerMedian_in_cross_view
#print axioms approximate_sub_le_of_bounds
#print axioms no_fault_approximate_eq
#print axioms Network.close_spec
#print axioms Protocol.broadcast_provenance
#print axioms Protocol.contraction
#print axioms Protocol.valid
#print axioms Protocol.agreement
#print axioms Protocol.terminates
#print axioms Protocol.solves_approximate_agreement

/-- A cutoff forbids any new send at or after that timestamp. -/
example (N : Network 4) (p : Fin 4) (halted : N.cutoff p = (2 : WithTop ℕ)) :
    N.next p 2 ≠ some 2 := by
  intro h
  have strict := (N.next_spec h).2.2
  simp [halted] at strict

/-- A sent message remains available after the sender's crash. -/
example (N : Network 4) (p q : Fin 4) (F : Network.Frame 4)
    (sent : F.time p = some 1) (halted : N.cutoff p = (2 : WithTop ℕ))
    (late : 2 ≤ N.arrival 1 p q) :
    N.packet F q p = some (N.arrival 1 p q, F.value p) ∧
      N.cutoff p ≤ (N.arrival 1 p q : WithTop ℕ) := by
  refine ⟨by simp [Network.packet, sent], ?_⟩
  simpa [halted] using late

/-- A missing sender slot cannot masquerade as a delivered zero. -/
example (N : Network 4) (q : Fin 4) (F : Network.Frame 4)
    (empty : ∀ p, F.time p = none) : ¬ N.Ready F q 1 := by
  intro ready
  obtain ⟨present, _⟩ := N.ready_provenance ready (0 : Fin (4-1))
  simp [empty] at present
