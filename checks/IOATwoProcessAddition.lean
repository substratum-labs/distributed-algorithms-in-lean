import DistributedAlgorithms.IOA.TwoProcessAddition

namespace DistributedAlgorithms.IOA.TwoProcessAddition.Checks

open ProcessChannelSafety

example : FiniteTrace system history := addition_trace.1

example {s xs t} (run : InitialExecution system s xs t) (observed : trace system xs = history) :
    (t (.inl p₁) p₁, t (.inl p₁) p₂) = (some 4, some 1) ∧
    (t (.inl p₂) p₁, t (.inl p₂) p₂) = (some 2, some 0) ∧
    t (.inr forward) = [] ∧ t (.inr backward) = [] := by
  obtain ⟨h₁, h₂, h₃, h₄, queues⟩ := addition_trace.2 run observed
  exact ⟨Prod.ext h₁ h₂, Prod.ext h₃ h₄, queues⟩

/-- Change just the fourth event. At that cut only 2 has entered the forward FIFO. -/
theorem wrong_receive : ¬ FiniteTrace system
    [.init p₁ 2, .init p₂ 1, .send forward (message 2), .receive forward (message 1)] := by
  intro tr
  have balance := fifo_at_prefix ((isTrace_ofList_iff_finiteTrace _ _).2 tr) forward le_rfl
  change [Sum.inl 1] <+: ([Sum.inl 2] : List (Nat ⊕ Empty)) at balance
  obtain ⟨tail, eq⟩ := balance
  cases eq

#print axioms visible_history
#print axioms initialized_execution
#print axioms step_unique
#print axioms endpoint_unique
#print axioms addition_trace
#print axioms wrong_receive

end DistributedAlgorithms.IOA.TwoProcessAddition.Checks
