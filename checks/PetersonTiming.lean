import DistributedAlgorithms.MutualExclusion.PetersonTiming

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Peterson
open scoped NNReal

example (ℓ c : Duration) :
    TryingTimeBound (tasks machine cyclicUsers) ℓ c (c.val + 13 * ℓ.val) :=
  theorem_10_14 ℓ c

/-- A user still trying at a later cut gets its own first grant after that cut.
The time bound still runs from its original request. -/
example {U : Collection signature} {P : TaskPartition (closed machine U)} {r : Run U}
    {ℓ c : Duration} {time : Nat → ℝ≥0} (fair : r.IsFairExecution P)
    (steps : ProcessTiming P r time ℓ) (returns : TimedReturns r time c)
    {s i} (waiting : At r s i = .trying) :
    ∃ k < s, RequestAt r k i .tryEntry ∧ ∃ j ≥ s,
      FirstFrom (fun l => ReplyAt r l i .grant) (k+1) j ∧
      time (j+1) ≤ time (k+1) + (c.val + 13 * ℓ.val) := by
  obtain ⟨k,ks,entry,pending⟩ := pending_request (b := .grant) fair.1 waiting
  obtain ⟨j,first,due⟩ := peterson_trying_time (P := P) ℓ c r fair time steps returns k i entry
  exact ⟨k,ks,entry,j,le_of_not_gt (fun early => pending j first.1 early first.2.1),first,due⟩

#print axioms peterson_trying_time
#print axioms theorem_10_14
