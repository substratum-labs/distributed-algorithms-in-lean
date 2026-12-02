import DistributedAlgorithms.MutualExclusion.PetersonNPTiming

open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.PetersonNP
open scoped NNReal

variable {m : Nat} {U : Collection (signature m)} {P : TaskPartition (closed (machine m) U)}

example (ℓ c : Duration) :
    TryingTimeBound P ℓ c (2^(m+1) * (c.val + (3*(m+2 : ℝ≥0)+11)*ℓ.val)) :=
  theorem_10_16 ℓ c

-- A peer is already in critical at the request. Its first release keeps
-- the prefix grant's deadline, and this request gets its own first grant.
example {r : Path (Config U) (Label (signature m))} {time : Nat → ℝ≥0}
    {ℓ c : Duration} (fair : r.IsFairExecution P) (steps : ProcessTiming P r time ℓ)
    (returns : TimedReturns r time c) {k i peer} (entry : RequestAt r k i .tryEntry)
    (held : localPC (r.stateAt k) peer = .critical) :
    (∃ g < k, ReplyAt r g peer .grant ∧ ∃ j ≥ k,
      FirstFrom (fun l => RequestAt r l peer .release) (g+1) j ∧
      time (j+1) ≤ time (g+1) + c.val) ∧
    (∃ j, FirstFrom (fun l => ReplyAt r l i .grant) (k+1) j ∧
      time (j+1) ≤ time (k+1) + 2^(m+1) * (c.val + (3*(m+2 : ℝ≥0)+11)*ℓ.val)) :=
  ⟨current_residence_deadline fair.1 returns held,
   theorem_10_16 ℓ c r fair time steps returns k i entry⟩

#print axioms current_residence_deadline
#print axioms theorem_10_16
