import DistributedAlgorithms
open DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Tournament
open scoped NNReal

example {h : Nat} {U : Collection (signature h)}
    {P : TaskPartition (closed (machine h) U)} (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((2 ^ h - 1 : ℕ) : ℝ≥0) * c.val + 12 * (2 ^ h : ℝ≥0) ^ 2 * ℓ.val) :=
  theorem_10_19 ℓ c

-- With one process there are no competitions. The request reaches the grant
-- instruction immediately, and the next controlled step incurs only ℓ.
example {U : Collection (signature 0)} {P : TaskPartition (closed (machine 0) U)}
    {r : Run U} {time : Nat → ℝ≥0} {ℓ c : Duration} (schedule : Schedule P r time ℓ c)
    {k : Nat} {i : Leaf 0} (entry : RequestAt r k i .tryEntry) :
    Within time (k + 1) ℓ.val (fun u => pc r u i = .critical) := by
  exact step_grant schedule (timing_entry_post schedule.run entry)

#print axioms theorem_10_19
