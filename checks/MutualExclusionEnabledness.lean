import DistributedAlgorithms.MutualExclusion.ObservedUsers
import DistributedAlgorithms.MutualExclusion.RetainingUser

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.LocalReplay (Signature)
open DistributedAlgorithms.MutualExclusion

namespace MutualExclusionEnablednessChecks

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}

/-- The enabled witness belongs to this process and is available with the
actual user and heap at the end of the supplied finite execution. -/
example (sol : Solves A) {z s : Config U} {as} (run : InitialExecution (closed A U) z as s)
    {i} (active : regionAt U s i = .trying ∨ regionAt U s i = .exit) :
    ∃ a t, a.1 = i ∧ processOp a.2 = true ∧ (closed A U).step s a t := by
  obtain ⟨a,t,own,st⟩ := enabled_of_active sol ⟨z,as,run⟩ active
  exact ⟨a,t,own.1,own.2,st⟩

/-- The same run witnesses prefix replay, absence of tries, actual releases
and the eventual simultaneous return to remainder. -/
example (sol : Solves A) {z s : Config U} {as} (run : InitialExecution (closed A U) z as s) :
    ∃ (r : Path (Config (returning M)) (Label M)) (k : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧
      r.stateAt k = copyState U s (fun _ => false) ∧
      (∃ xs : List (Label M × Config (returning M)), xs.length = k ∧ xs.map Prod.fst = as ∧
        ∀ j < k, r.events.get? j = xs[j]?) ∧
      (∀ j ≥ k, ∀ i t, r.events.get? j ≠ some (⟨i,.port .input .tryEntry⟩,t)) ∧
      (∀ j ≥ k, ∀ i, At r j i = .critical →
        ∃ l ≥ j, ∃ t, r.events.get? l = some (⟨i,.port .input .release⟩,t)) ∧
      ∃ l ≥ k, ∀ i, At r l i = .remainder := by
  obtain ⟨r,k,fair,boundary,trace⟩ := returning_extension run
  have quiet : Retired (r.stateAt k) := boundary ▸ fun _ => rfl
  exact ⟨r,k,fair,boundary,trace,fun _ le => no_fresh_try fair.1.2 quiet le,
    fun _ le _ => holder_returns sol fair (retired_suffix fair.1.2 quiet le),
    finite_drain sol fair quiet⟩

/-- A raw Chapter 9 prefix supplies its own region history. Even the
private user labels survive the change to returning users. -/
example (sol : Solves A) (cyclic : UsersPreserve A) {z s as}
    (run : InitialExecution (DistributedAlgorithms.SharedMemory.LocalReplay.closed A) z as s) :
    ∃ (r : Path (Config (returning M)) (Label M)) (k : Nat),
      r.IsFairExecution (tasks A (returning M)) ∧ (r.stateAt k).1 = s.1 ∧
      (∀ i, At r k i = as.foldl record (fun _ => .remainder) i) ∧
      ∃ xs : List (Label M × Config (returning M)), xs.length = k ∧ xs.map Prod.fst = as ∧
        ∀ j < k, r.events.get? j = xs[j]? := by
  obtain ⟨r,k,fair,boundary,labels⟩ := returning_extension (observe_prefix sol cyclic run)
  exact ⟨r,k,fair,congrArg Prod.fst boundary,
    fun i => congrArg (fun t => regionAt (returning M) t i) boundary,labels⟩

/-- Changing the heap and the users preserves process readiness whenever the
local machine state agrees. -/
example {V : Collection M} (s : Config U) (t : Config V) (i)
    (same : s.1.proc i = t.1.proc i) : Enabled A U s i ↔ Enabled A V t i := by
  simp only [enabled_iff_local,same]

/-- Negative control for extending with the original users. -/
example {S : Signature 1} (B : Machine S) (sol : Solves B) :
    ¬ (∀ (r : Path (Config (retaining S)) (Label S)),
      r.IsFairExecution (tasks B (retaining S)) →
      ∀ xs, r.events = Word.ofList xs → At r xs.length 0 = .remainder) := by
  obtain ⟨r,xs,fair,finite,held⟩ := fair_terminal_holder sol
  exact fun claim => Region.noConfusion (held.symm.trans (claim r fair xs finite))

#print axioms DistributedAlgorithms.MutualExclusion.enabled_at_raw_prefix
#print axioms DistributedAlgorithms.MutualExclusion.enabled_of_active
#print axioms DistributedAlgorithms.MutualExclusion.terminal_remainder
#print axioms DistributedAlgorithms.MutualExclusion.fair_terminal_holder

end MutualExclusionEnablednessChecks
