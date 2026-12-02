import DistributedAlgorithms.MutualExclusion.DijkstraTiming
import DistributedAlgorithms.MutualExclusion.DijkstraLiteralSingleton

open DistributedAlgorithms DistributedAlgorithms.IOA DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Dijkstra
open scoped NNReal

namespace DijkstraTimingChecks
variable {n : Nat} [NeZero n] {U : Collection (signature n)}

/-- Instantiation using the standard Chapter 10 partition. The clock is the
timing assumption. Both the request region and the output are closed-path observations. -/
example (peers : 2 ≤ n) {r : ClosedRun U}
    (fair : r.IsFairExecution (tasks (machine .literal n) U)) (ℓ : Duration)
    (T : Path.Clock fair (processBounds ℓ)) (k) (i : Fin n)
    (trying : At r k i = .trying) (clear : ∀ t, At r k t ≠ .critical) :
    ∃ j ≥ k, (∃ who s, r.events.get? j = some (⟨who,.port .output .grant⟩,s)) ∧
      T.val (j+1) - T.val k ≤ 13*n*ℓ.val :=
  literal_theorem_10_7 peers fair (processDeadlines_standard ℓ) T.property k ⟨i,trying⟩ clear

private abbrev soloTasks := tasks (machine .literal 1) (retaining (signature 1))

/-- Regression on the literal singleton. All its finite execution's events
may tie at zero, with a trying user and no possible later grant. -/
example (ℓ : Duration) :
    literalClosedSingleton.Admissible soloTasks (processBounds ℓ) (fun _ => 0) ∧
    At literalClosedSingleton 4 0 = .trying ∧
    (∀ i, At literalClosedSingleton 4 i ≠ .critical) ∧
    ∀ j ≥ 4, ¬ MutualExclusion.Emits literalClosedSingleton j .grant := by
  obtain ⟨T⟩ := processClock_nonempty literal_closed_singleton_fair ℓ
  refine ⟨⟨rfl,monotone_const,?_,?_⟩,rfl,fun _ => Region.noConfusion,?_⟩
  · intro infinite
    have present := infinite 4
    change false = true at present
    cases present
  · intro t k d eq on
    obtain ⟨j,kj,cls,_⟩ := T.property.wait t k d eq on
    exact ⟨j,kj,cls,by simp⟩
  · rintro j le ⟨_,_,he⟩
    rw [literalClosedSingleton.events.none_of_le (i := 4) rfl le] at he
    cases he

/-- Regression distinguishing fairness from a process deadline. Delaying
the first flag write by 2ℓ leaves the same fair execution and violates wait. -/
example (ℓ : Duration) : literalClosedSingleton.IsFairExecution soloTasks ∧
    ¬ literalClosedSingleton.Admissible soloTasks (processBounds ℓ)
      (fun k => if k < 2 then 0 else 2*ℓ.val) := by
  refine ⟨literal_closed_singleton_fair,fun clock => ?_⟩
  have on : soloTasks.Enabled (0,true) (literalClosedSingleton.stateAt 1) := by
    obtain ⟨a,t,ha,st⟩ := (enabled_iff_local (machine .literal 1) (retaining (signature 1))
      (literalClosedSingleton.stateAt 1) 0).2 ⟨.access _ (Access.set1 (i := 0)),false,rfl⟩
    exact ⟨a,t,Prod.ext ha.1 ha.2,st⟩
  obtain ⟨j,lo,_,due⟩ := clock.wait (0,true) 1 ℓ rfl on
  simp [show ¬ j+1 < 2 by omega, two_mul] at due
  exact (ne_of_gt ℓ.property) due

#print axioms deadline_round
#print axioms Rounds.clear
#print axioms testTurn_or_grant
#print axioms grant_in_rounds
#print axioms processClock_nonempty
#print axioms literal_theorem_10_7
#print axioms literal_closed_singleton_fair
end DijkstraTimingChecks
