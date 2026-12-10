import DistributedAlgorithms.IOA.AsyncGHSNoReciprocalChangeRootLoop
import DistributedAlgorithms.IOA.AsyncGHSLeaderElection

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section Fair

variable [Countable Node] [Countable Port]

/-- End-to-end conditional §15.5.5 MST agreement and §15.5.9 unique
core-endpoint leader election for a fair connected execution: combining
`fair_execution_connected_or_minimum_quiet_frontier`,
`completed_join_graph_eq_mst_of_spanning`, and
`spanning_mst_elects_unique_core_leader`, a certified, woken,
eventually-aligned fair connected execution with no premature halt, at
most one `ChangeRoot` per level per node (strictly increasing installed
levels across sends from the same source), and no permanent quiet minimum
frontier with an unpromoted `Basic` exit eventually reaches a state `k`
where `CompletedJoinGraph W r k = T` for every MST `T`; moreover, whenever
some node has positive `completedLevels` at `k`, there is a unique global
core `(core, birth)` with `T.Adj (W.source core) (W.target core)` and
unique larger-UID leader `coreLeader W uid core` across both orientations. -/
theorem fair_execution_reaches_mst_and_core_leader
    [Fintype Node] [Finite Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k, BoundaryCertificate W r k)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    (alignedEventually : ∃ a, ∀ k ≥ a, ∀ i,
      (r.stateAt k (.inl i)).level = completedLevels W r k i)
    (haltImpliesConnected : ∀ k i, (r.stateAt k (.inl i)).phase = .halted →
      (CompletedJoinGraph W r k).Preconnected)
    (oneChangeRootPerLevel : ∀ a b, a < b → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot,t) →
      r.events.get? b = some (.send q .changeRoot,u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level)
    (noQuietFrontier : ¬ ∃ n i e,
      (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m,t)) ∧
      (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m,t)) ∧
      (∀ x p m, (p,m) ∈ (r.stateAt n (.inl x)).inbox →
        DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m) ∧
      (∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x) ∧
      (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
      (¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
        HasBranch (r.stateAt n) (W.source p) p) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
      (r.stateAt n (.inl (W.source e))).status e = .basic)
    {T : SimpleGraph Node} (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (uid : Node → Nat) (uidInj : Function.Injective uid) :
    ∃ k, CompletedJoinGraph W r k = T ∧
      ∀ x0, 0 < completedLevels W r k x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r k x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r k x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  rcases fair_execution_connected_or_minimum_quiet_frontier
      fair networkConnected distinct onePort live certified woken alignedEventually
      haltImpliesConnected oneChangeRootPerLevel with
    ⟨k,spanning⟩ | quiet
  · have included : BranchGraph W (r.stateAt k) ≤ T :=
      branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
        (fun j _ e tag action state event absent queued missing =>
          ((certified j).staging e tag ⟨action,state,event,absent,queued,missing⟩).1)
    have eqT : CompletedJoinGraph W r k = T :=
      completed_join_graph_eq_mst_of_spanning fair.1 minimum included spanning
    refine ⟨k,eqT,?_⟩
    intro x0 posRank
    exact (spanning_mst_elects_unique_core_leader fair.1 uidInj minimum included spanning posRank).2
  · exact (noQuietFrontier quiet).elim

end Fair


end DistributedAlgorithms.GHS.Protocol

