import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumSearch

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem awake_persists
    (run : r.IsExecution (network W.toLinks))
    {i a n} (before : a ≤ n)
    (awake : (r.stateAt a (.inl i)).phase ≠ .asleep) :
    (r.stateAt n (.inl i)).phase ≠ .asleep := by
  induction before with
  | refl => exact awake
  | @step k ordered ih =>
    intro asleep
    apply ih
    cases event : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,event]
      exact same ▸ asleep
    | some pair =>
      obtain ⟨action,t⟩ := pair
      have after : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      have part := (run.2 k action t event).2 (.inl i)
      unfold Participates at part
      rw [after] at asleep
      split at part
      · exact part ▸ asleep
      · exact local_sleep_persists_backwards part (sleeping_core_invariant.stateAt run k i) asleep

section Fair

variable [Countable Node] [Countable Port]

/-- A fair connected execution either forms one completed component,
has unbounded reciprocal routing, or reaches a quiet aligned state
with a minimum-level component that has a Basic exit and no outgoing
Branch marks. The quiet alternative also retains the assumptions for
component-local search and Report analysis. -/
theorem fair_execution_connected_or_minimum_quiet_frontier_or_reciprocal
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
      (CompletedJoinGraph W r k).Preconnected) :
    (∃ k, (CompletedJoinGraph W r k).Preconnected) ∨
      (∃ b p, MutualBranchBest W.toLinks (r.stateAt b) p ∧
        UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (W.reverse p)) ∨
      ∃ n i e,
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
        (r.stateAt n (.inl (W.source e))).status e = .basic := by
  classical
  by_cases connected : ∃ k, (CompletedJoinGraph W r k).Preconnected
  · exact Or.inl connected
  obtain ⟨T,minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
  have forest k : (BranchGraph W (r.stateAt k)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
      (fun j _ e tag action state event absent queued missing =>
        ((certified j).staging e tag ⟨action,state,event,absent,queued,missing⟩).1))
  rcases branch_forest_eventual_local_deferrals_or_reciprocal W fair live onePort forest with
    ⟨b,notSent,notReceived,_⟩ | loop
  · refine Or.inr (Or.inr ?_)
    choose wakeAt awakeAt using woken
    obtain ⟨a,alignedFrom⟩ := alignedEventually
    obtain ⟨first,awakeBound⟩ := (Set.finite_range wakeAt).bddAbove
    let cutoff := max b (max a first)
    have quietStart : b ≤ cutoff := le_max_left ..
    have firstBefore : first ≤ cutoff :=
      (le_max_right ..).trans (le_max_right ..)
    have pastWake (k) (later : cutoff ≤ k) (i) : (r.stateAt k (.inl i)).phase ≠ .asleep :=
      awake_persists fair.1 ((awakeBound ⟨i,rfl⟩).trans (firstBefore.trans later)) (awakeAt i)
    have active (k i) : (r.stateAt k (.inl i)).phase ≠ .halted :=
      fun halted => connected ⟨k,haltImpliesConnected k i halted⟩
    have receives k (later : k ≥ cutoff) := notReceived k (quietStart.trans later)
    have sends k (later : k ≥ cutoff) := notSent k (quietStart.trans later)
    have defers := fun i => fair_quiescent_active_inbox_only_deferred fair receives sends
      (fun k _ => live k i) (fun k later => pastWake k later i) (fun k _ => active k i)
    choose relaxed afterCutoff deferredFrom using defers
    obtain ⟨all,above⟩ := (Set.finite_range relaxed).bddAbove
    let n := max cutoff all
    have ready : cutoff ≤ n := le_max_left ..
    have deferred i := deferredFrom i n ((above ⟨i,rfl⟩).trans (le_max_right ..))
    have aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i :=
      alignedFrom n ((le_max_left a first).trans ((le_max_right b (max a first)).trans ready))
    obtain ⟨i,minimal,unmarked,e,inside,outside,basic⟩ :=
      quiet_incomplete_has_minimum_component_with_basic_exit fair networkConnected distinct onePort
        (fun spanned => connected ⟨n,spanned⟩)
        (fun k later => receives k (ready.trans later)) (fun k later => sends k (ready.trans later))
        (fun k _ => live k) (fun k _ => certified k) (forest n) aligned (pastWake n ready) deferred
    exact ⟨n,i,e,fun k later => sends k (ready.trans later),
      fun k later => receives k (ready.trans later),deferred,aligned,minimal,unmarked,inside,outside,basic⟩
  · exact Or.inr (Or.inl loop)

end Fair


end DistributedAlgorithms.GHS.Protocol

