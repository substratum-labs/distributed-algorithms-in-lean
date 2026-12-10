import DistributedAlgorithms.IOA.AsyncGHSReadyAcceptOrder
import DistributedAlgorithms.IOA.AsyncGHSBranchPromotion
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The old and newly entering named cores have already joined by the
installation prestate. Their first appearance in one completed component is
an actual Connect completion strictly before the installer changes its core. -/
theorem SettledProbeCoreEntry.first_core_overlap_before_installation
    (run : r.IsExecution (network W.toLinks))
    {i k core} (entry : SettledProbeCoreEntry W.toLinks r i k core)
    (linked : InitiatesUseCompletedLinks W r k)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic) :
    ∃ old oldEdge newEdge, (r.stateAt k (.inl i)).core = some old ∧
      W.weight oldEdge = old ∧ W.weight newEdge = core ∧ old ≠ core ∧
      Nonempty (FirstCoreOverlap W r oldEdge newEdge k) := by
  have named : ∃ old, (r.stateAt k (.inl i)).core = some old := by
    cases value : (r.stateAt k (.inl i)).core with
    | none =>
      have empty := coreless_slot_empty run k i value
      rw [entry.liveAtInstallation] at empty
      cases empty
    | some old => exact ⟨old, rfl⟩
  obtain ⟨old, previous⟩ := named
  have different : old ≠ core := by
    intro eq
    exact entry.previous (by simpa only [eq] using previous)
  obtain ⟨oldEdge, oldWeight, oldLink, oldSide, _⟩ :=
    stored_core_in_completed_component W run linked previous
  obtain ⟨root, stage, early, ⟨absorb⟩, path⟩ := entry.has_connected_absorption run linked
  have stageBefore := early.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  have olderLinks : InitiatesUseCompletedLinks W r stage :=
    fun a before => linked a (before.trans stageBefore)
  have rootCore : (r.stateAt stage (.inl (W.source root))).core = some core := by
    have settled := (absorb.settled_and_reciprocal run).1
    have awake : (r.stateAt stage (.inl (W.source root))).phase ≠ .asleep := by
      rw [settled]
      decide
    have coreAtRoot := absorb.wokenCore
    change (wake (W.incident (W.source root)) W.weight
      {r.stateAt stage (.inl (W.source root)) with inbox := absorb.tail}).core = some core at coreAtRoot
    have same : wake (W.incident (W.source root)) W.weight
        {r.stateAt stage (.inl (W.source root)) with inbox := absorb.tail} =
        {r.stateAt stage (.inl (W.source root)) with inbox := absorb.tail} := ite_eq_right awake
    rw [same] at coreAtRoot
    exact coreAtRoot
  obtain ⟨newEdge, newWeight, newLink, newSide, _⟩ :=
    stored_core_in_completed_component W run olderLinks rootCore
  have grown := completed_join_graph_mono W (r := r) stageBefore.le
  have together : CoreEdgesTogether W (CompletedJoinGraph W r k) oldEdge newEdge :=
    ⟨oldLink, grown newLink, oldSide.symm.trans (path.symm.trans (newSide.mono grown))⟩
  exact ⟨old, oldEdge, newEdge, previous, oldWeight, newWeight, different,
    first_core_overlap_has_connect_completion W run forest together⟩

/-- A failing matching Test exposes an actual Connect completion at which
the old and new named cores first share a completed component, even though
the settled installer still holds the old core at its own service prestate. -/
theorem matching_ready_probe_failure_has_first_core_overlap
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ k < n, ∃ node core, ∃ _entry : SettledProbeCoreEntry W.toLinks r node k core,
      (node = i ∨ node = W.target p) ∧
      ∃ old oldEdge newEdge, (r.stateAt k (.inl node)).core = some old ∧
        W.weight oldEdge = old ∧ W.weight newEdge = core ∧ old ≠ core ∧
        Nonempty (FirstCoreOverlap W r oldEdge newEdge k) := by
  obtain ⟨k, kn, node, core, entry, _, _, location, _, _, _⟩ :=
    matching_ready_probe_failure_has_completed_absorption run distinct
      event head awake ready same counts linked failure
  have forestAtInstall := forest.anti (branch_graph_mono W run.2 kn.le)
  exact ⟨k, kn, node, core, entry, location,
    entry.first_core_overlap_before_installation run (fun b bk => linked b (bk.trans kn)) forestAtInstall⟩


end DistributedAlgorithms.GHS.Protocol

