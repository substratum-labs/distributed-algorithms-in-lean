import DistributedAlgorithms.IOA.AsyncGHSHaltOffCoreJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
/-- Any preconnected subgraph `H ≤ T` of an acyclic graph `T` equals `T`:
if a `T`-edge `s(u, v)` were missing from `H`, any `H`-walk from `u` to
`v` would avoid `s(u, v)` and lift to a `T`-walk contradicting that every
edge of `T` is a bridge. -/
theorem spanning_subgraph_of_tree_eq {H T : SimpleGraph Node}
    (sub : H ≤ T) (span : H.Preconnected) (acyclic : T.IsAcyclic) :
    H = T := by
  ext u v
  constructor
  · exact fun h => sub h
  · intro tuv
    by_contra notH
    have bridge := isAcyclic_iff_forall_adj_isBridge.mp acyclic tuv
    have hSubDel : H ≤ T.deleteEdges {s(u,v)} := by
      intro x y hxy
      refine ⟨sub hxy,?_⟩
      intro mem
      have eqSym : s(x,y) = s(u,v) := mem.1
      rcases Sym2.eq_iff.mp eqSym with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact notH hxy
      · exact notH hxy.symm
    exact (isBridge_iff.mp bridge) ((span u v).mono hSubDel)

/-- Whenever the completed join graph is preconnected and the Branch
graph is contained in a minimum spanning tree `T`, the completed join
graph equals `T` exactly (MST agreement). -/
theorem completed_join_graph_eq_mst_of_spanning [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (included : BranchGraph W (r.stateAt n) ≤ T)
    (span : (CompletedJoinGraph W r n).Preconnected) :
    CompletedJoinGraph W r n = T :=
  spanning_subgraph_of_tree_eq
    ((completed_join_graph_le_branch W run n).trans included)
    span minimum.1.2.isAcyclic

/-- Under Branch forestness (`(BranchGraph W (r.stateAt n)).IsAcyclic`)
and a preconnected `CompletedJoinGraph W r n` with positive rank at some
node `i`, every node in the network shares the exact same unique
`LogicalParticipationCore` `(core, birth)` and completed rank. -/
theorem spanning_positive_rank_has_unique_global_core
    (run : r.IsExecution (network W.toLinks)) {n i}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (span : (CompletedJoinGraph W r n).Preconnected)
    (pos : 0 < completedLevels W r n i) :
    ∃ core birth,
      (∀ x, LogicalParticipationCore W r n x core birth ∧
        completedLevels W r n x = completedLevels W r n i) ∧
      (∀ x core' birth', LogicalParticipationCore W r n x core' birth' →
        birth' = birth ∧ core' = core) := by
  obtain ⟨core,birth,logI⟩ := positive_rank_has_logical_participation_core pos
  refine ⟨core,birth,?_,?_⟩
  · intro x
    have reach : (CompletedJoinGraph W r n).Reachable x i := span x i
    exact ⟨logI.along_component reach,completedLevels_eq_of_reachable W reach⟩
  · intro x core' birth' logX
    have reach : (CompletedJoinGraph W r n).Reachable x i := span x i
    exact logX.unique run forest (logI.along_component reach)

/-- Core-endpoint leader selection rule for §15.5.9: selects the
endpoint of the final core edge with the larger UID. -/
def coreLeader (W : WeightedLinks Node Port) (uid : Node → Nat) (core : Port) : Node :=
  if uid (W.source core) < uid (W.target core) then W.target core else W.source core

omit [DecidableEq Node] [DecidableEq Port] in
/-- For injective UIDs, `coreLeader` is invariant under port reversal
(both core endpoints agree on the exact same leader). -/
theorem coreLeader_reverse (W : WeightedLinks Node Port) {uid : Node → Nat}
    (inj : Function.Injective uid) (core : Port) :
    coreLeader W uid (W.reverse core) = coreLeader W uid core := by
  unfold coreLeader
  rw [W.source_reverse,W.target_reverse]
  by_cases hlt : uid (W.source core) < uid (W.target core)
  · rw [ite_eq_left hlt,ite_eq_right (Nat.not_lt_of_gt hlt)]
  · by_cases eq : W.source core = W.target core
    · rw [eq]
    · have neUid : uid (W.source core) ≠ uid (W.target core) := fun h => eq (inj h)
      have hgt : uid (W.target core) < uid (W.source core) := by omega
      rw [ite_eq_right hlt,ite_eq_left hgt]

/-- End-to-end §15.5.9 GHS leader election from a halted spanning MST:
given injective UIDs, a preconnected `CompletedJoinGraph W r n` inside
a minimum spanning tree `T`, and positive rank at some node `i`, the
completed join graph equals `T`, the unique global core edge `core` is
an edge of `T`, and `leader = coreLeader W uid core` is the unique
globally agreed leader endpoint across both orientations of `core`. -/
theorem spanning_mst_elects_unique_core_leader [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n i T} {uid : Node → Nat}
    (inj : Function.Injective uid)
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (included : BranchGraph W (r.stateAt n) ≤ T)
    (span : (CompletedJoinGraph W r n).Preconnected)
    (pos : 0 < completedLevels W r n i) :
    CompletedJoinGraph W r n = T ∧
      ∃ leader core birth,
        T.Adj (W.source core) (W.target core) ∧
        leader = coreLeader W uid core ∧
        (leader = W.source core ∨ leader = W.target core) ∧
        (∀ x, LogicalParticipationCore W r n x core birth) ∧
        (∀ x core' birth', LogicalParticipationCore W r n x core' birth' →
          birth' = birth ∧ core' = core ∧
            coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  have forest : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti included
  have eqT := completed_join_graph_eq_mst_of_spanning run minimum included span
  obtain ⟨core,birth,allCore,uniqCore⟩ :=
    spanning_positive_rank_has_unique_global_core run forest span pos
  have coreInT : T.Adj (W.source core) (W.target core) := by
    rw [← eqT]
    exact (allCore i).1.origin.edge_after (allCore i).1.earlier
  refine ⟨eqT,coreLeader W uid core,core,birth,coreInT,rfl,?_,fun x => (allCore x).1,?_⟩
  · unfold coreLeader
    split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · intro x core' birth' logX
    obtain ⟨hb,hc⟩ := uniqCore x core' birth' logX
    subst hb hc
    exact ⟨rfl,rfl,rfl,coreLeader_reverse W inj core'⟩


end DistributedAlgorithms.GHS.Protocol

