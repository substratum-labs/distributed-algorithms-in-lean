import DistributedAlgorithms.IOA.AsyncGHSCompletedSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSBoundaryGrowth

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Deleting one completed link in the forest partitions its old
component into the two sides rooted at the link endpoints. -/
theorem completed_parent_cut_sides {anchor p x}
    (forest : (CompletedJoinGraph W r anchor).IsAcyclic)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p))
    (inside : (CompletedJoinGraph W r anchor).Reachable (W.source p) x) :
    let cut := (CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}
    cut.Reachable (W.source p) x ∨ cut.Reachable (W.target p) x := by
  classical
  let H := CompletedJoinGraph W r anchor
  let u := W.source p
  let v := W.target p
  let cut := H.deleteEdges {s(u,v)}
  have separate : ¬ cut.Reachable u v :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) link)
  have reconstructed : H = cut ⊔ edge u v := by
    apply le_antisymm
    · intro x y adjacent
      by_cases correct : s(x,y) = s(u,v)
      · exact Or.inr ((edge_adj ..).2 ⟨Sym2.eq_iff.mp correct,adjacent.ne⟩)
      · exact Or.inl (deleteEdges_adj.mpr ⟨adjacent,
          fun found => correct (Set.mem_singleton_iff.mp found)⟩)
    · exact sup_le (deleteEdges_le ..) ((edge_le_iff (G := H)).2 (Or.inr link))
  have after : (cut ⊔ edge u v).Reachable u x := reconstructed ▸ inside
  exact (component_after_one_edge cut (Reachable.refl u) separate).mp after

/-- A boundary port on the nonparent side at the searching installation
has an accepted probe reaching the designated snapshot, or an actual
pending Connect at the later observation. -/
theorem ReportReturnPath.initial_completed_side_exit_has_contribution_or_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {p q n root m j value t anchor} (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (installed : ParentInstallation W.toLinks r n p) (searching : installed.mode = .searching)
    (anchored : anchor ≤ installed.installation)
    (link : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p))
    (reachable : ((CompletedJoinGraph W r anchor).deleteEdges
      {s(W.source p,W.target p)}).Reachable (W.source p) (W.source q))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (linked : InitiatesUseCompletedLinks W r j)
    (observed : m ≤ j)
    (counts : ∀ h < n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (origins : ∀ actor h, h < n → ChildReportDebit r actor h →
      Nonempty (CountedDebitOrigin W.toLinks r actor h))
    (exit : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      ∃ a < n, ∃ e, ∃ _probe : AcceptExchange W.toLinks r a (W.source q) e,
        W.weight e ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight e) root m := by
  have prefixGood : InitiatesUseCompletedLinks W r n :=
    fun h before => linked h (before.trans_le (path.ordered.trans observed))
  have anchorForest := (forest.anti (branch_graph_mono W run.2
    (anchored.trans installed.installedBeforeObservation.le))).anti
    (completed_join_graph_le_branch W run anchor)
  have searchPath := CompletedSearchPath.of_reachable_without_parent anchorForest link reachable
  obtain ⟨b,bn,e,weight,u,owner,report,⟨leaf,leafSearching,_⟩,returned⟩ :=
    path.searching_report_covers_completed_search_path run distinct onePort searchPath
      sent installed searching anchored forest prefixGood counts origins
  rw [← owner] at returned
  rcases returned.searching_report_covers_completed_exit run distinct report leaf leafSearching
    owner.symm observed linked exit with pending | ⟨a,ab,probe,exchange,bound,contributed⟩
  · exact Or.inl pending
  · exact Or.inr ⟨a,ab.trans_le bn,probe,exchange,bound,contributed⟩


end DistributedAlgorithms.GHS.Protocol

