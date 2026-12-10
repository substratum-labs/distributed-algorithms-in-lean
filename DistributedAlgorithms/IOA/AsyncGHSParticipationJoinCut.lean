import DistributedAlgorithms.IOA.AsyncGHSSearchParticipationForest
import DistributedAlgorithms.IOA.AsyncGHSAtomicSearchAccounting

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A fresh completed Connect separates the sender's previous
component from the recipient's. Edges crossing the old sender's
component at the next boundary are exactly the completed link. -/
theorem fresh_completed_join_has_exact_participation_cut
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    let old := CompletedJoinGraph W r n
    let new := CompletedJoinGraph W r (n+1)
    let donor := fun v => old.Reachable (W.source e) v
    donor (W.source e) ∧ ¬ donor (W.target e) ∧ new.Adj (W.source e) (W.target e) ∧
      (∀ p v, new.Adj p v → ¬ old.Adj p v →
        (p = W.source e ∧ v = W.target e) ∨ (p = W.target e ∧ v = W.source e)) ∧
      (∀ p v, new.Adj p v → (donor p ↔ donor v) ∨
        (p = W.source e ∧ v = W.target e) ∨ (p = W.target e ∧ v = W.source e)) := by
  let old := CompletedJoinGraph W r n
  let new := CompletedJoinGraph W r (n+1)
  have added : new.Adj (W.source e) (W.target e) :=
    Or.inl ⟨e,rfl,rfl,n,Nat.lt_succ_self n,complete⟩
  have update : new = old ⊔ edge (W.source e) (W.target e) := by
    rcases completed_join_graph_step W (r := r) (n := n) with unchanged | ⟨q,other,_,changed⟩
    · exact (fresh (unchanged ▸ added)).elim
    · have eq := completed_join_event_unique other complete
      subst q
      exact changed
  have distinctComponents := first_completed_join_connects_distinct_components W run complete fresh forest
  have addedOnly {p v} (adjacent : new.Adj p v) (earlier : ¬ old.Adj p v) :
      (p = W.source e ∧ v = W.target e) ∨ (p = W.target e ∧ v = W.source e) := by
    rw [update] at adjacent
    rcases adjacent with existing | newEdge
    · exact (earlier existing).elim
    · exact ((edge_adj ..).1 newEdge).1
  refine ⟨SimpleGraph.Reachable.refl _,distinctComponents,added,fun _ _ => addedOnly,?_⟩
  intro p v adjacent
  by_cases earlier : old.Adj p v
  · left
    exact ⟨fun reaches => reaches.trans earlier.reachable,
      fun reaches => reaches.trans earlier.symm.reachable⟩
  · exact Or.inr (addedOnly adjacent earlier)

/-- If the new directed forest keeps the exterior orientation and
orients the newly completed edge toward the old sender component,
then the actual graph change has the shape of an abstract absorption.
No assumption is made about how internal donor edges reorient. -/
theorem fresh_completed_join_has_absorption_shape
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (before : ParticipationForest Node) (child : Node → Node → Prop)
    (hostLive : before.color (W.target e) ≠ .inactive)
    (edgeSound : ∀ p v, child p v → (CompletedJoinGraph W r (n+1)).Adj p v)
    (outside : ∀ p v,
      ¬ (CompletedJoinGraph W r n).Reachable (W.source e) p →
      ¬ (CompletedJoinGraph W r n).Reachable (W.source e) v →
      child p v → before.child p v)
    (direction : ¬ child (W.source e) (W.target e)) :
    ∃ inside : Node → Bool,
      (∀ v, inside v = true ↔ (CompletedJoinGraph W r n).Reachable (W.source e) v) ∧
      ParticipationForest.RegionMove before
        ⟨child,fun v => if inside v then (before.color (W.target e)).donorColor else before.color v⟩ := by
  classical
  let donor := fun v => (CompletedJoinGraph W r n).Reachable (W.source e) v
  let inside := fun v => decide (donor v)
  have recognized (v : Node) : inside v = true ↔ donor v := by simp [inside]
  have rejected (v : Node) : inside v = false ↔ ¬ donor v := by simp [inside]
  obtain ⟨sender,host,_,_,edges⟩ := fresh_completed_join_has_exact_participation_cut run complete fresh forest
  refine ⟨inside,recognized,.absorb inside child (W.target e) (W.source e)
    ((rejected _).2 host) ((recognized _).2 sender) hostLive ?_ ?_⟩
  · exact fun p v left right has => outside p v ((rejected _).1 left) ((rejected _).1 right) has
  · intro p v has changed
    rcases edges p v (edgeSound p v has) with same | wrong | correct
    · have eq : inside p = inside v := by
        apply Bool.eq_iff_iff.mpr
        exact (recognized p).trans (same.trans (recognized v).symm)
      exact (changed eq).elim
    · obtain ⟨rfl,rfl⟩ := wrong
      exact (direction has).elim
    · exact correct

/-- Reorienting a fresh join of two old components has the topology
of an abstract merge when its exterior stays fixed. The reset region
contains precisely the old components of the two endpoints. -/
theorem fresh_completed_join_has_merge_shape
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (before : ParticipationForest Node) (child : Node → Node → Prop)
    (edgeSound : ∀ p v, child p v → (CompletedJoinGraph W r (n+1)).Adj p v)
    (outside : ∀ p v,
      ¬ ((CompletedJoinGraph W r n).Reachable (W.source e) p ∨
        (CompletedJoinGraph W r n).Reachable (W.target e) p) →
      ¬ ((CompletedJoinGraph W r n).Reachable (W.source e) v ∨
        (CompletedJoinGraph W r n).Reachable (W.target e) v) →
      child p v → before.child p v) :
    let old := CompletedJoinGraph W r n
    ∃ inside : Node → Bool,
      (∀ v, inside v = true ↔ old.Reachable (W.source e) v ∨ old.Reachable (W.target e) v) ∧
      ParticipationForest.RegionMove before
        ⟨child,fun v => if inside v then .waiting else before.color v⟩ := by
  classical
  let old := CompletedJoinGraph W r n
  let region := fun v => old.Reachable (W.source e) v ∨ old.Reachable (W.target e) v
  let inside := fun v => decide (region v)
  have positive (v : Node) : inside v = true ↔ region v := by simp [inside]
  have negative (v : Node) : inside v = false ↔ ¬ region v := by simp [inside]
  obtain ⟨sender,_,_,newEdges,_⟩ := fresh_completed_join_has_exact_participation_cut run complete fresh forest
  refine ⟨inside,positive,.merge inside child ?_ ?_⟩
  · exact fun p v hp hv edge => outside p v ((negative _).1 hp) ((negative _).1 hv) edge
  · intro p v edge
    by_cases previous : old.Adj p v
    · apply Bool.eq_iff_iff.mpr
      have extend {x y : Node} (link : old.Adj x y) : region x → region y :=
        fun regionX => regionX.imp (fun a => a.trans link.reachable)
          (fun a => a.trans link.reachable)
      have equivalent : region p ↔ region v := ⟨extend previous,extend previous.symm⟩
      exact (positive p).trans (equivalent.trans (positive v).symm)
    · have fromIn : inside (W.source e) = true := (positive _).2 (Or.inl sender)
      have toIn : inside (W.target e) = true := (positive _).2 (Or.inr (SimpleGraph.Reachable.refl _))
      rcases newEdges _ _ (edgeSound p v edge) previous with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact fromIn.trans toIn.symm
      · exact toIn.trans fromIn.symm

/-- The old and new completed graphs used by the cut lemmas are
exactly the graphs before and after the retained atomic handler. -/
theorem completed_join_participation_graphs_at_atomic_boundaries
    (run : r.IsExecution (network W.toLinks)) {e n}
    (complete : JoinCompletedAt W.toLinks r e n) :
    let q := projectAtomic W.toLinks r
    let h := r.localCount (atomicHandlerNetwork W.toLinks) n
    atomicCompletedJoinGraph W q h = CompletedJoinGraph W r n ∧
      atomicCompletedJoinGraph W q (h+1) = CompletedJoinGraph W r (n+1) := by
  obtain ⟨_,t,tail,event,head,guard⟩ := complete
  have retained : signature (atomicHandlerNetwork W.toLinks) (.internal (W.target e) ()) = true := rfl
  have index : r.localCount (atomicHandlerNetwork W.toLinks) (n+1) =
      r.localCount (atomicHandlerNetwork W.toLinks) n + 1 := by
    simp [Path.localCount,Word.rank,event,retained]
  refine ⟨atomic_handler_view_preserves_completed_join_graph run n,?_⟩
  exact index ▸ atomic_handler_view_preserves_completed_join_graph run (n+1)


end DistributedAlgorithms.GHS.Protocol

