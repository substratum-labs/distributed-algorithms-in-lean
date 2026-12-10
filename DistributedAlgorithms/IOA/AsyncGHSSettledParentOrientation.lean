import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore
import DistributedAlgorithms.IOA.AsyncGHSRootOrientationCut
import DistributedAlgorithms.IOA.AsyncGHSSettledAncestry

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A settled wave follows a simple path out of its actual absorption
source, since a relay never sends back along its input. In a completed
forest the last wire therefore points away from that source. -/
theorem SettledInitiateChain.has_absorption_rooted_prefix
    (run : r.IsExecution (network W.toLinks))
    {a l f e n} (chain : SettledInitiateChain W.toLinks r l f e n) (before : n < a)
    (linked : InitiatesUseCompletedLinks W r a)
    (forest : (CompletedJoinGraph W r a).IsAcyclic)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q) :
    let H := CompletedJoinGraph W r a
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
      ∃ walk : H.Walk (W.source root) (W.source e),
        walk.IsPath ∧ W.target e ∉ walk.support ∧ H.Adj (W.source e) (W.target e) := by
  classical
  let H := CompletedJoinGraph W r a
  induction chain with
  | @absorb e n b t earlier source sent =>
    have link := completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
    refine ⟨e,b,earlier,⟨source⟩,.nil,SimpleGraph.Walk.IsPath.nil,?_ ,link⟩
    simpa only [SimpleGraph.Walk.support_nil,List.mem_singleton] using link.ne.symm
  | @relay e p n b d k tail u v t previous sd db bn different marked delivery service head sent ih =>
    obtain ⟨root,stage,early,absorption,walk,simple,off,link⟩ :=
      ih (sd.trans (db.trans (bn.trans before)))
    have orientation : W.source (W.reverse p) = W.target p := W.source_reverse p
    have inputOwner := (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    have arrive : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans inputOwner
    rw [arrive] at link
    let path := walk.concat link
    have simplePath : path.IsPath := simple.concat (by simpa only [arrive] using off) link
    have last : path.penultimate = W.source (W.reverse p) := walk.penultimate_concat link
    have next := completed_join_graph_mono W before.le (linked n before e l f .settled t sent)
    have away : W.target e ∉ path.support := by
      intro present
      have target : W.target e = W.target p :=
        (forest.eq_penultimate_of_adj_end simplePath next present).trans (last.trans orientation)
      exact (different (onePort (by simpa only [W.target_reverse] using arrive.symm) target)).elim
    exact ⟨root,stage,early.trans (sd.trans (db.trans bn)),absorption,path,simplePath,away,next⟩

/-- A settled Initiate actually consumed at a node installs a parent
pointing back toward its earlier absorption source. Temporal
staging and rooted geometry are separate witnesses. -/
theorem settled_installation_parent_points_to_absorption_source
    (run : r.IsExecution (network W.toLinks)) {n i p l f t tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .settled) :: tail)
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (CompletedJoinGraph W r n).IsAcyclic)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q) :
    (t (.inl i)).parent = some p ∧ (t (.inl i)).core = some f ∧
      ∃ k d u v labels, k < d ∧ d < n ∧
        r.events.get? k = some (.send (W.reverse p) (.initiate l f .settled),u) ∧
        r.events.get? d = some (.receive (W.reverse p) (.initiate l f .settled),v) ∧
        inboxOccurrences W.toLinks r i n = (d,p,.initiate l f .settled) :: labels ∧
        WireOccurrenceMatch r (W.reverse p) k d ∧
        ∃ root stage, stage < k ∧ Nonempty (SettledAbsorption W.toLinks r root stage l f) ∧
          rootedChild (CompletedJoinGraph W r n) (W.source root) (W.target p) i := by
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  obtain ⟨d,dn,labels,v,labeledHead,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨k,kd,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  have chain := sent_settled_initiate_has_chain run k sent rfl
  have before := kd.trans dn
  obtain ⟨root,stage,earlier,absorption,walk,simple,away,edge⟩ :=
    chain.has_absorption_rooted_prefix run before linked forest onePort
  have earlierState := service_head_effect run.2 event head
  have installed : (t (.inl i)).parent = some p ∧ (t (.inl i)).core = some f := by
    rw [earlierState]
    simp [dispatch,receiveInitiate]
  refine ⟨installed.1,installed.2,k,d,u,v,labels,kd,dn,sent,received,labeledHead,ordinal,root,stage,earlier,absorption,?_⟩
  have first : rootedChild (CompletedJoinGraph W r n) (W.source root)
      (W.source (W.reverse p)) (W.target (W.reverse p)) := by
    apply (rootedChild_iff_source_reachable_without_edge forest edge).mpr
    apply reachable_deleteEdges_iff_exists_walk.mpr
    exact ⟨walk,fun crossing => away (walk.snd_mem_support_of_mem_edges crossing)⟩
  simpa only [W.source_reverse,W.target_reverse,owner] using first


end DistributedAlgorithms.GHS.Protocol

