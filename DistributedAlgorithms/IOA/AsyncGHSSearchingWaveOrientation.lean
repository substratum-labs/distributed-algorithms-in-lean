import DistributedAlgorithms.IOA.AsyncGHSSettledLogicalParent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The root of a searching wave is an actual handled Connect.
It either absorbs at the existing level or announces a successor
tag naming that edge. -/
structure SearchingWaveRoot (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (port : Port) (stage l f through : Nat) : Prop where
  origin : ∃ k n t u tail, stage < n ∧ n ≤ through ∧
    r.events.get? stage = some (.internal (W.source port) (),t) ∧
    (r.stateAt stage (.inl (W.source port))).inbox = (port,.connect k) :: tail ∧
    r.events.get? n = some (.send port (.initiate l f .searching),u) ∧
    let woken := wake (W.incident (W.source port)) W.weight
      {r.stateAt stage (.inl (W.source port)) with inbox := tail}
    let senderLevel := (r.stateAt n (.inl (W.source port))).level
    (k < woken.level ∧ l = senderLevel) ∨
      (woken.level ≤ k ∧ l = senderLevel + 1 ∧ f = W.weight port)
  name : W.weight port = f ∨ (r.stateAt stage (.inl (W.source port))).core = some f

omit [DecidableEq Node] in
private theorem SearchingWaveRoot.extend {port stage l f earlier later}
    (root : SearchingWaveRoot W r port stage l f earlier) (before : earlier ≤ later) :
    SearchingWaveRoot W r port stage l f later := by
  obtain ⟨tag,index,state,post,tail,stageBefore,sendBefore,handler,head,sent,kind⟩ := root.origin
  exact ⟨⟨tag,index,state,post,tail,stageBefore,sendBefore.trans before,handler,head,sent,kind⟩,
    root.name⟩

private theorem strict_search_reply_uses_stored_core
    (run : r.IsExecution (network W.toLinks)) {stage e k l f u tail}
    (event : r.events.get? stage = some (.internal (W.source e) (),u))
    (head : (r.stateAt stage (.inl (W.source e))).inbox = (e,.connect k) :: tail)
    (lower : k < (wake (W.incident (W.source e)) W.weight
      {r.stateAt stage (.inl (W.source e)) with inbox := tail}).level)
    (output : (e,Packet.initiate l f .searching) ∈ (u (.inl (W.source e))).outbox) :
    (r.stateAt stage (.inl (W.source e))).core = some f := by
  let i := W.source e
  let s := r.stateAt stage (.inl i)
  have part : Participates (process W.toLinks i) s (.internal i ()) (u (.inl i)) :=
    (run.2 stage _ _ event).2 (.inl i)
  have move : localStep W.toLinks i s (.internal i ()) (u (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  let rest := {s with inbox := tail}
  let woken := wake (W.incident i) W.weight rest
  have noOld : (e,Packet.initiate l f .searching) ∉ woken.outbox := by
    intro membership
    exact List.not_mem_nil (move.2.2.2.2.1 ▸ wake_no_initiate membership)
  have guard : k < woken.level := lower
  rw [service_head_effect run.2 event head] at output
  change (e,Packet.initiate l f .searching) ∈ (receiveConnect (W.incident i) W.weight rest e k).outbox at output
  have stored : woken.core = some f := by
    cases found : woken.core with
    | none =>
      have old : (e,Packet.initiate l f .searching) ∈ woken.outbox := by
        simpa [receiveConnect,show k < (wake (W.incident i) W.weight rest).level from guard,
          show (wake (W.incident i) W.weight rest).core = none from found,select] using output
      exact (noOld old).elim
    | some name =>
      have entry : ∃ mode, (e,Packet.initiate l f .searching) ∈
          woken.outbox ++ [(e,Packet.initiate woken.level name mode)] := by
        by_cases active : woken.phase = .searching
        · refine ⟨.searching,?_⟩
          simpa [receiveConnect,show k < (wake (W.incident i) W.weight rest).level from guard,
            show (wake (W.incident i) W.weight rest).core = some name from found,
            show (wake (W.incident i) W.weight rest).phase = .searching from active,
            emit,select] using output
        · refine ⟨.settled,?_⟩
          simpa [receiveConnect,show k < (wake (W.incident i) W.weight rest).level from guard,
            show (wake (W.incident i) W.weight rest).core = some name from found,
            show (wake (W.incident i) W.weight rest).phase ≠ .searching from active,
            emit,select] using output
      obtain ⟨mode,inQueue⟩ := entry
      rcases List.mem_append.mp inQueue with earlier | last
      · exact (noOld earlier).elim
      · have same := (Packet.initiate.inj (Prod.mk.inj (List.mem_singleton.mp last)).2).2.1
        exact congrArg some same.symm
  have well := sleeping_core_invariant.stateAt run stage i
  exact (wake_stored_core (s := rest) well stored).1

/-- In a completed forest with unique directed ports, a searching
wave follows a nonbacktracking simple path from its root handler.
Each recursive relay is traced through the actual inbox head and
the matching FIFO send. -/
theorem sent_searching_initiate_has_rooted_provenance
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {a n e l f t} (sent : r.events.get? n = some (.send e (.initiate l f .searching),t))
    (before : n < a) (linked : InitiatesUseCompletedLinks W r a)
    (forest : (CompletedJoinGraph W r a).IsAcyclic) :
    let H := CompletedJoinGraph W r a
    ∃ root stage, stage < n ∧ SearchingWaveRoot W r root stage l f n ∧
      H.Adj (W.source root) (W.target root) ∧
      relaySourceSide H (W.target e) (W.source e) ⊆ relaySourceSide H (W.target root) (W.source root) ∧
      ∃ path : H.Walk (W.source root) (W.source e),
        path.IsPath ∧ W.target e ∉ path.support ∧ H.Adj (W.source e) (W.target e) := by
  classical
  let H := CompletedJoinGraph W r a
  induction n using Nat.strong_induction_on generalizing e t with
  | ind n ih =>
    have edge : H.Adj (W.source e) (W.target e) :=
      completed_join_graph_mono W before.le (linked n before e l f .searching t sent)
    obtain ⟨stage,early,u,event,pending,forward | ⟨tag,tail,head,_,kind⟩⟩ :=
      sent_initiate_handler_cases run sent
    · obtain ⟨_,p,rest,different,head⟩ := forward
      obtain ⟨d,ds,_,v,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
      obtain ⟨k,kd,w,prior,_⟩ := receive_has_wire_occurrence run received
      have earlier := kd.trans (ds.trans early)
      obtain ⟨root,start,starts,rootEvent,rootEdge,contained,path,simple,off,previousEdge⟩ :=
        ih k earlier prior (earlier.trans before)
      have inputOwner := (inbox_packet_has_receive run stage (head ▸ List.mem_cons_self ..)).1
      have arrives : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans inputOwner
      rw [arrives] at previousEdge
      let extended := path.concat previousEdge
      have simpleExtension : extended.IsPath :=
        simple.concat (by simpa only [arrives] using off) previousEdge
      have penultimate : extended.penultimate = W.source (W.reverse p) :=
        path.penultimate_concat previousEdge
      have notReverse : W.target e ≠ W.source (W.reverse p) := fun eq =>
        (different (onePort inputOwner.symm (eq.trans (W.source_reverse p))).symm)
      have nested : relaySourceSide H (W.target e) (W.source e) ⊆
          relaySourceSide H (W.target (W.reverse p)) (W.source (W.reverse p)) := by
        rw [arrives]
        exact (relaySourceSide_ssubset H forest edge.symm previousEdge.symm notReverse).1
      have notBacktracking : W.target e ∉ extended.support := by
        intro repeats
        have endpoints : W.target e = W.target p :=
          (forest.eq_penultimate_of_adj_end simpleExtension edge repeats).trans
            (penultimate.trans (W.source_reverse p))
        exact (different (onePort inputOwner.symm endpoints).symm).elim
      exact ⟨root,start,starts.trans earlier,rootEvent.extend earlier.le,rootEdge,nested.trans contained,
        extended,simpleExtension,notBacktracking,edge⟩
    · have reason : SearchingWaveRoot W r e stage l f n := by
        refine ⟨⟨tag,n,u,t,tail,early,le_rfl,event,head,sent,?_⟩,?_⟩
        · exact kind.imp id (fun ⟨ready,level,weight,_⟩ => ⟨ready,level,weight⟩)
        · rcases kind with ⟨below,_⟩ | ⟨_,_,weight,_⟩
          · right
            have after : r.stateAt (stage+1) = u := by simp only [Path.stateAt,event]
            exact strict_search_reply_uses_stored_core run event head below
              (after ▸ pending (stage+1) (Nat.lt_succ_self _) early)
          · exact Or.inl weight.symm
      refine ⟨e,stage,early,reason,edge,(fun _ => id),.nil,SimpleGraph.Walk.IsPath.nil,?_,edge⟩
      simpa only [SimpleGraph.Walk.support_nil,List.mem_singleton] using edge.ne.symm

/-- The exact consumed searching Initiate has a physical send and a
rooted parent path. The root's identification with the current
logical core is a separate obligation. -/
theorem searching_installation_has_wave_rooted_parent_path
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f u tail}
    (event : r.events.get? n = some (.internal i (),u))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (linked : InitiatesUseCompletedLinks W r n) (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    (u (.inl i)).parent = some p ∧ (u (.inl i)).core = some f ∧
      ∃ k d t v labels, k < d ∧ d < n ∧
        r.events.get? k = some (.send (W.reverse p) (.initiate l f .searching),t) ∧
        r.events.get? d = some (.receive (W.reverse p) (.initiate l f .searching),v) ∧
        inboxOccurrences W.toLinks r i n = (d,p,.initiate l f .searching) :: labels ∧
        WireOccurrenceMatch r (W.reverse p) k d ∧
        ∃ root stage, stage < k ∧ SearchingWaveRoot W r root stage l f k ∧
          rootedChild (CompletedJoinGraph W r n) (W.source root) (W.target p) i := by
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  obtain ⟨d,dn,labels,v,labeledHead,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨k,kd,t,sent,ordinal⟩ := receive_has_wire_occurrence run received
  obtain ⟨root,stage,earlier,origin,_,_,path,simple,away,edge⟩ :=
    sent_searching_initiate_has_rooted_provenance run onePort sent (kd.trans dn) linked forest
  have after := service_head_effect run.2 event head
  have parent : (u (.inl i)).parent = some p := by rw [after,dispatch_initiate_sets_parent]
  have core : (u (.inl i)).core = some f := by rw [after,dispatch_initiate_stores_core]
  have oriented : rootedChild (CompletedJoinGraph W r n) (W.source root)
      (W.source (W.reverse p)) (W.target (W.reverse p)) :=
    (rootedChild_iff_source_reachable_without_edge forest edge).mpr
      (reachable_deleteEdges_iff_exists_walk.mpr
        ⟨path,fun crossing => away (path.snd_mem_support_of_mem_edges crossing)⟩)
  exact ⟨parent,core,k,d,t,v,labels,kd,dn,sent,received,labeledHead,ordinal,root,stage,earlier,origin,
    by simpa only [W.source_reverse,W.target_reverse,owner] using oriented⟩

omit [DecidableEq Node] in
/-- A searching-wave root different from the advertised core
must be a strict Connect absorption, since successor announcements
name the handled edge itself. -/
theorem SearchingWaveRoot.off_core_is_absorption {root stage l f through}
    (reason : SearchingWaveRoot W r root stage l f through) (offCore : W.weight root ≠ f) :
    ∃ k j t tail, stage < j ∧ j ≤ through ∧
      r.events.get? stage = some (.internal (W.source root) (),t) ∧
      (r.stateAt stage (.inl (W.source root))).inbox = (root,.connect k) :: tail ∧
      k < (wake (W.incident (W.source root)) W.weight
        {r.stateAt stage (.inl (W.source root)) with inbox := tail}).level ∧
      l = (r.stateAt j (.inl (W.source root))).level := by
  obtain ⟨tag,j,t,_,tail,before,upto,event,head,_,lower | ⟨_,_,named⟩⟩ := reason.origin
  · exact ⟨tag,j,t,tail,before,upto,event,head,lower.1,lower.2⟩
  · exact (offCore named.symm).elim

/-- When the actual searching wave begins on the active logical core,
an exact installation follows a child edge or names the other core
endpoint. The name identifies the edge by distinct weights. An
off-core root is a concrete strict absorption. -/
theorem matched_searching_installation_has_child_core_or_absorption
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f u tail core}
    (event : r.events.get? n = some (.internal i (),u))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (named : W.weight core = f)
    (linked : InitiatesUseCompletedLinks W r n) (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    (u (.inl i)).parent = some p ∧ (u (.inl i)).core = some f ∧
      (logicalCoreChild (CompletedJoinGraph W r n) (W.source core) (W.target core) (W.target p) i ∨
        s(W.target p,i) = s(W.source core,W.target core) ∨
        ∃ root stage last, last < n ∧ stage < last ∧ SearchingWaveRoot W r root stage l f last ∧
          W.weight root ≠ f ∧ ∃ k j t tail, stage < j ∧ j ≤ last ∧
            r.events.get? stage = some (.internal (W.source root) (),t) ∧
            (r.stateAt stage (.inl (W.source root))).inbox = (root,.connect k) :: tail ∧
            k < (wake (W.incident (W.source root)) W.weight
              {r.stateAt stage (.inl (W.source root)) with inbox := tail}).level ∧
            l = (r.stateAt j (.inl (W.source root))).level) := by
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  obtain ⟨parent,installed,k,d,t,_,_,kd,dn,sent,_,_,_,_⟩ :=
    searching_installation_has_wave_rooted_parent_path run onePort event head linked forest
  have before := kd.trans dn
  obtain ⟨root,stage,prior,reason,rootEdge,subset,_,_,_,edge⟩ :=
    sent_searching_initiate_has_rooted_provenance run onePort sent before linked forest
  refine ⟨parent,installed,?_⟩
  by_cases same : W.weight root = f
  · have graphEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨q,rfl,rfl⟩
    have rootCore : s(W.source root,W.target root) = s(W.source core,W.target core) :=
      distinct (graphEdge _) (graphEdge _) (by simpa only [← W.correct_weight] using same.trans named.symm)
    rcases child_or_core_from_nested_destination_side forest edge rootEdge rootCore subset with child | peer
    · exact Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using child)
    · exact Or.inr (Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using peer))
  · exact Or.inr (Or.inr ⟨root,stage,k,before,prior,reason,same,reason.off_core_is_absorption same⟩)

/-- A searching installation with a matching active core can also
align after fresh absorption. Only a previously completed off-core
root remains outside the canonical child and core-peer cases. -/
theorem searching_installation_has_logical_parent_or_prior_join
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f u tail core birth}
    (event : r.events.get? n = some (.internal i (),u))
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f .searching) :: tail)
    (logical : LogicalParticipationCore W r n i core birth) (named : W.weight core = f)
    (linked : InitiatesUseCompletedLinks W r n) (forest : (CompletedJoinGraph W r n).IsAcyclic) :
    (u (.inl i)).parent = some p ∧ (u (.inl i)).core = some f ∧
      (logicalCoreChild (CompletedJoinGraph W r n) (W.source core) (W.target core) (W.target p) i ∨
        s(W.target p,i) = s(W.source core,W.target core) ∨
        ∃ root stage last, last < n ∧ stage < last ∧ SearchingWaveRoot W r root stage l f last ∧
          W.weight root ≠ f ∧ (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root) ∧
          (CompletedJoinGraph W r n).Reachable (W.source root) i) := by
  have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
  obtain ⟨parent,installed,k,d,t,_,_,kd,dn,sent,_,_,_,_⟩ :=
    searching_installation_has_wave_rooted_parent_path run onePort event head linked forest
  have before := kd.trans dn
  obtain ⟨root,stage,prior,reason,rootEdge,subset,path,_,_,edge⟩ :=
    sent_searching_initiate_has_rooted_provenance run onePort sent before linked forest
  refine ⟨parent,installed,?_⟩
  by_cases same : W.weight root = f
  · have graphEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
      (W.adjacent_iff _ _).mpr ⟨q,rfl,rfl⟩
    have rootCore : s(W.source root,W.target root) = s(W.source core,W.target core) :=
      distinct (graphEdge _) (graphEdge _) (by simpa only [← W.correct_weight] using same.trans named.symm)
    rcases child_or_core_from_nested_destination_side forest edge rootEdge rootCore subset with child | peer
    · exact Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using child)
    · exact Or.inr (Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using peer))
  · by_cases already : (CompletedJoinGraph W r stage).Adj (W.source root) (W.target root)
    · have reaches := path.reachable.trans edge.reachable
      rw [W.target_reverse,owner] at reaches
      exact Or.inr (Or.inr ⟨root,stage,k,before,prior,reason,same,already,reaches⟩)
    · have stored := reason.name.resolve_left same
      have reaches : (CompletedJoinGraph W r n).Reachable (W.source (W.reverse p)) i := by
        rw [← owner,← W.target_reverse p]
        exact edge.reachable
      have oriented := logical_child_from_fresh_root_with_stored_core run distinct
        (prior.trans before) linked forest already stored (logical.along_component reaches)
        named rootEdge edge subset
      exact Or.inl (by simpa only [W.source_reverse,W.target_reverse,owner] using oriented)


end DistributedAlgorithms.GHS.Protocol

