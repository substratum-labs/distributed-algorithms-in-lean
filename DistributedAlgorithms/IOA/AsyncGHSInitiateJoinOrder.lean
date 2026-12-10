import DistributedAlgorithms.IOA.AsyncGHSJoinLevelObstruction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- Every physical Initiate in this prefix used a link already
completed by a Connect service at the send's own prestate. -/
def InitiatesUseCompletedLinks (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) : Prop :=
  ∀ a < n, ∀ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode),t) →
    (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)

omit [DecidableEq Node] in
theorem InitiatesUseCompletedLinks.reachable
    {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}
    {h n x y} (good : InitiatesUseCompletedLinks W r n) (before : h ≤ n)
    (trace : InitiatedConnected W.toLinks r h x y) :
    (CompletedJoinGraph W r h).Reachable x y := by
  induction trace with
  | rel x y edge =>
    obtain ⟨p,rfl,rfl,a,earlier,l,f,mode,t,sent⟩ := edge
    exact (completed_join_graph_mono W earlier.le (good a (earlier.trans_le before) p l f mode t sent)).reachable
  | refl => exact Reachable.refl _
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-- The orientation of an actual request persists as a pending
request until that request completes. -/
theorem physical_connect_pending_or_completed
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {a n e l t}
    (sent : r.events.get? a = some (.send e (.connect l),t)) (before : a < n) :
    PendingJoin G (r.stateAt n) e ∨ JoinCompletedBefore G r e n := by
  rcases sent_wire_ordinal_pending_or_delivered run sent before with
    wire | ⟨d,ad,dn,u,received,ordinal⟩
  · exact Or.inl ⟨l,Or.inr (Or.inl wire)⟩
  · rcases received_connect_pending_or_completed run received dn with
      buffered | ⟨j,dj,jn,v,tail,event,head,done⟩
    · exact Or.inl ⟨l,Or.inr (Or.inr buffered)⟩
    · exact Or.inr ⟨j,jn,l,v,tail,event,head,done⟩

/-- The first physical Initiate that uses an uncompleted link was
relayed while an earlier outgoing Connect on that very wire still
waited. The installed Initiate came from a different, already
completed link. The exact incoming send and delivery are recovered. -/
theorem first_initiate_before_completion_has_pending_connect_and_completed_input
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e l f mode t}
    (sent : r.events.get? n = some (.send e (.initiate l f mode),t))
    (uncompleted : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (old : InitiatesUseCompletedLinks W r n) :
    ∃ j p tail u a level c b d v w,
      a < j ∧ b < d ∧ d < j ∧ j < n ∧ W.source p = W.source e ∧
      W.target p ≠ W.target e ∧
      r.events.get? a = some (.send e (.connect level),c) ∧
      PendingJoin W.toLinks (r.stateAt j) e ∧
      r.events.get? b = some (.send (W.reverse p) (.initiate l f mode),v) ∧
      r.events.get? d = some (.receive (W.reverse p) (.initiate l f mode),w) ∧
      WireOccurrenceMatch r (W.reverse p) b d ∧
      (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) ∧
      r.events.get? j = some (.internal (W.source e) (),u) ∧
      (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate l f mode) :: tail := by
  have first (a : Nat) (an : a < n) (tag name : Nat) (m : Mode) (post : Config Node Port) :
      r.events.get? a ≠ some (.send e (.initiate tag name m),post) := by
    intro prior
    exact uncompleted (completed_join_graph_mono W an.le (old a an e tag name m post prior))
  obtain ⟨j,jn,u,p,packet,tail,event,head,cause,earlier⟩ :=
    first_initiate_relay_has_connect run sent first
  have directImpossible {tag} (connectHead : (r.stateAt j (.inl (W.source e))).inbox =
      (e,.connect tag) :: tail)
      (done : CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt j (.inl (W.source e)) with inbox := tail} e tag) : False := by
    have completion : JoinCompletedAt W.toLinks r (W.reverse e) j := by
      refine ⟨tag,?_⟩
      simpa only [W.target_reverse,W.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source e) e tag j from ⟨u,tail,event,connectHead,done⟩)
    exact uncompleted (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,j,jn,completion⟩)
  cases cause with
  | absorb lower _ => exact (directImpossible head (Or.inl lower)).elim
  | announce _ marked => exact (directImpossible head (Or.inr marked)).elim
  | forward _ _ _ =>
    obtain ⟨a,aj,level,c,connect⟩ := earlier l f mode rfl
    have pending : PendingJoin W.toLinks (r.stateAt j) e := by
      rcases physical_connect_pending_or_completed run connect aj with waiting | ⟨k,kj,completed⟩
      · exact waiting
      · exact (uncompleted (Or.inl ⟨e,rfl,rfl,k,kj.trans jn,completed⟩)).elim
    obtain ⟨d,dj,labels,w,occurrence,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨b,bd,v,sendBefore,ordinal⟩ := receive_has_wire_occurrence run received
    have bn := bd.trans (dj.trans jn)
    have incoming := completed_join_graph_mono W (bd.trans dj).le
      (old b bn (W.reverse p) l f mode v sendBefore)
    rw [W.source_reverse,W.target_reverse] at incoming
    have owner : W.source p = W.source e :=
      (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
    have other : W.target p ≠ W.target e := by
      intro same
      apply uncompleted
      have marked := completed_join_graph_mono W jn.le incoming.symm
      simpa only [owner,same] using marked
    exact ⟨j,p,tail,u,a,level,c,b,d,v,w,aj,bd,dj,jn,owner,other,connect,pending,
      sendBefore,received,ordinal,incoming.symm,event,head⟩

/-- If all prior Initiates used completed links, an earlier rejected
direction cannot belong to the first completed edge of a Branch forest. -/
theorem first_completed_edge_cannot_have_prior_rejection
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {e h n} (ordered : h ≤ n)
    (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n) :
    (r.stateAt h (.inl (W.source e))).status e ≠ .rejected ∧
      (r.stateAt h (.inl (W.target e))).status (W.reverse e) ≠ .rejected := by
  have separate := first_completed_join_connects_distinct_components W run complete fresh forest
  have prior {p : Port} (rejected : (r.stateAt h (.inl (W.source p))).status p = .rejected) :
      (CompletedJoinGraph W r n).Reachable (W.source p) (W.target p) := by
    obtain ⟨j,jh,t,msg,tail,event,_,head,cause⟩ := rejected_mark_has_basic_origin run rejected
    have jn := jh.le.trans ordered
    have connected := rejection_service_already_connects_endpoints W run distinct ⟨t,event⟩ head cause
    exact (good.reachable jn connected).mono (completed_join_graph_mono W jn)
  refine ⟨fun rejected => separate (prior rejected),?_⟩
  intro rejected
  have other : (r.stateAt h (.inl (W.source (W.reverse e)))).status (W.reverse e) = .rejected := by
    rw [W.source_reverse]
    exact rejected
  apply separate
  simpa only [W.source_reverse,W.target_reverse] using (prior other).symm

/-- Before the first premature relay, only the Basic-port stale
probe or receiver decrease can explain a first completed join with an
over-high incoming tag. The local staging cannot already be Rejected. -/
theorem first_completed_join_tag_or_stale_probe
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e n} (complete : JoinCompletedAt W.toLinks r e n)
    (fresh : ¬ (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k)) :
    ∃ l q a t x u tail,
      q < a ∧ a < n ∧
      r.events.get? q = some (x,u) ∧
      (e,Packet.connect l) ∈ (u (.inl (W.source e))).outbox ∧
      r.events.get? a = some (.send e (.connect l),t) ∧
      (r.stateAt n (.inl (W.target e))).inbox = (W.reverse e,.connect l) :: tail ∧
      (l ≤ (r.stateAt n (.inl (W.target e))).level ∨
        JoinLevelObstruction W.toLinks r e l q n) := by
  obtain ⟨l,q,a,d,t,u,x,v,tail,qa,ad,dn,stage,_,queued,sent,_,head,
    agrees | ⟨rejected,_⟩ | stale⟩ :=
    first_completed_join_level_or_obstruction W run distinct onePort complete fresh forest counts
  all_goals
    have an := ad.trans dn
  · exact ⟨l,q,a,t,x,v,tail,qa,an,stage,queued,sent,head,Or.inl agrees⟩
  · have valid := first_completed_edge_cannot_have_prior_rejection W run distinct
      (qa.trans an).le complete fresh forest good
    exact (valid.1 rejected).elim
  · exact ⟨l,q,a,t,x,v,tail,qa,an,stage,queued,sent,head,Or.inr stale⟩

/-- Before a premature send, a node's stored core names an edge in
its own completed component. -/
theorem stored_core_in_completed_component
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n i name}
    (good : InitiatesUseCompletedLinks W r n)
    (stored : (r.stateAt n (.inl i)).core = some name) :
    ∃ p, W.weight p = name ∧
      (CompletedJoinGraph W r n).Adj (W.source p) (W.target p) ∧
      (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
      (CompletedJoinGraph W r n).Reachable i (W.target p) := by
  obtain ⟨p,weight,edge,source,target⟩ := stored_core_attached run stored
  obtain ⟨q,qs,qt,a,an,l,f,mode,t,sent⟩ := edge
  have marked := completed_join_graph_mono W an.le (good a an q l f mode t sent)
  rw [qs,qt] at marked
  exact ⟨p,weight,marked,good.reachable le_rfl source,good.reachable le_rfl target⟩

theorem matching_test_compares_within_completed_component
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {n e l f}
    (good : InitiatesUseCompletedLinks W r n)
    (pending : Packet.test l f ∈ pendingOn W.toLinks (r.stateAt n) e)
    (same : f = (r.stateAt n (.inl (W.target e))).core) :
    (CompletedJoinGraph W r n).Reachable (W.source e) (W.target e) :=
  good.reachable le_rfl (matching_test_endpoints_connected W run distinct pending same)


end DistributedAlgorithms.GHS.Protocol

