import DistributedAlgorithms.IOA.AsyncGHSWinningRouteReceivingSide

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The physical send of a routing hop and the handler at which the
sender had already marked the outgoing direction Branch. -/
structure PhysicalChangeRootHop (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (a : Nat) where
  stage : Nat
  stageBeforeSend : stage < a
  stageState : Config Node Port
  event : r.events.get? stage = some (.internal (W.source e) (),stageState)
  marked : HasBranch (r.stateAt stage) (W.source e) e
  sendState : Config Node Port
  sent : r.events.get? a = some (.send e .changeRoot,sendState)

/-- The physical hop's matched receive and the exact labeled
inbox head from which the next action was driven. -/
structure HandledChangeRootHop (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (a service : Nat) where
  delivery : Nat
  sendBeforeDelivery : a < delivery
  deliveryBeforeService : delivery < service
  receiveState : Config Node Port
  delivered : r.events.get? delivery = some (.receive e .changeRoot,receiveState)
  ordinal : WireOccurrenceMatch r e a delivery
  serviceState : Config Node Port
  event : r.events.get? service = some (.internal (W.target e) (),serviceState)
  labels : List (Nat × (Port × Packet))
  head : inboxOccurrences W.toLinks r (W.target e) service = (delivery,W.reverse e,.changeRoot) :: labels

/-- Match the physical hop to the exact consumed input of its next handler. -/
theorem serviced_changeRoot_has_handled_hop
    (run : r.IsExecution (network W.toLinks))
    {i p j t tail} (event : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,.changeRoot) :: tail) :
    ∃ a, ∃ sentState, r.events.get? a = some (.send (W.reverse p) .changeRoot,sentState) ∧
      Nonempty (HandledChangeRootHop W r (W.reverse p) a j) := by
  have owner := (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
  have target : W.target (W.reverse p) = i := (W.target_reverse p).trans owner
  obtain ⟨d,dj,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  exact ⟨a,u,sent,⟨⟨d,ad,dj,v,received,ordinal,t,by rwa [target],labels,by
    rw [target,W.reverse_reverse]
    exact labeled⟩⟩⟩

/-- Follow the actual causal chain. Either its route avoids the named
edge, or a matched send and inbox service traversed that edge. -/
theorem physical_changeRoot_avoids_edge_or_has_physical_hop
    (run : r.IsExecution (network W.toLinks))
    {e a j h t} (actual : r.events.get? a = some (.send e .changeRoot,t))
    (terminal : HandledChangeRootHop W r e a j) (observed : j ≤ h) (q : Port) :
    ∃ root k, k < a ∧ WinningParentReportAt r root k ∧
      (((BranchGraph W (r.stateAt h)).deleteEdges {s(W.source q,W.target q)}).Reachable
          root (W.target e) ∨
        ∃ p b c, b ≤ a ∧ c ≤ j ∧ s(W.source p,W.target p) = s(W.source q,W.target q) ∧
          Nonempty (PhysicalChangeRootHop W r p b × HandledChangeRootHop W r p b c)) := by
  let cut := (BranchGraph W (r.stateAt h)).deleteEdges {s(W.source q,W.target q)}
  have extend {root p b c t} (sent : r.events.get? b = some (.send p .changeRoot,t))
      (consumed : HandledChangeRootHop W r p b c) (before : c ≤ h)
      (path : cut.Reachable root (W.source p)) :
      cut.Reachable root (W.target p) ∨
        ∃ e a j, a ≤ b ∧ j ≤ c ∧ s(W.source e,W.target e) = s(W.source q,W.target q) ∧
          Nonempty (PhysicalChangeRootHop W r e a × HandledChangeRootHop W r e a j) := by
    obtain ⟨stage,stageBefore,u,_,_,_,event,_,_,mark,_⟩ := sent_changeRoot_has_origin run sent
    have marked : HasBranch (r.stateAt stage) (W.source p) p := mark
    by_cases equal : s(W.source p,W.target p) = s(W.source q,W.target q)
    · exact Or.inr ⟨p,b,c,le_rfl,le_rfl,equal,⟨⟨⟨stage,stageBefore,u,event,marked,t,sent⟩,consumed⟩⟩⟩
    · have stageBeforeAnchor :=
        (stageBefore.trans (consumed.sendBeforeDelivery.trans consumed.deliveryBeforeService)).le.trans before
      have edge : cut.Adj (W.source p) (W.target p) :=
        deleteEdges_adj.mpr ⟨Or.inl ⟨p,rfl,rfl,branch_persists run.2 stageBeforeAnchor marked⟩,
          fun member => equal (Set.mem_singleton_iff.mp member)⟩
      exact Or.inl (path.trans edge.reachable)
  induction a using Nat.strong_induction_on generalizing e j t with
  | ind a ih =>
    obtain ⟨stage,stageBefore,u,p,packet,tail,event,head,_,_,cause⟩ := sent_changeRoot_has_origin run actual
    rcases cause with rfl | ⟨value,rfl,parent,ready,wins⟩
    · obtain ⟨b,v,earlierSend,⟨previousHop⟩⟩ := serviced_changeRoot_has_handled_hop run event head
      have ba := previousHop.sendBeforeDelivery.trans (previousHop.deliveryBeforeService.trans stageBefore)
      have stageBeforeEnd := stageBefore.trans (terminal.sendBeforeDelivery.trans terminal.deliveryBeforeService)
      have owner := (inbox_packet_has_receive run stage (head ▸ List.mem_cons_self ..)).1
      have arrives : W.target (W.reverse p) = W.source e := (W.target_reverse p).trans owner
      obtain ⟨root,k,kb,winner,avoid | ⟨wire,c,s,cb,sj,edge,hop⟩⟩ :=
        ih b ba earlierSend previousHop (stageBeforeEnd.le.trans observed)
      · rw [arrives] at avoid
        exact ⟨root,k,kb.trans ba,winner,extend actual terminal observed avoid⟩
      · exact ⟨root,k,kb.trans ba,winner,Or.inr ⟨wire,c,s,cb.trans ba.le,sj.trans stageBeforeEnd.le,edge,hop⟩⟩
    · exact ⟨W.source e,stage,stageBefore,⟨p,value,u,tail,event,head,parent,ready,wins⟩,
        extend actual terminal observed (Reachable.refl _)⟩

/-- On an uncompleted link, an earlier directed control message
required by ChangeRoot is a physical Connect. Completed-link
Initiates exclude the other control opcode. -/
theorem PhysicalChangeRootHop.before_completion_has_earlier_connect
    (run : r.IsExecution (network W.toLinks))
    {e a h} (hop : PhysicalChangeRootHop W r e a)
    (before : a < h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ b < hop.stage, ∃ tag state, r.events.get? b = some (.send e (.connect tag),state) := by
  obtain ⟨b,bs,packet,t,control,sent⟩ :=
    forward_initiate_has_earlier_control run hop.event hop.marked
  have bh := bs.trans (hop.stageBeforeSend.trans before)
  cases packet with
  | connect tag => exact ⟨b,bs,tag,t,sent⟩
  | initiate level core mode =>
    exact (fresh (completed_join_graph_mono W bh.le (linked b bh e level core mode t sent))).elim
  | test | accept | reject | report | changeRoot => exact (False.elim control)

/-- The actual reverse hop selected by a winning Report on the
receiving side. The reverse Connect has physically sent even before
the handler responsible for this ChangeRoot hop. -/
structure ReciprocalPhysicalRoute (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (q : Port) (a : Nat) where
  hopSend : Nat
  hopBeforeStaging : hopSend < a
  hop : PhysicalChangeRootHop W r (W.reverse q) hopSend
  hopService : Nat
  hopServiceBeforeStaging : hopService ≤ a
  handled : HandledChangeRootHop W r (W.reverse q) hopSend hopService
  reverseSend : Nat
  sendBeforeHopStage : reverseSend < hop.stage
  reverseTag : Nat
  reverseState : Config Node Port
  reverseSent : r.events.get? reverseSend = some (.send (W.reverse q) (.connect reverseTag),reverseState)

/-- At a positive outgoing Connect stage, recover the winning
Report. If its root lies in the receiving component at first
completion, the recovered physical chain crossed the same edge in
the reverse direction, after sending the reverse Connect. -/
theorem FreshConnectStaging.receiving_winner_has_physical_reciprocal_route
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q tag a h} (stage : FreshConnectStaging W r q tag a)
    (positive : 0 < tag) (before : a < h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (done : JoinCompletedAt W.toLinks r q h)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
      ((CompletedJoinGraph W r h).Reachable (W.target q) root →
        Nonempty (ReciprocalPhysicalRoute W r q a)) := by
  obtain ⟨action,state,event,old,queued,_⟩ := stage
  have separate := first_completed_join_connects_distinct_components W run done fresh forest
  rcases actual_connect_generation run event old queued with ⟨_,woke⟩ |
    ⟨p,msg,tail,rfl,head,cause⟩
  · exact (Nat.ne_of_gt positive woke.2.2).elim
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact (Nat.ne_of_gt positive woke.2.2).elim
    | parentReport route parent ready wins =>
      exact ⟨W.source q,a,le_rfl,⟨p,_,state,tail,event,head,parent,ready,wins⟩,
        fun reversePath => (separate reversePath.symm).elim⟩
    | changeRoot route =>
      obtain ⟨s,sendState,sent,⟨terminal⟩⟩ := serviced_changeRoot_has_handled_hop run event head
      have sa := terminal.sendBeforeDelivery.trans terminal.deliveryBeforeService
      obtain ⟨root,k,ks,winner,avoid | ⟨e,b,c,bs,ca,sameEdge,⟨hop,handled⟩⟩⟩ :=
        physical_changeRoot_avoids_edge_or_has_physical_hop run sent terminal le_rfl q
      · refine ⟨root,k,(ks.trans sa).le,winner,?_⟩
        intro reversePath
        have cutBound : CompletedJoinGraph W r h ≤
            (BranchGraph W (r.stateAt h)).deleteEdges {s(W.source q,W.target q)} := by
          intro x y adjacent
          refine deleteEdges_adj.mpr ⟨completed_join_graph_le_branch W run h adjacent,?_⟩
          intro excluded
          have eq : s(x,y) = s(W.source q,W.target q) := Set.mem_singleton_iff.mp excluded
          rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
          · exact fresh adjacent
          · exact fresh adjacent.symm
        have lift : (BranchGraph W (r.stateAt a)).deleteEdges {s(W.source q,W.target q)} ≤
            (BranchGraph W (r.stateAt h)).deleteEdges {s(W.source q,W.target q)} := by
          intro x y adjacent
          obtain ⟨edge,retained⟩ := deleteEdges_adj.mp adjacent
          exact deleteEdges_adj.mpr ⟨branch_graph_mono W run.2 before.le edge,retained⟩
        have owner := (inbox_packet_has_receive run a (head ▸ List.mem_cons_self ..)).1
        have target : W.target (W.reverse p) = W.source q := (W.target_reverse p).trans owner
        have atSource := avoid.mono lift
        rw [target] at atSource
        have mark : (BranchGraph W (r.stateAt h)).Adj (W.source q) (W.target q) :=
          Or.inl ⟨q,rfl,rfl,done.sender_branch run⟩
        have bridge := isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp forest) mark)
        exact (bridge ((reversePath.mono cutBound).trans atSource).symm).elim
      · have ba := bs.trans_lt sa
        have reverse : e = W.reverse q := by
          rcases Sym2.eq_iff.mp sameEdge with ⟨src,dst⟩ | ⟨src,dst⟩
          · have eq := onePort src dst
            subst e
            have mark := branch_persists run.2 (hop.stageBeforeSend.trans ba).le hop.marked
            exact (route.2.1 mark).elim
          · exact onePort (src.trans (W.source_reverse q).symm) (dst.trans (W.target_reverse q).symm)
        subst e
        have notDone : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
          rw [W.source_reverse,W.target_reverse]
          exact fun edge => fresh edge.symm
        obtain ⟨r,previous,level,u,connect⟩ :=
          hop.before_completion_has_earlier_connect run (ba.trans before) notDone linked
        exact ⟨root,k,(ks.trans sa).le,winner,fun _ =>
          ⟨⟨b,ba,hop,c,ca,handled,r,previous,level,u,connect⟩⟩⟩

/-- The same physical reverse Connect was delivered and serviced
before the reverse ChangeRoot could drive a later handler. Since
the link is still uncompleted, that earlier service was a deferral. -/
theorem ReciprocalPhysicalRoute.earlier_deferral
    (run : r.IsExecution (network W.toLinks)) {q a h}
    (route : ReciprocalPhysicalRoute W r q a) (before : a ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q)) :
    ∃ d, route.reverseSend < d ∧ d < route.handled.delivery ∧
      ∃ t, r.events.get? d = some (.receive (W.reverse q) (.connect route.reverseTag),t) ∧
        WireOccurrenceMatch r (W.reverse q) route.reverseSend d ∧
        ∃ j, d < j ∧ j < route.hopService ∧ ∃ u tail,
          r.events.get? j = some (.internal (W.source q) (),u) ∧
          (r.stateAt j (.inl (W.source q))).inbox = (q,.connect route.reverseTag) :: tail ∧
          ¬ CompletedConnect (W.incident (W.source q)) W.weight
            {r.stateAt j (.inl (W.source q)) with inbox := tail} q route.reverseTag := by
  have oldSend := route.sendBeforeHopStage.trans route.hop.stageBeforeSend
  obtain ⟨d,cd,dr,t,delivered,ordinal⟩ :=
    wire_occurrence_earlier_sends_matched run route.handled.sendBeforeDelivery route.handled.ordinal
      oldSend route.reverseSent
  have headLabels : inboxDeliveryLabels W.toLinks r (W.target (W.reverse q)) route.hopService =
      route.handled.delivery :: route.handled.labels.map Prod.fst := by
    simp only [inboxDeliveryLabels,route.handled.head,List.map_cons]
  obtain ⟨j,dj,jr,u,ids,service,head⟩ := earlier_delivery_serviced_before_later_head W.toLinks
    delivered route.handled.delivered rfl rfl dr route.handled.deliveryBeforeService headLabels
  obtain ⟨tail,connectHead⟩ := label_head_is_delivered_pair run delivered head
  rw [W.target_reverse,W.reverse_reverse] at connectHead
  rw [W.target_reverse] at service
  refine ⟨d,cd,dr,t,delivered,ordinal,j,dj,jr,u,tail,service,connectHead,?_⟩
  intro completed
  have earlier : j < h := jr.trans_le (route.hopServiceBeforeStaging.trans before)
  have joined : JoinCompletedAt W.toLinks r (W.reverse q) j := by
    refine ⟨route.reverseTag,?_⟩
    simpa only [W.toLinks.target_reverse,W.toLinks.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source q) q route.reverseTag j from
        ⟨u,tail,service,connectHead,completed⟩)
  exact fresh (Or.inr ⟨W.reverse q,W.source_reverse q,W.target_reverse q,j,earlier,joined⟩)


end DistributedAlgorithms.GHS.Protocol

