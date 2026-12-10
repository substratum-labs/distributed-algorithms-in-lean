import DistributedAlgorithms.IOA.AsyncGHSHaltCoreBirth
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept
import DistributedAlgorithms.IOA.AsyncGHSFrontierReciprocalPending

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The endpoint that later absorbs the reciprocal Connect at the
active core rank acquired that rank at a real intermediate Initiate.
The initial equal-rank core birth occurs at the opposite endpoint. -/
theorem SettledAbsorption.current_core_has_intermediate_threshold_installation
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e core stage birth level name}
    (root : SettledAbsorption W.toLinks r e stage level name)
    (origin : CompletedRankOrigin W r core birth level)
    (sameEdge : s(W.source e,W.target e) = s(W.source core,W.target core))
    (current : completedLevels W r stage (W.source e) = level)
    (certified : ∀ j ≤ stage, BoundaryCertificate W r j) :
    birth < stage ∧ e = core ∧
      ∃ j, birth < j ∧ j < stage ∧ (r.stateAt j (.inl (W.source e))).level < level ∧
        ∃ p f mode t tail, r.events.get? j = some (.internal (W.source e) (),t) ∧
          (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate level f mode) :: tail ∧
          (t (.inl (W.source e))).level = level := by
  obtain ⟨prior,same⟩ := root.on_current_core_is_reciprocal run onePort origin sameEdge
    ((certified stage le_rfl).upper _)
  subst core
  have low : (r.stateAt birth (.inl (W.source e))).level < level := by
    rw [origin.successor]
    exact Nat.lt_succ_of_le ((certified birth prior.le).upper _)
  obtain ⟨j,bj,js,pre,t,p,l,f,mode,tail,event,head,post,reached⟩ :=
    level_threshold_crossing_has_initiate run prior.le low (root.root_level run).ge
  have after : birth < j := by
    apply lt_of_le_of_ne bj
    intro equal
    subst j
    obtain ⟨_,_,_,atBirth,_,_⟩ := origin.completed
    have sameActor := (PointToPoint.Action.internal.inj
      (congrArg Prod.fst (Option.some.inj (event.symm.trans atBirth)))).1
    have edge := (W.adjacent_iff (W.source e) (W.target e)).mpr ⟨e,rfl,rfl⟩
    exact edge.ne sameActor
  have knownPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,event]
  have logicalUpper := (certified (j+1) js).upper (W.source e)
  rw [knownPost,post] at logicalUpper
  have rankUpper := logicalUpper.trans (completedLevels_mono W js (W.source e))
  rw [current] at rankUpper
  have rank : l = level := le_antisymm rankUpper reached
  rw [rank] at head post
  exact ⟨prior,rfl,j,after,js,pre,p,f,mode,t,tail,event,head,post⟩

/-- When the core birth wakes its receiving process, the wake Connect
is sent before any later Initiate on that wire, regardless of the
later packet's level, name, or mode. -/
private theorem CoreAnnouncementAt.wake_connect_precedes_any_initiate
    (run : r.IsExecution (network W.toLinks)) {p birth level a tag name mode t}
    (announcement : CoreAnnouncementAt W.toLinks r p birth level)
    (asleep : (r.stateAt birth (.inl (W.source p))).phase = .asleep)
    (later : birth < a)
    (sent : r.events.get? a = some (.send p (.initiate tag name mode),t)) :
    ∃ b < a, ∃ u, r.events.get? b = some (.send p (.connect 0),u) := by
  have staged := announcement.sleeping_stages_connect_first run asleep
  rcases outbox_head_stays_or_has_earlier_send run later staged with ⟨rest,front⟩ |
    ⟨b,_,ba,u,connect⟩
  · have part : Participates (process W.toLinks (W.source p)) (r.stateAt a (.inl (W.source p)))
        (.send p (.initiate tag name mode)) (t (.inl (W.source p))) :=
      (run.2 a _ t sent).2 (.inl (W.source p))
    have move : localStep W.toLinks (W.source p) (r.stateAt a (.inl (W.source p)))
        (.send p (.initiate tag name mode)) (t (.inl (W.source p))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    obtain ⟨_,_,_,sending,_⟩ := move
    have conflict := congrArg Prod.snd (List.cons.inj (front.symm.trans sending)).1
    cases conflict
  · exact ⟨b,ba,u,connect⟩

/-- A strict absorption on the core cannot have installed any physical
Initiate from the core wire after the birth and before the absorption.
The older reciprocal Connect would have reached a service after the
absorbing endpoint had marked the port Branch. -/
theorem SettledAbsorption.no_same_wire_installation_after_core_birth
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e birth stage level name a j t announced tag core mode}
    (root : SettledAbsorption W.toLinks r e stage level name)
    (origin : CompletedRankOrigin W r e birth level)
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse e) birth announced)
    (forest : (BranchGraph W (r.stateAt birth)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r birth)
    (before : birth < a)
    (sent : r.events.get? a = some (.send (W.reverse e) (.initiate tag core mode),t))
    (later : j < stage)
    {d} (matched : WireOccurrenceMatch r (W.reverse e) a d)
    (physicalHead : ∃ labels, inboxOccurrences W.toLinks r (W.source e) j =
      (d,e,.initiate tag core mode) :: labels) :
    False := by
  have fresh : ¬ (CompletedJoinGraph W r birth).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun adjacent => origin.fresh adjacent.symm
  have sendOrder : root.connectSend < a := by
    rcases announcement.fresh_has_pending_connect_or_wakes run fresh distinct onePort forest linked with
      ⟨_,b,bb,tag,v,connect⟩ | ⟨asleep,_,_⟩
    · exact (connect_send_index_unique run connect root.connect) ▸ (bb.trans before)
    · obtain ⟨b,ba,v,connect⟩ :=
        announcement.wake_connect_precedes_any_initiate run asleep before sent
      exact (connect_send_index_unique run connect root.connect) ▸ ba
  obtain ⟨arrival,_,_,_,oldHead,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run root.head
  obtain ⟨b,_,w,connect,matchOld⟩ := receive_has_wire_occurrence run received
  have sameSend := connect_send_index_unique run connect root.connect
  have arrivesFirst := wire_occurrence_receive_lt_of_send_lt
    (show b < a from sameSend.symm ▸ sendOrder) connect matchOld matched
  obtain ⟨labels,front⟩ := physicalHead
  obtain ⟨dj,z,receiveInit,here⟩ :=
    inbox_occurrence_label_is_delivery W.toLinks (front ▸ List.mem_cons_self ..)
  have labelHead : inboxDeliveryLabels W.toLinks r (W.source e) j = d :: labels.map Prod.fst := by
    simp [inboxDeliveryLabels,front]
  have atAbsorption : arrival ∈ inboxDeliveryLabels W.toLinks r (W.source e) stage := by
    simp [inboxDeliveryLabels,oldHead]
  have pending : arrival ∈ inboxDeliveryLabels W.toLinks r (W.source e) d := by
    by_contra missing
    exact inbox_delivery_label_absence_persists W.toLinks arrivesFirst (dj.trans later).le
      missing atAbsorption
  obtain ⟨h,dh,hj,ta,_,earlierEvent,earlierHead⟩ :=
    pending_label_serviced_after_delivery W.toLinks pending receiveInit here dj labelHead
  obtain ⟨rest,raw⟩ := label_head_is_delivered_pair run received earlierHead
  rw [W.toLinks.reverse_reverse] at raw
  obtain ⟨a',ad,_,actual,actualMatch⟩ := receive_has_wire_occurrence run receiveInit
  have sentBeforeReceive : a < d :=
    (wire_occurrence_send_unique actual sent actualMatch matched) ▸ ad
  obtain ⟨_,_,_,_,_,_,_,originBefore,receivedBefore,firstConnect,_,_,_,_,_⟩ :=
    origin.completed.wire_origin run
  have marked := branch_persists run.2
    (originBefore.trans (receivedBefore.trans (before.trans (sentBeforeReceive.trans dh)))).le
    (sent_connect_has_branch run firstConnect)
  have completes : CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel := by
    right
    rw [wake_keeps (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e marked]
    decide
  have rootDone : CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt stage (.inl (W.source e)) with inbox := root.tail} e root.incomingLevel :=
    Or.inl (root.wokenLevel.symm ▸ root.lower)
  exact (hj.trans later).ne (completed_connect_index_unique run earlierEvent raw completes
    root.service root.head rootDone)

/-- The rank-acquiring handler of a reciprocal settled absorption
on the current core uses a different link. Any earlier core-wire
Initiate would already need a completed core edge, and any later
one cannot overtake the reciprocal Connect occurrence. -/
theorem SettledAbsorption.current_core_requires_off_port_threshold
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e core stage birth level name}
    (root : SettledAbsorption W.toLinks r e stage level name)
    (origin : CompletedRankOrigin W r core birth level)
    (sameEdge : s(W.source e,W.target e) = s(W.source core,W.target core))
    (current : completedLevels W r stage (W.source e) = level)
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (certified : ∀ j ≤ stage, BoundaryCertificate W r j) :
    birth < stage ∧ e = core ∧
      ∃ j, birth < j ∧ j < stage ∧ (r.stateAt j (.inl (W.source e))).level < level ∧
        ∃ p f mode t tail, p ≠ e ∧ r.events.get? j = some (.internal (W.source e) (),t) ∧
          (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate level f mode) :: tail ∧
          (t (.inl (W.source e))).level = level := by
  obtain ⟨prior,same,j,bj,js,low,p,f,mode,t,tail,event,head,post⟩ :=
    root.current_core_has_intermediate_threshold_installation run onePort origin sameEdge current certified
  subst core
  refine ⟨prior,rfl,j,bj,js,low,p,f,mode,t,tail,?_ ,event,head,post⟩
  rintro rfl
  obtain ⟨d,dj,labels,v,physicalHead,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,u,sent,matched⟩ := receive_has_wire_occurrence run received
  have afterBirth : birth < a := by
    rcases lt_trichotomy a birth with earlier | rfl | later
    · have present := (certified a (earlier.trans prior).le).completedInitiate _ _ _ _ _ sent
      rw [W.source_reverse,W.target_reverse] at present
      exact (origin.fresh (completed_join_graph_mono W earlier.le present.symm)).elim
    · obtain ⟨_,_,_,birthEvent,_,_⟩ := origin.completed
      have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans birthEvent))
      cases conflict
    · exact later
  have announcement := (origin.has_physical_searching_announcement run distinct onePort
    prior forest (fun k ks => certified k ks.le)).1
  exact root.no_same_wire_installation_after_core_birth run distinct onePort origin announcement
    (forest.anti (branch_graph_mono W run.2 prior.le))
    (fun k kb => (certified k (kb.trans prior).le).completedInitiate)
    afterBirth sent js matched ⟨labels,physicalHead⟩

/-- At the active core rank the absorber is a core endpoint, so a
normal current-rank installation cannot point to a different port.
The exact threshold identified by FIFO therefore exposes an older
parent-orientation exception. -/
theorem SettledAbsorption.current_core_requires_prior_parent_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e core stage birth level name}
    (root : SettledAbsorption W.toLinks r e stage level name)
    (origin : CompletedRankOrigin W r core birth level)
    (sameEdge : s(W.source e,W.target e) = s(W.source core,W.target core))
    (current : completedLevels W r stage (W.source e) = level)
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (certified : ∀ j ≤ stage, BoundaryCertificate W r j) :
    ∃ j, birth < j ∧ j < stage ∧ ∃ p, p ≠ e ∧
      ∃ parent : ParentInstallation W.toLinks r (j+1) p,
        parent.installation = j ∧ parent.HasParentException := by
  obtain ⟨_,same,j,bj,js,_,p,f,mode,t,tail,off,event,head,post⟩ :=
    root.current_core_requires_off_port_threshold run distinct onePort origin sameEdge current forest certified
  subst core
  have owner : W.source p = W.source e :=
    (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
  have actual : InstallsOn r (W.source e) j p := ⟨t,level,f,mode,tail,event,head⟩
  have nextParent : (r.stateAt (j+1) (.inl (W.source p))).parent = some p := by
    rw [owner]
    exact actual.parent_at_next run
  obtain ⟨parent⟩ := latest_parent_has_precise_initiate run nextParent
  have precise : parent.installation = j := by
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ parent.installedBeforeObservation) with older | equal
    · have raw := head
      have actualEvent := event
      rw [← owner] at raw actualEvent
      exact (parent.epoch j older (Nat.lt_succ_self _) _ _ _ _ _ _ actualEvent raw).elim
    · exact equal
  have rank : completedLevels W r j (W.source e) = level := by
    apply le_antisymm
    · exact (completedLevels_mono W js.le _).trans_eq current
    · exact origin.rank_at_source.symm.trans_le (completedLevels_mono W bj _)
  have rankAtHandler : (r.stateAt (j+1) (.inl (W.source p))).level =
      completedLevels W r parent.installation (W.source p) := by
    rw [precise,owner,rank,show r.stateAt (j+1) = t by simp only [Path.stateAt,event]]
    exact post
  have later : parent.installation + 1 ≤ stage := precise.symm ▸ js
  have forestAtNext := forest.anti (branch_graph_mono W run.2 later)
  rcases parent.canonical_parent_or_history run distinct onePort rankAtHandler forestAtNext
      (fun k kp => certified k (kp.le.trans later)) with
    exceptional | ⟨actualCore,born,logical,oriented⟩
  · exact ⟨j,bj,js,p,off,parent,precise,exceptional⟩
  · have atBoundary : LogicalParticipationCore W r j (W.source e) actualCore born := by
      rwa [precise,owner] at logical
    have trueCore : LogicalParticipationCore W r j (W.source e) e birth :=
      ⟨bj,rank.symm ▸ origin,Reachable.refl _⟩
    have localForest := forest.anti (branch_graph_mono W run.2 js.le)
    have sameCore := (atBoundary.unique run localForest trueCore).2
    rw [sameCore,precise,owner] at oriented
    rcases oriented with child | peer
    · exact (((trueCore.child_roots_and_unique_parent
        (localForest.anti (completed_join_graph_le_branch W run j))).1 _).1 child).elim
    · have ends : W.target p = W.target e := by
        rcases Sym2.eq_iff.mp peer with ⟨_,endEq⟩ | ⟨loop,_⟩
        · exact endEq
        · exact (((W.adjacent_iff (W.source e) (W.target e)).mpr ⟨e,rfl,rfl⟩).ne loop).elim
      exact (off (onePort owner ends)).elim


end DistributedAlgorithms.GHS.Protocol

