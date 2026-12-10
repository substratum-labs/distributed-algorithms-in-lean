import DistributedAlgorithms.IOA.AsyncGHSIncidentProbeRestart
import DistributedAlgorithms.IOA.AsyncGHSInitiateStagingCount

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A searching installation after the incident Connect was sent
comes over an already completed link to a different neighbor. It
occurs while the earlier Connect is still pending, at unchanged
completed rank. -/
theorem IncidentConnectBeforeProbe.restart_uses_other_completed_link
    (run : r.IsExecution (network W.toLinks))
    {e p n h l f}
    (prior : IncidentConnectBeforeProbe W r e p n h l f)
    (origin : TestSearchOrigin W.toLinks r (W.source p) n)
    (afterSend : prior.connectSend < origin.installation)
    (before : n < h)
    (owner : W.source e = W.source p)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ a < h, BoundaryCertificate W r a) :
    W.source origin.input = W.source p ∧ W.target origin.input ≠ W.target e ∧
      (CompletedJoinGraph W r origin.sendAt).Adj (W.source origin.input) (W.target origin.input) ∧
      PendingJoin W.toLinks (r.stateAt origin.installation) e ∧
      ∀ a, prior.connectSend ≤ a → a ≤ h → completedLevels W r a (W.source p) = prior.tag := by
  have installBeforeJoin := origin.installationBeforeTest.trans before
  have sentBeforeInstall := origin.sendBeforeDelivery.trans origin.deliveryBeforeInstallation
  have incoming := linked origin.sendAt (sentBeforeInstall.trans installBeforeJoin) _ _ _ _ _ origin.sent
  rw [W.source_reverse,W.target_reverse] at incoming
  have inputOwner : W.source origin.input = W.source p :=
    (inbox_packet_has_receive run origin.installation (origin.head ▸ List.mem_cons_self ..)).1
  have other : W.target origin.input ≠ W.target e := by
    intro same
    apply fresh
    have present := completed_join_graph_mono W (sentBeforeInstall.trans installBeforeJoin).le incoming.symm
    simpa only [inputOwner,owner,same] using present
  have pending : PendingJoin W.toLinks (r.stateAt origin.installation) e := by
    rcases physical_connect_pending_or_completed run prior.sent afterSend with
      pending | ⟨k,beforeInstall,completed⟩
    · exact pending
    · exact (fresh (Or.inl ⟨e,rfl,rfl,k,beforeInstall.trans installBeforeJoin,completed⟩)).elim
  have fromSend := (earlier prior.connectSend (afterSend.trans installBeforeJoin)).upper (W.source e)
  rw [← sent_connect_advertises_level run prior.sent] at fromSend
  refine ⟨inputOwner,other,incoming.symm,pending,?_⟩
  intro a afterConnect toJoin
  rw [← owner]
  exact le_antisymm ((completedLevels_mono W toJoin _).trans prior.tagAtJoin.symm.le)
    (fromSend.trans (completedLevels_mono W afterConnect _))

/-- Two Initiate head services at the same node consume occurrences
in arrival order. Even though Connect and Report can be deferred,
the earlier Initiate's delivery label cannot reappear after service. -/
theorem InstallationOrigin.delivery_lt_of_same_receiver
    (run : r.IsExecution (network W.toLinks)) {j k}
    (first : InstallationOrigin W.toLinks r j) (second : InstallationOrigin W.toLinks r k)
    (earlier : j < k) (sameNode : W.target first.wire = W.target second.wire) :
    first.deliveredAt < second.deliveredAt := by
  have notPresent := installed_initiate_label_cannot_recur run first.handled first.head earlier
  have firstHead := first.head
  have secondHead := second.head
  rw [← sameNode] at secondHead
  have byFirst := (inbox_occurrence_label_is_delivery W.toLinks
    (firstHead ▸ List.mem_cons_self ..)).1
  rcases lt_trichotomy first.deliveredAt second.deliveredAt with ordered | same | reversed
  · exact ordered
  · exact (notPresent (by simp [inboxDeliveryLabels,secondHead,same])).elim
  · have pending := later_delivery_pending_after_initiate_head W.toLinks run reversed secondHead
      first.delivered rfl
    have finish : max (first.deliveredAt+1) (k+1) = k+1 :=
      max_eq_right (Nat.succ_le_succ (by omega))
    rw [finish] at pending
    exact (installed_initiate_label_cannot_recur run first.handled first.head
      (earlier.trans (Nat.lt_succ_self k)) pending).elim

/-- A repeated Initiate on the same directed wire also has strictly
ordered physical sends, by the wire's ordinal correspondence. -/
theorem InstallationOrigin.send_lt_of_same_wire
    (run : r.IsExecution (network W.toLinks)) {j k}
    (first : InstallationOrigin W.toLinks r j) (second : InstallationOrigin W.toLinks r k)
    (earlier : j < k) (sameWire : first.wire = second.wire) :
    first.sentAt < second.sentAt := by
  have deliveries := first.delivery_lt_of_same_receiver run second earlier (congrArg W.target sameWire)
  have linked := second.ordinal
  rw [← sameWire] at linked
  exact wire_occurrence_send_lt_of_receive_lt deliveries first.delivered first.ordinal linked

/-- With no actual level drop, a restart of an already installed rank
either repeats the same named core on another physical Initiate, or
the changed name exposes a prior exception to certified rank ancestry. -/
theorem IncidentConnectBeforeProbe.restart_reinstalls_core_or_exposes_rank_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e p n h l f}
    (prior : IncidentConnectBeforeProbe W r e p n h l f)
    (origin : TestSearchOrigin W.toLinks r (W.source p) n)
    (afterSend : prior.connectSend < origin.installation)
    (before : n < h)
    (owner : W.source e = W.source p)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ a < h, BoundaryCertificate W r a)
    (noDrop : ∀ a, prior.connectSend ≤ a → a ≤ origin.installation →
      (r.stateAt a (.inl (W.source p))).level ≤ (r.stateAt (a+1) (.inl (W.source p))).level) :
    origin.level = prior.tag ∧
      ∃ previousParent, W.source previousParent = W.source p ∧
        ∃ old : ParentInstallation W.toLinks r origin.installation previousParent,
          ((old.core = origin.core ∧
              ∃ first : InstallationOrigin W.toLinks r old.installation,
                ∃ second : InstallationOrigin W.toLinks r origin.installation,
                  first.wire = W.reverse previousParent ∧ second.wire = W.reverse origin.input ∧
                  first.sentAt ≠ second.sentAt ∧
                  (previousParent = origin.input → first.sentAt < second.sentAt)) ∨
            CoreRankOriginException W r (origin.installation+1) old.core prior.tag ∨
            CoreRankOriginException W r (origin.installation+1) origin.core prior.tag) := by
  obtain ⟨_,_,_,_,rank⟩ :=
    prior.restart_uses_other_completed_link run origin afterSend before owner fresh linked earlier
  have installBeforeJoin := origin.installationBeforeTest.trans before
  have postBeforeJoin : origin.installation+1 < h :=
    (show origin.installation+1 ≤ n from origin.installationBeforeTest).trans_lt before
  have sendTag := sent_connect_advertises_level run prior.sent
  rw [owner] at sendTag
  have lower {a : Nat} (afterConnect : prior.connectSend ≤ a) (upto : a ≤ origin.installation+1) :
      prior.tag ≤ (r.stateAt a (.inl (W.source p))).level := by
    induction afterConnect with
    | refl => exact sendTag.le
    | @step a beforeA ih =>
      have bound := Nat.le_of_lt_succ (Nat.lt_of_succ_le upto)
      exact (ih (Nat.le_trans bound (Nat.le_succ _))).trans (noDrop a beforeA bound)
  have currentLevel : (r.stateAt origin.installation (.inl (W.source p))).level = prior.tag := by
    have upper := (earlier origin.installation installBeforeJoin).upper (W.source p)
    rw [rank _ afterSend.le installBeforeJoin.le] at upper
    exact le_antisymm upper (lower afterSend.le (Nat.le_succ _))
  have post : r.stateAt (origin.installation+1) = origin.installedState := by
    simp only [Path.stateAt,origin.installed]
  have installedLevel : (r.stateAt (origin.installation+1) (.inl (W.source p))).level = origin.level := by
    rw [post,service_head_effect run.2 origin.installed origin.head,dispatch_initiate_sets_level]
  have installedCore : (r.stateAt (origin.installation+1) (.inl (W.source p))).core = some origin.core := by
    rw [post,service_head_effect run.2 origin.installed origin.head,dispatch_initiate_stores_core]
  have postRank := rank (origin.installation+1) (Nat.le_succ_of_le afterSend.le) postBeforeJoin.le
  have originTag : origin.level = prior.tag := by
    have upper := (earlier (origin.installation+1) postBeforeJoin).upper (W.source p)
    rw [postRank,installedLevel] at upper
    exact le_antisymm upper (installedLevel ▸ lower (Nat.le_succ_of_le afterSend.le) le_rfl)
  have positive := (sent_initiate_has_seed run origin.sent).positive_level_and_edge.1
  have named : ∃ core, (r.stateAt origin.installation (.inl (W.source p))).core = some core := by
    cases namedCore : (r.stateAt origin.installation (.inl (W.source p))).core with
    | none =>
      have zero := coreless_level_invariant.stateAt run origin.installation (W.source p) namedCore
      exact (Nat.ne_of_gt positive (originTag.trans (currentLevel.symm.trans zero))).elim
    | some core => exact ⟨core,rfl⟩
  obtain ⟨core, stored⟩ := named
  obtain ⟨j,_,u,previousParent,mode,tail,event,head,parent⟩ :=
    stored_core_parent_has_initiate run origin.installation stored
  have previousOwner : W.source previousParent = W.source p :=
    (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
  have parentAtOwner := show (r.stateAt origin.installation (.inl (W.source previousParent))).parent =
    some previousParent by rwa [previousOwner]
  obtain ⟨old⟩ := latest_parent_has_precise_initiate run parentAtOwner
  have oldCore := old.coreAtObservation
  rw [previousOwner] at oldCore
  refine ⟨originTag,previousParent,previousOwner,old,?_⟩
  by_cases same : old.core = origin.core
  · obtain ⟨s,lev,name,mode,rest,service,atHead⟩ := old.actual
    obtain ⟨first,wire₁⟩ := installation_has_origin_on_input_wire run service atHead
    obtain ⟨second,wire₂⟩ := installation_has_origin_on_input_wire run origin.installed origin.head
    have distinctSends : first.sentAt ≠ second.sentAt := by
      intro sameSend
      exact old.installedBeforeObservation.ne (first.same_send_same_service run second sameSend)
    refine Or.inl ⟨same,first,second,wire₁,wire₂,distinctSends,?_⟩
    intro sameParent
    exact first.send_lt_of_same_wire run second old.installedBeforeObservation
      (wire₁.trans ((congrArg W.reverse sameParent).trans wire₂.symm))
  · exact Or.inr (different_stored_cores_at_one_completed_rank_require_prior_exception run distinct onePort
      (Nat.le_succ _) le_rfl oldCore installedCore currentLevel (installedLevel.trans originTag) same
      (Reachable.refl _) postRank (forest.anti (branch_graph_mono W run.2 postBeforeJoin.le))
      (fun k beforePost => earlier k (beforePost.trans postBeforeJoin)))

/-- Two physical Initiates on the same wire come from different
ordered handler calls. Only one may be produced by a Connect on
that wire. At least one is an exact forward from a different port. -/
theorem repeated_initiate_on_wire_requires_forwarding
    (run : r.IsExecution (network W.toLinks)) {a b e x y m l f mode t u}
    (first : r.events.get? a = some (.send e (.initiate x y m),t))
    (second : r.events.get? b = some (.send e (.initiate l f mode),u))
    (ordered : a < b) :
    ∃ j k, j < a ∧ a < k ∧ k < b ∧
      ((∃ s p tail, r.events.get? j = some (.internal (W.source e) (),s) ∧ p ≠ e ∧
        (r.stateAt j (.inl (W.source e))).inbox = (p,.initiate x y m) :: tail ∧
        ∃ c < j, ∃ v, r.events.get? c = some (.send (W.reverse p) (.initiate x y m),v)) ∨
      (∃ s p tail, r.events.get? k = some (.internal (W.source e) (),s) ∧ p ≠ e ∧
        (r.stateAt k (.inl (W.source e))).inbox = (p,.initiate l f mode) :: tail ∧
        ∃ c < k, ∃ v, r.events.get? c = some (.send (W.reverse p) (.initiate l f mode),v))) := by
  obtain ⟨j,ja,s,event,window,left⟩ := sent_initiate_handler_cases run first
  obtain ⟨k,kb,v,event',window',right⟩ := sent_initiate_handler_cases run second
  have emptyOutbox {i h state} (actual : r.events.get? h = some (.internal i (),state)) :
      (r.stateAt h (.inl i)).outbox = [] := by
    have part : Participates (process W.toLinks i) (r.stateAt h (.inl i)) (.internal i ()) (state (.inl i)) :=
      (run.2 h _ state actual).2 (.inl i)
    have move : localStep W.toLinks i (r.stateAt h (.inl i)) (.internal i ()) (state (.inl i)) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    exact move.2.2.2.2.1
  have jaToK : a < k := by
    by_contra! ka
    rcases lt_trichotomy j k with jk | eq | kj
    · exact List.not_mem_nil (emptyOutbox event' ▸ window k jk ka)
    · subst k
      exact ordered.ne (initiate_sends_with_common_staging_are_equal run ja kb first second window window')
    · exact List.not_mem_nil (emptyOutbox event ▸ window' j kj (ja.trans ordered).le)
  have traceForward {stage p level core mode tail}
      (head : (r.stateAt stage (.inl (W.source e))).inbox = (p,.initiate level core mode) :: tail) :
      ∃ c < stage, ∃ state,
        r.events.get? c = some (.send (W.reverse p) (.initiate level core mode),state) := by
    obtain ⟨d,previous,_,_,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨c,cd,state,sent,_⟩ := receive_has_wire_occurrence run received
    exact ⟨c,cd.trans previous,state,sent⟩
  refine ⟨j,k,ja,jaToK,kb,?_⟩
  rcases left with ⟨_,p,tail,different,head⟩ | ⟨tag,tail,head,completed,_⟩
  · exact Or.inl ⟨s,p,tail,event,different,head,traceForward head⟩
  · rcases right with ⟨_,p,rest,different,atHead⟩ | ⟨tag',rest,atHead,completed',_⟩
    · exact Or.inr ⟨v,p,rest,event',different,atHead,traceForward atHead⟩
    · exact ((ja.trans jaToK).ne
        (completed_connect_index_unique run event head completed event' atHead completed')).elim



end DistributedAlgorithms.GHS.Protocol

