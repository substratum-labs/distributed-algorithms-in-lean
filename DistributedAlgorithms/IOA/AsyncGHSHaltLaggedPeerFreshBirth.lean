import DistributedAlgorithms.IOA.AsyncGHSHaltLaggedPeer
import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag
import DistributedAlgorithms.IOA.AsyncGHSSuccessorParentChronology

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A peer's old tag cannot have been installed from the new core
wire before the fresh birth, under completed-link certification. -/
theorem HaltReportTrace.fresh_core_precedes_peer_installation_send
    {i h birth level}
    (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth level)
    (linked : InitiatesUseCompletedLinks W r h) :
    birth < trace.peerInstall.sentAt := by
  rcases lt_trichotomy trace.peerInstall.sentAt birth with early | equal | later
  · have ph := trace.peerInstall.sendBeforeInstallation.trans
      (trace.peerInstall.installedBeforeObservation.trans (trace.sendBeforeDelivery.trans trace.beforeHalt))
    have completed := linked _ ph _ _ _ _ _ trace.peerInstall.sent
    rw [W.toLinks.reverse_reverse] at completed
    exact (origin.fresh (completed_join_graph_mono W early.le completed)).elim
  · obtain ⟨_,_,_,event,_,_⟩ := origin.completed
    have sent := trace.peerInstall.sent
    rw [equal] at sent
    have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans event))
    cases conflict
  · exact later

/-- When a newer searching announcement coincides with a fresh
equal-rank birth and the peer Report has the immediately preceding
tag, that peer's installing Initiate was relayed from a different
port, unless unequal reciprocal announcements expose a level drop.
An ordinary direct absorption cannot supply the preceding tag. -/
theorem HaltReportTrace.fresh_birth_lagged_peer_uses_off_port_relay_or_drop
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h birth} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) birth
      (r.stateAt h (.inl i)).level)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    ∃ j < trace.peerInstall.sentAt, ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      (j < birth ∨
        (u (.inl i)).level < completedLevels W r (j+1) i) := by
  let p := trace.parent
  let tag := (r.stateAt trace.sendAt (.inl (W.target p))).level
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  have bornBefore := trace.fresh_core_precedes_peer_installation_send origin linked
  have sendH := trace.peerInstall.sendBeforeInstallation.trans
    (trace.peerInstall.installedBeforeObservation.trans (trace.sendBeforeDelivery.trans trace.beforeHalt))
  have sent : r.events.get? trace.peerInstall.sentAt =
      some (.send p (.initiate tag trace.peerInstall.core trace.peerInstall.mode),trace.peerInstall.sentState) := by
    have payload := trace.peerInstall.sent
    change r.events.get? trace.peerInstall.sentAt =
      some (.send (W.reverse (W.reverse p)) (.initiate
        (r.stateAt trace.sendAt (.inl (W.source (W.reverse p)))).level
        trace.peerInstall.core trace.peerInstall.mode),trace.peerInstall.sentState) at payload
    rw [W.toLinks.reverse_reverse,W.source_reverse] at payload
    exact payload
  obtain ⟨j,ja,u,event,queued,forward | ⟨k,tail,head,done,absorbs | higher⟩⟩ :=
    sent_initiate_handler_cases run sent
  · obtain ⟨_,q,tail,other,head⟩ := forward
    have postLevel : (u (.inl (W.source p))).level = tag := by
      rw [service_head_effect run.2 event head]
      exact dispatch_initiate_sets_level ..
    have late : birth < j ∨ j = birth ∨ j < birth := by omega
    rw [trace.owner] at event head postLevel
    refine Or.inr ⟨j,ja,q,u,tail,other,event,head,?_⟩
    rcases late with after | equal | before
    · have lower := (completedLevels_mono W (r := r) (Nat.succ_le_succ after.le) (W.source p))
      have atBirth := origin.rank_at_source
      change completedLevels W r (birth+1) (W.source trace.parent) = _ at atBirth
      change completedLevels W r (birth+1) (W.source trace.parent) ≤
        completedLevels W r (j+1) (W.source trace.parent) at lower
      rw [trace.owner] at lower atBirth
      rw [atBirth,successor] at lower
      right
      rw [postLevel]
      exact (Nat.lt_succ_self tag).trans_le lower
    · obtain ⟨_,_,_,born,_,_⟩ := origin.completed
      rw [equal] at event
      have same := (PointToPoint.Action.internal.inj
        (congrArg Prod.fst (Option.some.inj (event.symm.trans born)))).1
      have adjacent := (W.adjacent_iff (W.source trace.parent) (W.target trace.parent)).mpr
        ⟨trace.parent,rfl,rfl⟩
      exact (adjacent.ne (trace.owner.trans same)).elim
    · exact Or.inl before
  · have completion : JoinCompletedAt W.toLinks r (W.reverse p) j :=
      ⟨k,by simpa only [W.toLinks.target_reverse,W.toLinks.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source p) p k j from ⟨u,tail,event,head,done⟩)⟩
    have after : birth < j := by
      rcases lt_trichotomy j birth with before | same | after
      · exact (origin.fresh (Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,j,before,completion⟩)).elim
      · have reversed : W.reverse p = p := completed_join_event_unique (same ▸ completion) origin.completed
        have adjacent := (W.adjacent_iff (W.source p) (W.target p)).mpr ⟨p,rfl,rfl⟩
        exact (adjacent.ne (((congrArg W.source reversed).symm).trans (W.source_reverse p))).elim
      · exact after
    obtain ⟨d,dj,_,v,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
    obtain ⟨a,ad,w,connect,_⟩ := receive_has_wire_occurrence run received
    have jh := ja.trans sendH
    obtain ⟨_,_,_,logicalTag⟩ := reciprocal_send_tag_at_first_completion run distinct onePort
      connect (ad.trans dj) origin.completed after origin.fresh
      (forest.anti (branch_graph_mono W run.2 jh.le)) (fun rj hj => earlier rj (hj.trans jh))
    have oldTag : k = tag := by
      have newRank := origin.successor.trans (congrArg (· + 1) origin.equalBelow)
      rw [logicalTag] at newRank
      exact Nat.succ.inj (newRank.symm.trans successor)
    let rest := {r.stateAt j (.inl (W.source p)) with inbox := tail}
    have sameWake := wake_keeps_level_of_sleep_zero (ports := W.incident (W.source p)) (w := W.weight)
      (s := rest) (fun sleep => coreless_level_invariant.stateAt run j _
        (sleeping_core_invariant.stateAt run j _ sleep))
    have stable : NoInstallation r (W.source p) j trace.peerInstall.sentAt := by
      intro s js sa t q l f mode other atEvent atHead
      rcases js.eq_or_lt with same | later
      · subst s
        have conflict := congrArg Prod.snd (List.cons.inj (head.symm.trans atHead)).1
        cases conflict
      · have part : Participates (process W.toLinks (W.source p)) (r.stateAt s (.inl (W.source p)))
            (.internal (W.source p) ()) (t (.inl (W.source p))) :=
          (run.2 s _ t atEvent).2 (.inl (W.source p))
        have move : localStep W.toLinks (W.source p) (r.stateAt s (.inl (W.source p)))
            (.internal (W.source p) ()) (t (.inl (W.source p))) := by
          simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
        exact List.not_mem_nil (move.2.2.2.2.1 ▸ queued s later sa.le)
    have keep := (metadata_preserved_without_installation run ja.le stable).2.1
    have impossible := absorbs.1
    change k < (wake (W.incident (W.source p)) W.weight rest).level at impossible
    rw [sameWake,← keep,← absorbs.2,oldTag] at impossible
    exact (Nat.lt_irrefl _ impossible).elim
  · have high : (r.stateAt trace.peerInstall.sentAt (.inl (W.source p))).level < tag := by
      rw [higher.2.1]
      exact Nat.lt_succ_self _
    obtain ⟨a,aa,opposite,_,_⟩ := physical_higher_initiate_has_successor_handler run sent high
    exact Or.inl (unequal_reciprocal_announcements_require_level_drop W run distinct onePort
      opposite announcement (aa.trans sendH) (bornBefore.trans sendH)
      (Nat.ne_of_lt (show tag < (r.stateAt h (.inl i)).level by rw [successor]; exact Nat.lt_succ_self _)) forest linked)


end DistributedAlgorithms.GHS.Protocol

