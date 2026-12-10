import DistributedAlgorithms.IOA.AsyncGHSHaltAlignedSpanning
import DistributedAlgorithms.IOA.AsyncGHSReplyStagingOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem internal_outbox_is_empty
    (run : r.IsExecution (network W.toLinks)) {i j t}
    (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have move : localStep W.toLinks i (r.stateAt j (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact move.2.2.2.2.1

/-- A higher advertised Initiate identifies its exact successor
handler and the unchanged sender tag between staging and send. -/
theorem physical_higher_initiate_has_successor_handler
    (run : r.IsExecution (network W.toLinks)) {a e tag name mode t}
    (sent : r.events.get? a = some (.send e (.initiate tag name mode),t))
    (higher : (r.stateAt a (.inl (W.source e))).level < tag) :
    ∃ j < a, CoreAnnouncementAt W.toLinks r e j tag ∧
      (r.stateAt j (.inl (W.source e))).level = (r.stateAt a (.inl (W.source e))).level ∧
      (∀ k, j < k → k ≤ a →
        (e,Packet.initiate tag name mode) ∈ (r.stateAt k (.inl (W.source e))).outbox) := by
  obtain ⟨j,ja,u,event,queued,forward | ⟨k,tail,head,done,absorb | successor⟩⟩ :=
    sent_initiate_handler_cases run sent
  · exact (higher.ne forward.1.symm).elim
  · exact (higher.ne absorb.2.symm).elim
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have steady : NoInstallation r (W.source e) (j+1) a := by
    intro s js sa state p l f mode tail event head
    exact List.not_mem_nil (internal_outbox_is_empty run event ▸ queued s js sa.le)
  have kept := (metadata_preserved_without_installation run ja steady).2.1
  rw [post] at kept
  let prior := {r.stateAt j (.inl (W.source e)) with inbox := tail}
  have sameWake := wake_keeps_level_of_sleep_zero (ports := W.incident (W.source e)) (w := W.weight)
    (s := prior) (fun sleep => coreless_level_invariant.stateAt run j _
      (sleeping_core_invariant.stateAt run j _ sleep))
  have afterStage : (u (.inl (W.source e))).level = (r.stateAt j (.inl (W.source e))).level := by
    rw [service_head_effect run.2 event head]
    have guard := Nat.not_lt_of_ge successor.1
    have marked := done.resolve_left guard
    change (receiveConnect (W.incident (W.source e)) W.weight prior e k).level = _
    unfold receiveConnect
    rw [ite_eq_right guard,ite_eq_right marked]
    exact sameWake
  have same := (kept.trans afterStage).symm
  have marked := done.resolve_left (Nat.not_lt_of_ge successor.1)
  exact ⟨j,ja,⟨k,tail,u,event,head,marked,successor.1,
    successor.2.1.trans (congrArg (· + 1) (same.symm.trans sameWake.symm))⟩,same,queued⟩

/-- The physical comparison history when the peer's empty Report
advertises an older installed rank. -/
def HaltReportTrace.HasPeerTagHistory {i h} (trace : HaltReportTrace W r i h) : Prop :=
    (trace.sendAt < trace.localInstall.sentAt ∧ ∃ j, trace.delivery < j ∧ j < trace.localInstall.installation ∧
      ∃ old : ParentInstallation W.toLinks r j trace.parent,
        old.mode = .searching ∧ old.installation < trace.localInstall.installation) ∨
    LevelDropsBetween r (W.target trace.parent) trace.localInstall.sentAt trace.sendAt ∨
    (trace.localInstall.sentAt < trace.sendAt ∧
      trace.localInstall.mode = .searching ∧ trace.localInstall.core = W.weight trace.parent ∧
      (r.stateAt h (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1 ∧
      ∃ j < trace.localInstall.sentAt,
        CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) j (r.stateAt h (.inl i)).level ∧
        (r.stateAt j (.inl (W.target trace.parent))).level =
          (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level)

/-- If the halt compares two unequal tags with the peer behind, the
empty peer Report is stale and crossed a same-port reinstallation,
or its sender dropped level after the local Initiate, or that
Initiate is the one-level searching successor of the peer's tag. -/
theorem HaltReportTrace.lagged_peer_has_stale_report_drop_or_successor
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level) :
    trace.HasPeerTagHistory := by
  rcases lt_trichotomy trace.sendAt trace.localInstall.sentAt with older | equal | newer
  · exact Or.inl ⟨older,trace.stale_report_requires_same_port_reinstallation run older⟩
  · have sent := trace.localInstall.sent
    rw [← equal] at sent
    have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans trace.sent))
    have payload := (PointToPoint.Action.send.inj conflict).2
    cases payload
  by_cases drop : LevelDropsBetween r (W.target trace.parent) trace.localInstall.sentAt trace.sendAt
  · exact Or.inr (Or.inl drop)
  have monotone {a b} (order : a ≤ b)
      (stable : ¬ LevelDropsBetween r (W.target trace.parent) a b) :
      (r.stateAt a (.inl (W.target trace.parent))).level ≤
        (r.stateAt b (.inl (W.target trace.parent))).level := by
    induction order with
    | refl => exact le_rfl
    | @step k before ih =>
      have earlier := ih (fun ⟨j,first,last,down⟩ =>
        stable ⟨j,first,last.trans (Nat.lt_succ_self _),down⟩)
      exact earlier.trans (Nat.le_of_not_gt (fun down =>
        stable ⟨k,before,Nat.lt_succ_self _,down⟩))
  have ordered := monotone newer.le drop
  have payload := sent_initiate_advertises_current_tag_or_successor run trace.localInstall.sent
  dsimp only at payload
  rw [trace.owner,W.source_reverse,W.toLinks.weight_reverse] at payload
  rcases payload with ⟨_,same⟩ | ⟨tag,name,searching⟩
  · exact (lower.not_ge (same.symm.trans_le ordered)).elim
  · have same : (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level := by omega
    have raised : (r.stateAt trace.localInstall.sentAt (.inl (W.source (W.reverse trace.parent)))).level <
        (r.stateAt h (.inl (W.source trace.parent))).level := by
      rw [W.source_reverse,trace.owner,tag]
      exact Nat.lt_succ_self _
    obtain ⟨j,ja,actual,rank,_⟩ := physical_higher_initiate_has_successor_handler run trace.localInstall.sent raised
    rw [trace.owner] at actual
    rw [W.source_reverse] at rank
    exact Or.inr (Or.inr ⟨newer,searching,name,
      tag.trans (congrArg (· + 1) same),j,ja,actual,rank.trans same⟩)

/-- A physical Report cannot overtake a successor already staged at
its own sender. The announcement consumes Connect and cannot stage a
Report itself. The earlier and later handlers also cannot share a
nonempty outbox. -/
theorem CoreAnnouncementAt.report_before_successor_send_precedes_staging
    (run : r.IsExecution (network W.toLinks))
    {p j a b level name mode value t}
    (announcement : CoreAnnouncementAt W.toLinks r p j level)
    (queued : ∀ k, j < k → k ≤ a →
      (p,Packet.initiate level name mode) ∈ (r.stateAt k (.inl (W.source p))).outbox)
    (report : r.events.get? b = some (.send p (.report value),t))
    (before : b < a) :
    b < j := by
  obtain ⟨tag,tail,z,announcementEvent,announcementHead,_,_,_⟩ := announcement
  obtain ⟨s,sb,u,q,packet,rest,reportStage,reportHead,trigger,staged⟩ :=
    sent_report_has_actual_staging_window run report
  rcases lt_trichotomy b j with earlier | rfl | later
  · exact earlier
  · have conflict := congrArg Prod.fst (Option.some.inj (report.symm.trans announcementEvent))
    cases conflict
  rcases lt_trichotomy s j with old | rfl | after
  · exact (List.not_mem_nil (internal_outbox_is_empty run announcementEvent ▸ staged j old later.le)).elim
  · have message : packet = Packet.connect tag :=
      congrArg Prod.snd (List.cons.inj (reportHead.symm.trans announcementHead)).1
    rw [message] at trigger
    exact trigger.elim
  · exact (List.not_mem_nil (internal_outbox_is_empty run reportStage ▸ queued s after
      (sb.trans before).le)).elim

/-- A stale empty Report cannot precede a physical higher Initiate
from a fresh core announcement on the same link. Its sender already
had the reciprocal parent installed, so the link was complete before
that successor was staged. -/
theorem HaltReportTrace.stale_peer_report_precludes_fresh_successor
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (higher : (r.stateAt trace.localInstall.sentAt (.inl (W.source (W.reverse trace.parent)))).level <
      (r.stateAt h (.inl (W.source trace.parent))).level)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ j < trace.localInstall.sentAt,
      CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) j
        (r.stateAt h (.inl (W.source trace.parent))).level ∧
      trace.sendAt < j ∧
      (CompletedJoinGraph W r j).Adj (W.source trace.parent) (W.target trace.parent) := by
  obtain ⟨j,ja,actual,_,queued⟩ :=
    physical_higher_initiate_has_successor_handler run trace.localInstall.sent higher
  have before := actual.report_before_successor_send_precedes_staging run queued trace.sent older
  have peerLink := trace.peerInstall.completed_parent_link
    (fun k kb => linked k (kb.trans (trace.sendBeforeDelivery.trans trace.beforeHalt)))
  have present := completed_join_graph_mono W
    (trace.peerInstall.installedBeforeObservation.le.trans before.le) peerLink
  rw [W.source_reverse,W.target_reverse] at present
  exact ⟨j,ja,actual,before,present.symm⟩


end DistributedAlgorithms.GHS.Protocol

