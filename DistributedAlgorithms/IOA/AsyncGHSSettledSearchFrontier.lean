import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchCoverage
import DistributedAlgorithms.IOA.AsyncGHSQuiescentInbox

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An internal service while settled in the current searching epoch
requires that the Report staged when it settled has already sent. -/
theorem SearchingReportSnapshot.settled_service_has_earlier_report {p n root m h state}
    (snapshot : SearchingReportSnapshot W r p n root m)
    (run : r.IsExecution (network W.toLinks))
    (afterInstall : snapshot.installed.installation < h) (early : h < n)
    (completed : r.events.get? h = some (.internal (W.source p) (),state))
    (settled : (r.stateAt h (.inl (W.source p))).phase = .settled) :
    ∃ a < h, snapshot.installed.installation < a ∧
      ∃ q value t, W.source q = W.source p ∧
        r.events.get? a = some (.send q (.report value),t) := by
  obtain ⟨_,_,_,_,_,installation,_⟩ := snapshot.installed.actual
  have head := (inbox_occurrences_erase W.toLinks run (W.source p)
    snapshot.installed.installation).symm
  rw [snapshot.installed.installedHead,snapshot.searching,List.map_cons] at head
  obtain ⟨b,installB,bh,q,value,queued⟩ := settled_search_epoch_stages_report run (n := h) installation head
    (fun j aj jh => snapshot.installed.epoch j aj (jh.trans early))
    ⟨h,afterInstall,le_rfl,settled⟩
  let receiver := W.source p
  have part : Participates (process W.toLinks receiver) (r.stateAt h (.inl receiver))
      (.internal receiver ()) (state (.inl receiver)) :=
    (run.2 _ _ state completed).2 (.inl receiver)
  have move : localStep W.toLinks (W.source p)
      (r.stateAt h (.inl (W.source p)))
      (.internal (W.source p) ()) (state (.inl (W.source p))) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,receiver] using part
  have empty := move.2.2.2.2.1
  have drained : (q,Packet.report value) ∉
      (r.stateAt h (.inl (W.source p))).outbox :=
    fun member => List.not_mem_nil (empty ▸ member)
  obtain ⟨a,ba,ah,t,sent⟩ := outgoing_disappearance_has_send run bh queued drained
  exact ⟨a,ah,installB.trans_le ba,q,value,t,outbox_packet_at_source run queued,sent⟩

/-- If a local first completion happens while settled but before the
physical Report being traced, its empty outbox forces a distinct
earlier Report from the same searching installation. -/
theorem SearchReportFrontier.settled_receiver_has_earlier_report {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks))
    (early : front.completedAt < front.reportAt)
    (localComplete : JoinCompletedAt W.toLinks r (W.reverse front.nextPort) front.completedAt)
    (settled : (r.stateAt front.completedAt (.inl (W.source front.parent))).phase = .settled) :
    ∃ a < front.completedAt, front.snapshot.installed.installation < a ∧
      ∃ q value state, W.source q = W.source front.parent ∧
        r.events.get? a = some (.send q (.report value),state) := by
  obtain ⟨_,state,_,completed,connectHead,_⟩ := localComplete
  rw [W.target_reverse,front.owner] at completed
  rw [W.target_reverse,W.reverse_reverse,front.owner] at connectHead
  exact front.snapshot.settled_service_has_earlier_report run
    (front.installation_before_local_service connectHead) early completed settled

/-- A settled local frontier requires a repeated physical Report in
the very same searching installation, keeping the earlier send and
the first completion in their strict order. -/
theorem SearchReportFrontier.completion_cases_with_report {anchor leaf root m}
    (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) :
    front.reportAt < front.completedAt ∨
      JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∨
      (front.completedAt < front.reportAt ∧
        ∃ a < front.completedAt, front.snapshot.installed.installation < a ∧
          ∃ q value state, W.source q = W.source front.parent ∧
            r.events.get? a = some (.send q (.report value),state)) ∨
      ∃ level, CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level := by
  rcases front.completion_cases run with late | opposite | ⟨early,localComplete,settled⟩ | successor
  · exact Or.inl late
  · exact Or.inr (Or.inl opposite)
  · exact Or.inr (Or.inr (Or.inl
      ⟨early,front.settled_receiver_has_earlier_report run early localComplete settled⟩))
  · exact Or.inr (Or.inr (Or.inr successor))


end DistributedAlgorithms.GHS.Protocol

