import DistributedAlgorithms.IOA.AsyncGHSReportReturnPath
import DistributedAlgorithms.IOA.AsyncGHSQuiescentInbox

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A ready handler after a searching installation has physically
sent its own Report in that installation epoch. The handler's empty
outbox forces the staged Report to have drained. -/
theorem ParentInstallation.searching_epoch_has_prior_report_at_ready_handler
    (run : r.IsExecution (network G)) {k p t}
    (installed : ParentInstallation G r k p)
    (searching : installed.mode = .searching)
    (event : r.events.get? k = some (.internal (G.source p) (),t))
    (ready : (r.stateAt k (.inl (G.source p))).phase ≠ .searching) :
    ∃ a < k, installed.installation < a ∧ ∃ q value t, G.source q = G.source p ∧
      r.events.get? a = some (.send q (.report value),t) ∧
      ReportReturnPath G r (G.source p) a (G.source p) k := by
  let i := G.source p
  have part : Participates (process G i) (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run.2 k _ t event).2 (.inl i)
  have move : localStep G i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  have awake : (r.stateAt k (.inl i)).phase ≠ .asleep := by
    intro sleeping
    have noneHere := sleeping_core_invariant.stateAt run k i sleeping
    have named := installed.coreAtObservation
    rw [noneHere] at named
    cases named
  have settled : (r.stateAt k (.inl i)).phase = .settled := by
    cases mode : (r.stateAt k (.inl i)).phase
    · exact (awake mode).elim
    · exact (ready mode).elim
    · rfl
    · exact (move.2.2.1 mode).elim
  obtain ⟨u,_,_,_,_,installation,_⟩ := installed.actual
  have headAtInstall := (inbox_occurrences_erase G run i installed.installation).symm
  rw [installed.installedHead,searching,List.map_cons] at headAtInstall
  obtain ⟨b,jb,bk,e,value,queued⟩ := settled_search_epoch_stages_report run
    installation headAtInstall installed.epoch ⟨k,installed.installedBeforeObservation,le_rfl,settled⟩
  have empty := move.2.2.2.2.1
  have absent : (e,Packet.report value) ∉ (r.stateAt k (.inl i)).outbox :=
    fun present => List.not_mem_nil (empty ▸ present)
  obtain ⟨a,ba,ak,z,sent⟩ := outgoing_disappearance_has_send run bk queued absent
  have source := outbox_packet_at_source run queued
  have ja := jb.trans_le ba
  exact ⟨a,ak,ja,e,value,z,source,sent,
    .hold (.refl _ _) ak.le (fun h ah hk => installed.epoch h (ja.trans_le ah) hk)⟩


end DistributedAlgorithms.GHS.Protocol

