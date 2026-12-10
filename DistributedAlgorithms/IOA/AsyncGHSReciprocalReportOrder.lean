import DistributedAlgorithms.IOA.AsyncGHSPeerReportOrder
import DistributedAlgorithms.IOA.AsyncGHSReportEpochCollision

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]

/-- The peer's actual reciprocal announcement is physically sent
before its later Initiate installation, so before the Report sent
from that installation. If the Report is debited, a different local
parent was installed afterward. -/
theorem ReportDebitOccurrence.reciprocal_announcement_requires_later_parent
    {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {i n} (debit : ReportDebitOccurrence G r i n)
    (epoch : DebitRequestEpoch debit) {b l}
    (announcement : CoreAnnouncementAt G r (G.reverse debit.port) b l)
    (beforeInstall : b < epoch.installation) :
    ∃ a < epoch.installation, ∃ t,
      r.events.get? a = some (.send (G.reverse debit.port)
        (.initiate l (G.weight (G.reverse debit.port)) .searching),t) ∧
      ∃ j k q u v tail rest level core nextMode,
        a < j ∧ j < k ∧ k < n ∧ q ≠ debit.port ∧
        r.events.get? j = some (.internal i (),u) ∧
        (r.stateAt j (.inl i)).inbox =
          (debit.port,.initiate l (G.weight (G.reverse debit.port)) .searching) :: tail ∧
        r.events.get? k = some (.internal i (),v) ∧
        (r.stateAt k (.inl i)).inbox = (q,.initiate level core nextMode) :: rest ∧
        (r.stateAt n (.inl i)).parent = some q := by
  obtain ⟨remote,rest,after,atService,head,marked,ready,rank⟩ := announcement
  let wire := G.reverse debit.port
  let owner := G.source wire
  let input : State Port := {r.stateAt b (.inl owner) with inbox := rest}
  have effect : (after (.inl owner)).outbox =
      (wake (G.incident owner) G.weight input).outbox ++ [(wire,.initiate l (G.weight wire) .searching)] := by
    rw [service_head_effect run.2 atService head]
    change (receiveConnect (G.incident owner) G.weight input wire remote).outbox = _
    unfold receiveConnect
    dsimp only
    rw [ite_eq_right (Nat.not_lt_of_ge ready),ite_eq_right marked]
    unfold emit
    rw [rank]
  have queued : (wire,.initiate l (G.weight wire) .searching) ∈ (after (.inl owner)).outbox := by
    rw [effect]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  have start : r.stateAt (b+1) = after := by simp only [Path.stateAt,atService]
  have peer : G.target debit.port = owner := (G.source_reverse debit.port).symm
  have peerInstall := epoch.installationEvent
  rw [peer] at peerInstall
  have part : Participates (process G owner) (r.stateAt epoch.installation (.inl owner))
      (.internal owner ()) (epoch.installedState (.inl owner)) :=
    (run.2 epoch.installation _ _ peerInstall).2 (.inl owner)
  have move : localStep G owner (r.stateAt epoch.installation (.inl owner)) (.internal owner ())
      (epoch.installedState (.inl owner)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  obtain ⟨a,_,before,t,sent⟩ := outgoing_disappearance_has_send run beforeInstall
    (start.symm ▸ queued) (by simp [move.2.2.2.2.1])
  obtain ⟨_,j,k,q,u,v,tail,rest,level,core,mode,afterSend,_,dBefore,beforeChange,beforeDebit,different,
    firstService,firstHead,secondService,secondHead,parent⟩ :=
    debit.earlier_peer_initiate_requires_later_parent run sent (before.trans epoch.beforeReport)
  exact ⟨a,before,t,sent,j,k,q,u,v,tail,rest,level,core,mode,afterSend.trans dBefore,
    beforeChange,beforeDebit,different,firstService,firstHead,secondService,secondHead,parent⟩


end DistributedAlgorithms.GHS.Protocol

