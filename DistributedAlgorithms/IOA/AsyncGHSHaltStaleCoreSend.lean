import DistributedAlgorithms.IOA.AsyncGHSHaltStalePeerOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- When `peer` installs `hi = (r.stateAt h (.inl i)).level` from `i` on
`W.reverse trace.parent` at `m < trace.localInstall.sentAt`, FIFO wire
matching traces that inbox head to an exact physical send `s < d < m` on
`trace.parent`. At `s`, either `i` already held installed level `hi`
before `trace.localInstall.sentAt`, or `i` staged a searching
`CoreAnnouncementAt W.toLinks r trace.parent a hi` at `a < s`. -/
theorem HaltReportTrace.stale_peer_rise_from_local_has_earlier_send_or_announcement
    (run : r.IsExecution (network W.toLinks))
    {i h m f mode tail} (trace : HaltReportTrace W r i h)
    (mLtLocal : m < trace.localInstall.sentAt)
    (mHead : (r.stateAt m (.inl (W.target trace.parent))).inbox =
      (W.reverse trace.parent,.initiate (r.stateAt h (.inl i)).level f mode) :: tail)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ s d, s < d ∧ d < m ∧ s < trace.localInstall.sentAt ∧
      ∃ v w,
        r.events.get? s = some (.send trace.parent
          (.initiate (r.stateAt h (.inl i)).level f mode),v) ∧
        r.events.get? d = some (.receive trace.parent
          (.initiate (r.stateAt h (.inl i)).level f mode),w) ∧
        WireOccurrenceMatch r trace.parent s d ∧
        ((r.stateAt s (.inl i)).level = (r.stateAt h (.inl i)).level ∨
          (∃ a < s, CoreAnnouncementAt W.toLinks r trace.parent a (r.stateAt h (.inl i)).level ∧
            (r.stateAt a (.inl i)).level = (r.stateAt s (.inl i)).level)) := by
  let hi := (r.stateAt h (.inl i)).level
  obtain ⟨d,dm,_,w,_,recv⟩ := inbox_head_occurrence_has_delivery W.toLinks run mHead
  rw [W.toLinks.reverse_reverse] at recv
  obtain ⟨s,sd,v,sent,ord⟩ := receive_has_wire_occurrence run recv
  have sLtM : s < m := sd.trans dm
  have sLtLocal : s < trace.localInstall.sentAt := sLtM.trans mLtLocal
  have sLtH : s < h := sLtLocal.trans
    (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  have upperS : (r.stateAt s (.inl i)).level ≤ hi := by
    have u1 := (earlier s sLtH).upper i
    have u2 := completedLevels_mono W (r := r) sLtH.le i
    omega
  refine ⟨s,d,sd,dm,sLtLocal,v,w,sent,recv,ord,?_⟩
  rcases Nat.lt_or_eq_of_le upperS with below | equal
  · have belowSrc : (r.stateAt s (.inl (W.source trace.parent))).level < hi := by
      rw [trace.owner]
      exact below
    obtain ⟨a,as,ann,sameLev,_⟩ := physical_higher_initiate_has_successor_handler run sent belowSrc
    rw [trace.owner] at sameLev
    exact Or.inr ⟨a,as,ann,sameLev⟩
  · exact Or.inl equal


end DistributedAlgorithms.GHS.Protocol

