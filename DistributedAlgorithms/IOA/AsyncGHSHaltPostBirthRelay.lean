import DistributedAlgorithms.IOA.AsyncGHSHaltPeerBirthClassification
import DistributedAlgorithms.IOA.AsyncGHSInitiateRankTimeline

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A post-birth off-port relay at the halted endpoint carrying the
peer's lagged tag either traces to a neighbor that was already behind
its completed rank at its exact FIFO send, or was physically sent
strictly before the core birth from a neighbor strictly on the halted
endpoint's side of the birth cut. -/
theorem HaltReportTrace.postbirth_peer_relay_has_sender_lag_or_prebirth_send
    (run : r.IsExecution (network W.toLinks))
    {i h birth k q tail} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (birthBefore : birth < k)
    (kBefore : k < trace.peerInstall.sentAt)
    (head : (r.stateAt k (.inl i)).inbox = (q,.initiate
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
      trace.peerInstall.core trace.peerInstall.mode) :: tail)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ m < h, BoundaryCertificate W r m) :
    ∃ s d, s < d ∧ d < k ∧
      ∃ v w labels,
        inboxOccurrences W.toLinks r i k =
          (d,q,.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode) :: labels ∧
        r.events.get? s = some (.send (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),v) ∧
        r.events.get? d = some (.receive (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),w) ∧
        WireOccurrenceMatch r (W.reverse q) s d ∧
        (((r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
            completedLevels W r s (W.target q) ∧
          (r.stateAt s (.inl (W.target q))).level <
            completedLevels W r s (W.target q)) ∨
          (s < birth ∧
            (CompletedJoinGraph W r birth).Reachable i (W.target q) ∧
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q))) := by
  let lo := (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
  have sendH := trace.peerInstall.sendBeforeInstallation.trans
    (trace.peerInstall.installedBeforeObservation.trans (trace.sendBeforeDelivery.trans trace.beforeHalt))
  have kh : k < h := kBefore.trans sendH
  have linkedK : InitiatesUseCompletedLinks W r k := fun m mk =>
    (earlier m (mk.trans kh)).completedInitiate
  have rankBirthSucc : completedLevels W r (birth+1) i = lo + 1 := by
    have atSource := origin.rank_at_source
    rw [trace.owner,successor] at atSource
    exact atSource
  have rankBirth : completedLevels W r birth i = lo := by
    have succEq := origin.successor
    rw [trace.owner,successor] at succEq
    omega
  have obsolete : lo < completedLevels W r k i := by
    have mono := completedLevels_mono W (r := r) (Nat.succ_le_of_lt birthBefore) i
    rw [rankBirthSucc] at mono
    omega
  obtain ⟨s,d,sd,dk,v,w,labels,labeled,sent,recv,ord,senderLag | ⟨b,sb,bk,bLe,bGt,_⟩⟩ :=
    stale_initiate_has_send_lag_or_completed_rank_crossing run head linkedK obsolete
  · exact ⟨s,d,sd,dk,v,w,labels,labeled,sent,recv,ord,Or.inl senderLag⟩
  · have bEqBirth : b = birth := by
      rcases lt_trichotomy b birth with early | equal | later
      · have mono := completedLevels_mono W (r := r) (show b + 1 ≤ birth from early) i
        rw [rankBirth] at mono
        omega
      · exact equal
      · have mono := completedLevels_mono W (r := r) (show birth + 1 ≤ b from later) i
        rw [rankBirthSucc] at mono
        omega
    subst b
    have sLtBirth : s < birth := sb
    have ownerQ : W.source q = i :=
      (inbox_packet_has_receive run k (head ▸ List.mem_cons_self ..)).1
    have linkAtS := linkedK s (sd.trans dk) (W.reverse q) lo
      trace.peerInstall.core trace.peerInstall.mode v sent
    rw [W.source_reverse,W.target_reverse,ownerQ] at linkAtS
    have reachBirth : (CompletedJoinGraph W r birth).Reachable i (W.target q) :=
      linkAtS.symm.reachable.mono (completed_join_graph_mono W sLtBirth.le)
    have forestBirth : (BranchGraph W (r.stateAt birth)).IsAcyclic :=
      forest.anti (branch_graph_mono W run.2 (birthBefore.trans kh).le)
    have separates := first_completed_join_connects_distinct_components W run
      origin.completed origin.fresh forestBirth
    rw [trace.owner] at separates
    have notPeer : ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q) :=
      fun fromPeer => separates (reachBirth.trans fromPeer.symm)
    exact ⟨s,d,sd,dk,v,w,labels,labeled,sent,recv,ord,Or.inr ⟨sLtBirth,reachBirth,notPeer⟩⟩


end DistributedAlgorithms.GHS.Protocol

