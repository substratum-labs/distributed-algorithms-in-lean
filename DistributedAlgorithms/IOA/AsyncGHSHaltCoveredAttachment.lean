import DistributedAlgorithms.IOA.AsyncGHSHaltLateExitRank
import DistributedAlgorithms.IOA.AsyncGHSSearchingAbsorbedSideCoverage
import DistributedAlgorithms.IOA.AsyncGHSWinningCountedReturns

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An exact absorption during a covered search accounts for every
still-crossing exit belonging to the donor's old component. If the
returned snapshot has no finite minimum, the exit is pending. -/
theorem ReportReturnPath.searching_absorption_exit_to_empty_snapshot_has_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {p e q b x m n j t core}
    (path : ReportReturnPath W.toLinks r (W.source p) b x m)
    (sent : r.events.get? b = some (.send p (.report none),t))
    (cert : CertifiedOverlapConnect W r e j) (owner : W.target e = W.source p)
    (active : (r.stateAt j (.inl (W.source p))).phase = .searching)
    (named : (r.stateAt j (.inl (W.source p))).core = some core)
    (lower : cert.tag < (r.stateAt j (.inl (W.source p))).level)
    (before : j < b) (steady : NoInstallation r (W.source p) (j+1) b)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (donor : (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q))
    (forest : (BranchGraph W (r.stateAt b)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) (observed : m ≤ n)
    (earlier : ∀ k < b, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q := by
  have sameOwner : W.source (W.reverse e) = W.source p := (W.source_reverse e).trans owner
  have event := cert.service
  have head := cert.head
  rw [owner] at event head
  have stillFresh : ¬ (CompletedJoinGraph W r j).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have donorSide : (CompletedJoinGraph W r j).Reachable (W.target (W.reverse e)) (W.source q) := by
    rwa [W.target_reverse]
  rcases path.absorbed_side_exit_has_contribution_or_pending run distinct onePort sent sameOwner
      event head active named lower before steady stillFresh donorSide forest linked observed
      (fun k kb => (earlier k kb).counts) (fun i k kb => (earlier k kb).origins i) crossing with
    pending | ⟨_,_,_,_,_,contribution⟩
  · exact pending
  · have bound := contribution.minimum_le run
    rw [empty] at bound
    simp [candidateWeight] at bound

/-- A searching boundary in the same installation epoch as a
physical Report precedes that send, which is already settled. -/
private theorem searching_precedes_epoch_report
    (run : r.IsExecution (network W.toLinks))
    {p b j t}
    (sent : r.events.get? b = some (.send p (.report none),t))
    (active : (r.stateAt j (.inl (W.source p))).phase = .searching)
    (steady : NoInstallation r (W.source p) b j) :
    j < b := by
  by_contra! after
  have settled := (sent_report_has_ready_minimum run sent).2.2.2.1
  have idle : (r.stateAt b (.inl (W.source p))).phase ≠ .searching := by simp [settled]
  exact nonsearching_persists_without_installation run after steady idle active

/-- A fresh strictly lower Connect at the halting node in its actual
searching epoch contributes the donor side to its own empty Report.
An exit of that donor cannot remain both unmarked and crossing. -/
theorem HaltReportTrace.local_searching_absorption_covers_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n e j q} (trace : HaltReportTrace W r i h)
    (localSearching : trace.localInstall.mode = .searching)
    (cert : CertifiedOverlapConnect W r e j)
    (owner : W.target e = i)
    (after : trace.localInstall.installation < j) (before : j < h)
    (active : (r.stateAt j (.inl i)).phase = .searching)
    (lower : cert.tag < (r.stateAt j (.inl i)).level)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (donor : (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) (observed : h ≤ n)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q := by
  obtain ⟨b,bh,ib,t,sent,path⟩ := trace.searching_epoch_sent_own_infinity_report run localSearching
  have receiver : W.target e = W.source trace.parent := owner.trans trace.owner.symm
  have act : (r.stateAt j (.inl (W.source trace.parent))).phase = .searching := by rwa [trace.owner]
  have below : cert.tag < (r.stateAt j (.inl (W.source trace.parent))).level := by rwa [trace.owner]
  have jb := searching_precedes_epoch_report run sent act
    (fun k bk kj => trace.localInstall.epoch k (ib.trans_le bk) (kj.trans before))
  have stable : NoInstallation r (W.source trace.parent) j h :=
    fun k jk kh => trace.localInstall.epoch k (after.trans_le jk) kh
  have named := (metadata_preserved_without_installation run before.le stable).1.symm.trans
    trace.localInstall.coreAtObservation
  have empty : (r.stateAt h (.inl (W.source trace.parent))).bestWeight = none := by
    rw [trace.owner]
    exact trace.noCandidate
  exact path.searching_absorption_exit_to_empty_snapshot_has_pending run distinct onePort sent
    cert receiver act named below jb (fun k start finish => stable k ((Nat.le_succ _).trans start)
      (finish.trans bh)) fresh donor (forest.anti (branch_graph_mono W run.2 bh.le))
    linked observed (fun k kb => earlier k (kb.trans bh)) empty crossing

/-- The peer's physical empty Report provides the same coverage for
a fresh absorption in its own immediately preceding searching epoch. -/
theorem HaltReportTrace.peer_searching_absorption_covers_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n e j q} (trace : HaltReportTrace W r i h)
    (cert : CertifiedOverlapConnect W r e j)
    (owner : W.target e = W.target trace.parent)
    (after : trace.peerInstall.installation < j) (before : j < trace.sendAt)
    (active : (r.stateAt j (.inl (W.target trace.parent))).phase = .searching)
    (lower : cert.tag < (r.stateAt j (.inl (W.target trace.parent))).level)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (donor : (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) (observed : h ≤ n)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (crossing : ¬ (CompletedJoinGraph W r n).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt n) q := by
  have bh := trace.sendBeforeDelivery.trans trace.beforeHalt
  have receiver : W.target e = W.source (W.reverse trace.parent) := by rwa [W.source_reverse]
  have stable : NoInstallation r (W.source (W.reverse trace.parent)) j trace.sendAt :=
    fun k jk kb => trace.peerInstall.epoch k (after.trans_le jk) kb
  have named := (metadata_preserved_without_installation run before.le stable).1.symm.trans
    trace.peerInstall.coreAtObservation
  have ready := (sent_report_has_ready_minimum run trace.sent).1
  have path : ReportReturnPath W.toLinks r (W.source (W.reverse trace.parent)) trace.sendAt
      (W.source (W.reverse trace.parent)) trace.sendAt := .refl _ _
  exact path.searching_absorption_exit_to_empty_snapshot_has_pending run distinct onePort trace.sent cert receiver
      (by rwa [W.source_reverse]) named (by rwa [W.source_reverse]) before
      (fun k start finish => stable k ((Nat.le_succ _).trans start) finish) fresh donor
      (forest.anti (branch_graph_mono W run.2 bh.le)) linked (bh.le.trans observed)
      (fun k kb => earlier k (kb.trans bh)) ready crossing


end DistributedAlgorithms.GHS.Protocol

