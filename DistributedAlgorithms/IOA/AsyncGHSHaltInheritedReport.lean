import DistributedAlgorithms.IOA.AsyncGHSSettledDebitWindow
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness
import DistributedAlgorithms.IOA.AsyncGHSHaltQuietCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- An empty Report after a settled installation with no inherited Test
requires an empty reply to a physical counted request from before that
installation. Its debit survives through the sending snapshot. -/
theorem ParentInstallation.empty_settled_report_has_inherited_reply
    (run : r.IsExecution (network G)) {n e t}
    (installed : ParentInstallation G r n e) (settled : installed.mode = .settled)
    (noProbe : (r.stateAt installed.installation (.inl (G.source e))).testing = none)
    (sent : r.events.get? n = some (.send e (.report none),t))
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ i k, k < n → ChildReportDebit r i k → Nonempty (CountedDebitOrigin G r i k)) :
    ∃ k, installed.installation < k ∧ k < n ∧
      ∃ origin : CountedDebitOrigin G r (G.source e) k,
        origin.epoch.requestSend < installed.installation ∧ origin.debit.value = none ∧
        ReportReturnPath G r (G.target origin.debit.port) origin.debit.sentAt (G.source e) n := by
  classical
  have inherited := (installed.settled_report_inherits_work run settled sent counts origins).resolve_left
    (fun live => live noProbe)
  obtain ⟨_,_,_,_,_,atInstall,_⟩ := installed.actual
  have head := (inbox_occurrences_erase G run (G.source e) installed.installation).symm
  rw [installed.installedHead,settled,List.map_cons] at head
  have positive (k : Nat) (kn : k < n) (debit : ChildReportDebit r (G.source e) k) :=
    counted_origins_exclude_zero_debit run (fun j jk => counts j (jk.trans kn))
      (fun actor j jk => origins actor j (jk.trans_lt kn)) debit
  have spent := settled_physical_report_spends_inherited_count run atInstall head
    installed.installedBeforeObservation installed.epoch sent positive
  obtain ⟨k,member⟩ := Finset.card_pos.mp (spent.symm ▸ inherited)
  simp only [childDebitsBetween,Finset.mem_filter,Finset.mem_Ico] at member
  obtain ⟨⟨past,kn⟩,debit⟩ := member
  obtain ⟨origin⟩ := origins _ k kn debit
  have oldRequest : origin.epoch.requestSend < installed.installation := by
    by_contra! later
    exact settled_epoch_has_no_counted_send run atInstall head installed.epoch
      later (origin.before.trans kn) origin.counted
  have stable : NoInstallation r (G.source e) (k+1) n :=
    fun j kj jn => installed.epoch j (past.trans ((Nat.le_succ _).trans kj)) jn
  have empty : origin.debit.value = none := by
    cases value : origin.debit.value with
    | none => rfl
    | some w =>
      have raw := (inbox_occurrences_erase G run (G.source e) k).symm
      rw [origin.debit.head,List.map_cons,value] at raw
      have combined := (serviced_nonparent_report_minimum run.2 origin.debit.serviceEvent
        raw origin.debit.nonparent).2
      have localBound : candidateWeight (r.stateAt (k+1) (.inl (G.source e))).bestWeight ≤
          candidateWeight (some w) := by
        simp only [Path.stateAt,origin.debit.serviceEvent,combined]
        exact min_le_right _ _
      have bound := (local_minimum_persists_without_installation run.2 kn stable).trans localBound
      rw [(sent_report_has_ready_minimum run sent).1] at bound
      simp [candidateWeight] at bound
  exact ⟨k,past,kn,origin,oldRequest,empty,.debit origin.debit (.refl _ _) kn stable⟩

/-- Descending through physical child replies stops at a sender whose
actual latest installation began a search or inherited a live Test. -/
theorem empty_report_has_search_ancestor
    (run : r.IsExecution (network W.toLinks)) {n e t}
    (sent : r.events.get? n = some (.send e (.report none),t))
    (earlier : ∀ k < n, BoundaryCertificate W r k) :
    ∃ a p u, r.events.get? a = some (.send p (.report none),u) ∧
      ∃ installed : ParentInstallation W.toLinks r a p,
        (installed.mode = .searching ∨ (installed.mode = .settled ∧
          ∃ probe, (r.stateAt installed.installation (.inl (W.source p))).testing = some probe)) ∧
        ReportReturnPath W.toLinks r (W.source p) a (W.source e) n := by
  induction n using Nat.strong_induction_on generalizing e t with
  | ind n ih =>
    obtain ⟨installed⟩ := latest_parent_has_precise_initiate run (sent_report_uses_parent run sent)
    cases mode : installed.mode with
    | searching => exact ⟨n,e,t,sent,installed,.inl mode,.refl _ _⟩
    | settled =>
      cases probe : (r.stateAt installed.installation (.inl (W.source e))).testing with
      | some p => exact ⟨n,e,t,sent,installed,.inr ⟨mode,p,probe⟩,.refl _ _⟩
      | none =>
        obtain ⟨k,_,kn,origin,_,empty,path⟩ := installed.empty_settled_report_has_inherited_reply
          run mode probe sent (fun j jn => (earlier j jn).counts)
          (fun i j jn => (earlier j jn).origins i)
        have old := origin.debit.sendBeforeDelivery.trans (origin.debit.deliveryBeforeService.trans kn)
        have reply := origin.debit.sendEvent
        rw [empty] at reply
        obtain ⟨a,p,u,physical,epoch,coverage,lead⟩ := ih _ old reply
          (fun j ja => earlier j (ja.trans old))
        rw [W.toLinks.source_reverse] at lead
        exact ⟨a,p,u,physical,epoch,coverage,lead.trans path⟩

/-- Even the parent Report consumed at halt has a physical return
path from a searching sender or a sender with an inherited probe. -/
theorem HaltReportTrace.peer_report_has_search_ancestor
    (run : r.IsExecution (network W.toLinks)) {i h}
    (trace : HaltReportTrace W r i h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ a p u, r.events.get? a = some (.send p (.report none),u) ∧
      ∃ installed : ParentInstallation W.toLinks r a p,
        (installed.mode = .searching ∨ (installed.mode = .settled ∧
          ∃ probe, (r.stateAt installed.installation (.inl (W.source p))).testing = some probe)) ∧
        ReportReturnPath W.toLinks r (W.source p) a (W.target trace.parent) trace.sendAt := by
  obtain ⟨a,p,u,sent,installed,coverage,path⟩ := empty_report_has_search_ancestor
    run trace.sent (fun k prior => earlier k (prior.trans (trace.sendBeforeDelivery.trans trace.beforeHalt)))
  rw [W.toLinks.source_reverse] at path
  exact ⟨a,p,u,sent,installed,coverage,path⟩

/-- An exit owned by a witnessed search ancestor stays pending if it
still crosses the completed graph at halt. The covered owner is
identified by the actual Report path, not by a current parent edge. -/
theorem HaltReportTrace.peer_report_has_pending_exits_at_search_ancestor
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {i h}
    (trace : HaltReportTrace W r i h)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ a p u, r.events.get? a = some (.send p (.report none),u) ∧
      ReportReturnPath W.toLinks r (W.source p) a (W.target trace.parent) trace.sendAt ∧
      ∀ q, W.source q = W.source p →
        ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) →
        PendingJoin W.toLinks (r.stateAt h) q := by
  obtain ⟨a,p,u,sent,installed,coverage,path⟩ :=
    trace.peer_report_has_search_ancestor run earlier
  refine ⟨a,p,u,sent,path,?_⟩
  intro q owner crossing
  have observed := (trace.sendBeforeDelivery.trans trace.beforeHalt).le
  have snapshot := sent_report_has_ready_minimum run trace.sent
  rw [W.toLinks.source_reverse] at snapshot
  rcases coverage with searching | ⟨settled,_,inherited⟩
  · exact path.searching_exit_to_empty_snapshot_requires_pending run distinct sent installed
      searching owner observed snapshot.1 linked crossing
  · rcases outgoing_completed_port_basic_or_pending W run distinct linked crossing with basic | pending
    · have earlierBasic : (r.stateAt a (.inl (W.source p))).status q = .basic := by
        rw [owner] at basic
        by_contra old
        exact nonbasic_persists run.2 (path.ordered.trans observed) old basic
      have ready := (sent_report_has_ready_minimum run sent).2.2.1
      obtain ⟨_,_,_,_,_,contribution⟩ :=
        installed.settled_with_inherited_probe_covers_basic run settled inherited ready owner earlierBasic
      have bound := (path.contribution run contribution).minimum_le run
      rw [snapshot.1] at bound
      simp [candidateWeight] at bound
    · exact pending


end DistributedAlgorithms.GHS.Protocol

