import DistributedAlgorithms.IOA.AsyncGHSSettledSearchFrontier
import DistributedAlgorithms.IOA.AsyncGHSReportBalance
import DistributedAlgorithms.IOA.AsyncGHSSettledSnapshotCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A witnessed zero-counter debit contradicts exact counted
origins and probe accounting on its prefix. -/
private theorem ReportDebitOccurrence.zero_contradicts_counted_origins {i j}
    (debit : ReportDebitOccurrence G r i j) (run : r.IsExecution (network G))
    (zero : (r.stateAt j (.inl i)).reportsDue = 0)
    (counts : ∀ k < j, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k ≤ j → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k)) : False := by
  have head := (inbox_occurrences_erase G run i j).symm
  rw [debit.head,List.map_cons] at head
  have actual : ChildReportDebit r i j :=
    ⟨debit.port,debit.value,debit.serviceState,_,debit.serviceEvent,head,debit.nonparent⟩
  exact (Nat.ne_of_gt (counted_origins_exclude_zero_debit run counts origins actual)) zero

/-- No second physical Report can be sent in the same installation
epoch while probe accounting and counted origins hold on the prefix. -/
theorem no_second_report_without_installation (run : r.IsExecution (network G))
    {a b p q v w s t} (first : r.events.get? a = some (.send p (.report v),s))
    (second : r.events.get? b = some (.send q (.report w),t))
    (owner : G.source q = G.source p) (earlier : a < b)
    (stable : NoInstallation r (G.source p) (a+1) b)
    (counts : ∀ k < b, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k < b → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k)) : False := by
  obtain ⟨j,_,jb,zero,_,⟨debit⟩⟩ := repeated_report_without_installation_requires_zero_debit
    run first second earlier owner (fun k _ kb => counts k kb) stable
  exact debit.zero_contradicts_counted_origins run zero
    (fun k kj => counts k (kj.trans jb))
    (fun actor k kj => origins actor k (kj.trans_lt jb))

/-- A local handler strictly between a searching installation and
its physical Report is still searching when the prefix is accounted. -/
theorem SearchingReportSnapshot.local_service_is_searching
    {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}
    {p n root m h state} (snapshot : SearchingReportSnapshot W r p n root m)
    (run : r.IsExecution (network W.toLinks))
    (afterInstall : snapshot.installed.installation < h) (early : h < n)
    (event : r.events.get? h = some (.internal (W.source p) (),state))
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k)) :
    (r.stateAt h (.inl (W.source p))).phase = .searching ∧
      (r.stateAt h (.inl (W.source p))).core = some snapshot.installed.core ∧
      (r.stateAt h (.inl (W.source p))).level = (r.stateAt n (.inl (W.source p))).level := by
  have preserved := metadata_preserved_without_installation run early.le
    (fun j hj jn => snapshot.installed.epoch j (afterInstall.trans_le hj) jn)
  have named := preserved.1.symm.trans snapshot.installed.coreAtObservation
  refine ⟨?_,named,preserved.2.1.symm⟩
  cases phase : (r.stateAt h (.inl (W.source p))).phase with
  | asleep =>
    have absent := sleeping_core_invariant.stateAt run h _ phase
    rw [named] at absent
    cases absent
  | searching => rfl
  | settled =>
    obtain ⟨a,ah,ia,q,value,t,owner,sent⟩ :=
      snapshot.settled_service_has_earlier_report run afterInstall early event phase
    have stable : NoInstallation r (W.source q) (a+1) n := by
      rw [owner]
      exact fun j aj jn => snapshot.installed.epoch j ((Nat.succ_le_succ ia.le).trans aj) jn
    exact (no_second_report_without_installation run sent snapshot.sent owner.symm
      (ah.trans early) stable counts origins).elim
  | halted =>
    have still := halted_phase_persists run early.le phase
    rw [(sent_report_has_ready_minimum run snapshot.sent).2.2.2.1] at still
    cases still

/-- The settled-receiver alternative at a search frontier is ruled
out by uniqueness of the Report in that actual installation epoch. -/
theorem SearchReportFrontier.completion_cases_of_accounted_search
    {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}
    {anchor leaf root m} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks))
    (counts : ∀ k < front.reportAt, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < front.reportAt → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k)) :
    front.reportAt < front.completedAt ∨
      JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∨
      ∃ level, CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level := by
  rcases front.completion_cases_with_report run with late | opposite | earlier | successor
  · exact Or.inl late
  · exact Or.inr (Or.inl opposite)
  · obtain ⟨hn,a,ah,ia,q,value,state,owner,sent⟩ := earlier
    have steady : NoInstallation r (W.source front.parent) (a+1) front.reportAt :=
      fun k ak kn => front.snapshot.installed.epoch k
        ((Nat.succ_le_succ ia.le).trans ak) kn
    have sameEpoch : NoInstallation r (W.source q) (a+1) front.reportAt := owner.symm ▸ steady
    exact (no_second_report_without_installation run sent front.snapshot.sent owner.symm
      (ah.trans hn) sameEpoch counts origins).elim
  · exact Or.inr (Or.inr successor)

/-- An actual Report in a settled installation epoch must inherit a
probe or a positive child counter when the installation occurs. -/
theorem ParentInstallation.settled_report_inherits_work {n p value t}
    (installed : ParentInstallation G r n p) (run : r.IsExecution (network G))
    (mode : installed.mode = .settled)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin G r actor k)) :
    (r.stateAt installed.installation (.inl (G.source p))).testing ≠ none ∨
      0 < (r.stateAt installed.installation (.inl (G.source p))).reportsDue := by
  by_cases probe : (r.stateAt installed.installation (.inl (G.source p))).testing = none
  · refine Or.inr (Nat.pos_of_ne_zero ?_)
    intro owing
    obtain ⟨_,_,_,_,_,installation,_⟩ := installed.actual
    have head := (inbox_occurrences_erase G run (G.source p) installed.installation).symm
    rw [installed.installedHead,mode,List.map_cons] at head
    obtain ⟨j,_,jn,zero,⟨debit⟩⟩ := quiet_settled_installation_report_requires_zero_debit
      run installation head owing probe sent installed.installedBeforeObservation
      installed.epoch (fun k _ kn => counts k kn)
    exact debit.zero_contradicts_counted_origins run zero
      (fun k kj => counts k (kj.trans jn))
      (fun actor k kj => origins actor k (kj.trans_lt jn))
  · exact Or.inl probe

/-- A lighter local exit without a pending Connect at observation can
survive a settled Report only if it inherited a positive child counter
and started the settled installation without a live probe. -/
theorem settled_report_lighter_local_exit_is_pending_or_inherited_counter
    {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n m p q e v t} (sent : r.events.get? n = some (.send p (.report v),t))
    (installed : ParentInstallation W.toLinks r n p) (settled : installed.mode = .settled)
    (owner : W.source q = W.source p) (observed : n ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (candidate : candidateWeight (some (W.weight e)) ≤ candidateWeight v)
    (lighter : W.weight q < W.weight e)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k)) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      ((r.stateAt installed.installation (.inl (W.source p))).testing = none ∧
       0 < (r.stateAt installed.installation (.inl (W.source p))).reportsDue) := by
  rcases settled_report_lighter_local_exit_is_pending_or_no_inherited_probe run distinct
    sent installed settled owner observed linked crossing candidate lighter with pending | none
  · exact Or.inl pending
  · exact Or.inr ⟨none,(installed.settled_report_inherits_work run settled sent counts origins).resolve_left
      (fun some => some none)⟩


end DistributedAlgorithms.GHS.Protocol

