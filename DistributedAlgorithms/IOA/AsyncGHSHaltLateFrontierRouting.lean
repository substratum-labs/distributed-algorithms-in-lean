import DistributedAlgorithms.IOA.AsyncGHSHaltFrontierRank
import DistributedAlgorithms.IOA.AsyncGHSPendingStagingCertificate
import DistributedAlgorithms.IOA.AsyncGHSConnectGeneration
import DistributedAlgorithms.IOA.AsyncGHSBestHopWitness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If an uncovered link is still incomplete when its searching
Report sends, it was not already Branch at that Report's installation.
Such a nonparent Branch would have sent its counted child request
before the Report, on a certified completed link. -/
theorem SearchReportFrontier.late_link_not_branch_at_installation
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (late : front.reportAt < front.completedAt)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (earlier : ∀ k < front.reportAt, BoundaryCertificate W r k) :
    ¬ HasBranch (r.stateAt front.snapshot.installed.installation)
      (W.source front.parent) front.nextPort := by
  intro marked
  obtain ⟨a,_,ab,d,_,origin,request,port,_,_⟩ :=
    front.snapshot.returned.searching_report_initial_child_returns run front.snapshot.sent
      front.snapshot.installed front.snapshot.searching front.owner front.other marked
      (fun k kb => (earlier k kb).counts) (fun i k kb => (earlier k kb).origins i)
  have physical := origin.epoch.sendEvent
  rw [request,port] at physical
  exact front.fresh (completed_join_graph_mono W (ab.trans late).le
    (linked a ab _ _ _ _ _ physical))

/-- If a late frontier link is pending when an empty search reports,
an actual ChangeRoot serviced within that searching epoch staged its
Connect. The stage and controlling physical packet are both named. -/
theorem SearchReportFrontier.empty_late_link_has_searching_changeRoot
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (late : front.reportAt < front.completedAt)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (earlier : ∀ k < front.reportAt, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    ∃ s, front.snapshot.installed.installation < s ∧ s < front.reportAt ∧
      ∃ p tag u tail a d t v, a < d ∧ d < s ∧
        r.events.get? a = some (.send (W.reverse p) .changeRoot,t) ∧
        r.events.get? d = some (.receive (W.reverse p) .changeRoot,v) ∧
        WireOccurrenceMatch r (W.reverse p) a d ∧
        r.events.get? s = some (.internal (W.source front.parent) (),u) ∧
        (r.stateAt s (.inl (W.source front.parent))).inbox = (p,.changeRoot) :: tail ∧
        (front.nextPort,Packet.connect tag) ∉ (r.stateAt s (.inl (W.source front.parent))).outbox ∧
        (front.nextPort,Packet.connect tag) ∈ (u (.inl (W.source front.parent))).outbox ∧
        (r.stateAt s (.inl (W.source front.parent))).phase = .searching ∧
        (r.stateAt s (.inl (W.source front.parent))).bestHop = some front.nextPort ∧
        tag = (r.stateAt front.reportAt (.inl (W.source front.parent))).level := by
  have pending := front.empty_late_link_has_pending_connect run distinct late forest linked empty
  obtain ⟨s,sb,tag,action,u,event,old,new⟩ := pending.has_earlier_staging run
  rw [front.owner] at old new
  have generation := actual_connect_generation run event old new
  have lower : front.snapshot.installed.installation ≤ s := by
    by_contra! earlierStage
    have marked : HasBranch (r.stateAt (s+1)) (W.source front.parent) front.nextPort := by
      have post : r.stateAt (s+1) = u := by simp only [Path.stateAt,event]
      exact network_connect_sound.stateAt run (s+1) _ _ _ (post.symm ▸ new)
    exact front.late_link_not_branch_at_installation run late linked earlier
      (branch_persists run.2 earlierStage marked)
  have after : front.snapshot.installed.installation < s := by
    apply lt_of_le_of_ne lower
    intro same
    rw [← same] at generation event
    obtain ⟨v,_,_,_,_,installed,head⟩ := front.snapshot.installed.actual
    rcases generation with ⟨wake,_⟩ | ⟨p,msg,tail,internal,raw,cause⟩
    · rw [wake] at event
      have conflict := congrArg Prod.fst (Option.some.inj (event.symm.trans installed))
      cases conflict
    · have identity := congrArg Prod.snd (List.cons.inj (raw.symm.trans head)).1
      cases cause <;> cases identity
  rcases generation with ⟨wake,waking⟩ | ⟨p,msg,tail,internal,raw,cause⟩
  · rw [wake] at event
    have oldCore := front.snapshot.installed.coreAtObservation
    have stable : NoInstallation r (W.source front.parent) s front.reportAt :=
      fun k sk kb => front.snapshot.installed.epoch k (after.trans_le sk) kb
    have same := (metadata_preserved_without_installation run sb.le stable).1
    rcases waking with ⟨sleep,_,_⟩
    have none := sleeping_core_invariant.stateAt run s _ sleep
    rw [same,none] at oldCore
    cases oldCore
  · rw [internal] at event
    obtain ⟨searching,_,level⟩ := front.snapshot.local_service_is_searching run after sb event
      (fun k kb => (earlier k kb).counts) (fun i k kb => (earlier k kb).origins i)
    cases cause with
    | wakingConnect wake => exact (Phase.noConfusion (wake.1.symm.trans searching))
    | wakingTest wake => exact (Phase.noConfusion (wake.1.symm.trans searching))
    | parentReport _ _ inactive _ => exact (inactive searching).elim
    | changeRoot route =>
      obtain ⟨d,ds,_,v,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run raw
      obtain ⟨a,ad,t,sent,matched⟩ := receive_has_wire_occurrence run received
      exact ⟨s,after,sb,p,tag,u,tail,a,d,t,v,ad,ds,sent,received,matched,event,raw,old,new,
        searching,route.1,route.2.2.trans level⟩

/-- Along an exact returned Report path the numerical minimum can
only get smaller, including when the starting snapshot has not been
decomposed into explicit probe contributions. -/
theorem ReportReturnPath.minimum_le_origin
    (run : r.IsExecution (network W.toLinks)) {x a y b}
    (path : ReportReturnPath W.toLinks r x a y b) :
    candidateWeight (r.stateAt b (.inl y)).bestWeight ≤
      candidateWeight (r.stateAt a (.inl x)).bestWeight := by
  induction path with
  | refl => exact le_rfl
  | hold _ ordered retained ih =>
    exact (local_minimum_persists_without_installation run.2 ordered retained).trans ih
  | @debit i j n report _ earlier retained ih =>
    have weight := (sent_report_has_ready_minimum run report.sendEvent).1
    rw [W.source_reverse] at weight
    have raw := (inbox_occurrences_erase W.toLinks run i j).symm
    rw [report.head,List.map_cons] at raw
    have update := (serviced_nonparent_report_minimum run.2 report.serviceEvent raw report.nonparent).2
    have bound : candidateWeight (r.stateAt (j+1) (.inl i)).bestWeight ≤
        candidateWeight report.value := by
      simp only [Path.stateAt,report.serviceEvent,update]
      exact min_le_right _ _
    rw [← weight] at bound
    exact (local_minimum_persists_without_installation run.2 earlier retained).trans (bound.trans ih)

/-- At an empty returned snapshot the still-uncompleted link cannot
have been pending before its reporter's send. A new same-epoch
Connect followed a finite saved best hop, which would have been
preserved in the actual Report and through its return path. -/
theorem SearchReportFrontier.empty_snapshot_rules_out_late_completion
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (earlier : ∀ k < front.reportAt, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none) :
    ¬ front.reportAt < front.completedAt := by
  intro late
  obtain ⟨s,after,sb,p,tag,u,tail,a,d,t,v,_,_,_,_,_,_,_,_,_,_,best,_⟩ :=
    front.empty_late_link_has_searching_changeRoot run distinct late forest linked earlier empty
  have finite : ∃ w, (r.stateAt s (.inl (W.source front.parent))).bestWeight = some w := by
    obtain ⟨_,_,_,_,_,choose⟩ := best_hop_has_accept_or_report run best
    rcases choose with ⟨_,weight⟩ | ⟨w,_,_,weight⟩
    · exact ⟨_,weight⟩
    · exact ⟨w,weight⟩
  obtain ⟨w,value⟩ := finite
  have kept := local_minimum_persists_without_installation run.2 sb.le
    (fun k sk kb => front.snapshot.installed.epoch k (after.trans_le sk) kb)
  have bound := (front.snapshot.returned.minimum_le_origin run).trans kept
  rw [empty,value] at bound
  simp [candidateWeight] at bound

/-- The incomplete link isolated by an aligned empty Report cannot
use its late-completion alternative. The earlier remote completion
still leaves either an unjoined donor owner or an exact pending
reciprocal request. -/
theorem SearchReportFrontier.empty_uncovered_completion_is_earlier_remote
    {n leaf x m} (front : SearchReportFrontier W r n leaf x m)
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (earlier : ∀ k < front.reportAt, BoundaryCertificate W r k)
    (empty : (r.stateAt m (.inl x)).bestWeight = none)
    (uncovered : front.HasUncoveredCompletion) :
    front.completedAt < front.reportAt ∧ JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∧
      (¬ (CompletedJoinGraph W r front.completedAt).Reachable (W.target front.nextPort) leaf ∨
        PendingConnectWithBound W (r.stateAt front.reportAt) (W.reverse front.nextPort)
          (completedLevels W r front.completedAt (W.target front.nextPort))) := by
  rcases uncovered with ⟨late,_⟩ | remote
  · exact (front.empty_snapshot_rules_out_late_completion run distinct forest linked earlier empty late).elim
  · exact remote


end DistributedAlgorithms.GHS.Protocol

