import DistributedAlgorithms.IOA.AsyncGHSSuccessorReportCases
import DistributedAlgorithms.IOA.AsyncGHSReportBalance
import DistributedAlgorithms.IOA.AsyncGHSBranchGraph

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The prestate of an actual successor announcement has one of three
forms. A rejected port has not sent Connect. An initially Basic port must
have become marked by the wake performed during this service. -/
theorem CoreAnnouncementAt.prestate_cases
    (run : r.IsExecution (network G)) {a p l}
    (announcement : CoreAnnouncementAt G r p a l) :
    (r.stateAt a (.inl (G.source p))).status p = .branch ∨
    ((r.stateAt a (.inl (G.source p))).status p = .rejected ∧
      ∀ j < a, ∀ k t, r.events.get? j ≠ some (.send p (.connect k),t)) ∨
    ((r.stateAt a (.inl (G.source p))).status p = .basic ∧
      (r.stateAt a (.inl (G.source p))).phase = .asleep ∧
      least G.weight (G.incident (G.source p)) = some p ∧ l = 1) := by
  obtain ⟨k,tail,t,event,head,marked,ready,level⟩ := announcement
  cases status : (r.stateAt a (.inl (G.source p))).status p with
  | branch => exact Or.inl rfl
  | rejected =>
    refine Or.inr (Or.inl ⟨rfl,?_⟩)
    intro j before l t sent
    have branch := branch_persists run.2 before.le (sent_connect_has_branch run sent)
    unfold HasBranch at branch
    rw [status] at branch
    cases branch
  | basic =>
    let pstate := r.stateAt a (.inl (G.source p))
    have asleep : pstate.phase = .asleep := by
      by_contra! awake
      exact marked (by simpa [wake,pstate,awake] using status)
    change (wake (G.incident (G.source p)) G.weight {pstate with inbox := tail}).status p ≠ .basic at marked
    change l = (wake (G.incident (G.source p)) G.weight {pstate with inbox := tail}).level + 1 at level
    cases choice : least G.weight (G.incident (G.source p)) with
    | none =>
      exact (marked (by simpa [wake,asleep,choice,pstate] using status)).elim
    | some q =>
      have atPort : q = p := by
        by_contra! other
        exact marked (by simpa [wake,asleep,choice,emit,select,Function.update,Ne.symm other,pstate] using status)
      subst q
      exact Or.inr (Or.inr ⟨rfl,asleep,rfl,by simpa [wake,asleep,choice,emit,select] using level⟩)

/-- Before a globally first nonparent Report debit at zero, an uncovered
request traces to an actual successor announcement or to a settled
installation inheriting an outstanding report count or probe. -/
theorem first_zero_debit_requires_announcement_or_inherited_obligation
    (run : r.IsExecution (network G)) {n i}
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k))
    (previous : ∀ k < n, ∀ x, ChildReportDebit r x k →
      0 < (r.stateAt k (.inl x)).reportsDue)
    (actual : ChildReportDebit r i n)
    (zero : (r.stateAt n (.inl i)).reportsDue = 0) :
    ∃ j ≤ n, ∃ x, ∃ debit : ReportDebitOccurrence G r x j,
      ∃ epoch : DebitRequestEpoch debit,
        (∃ a < epoch.requestSend, CoreAnnouncementAt G r debit.port a epoch.level) ∨
        (epoch.mode = .settled ∧
          ((r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue ≠ 0 ∨
            (r.stateAt epoch.installation (.inl (G.target debit.port))).testing ≠ none)) := by
  obtain ⟨j,prior,x,debit,epoch,successor | inherited⟩ :=
    first_zero_debit_requires_uncovered_origin run counts previous actual zero
  · have physical := debit.head ▸ List.mem_cons_self (a := (debit.deliveredAt,debit.port,Packet.report debit.value))
      (l := debit.labels)
    obtain ⟨_,_,deliveredHere⟩ := (inbox_occurrence_label_is_delivery G physical).2
    have source : G.source debit.port = x := (G.target_reverse _).symm.trans deliveredHere
    exact ⟨j,prior,x,debit,epoch,Or.inl
      (successor_initiate_send_has_actual_announcement run epoch.sendEvent (source.symm ▸ successor))⟩
  · exact ⟨j,prior,x,debit,epoch,Or.inr inherited⟩

/-- If the actual Branch graph is acyclic at an announcement on a
Rejected port, the opposite endpoint already marked that edge Branch
before the local rejection. The incoming Connect supplies the later
opposite mark even though the local announcement leaves its port Rejected. -/
theorem CoreAnnouncementAt.rejected_prestate_requires_earlier_opposite_branch
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {a p l} (announcement : CoreAnnouncementAt W.toLinks r p a l)
    (rejected : (r.stateAt a (.inl (W.source p))).status p = .rejected)
    (acyclic : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ∃ j < a, ∃ t msg tail, r.events.get? j = some (.internal (W.source p) (),t) ∧
      (r.stateAt j (.inl (W.source p))).status p = .basic ∧
      (r.stateAt j (.inl (W.source p))).inbox = (p,msg) :: tail ∧
      RejectionCause (W.incident (W.source p)) W.weight
        {r.stateAt j (.inl (W.source p)) with inbox := tail} msg ∧
      HasBranch (r.stateAt j) (W.target p) (W.reverse p) := by
  obtain ⟨j,before,t,msg,tail,event,basic,head,cause⟩ := rejected_mark_has_basic_origin run rejected
  refine ⟨j,before,t,msg,tail,event,basic,head,cause,?_⟩
  obtain ⟨k,rest,u,service,connectHead,_,_,_⟩ := announcement
  obtain ⟨_,b,earlier,v,sent,_,remoteBranch⟩ :=
    inbox_connect_has_level_witness run (connectHead ▸ List.mem_cons_self ..)
  have marked := branch_persists run.2 earlier.le remoteBranch
  by_contra absent
  apply rejected_edge_later_mark_closes_branch_cycle W run distinct onePort ⟨t,event⟩
    head cause (fun branch => by unfold HasBranch at branch; rw [basic] at branch; cases branch)
    absent before.le (Or.inr marked) acyclic


end DistributedAlgorithms.GHS.Protocol

