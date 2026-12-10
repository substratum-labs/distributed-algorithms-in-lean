import DistributedAlgorithms.IOA.AsyncGHSWinningRoutePendingCertificate
import DistributedAlgorithms.IOA.AsyncGHSReportBalance
import DistributedAlgorithms.IOA.AsyncGHSExactDebitCases

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The simultaneous safety obligations at one actual event boundary. -/
structure BoundaryCertificate (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (a : Nat) : Prop where
  upper : ∀ i, (r.stateAt a (.inl i)).level ≤ completedLevels W r a i
  completedInitiate : ∀ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode),t) →
    (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)
  staging : ∀ e tag, FreshConnectStaging W r e tag a →
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
      tag = completedLevels W r a (W.source e)
  counts : ProbeMessageInvariant W.toLinks (r.stateAt a)
  origins : ∀ i, ChildReportDebit r i a → Nonempty (CountedDebitOrigin W.toLinks r i a)

/-- Before any event, the local state is asleep at level zero.
No send or debit can already be present, and an initial staging
uses the minimum singleton wake edge. -/
theorem boundary_certificate_initial (run : r.IsExecution (network W.toLinks)) :
    BoundaryCertificate W r 0 := by
  have initialNode (i : Node) : r.stateAt 0 (.inl i) = initial := run.1 (.inl i)
  constructor
  · intro i
    rw [initialNode]
    exact Nat.zero_le _
  · intro p l f mode t sent
    have queued := sent_packet_in_outbox run sent
    rw [initialNode] at queued
    exact (List.not_mem_nil queued).elim
  · intro e tag staged
    obtain ⟨action,state,event,old,queued,_⟩ := staged
    rcases actual_connect_generation run event old queued with ⟨_,wake⟩ |
      ⟨_,_,_,_,head,_⟩
    · exact wake_staging_has_cut_certificate run wake
    · rw [initialNode] at head
      cases head
  · exact probe_messages_initial W.toLinks run.1
  · intro i debit
    obtain ⟨_,_,_,_,_,head,_⟩ := debit
    rw [initialNode] at head
    cases head

/-- Failure of a boundary certificate always identifies an actual
failed condition. The staging alternative retains the concrete
outbox event, including when the packet has not sent. -/
theorem BoundaryCertificate.failure_cases {a}
    (fails : ¬ BoundaryCertificate W r a) :
    (∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
    (∃ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode),t) ∧
      ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) ∨
    (∃ e tag, FreshConnectStaging W r e tag a ∧
      ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        tag = completedLevels W r a (W.source e))) ∨
    (¬ ProbeMessageInvariant W.toLinks (r.stateAt a)) ∨
    (∃ i, ChildReportDebit r i a ∧ ¬ Nonempty (CountedDebitOrigin W.toLinks r i a)) := by
  classical
  by_contra! safe
  exact fails ⟨safe.1,safe.2.1,safe.2.2.1,
    safe.2.2.2.1,safe.2.2.2.2⟩

/-- At the least failure of the simultaneous safety obligations, all
strictly earlier obligations and completed-join certificates are
available. No forest assumption on the failure boundary is needed. -/
theorem first_boundary_failure_has_certified_history [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ BoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧ ¬ BoundaryCertificate W r a ∧
      (∀ b < a, BoundaryCertificate W r b) ∧ BranchGraph W (r.stateAt a) ≤ T ∧
      (∀ j < a, ∀ e, JoinCompletedAt W.toLinks r e j →
        ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) →
        CompletedJoinCertificate W r j e) ∧
      (∀ b ≤ a, ∀ p, PendingJoin W.toLinks (r.stateAt b) p →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p)) ∧
      (∀ b ≤ a, ∀ p tag t, r.events.get? b = some (.send p (.connect tag),t) →
        ¬ (CompletedJoinGraph W r b).Adj (W.source p) (W.target p) →
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) (W.source p) (W.target p) ∧
          tag = completedLevels W r b (W.source p)) := by
  classical
  have failure : ∃ a, ¬ BoundaryCertificate W r a := ⟨n,fails⟩
  let a := Nat.find failure
  have first : ∀ b < a, BoundaryCertificate W r b :=
    fun b ba => not_not.mp (Nat.find_min failure ba)
  have staged b (ba : b < a) e tag action state event absent queued fresh :=
    (first b ba).staging e tag ⟨action,state,event,absent,queued,fresh⟩
  have included := branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
    (fun b ba e tag action state event absent queued fresh =>
      (staged b ba e tag action state event absent queued fresh).1)
  have joined := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun b ba => (first b ba).upper) (minimum.1.2.isAcyclic.anti included)
    (fun b ba => (first b ba).completedInitiate) staged
  have positive : 0 < a := by
    apply Nat.pos_of_ne_zero
    intro zero
    have bad : ¬ BoundaryCertificate W r a := Nat.find_spec failure
    rw [zero] at bad
    exact bad (boundary_certificate_initial run)
  refine ⟨a,positive,Nat.find_min' failure fails,Nat.find_spec failure,first,included,joined,?_,?_⟩
  · intro b ba p pending fresh
    exact (pending.certified_from_earlier_staging run distinct fresh
      (fun k kb tag action state event absent queued openLink =>
        staged k (kb.trans_le ba) p tag action state event absent queued openLink)
      (fun k kb => joined k (kb.trans_le ba))).1
  · intro b ba p tag t sent fresh
    exact physical_connect_certified_from_earlier_staging run distinct sent fresh
      (fun k kb label action state event absent queued openLink =>
        staged k (kb.trans_le ba) p label action state event absent queued openLink)
      (fun k kb => joined k (kb.trans_le ba))

/-- A missing counted origin at the first failing boundary still
has an exact physical request epoch. It is inherited settled work
or a successor request followed by a different parent installation. -/
theorem first_uncounted_debit_at_joint_boundary_has_epoch_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (actual : ChildReportDebit r i n)
    (missing : ¬ Nonempty (CountedDebitOrigin W.toLinks r i n))
    (previous : ∀ a < n, BoundaryCertificate W r a)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ debit : ReportDebitOccurrence W.toLinks r i n, ∃ epoch : DebitRequestEpoch debit,
      (epoch.mode = .settled ∧ InheritedPhysicalObligation epoch) ∨
      (∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
        DifferentParentInstallation debit) := by
  obtain ⟨p,value,t,tail,event,head,parent⟩ := actual
  obtain ⟨debit⟩ := nonparent_report_has_debit_occurrence run event head parent
  obtain ⟨epoch⟩ := debit.has_request_epoch run
  have positive (j) (jn : j < n) (actor) (report : ChildReportDebit r actor j) :
      0 < (r.stateAt j (.inl actor)).reportsDue :=
    counted_origins_exclude_zero_debit run
      (fun k kj => (previous k (kj.trans jn)).counts)
      (fun i k kj => (previous k (kj.trans_lt jn)).origins i) report
  rcases debit.counted_or_epoch_exception W run distinct onePort epoch forest
    (fun a an => (previous a an).completedInitiate)
    (fun a an => (previous a an).counts) positive with counted | exceptional
  · have strict := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
      (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
    exact (missing ⟨⟨debit,epoch,counted,strict⟩⟩).elim
  · exact ⟨debit,epoch,exceptional⟩


end DistributedAlgorithms.GHS.Protocol

