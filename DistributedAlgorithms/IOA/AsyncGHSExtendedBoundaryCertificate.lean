import DistributedAlgorithms.IOA.AsyncGHSQuietSettledWaveElimination
import DistributedAlgorithms.IOA.AsyncGHSOriginsRefinement
import DistributedAlgorithms.IOA.AsyncGHSRoutingProbeCount
import DistributedAlgorithms.IOA.AsyncGHSStagingBranchForest

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The 6-component simultaneous safety invariant at event boundary `a`:
the five `BoundaryCertificate` obligations plus `QuietSettledWaveAt r a`
(every `.settled` `Initiate` serviced at `a` arrives at a quiet process with
`testing = none ∧ reportsDue = 0`). -/
structure ExtendedBoundaryCertificate (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (a : Nat) : Prop where
  boundary : BoundaryCertificate W r a
  quietWave : QuietSettledWaveAt r a

/-- Before any event, every process is in `initial` with `inbox = []`, so both
`BoundaryCertificate W r 0` and `QuietSettledWaveAt r 0` hold unconditionally. -/
theorem extended_boundary_certificate_initial
    (run : r.IsExecution (network W.toLinks)) :
    ExtendedBoundaryCertificate W r 0 := by
  refine ⟨boundary_certificate_initial run, ?_⟩
  intro i p l f u tail _ head
  have hInit : r.stateAt 0 (.inl i) = initial := run.1 (.inl i)
  rw [hInit] at head
  cases head

/-- Under `∀ m < a, BoundaryCertificate W r m` and `∀ m < a, QuietSettledWaveAt r m`,
the earliest failure of `ProbeMessageInvariant` at `a` (`0 < a`) MUST be a
searching `Initiate` service at `k` (`k + 1 = a`) overwriting a live `testing`
slot (`ready-Test` failures are 100% eliminated with zero `SettledAbsorption`
bailout). -/
theorem first_probe_count_failure_is_searching_live_slot_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a} (forests : ∀ m < a, (BranchGraph W (r.stateAt m)).IsAcyclic)
    (earlier : ∀ m < a, BoundaryCertificate W r m)
    (quietBefore : ∀ m < a, QuietSettledWaveAt r m)
    (fails : ¬ ProbeMessageInvariant W.toLinks (r.stateAt a)) :
    ∃ k, k + 1 = a ∧ ∃ i p l f u tail,
      r.events.get? k = some (.internal i (), u) ∧
      (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
      (r.stateAt k (.inl i)).testing ≠ none := by
  have hCountsBefore : ∀ m < a, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
    fun m hm => (earlier m hm).counts
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun m hm p' l' f' mode' t' sent' => (earlier m hm).completedInitiate p' l' f' mode' t' sent'
  obtain ⟨k, i, p, packet, tail, u, hka, ev, head, hCases⟩ :=
    first_probe_count_failure_has_search_installation_or_ready_test run distinct onePort
      forests hLinkedA hCountsBefore fails
  rcases hCases with ⟨l, f, rfl, live⟩ | ⟨l, f, rfl, hasCore, ready⟩
  · exact ⟨k, hka.symm, i, p, l, f, u, tail, ev, head, live⟩
  · exfalso
    have hAwake : (r.stateAt k (.inl i)).phase ≠ .asleep := fun hAsleep =>
      hasCore (sleeping_core_invariant.stateAt run k i hAsleep)
    have hCountsK : ∀ m ≤ k, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
      fun m hm => (earlier m (by omega)).counts
    have hLinkedK : InitiatesUseCompletedLinks W r k :=
      fun m hm p' l' f' mode' t' sent' => (earlier m (by omega)).completedInitiate p' l' f' mode' t' sent'
    have hQuietK : ∀ m < k, QuietSettledWaveAt r m :=
      fun m hm => quietBefore m (by omega)
    have hPostFail : ¬ ProbeMessageInvariant W.toLinks u := by
      have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, ev]
      rw [hka, post] at fails
      exact fails
    exact hPostFail (ready_probe_failure_impossible_of_quiet_settled_wave run distinct
      ev head hAwake ready hCountsK hLinkedK hQuietK)

/-- Under `∀ m < n, BoundaryCertificate W r m`, `∀ m < n, QuietSettledWaveAt r m`,
and acyclic `BranchGraph W (r.stateAt n)`, any uncounted `ChildReportDebit` at
`n` has NO settled `InheritedPhysicalObligation` branch (eliminated cleanly via
earlier GHS) and reduces to either an earlier level drop `< n` or a successor
`CoreAnnouncementAt` with a cut-side replacement `ParentInstallation`. -/
theorem first_uncounted_debit_no_settled_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (actual : ChildReportDebit r i n)
    (missing : ¬ Nonempty (CountedDebitOrigin W.toLinks r i n))
    (previous : ∀ a < n, BoundaryCertificate W r a)
    (quietBefore : ∀ a < n, QuietSettledWaveAt r a)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    (∃ h < n, ∃ v, (r.stateAt (h + 1) (.inl v)).level < (r.stateAt h (.inl v)).level) ∨
    ∃ debit : ReportDebitOccurrence W.toLinks r i n, ∃ epoch : DebitRequestEpoch debit,
      let cut := (CompletedJoinGraph W r n).deleteEdges {s(W.source debit.port, W.target debit.port)}
      ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
        ∃ q, W.source q = i ∧ q ≠ debit.port ∧
          ∃ replacement : ParentInstallation W.toLinks r n q,
            cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
            ((replacement.installation < a ∧ replacement.core ≠ W.weight debit.port) ∨
              epoch.requestSend < replacement.installation) := by
  rcases first_uncounted_debit_at_joint_boundary_has_drop_settled_or_replacement
      run distinct onePort actual missing previous forest with
    hDrop | ⟨debit, epoch, ⟨hSettled, hInh⟩ | hRep⟩
  · exact Or.inl hDrop
  · exfalso
    have reportedBefore : debit.sentAt < n :=
      debit.sendBeforeDelivery.trans debit.deliveryBeforeService
    have hInstLt : epoch.installation < n :=
      epoch.beforeReport.trans reportedBefore
    have hQuiet := quietBefore epoch.installation hInstLt
    have hErase := (inbox_occurrences_erase W.toLinks run (W.target debit.port) epoch.installation).symm
    rw [epoch.installationHead, hSettled, List.map_cons] at hErase
    have hq := hQuiet (W.target debit.port) (W.reverse debit.port) epoch.level epoch.core
      epoch.installedState (epoch.installationLabels.map Prod.snd) epoch.installationEvent hErase
    have reverseSource := W.source_reverse debit.port
    have installation := epoch.installationEvent
    rw [← reverseSource] at installation
    have head := hErase
    rw [← reverseSource] at head
    have owed : (r.stateAt epoch.installation (.inl (W.source (W.reverse debit.port)))).reportsDue = 0 := by
      rw [reverseSource]; exact hq.2
    have test : (r.stateAt epoch.installation (.inl (W.source (W.reverse debit.port)))).testing = none := by
      rw [reverseSource]; exact hq.1
    have stable := epoch.stable
    rw [← reverseSource] at stable
    obtain ⟨k, _, before, empty, ⟨prior⟩⟩ :=
      quiet_settled_installation_report_requires_zero_debit run installation head owed test
        debit.sendEvent epoch.beforeReport stable
        (fun k _ older => (previous k (older.trans reportedBefore)).counts)
    have erased := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse debit.port)) k).symm
    rw [prior.head, List.map_cons] at erased
    have actualK : ChildReportDebit r _ k :=
      ⟨prior.port, prior.value, prior.serviceState, _, prior.serviceEvent, erased, prior.nonparent⟩
    have hPosK : 0 < (r.stateAt k (.inl (W.source (W.reverse debit.port)))).reportsDue :=
      counted_origins_exclude_zero_debit run
        (fun m hm => (previous m (hm.trans (before.trans reportedBefore))).counts)
        (fun x m hm => (previous m (hm.trans_lt (before.trans reportedBefore))).origins x) actualK
    exact (Nat.ne_of_gt hPosK) empty
  · exact Or.inr ⟨debit, epoch, hRep⟩

/-- At the earliest step `a` (`0 < a ≤ n`) where `ExtendedBoundaryCertificate W r a`
fails while `∀ b < a, ExtendedBoundaryCertificate W r b` (and hence
`BranchGraph W (r.stateAt a) ≤ T`):
- Component 4 (`counts`) ready-`Test` failures are completely eliminated,
- Component 5 (`origins`) settled `InheritedPhysicalObligation` failures are
  completely eliminated, and
- Component 6 (`QuietSettledWaveAt r a`) failure yields an exact `.searching`
  process servicing `(p, .initiate l f .settled)` backed by either a level-0
  coreless quiet sender or a positive-level `WinningParentReportAt` component. -/
theorem first_extended_boundary_failure [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ ExtendedBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, ExtendedBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
       (∃ p l f mode t, r.events.get? a = some (.send p (.initiate l f mode), t) ∧
         ¬ (CompletedJoinGraph W r a).Adj (W.source p) (W.target p)) ∨
       (∃ e tag, FreshConnectStaging W r e tag a ∧
         ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
           tag = completedLevels W r a (W.source e))) ∨
       (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
         r.events.get? k = some (.internal i (), u) ∧
         (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
         (r.stateAt k (.inl i)).testing ≠ none) ∨
       (∃ i,
         (∃ h < a, ∃ v, (r.stateAt (h + 1) (.inl v)).level < (r.stateAt h (.inl v)).level) ∨
         ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
           let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
           ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
             ∃ q, W.source q = i ∧ q ≠ debit.port ∧
               ∃ replacement : ParentInstallation W.toLinks r a q,
                 cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                 ((replacement.installation < a0 ∧ replacement.core ≠ W.weight debit.port) ∨
                   epoch.requestSend < replacement.installation)) ∨
       (∃ i p l f u tail,
         r.events.get? a = some (.internal i (), u) ∧
         (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
         (r.stateAt a (.inl i)).phase = .searching ∧
         ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) ∧
         ∃ root stage, stage < a ∧
           ∃ abs : SettledAbsorption W.toLinks r root stage l f,
             (CompletedJoinGraph W r a).Reachable (W.source root) i ∧
             ((abs.incomingLevel = 0 ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).core = none ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).testing = none ∧
               (r.stateAt abs.connectSend (.inl (W.target root))).reportsDue = 0 ∧
               (∀ q, HasBranch (r.stateAt abs.connectSend) (W.target root) q → q = W.reverse root)) ∨
              (0 < abs.incomingLevel ∧
               ∃ j_c < abs.connectSend,
                 (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
                 ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
                 ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                   (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))))) := by
  classical
  have hEx : ∃ k, ¬ ExtendedBoundaryCertificate W r k := ⟨n, fails⟩
  let a := Nat.find hEx
  have haFail : ¬ ExtendedBoundaryCertificate W r a := Nat.find_spec hEx
  have haLe : a ≤ n := Nat.find_min' hEx fails
  have hEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b := by
    intro b hb
    by_contra hnb
    exact Nat.find_min hEx hb hnb
  have haPos : 0 < a := by
    by_contra hZero
    have ha0 : a = 0 := by omega
    rw [ha0] at haFail
    exact haFail (extended_boundary_certificate_initial run)
  have hEarlierBnd : ∀ b < a, BoundaryCertificate W r b := fun b hb => (hEarlier b hb).boundary
  have hEarlierQuiet : ∀ b < a, QuietSettledWaveAt r b := fun b hb => (hEarlier b hb).quietWave
  have hInTree : BranchGraph W (r.stateAt a) ≤ T :=
    branch_graph_le_minimum_tree_of_certified_staging run minimum distinct
      (fun b hb e tag act st ev absent queued fresh =>
        ((hEarlierBnd b hb).staging e tag ⟨act, st, ev, absent, queued, fresh⟩).1)
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti hInTree
  have hForestsBefore : ∀ m < a, (BranchGraph W (r.stateAt m)).IsAcyclic :=
    fun m hm => hForestA.anti (branch_graph_mono W run.2 hm.le)
  refine ⟨a, haPos, haLe, hEarlier, hInTree, ?_⟩
  by_cases hBnd : BoundaryCertificate W r a
  · -- `QuietSettledWaveAt r a` must fail.
    have hNotQuiet : ¬ QuietSettledWaveAt r a := fun hQ => haFail ⟨hBnd, hQ⟩
    unfold QuietSettledWaveAt at hNotQuiet
    have hExQ : ∃ i p l f u tail,
        r.events.get? a = some (.internal i (), u) ∧
        (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
        ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) := by
      by_contra hNone
      apply hNotQuiet
      intro i p l f u tail ev head
      by_contra hBad
      have hDisj : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue := by
        by_cases ht : (r.stateAt a (.inl i)).testing = none
        · right
          have hne : (r.stateAt a (.inl i)).reportsDue ≠ 0 := fun hd => hBad ⟨ht, hd⟩
          exact Nat.pos_of_ne_zero hne
        · exact Or.inl ht
      exact hNone ⟨i, p, l, f, u, tail, ev, head, hDisj⟩
    obtain ⟨i, p, l, f, u, tail, evA, headA, hNonQuiet⟩ := hExQ
    have hSearch := (nonquiet_before_first_interruption_is_searching run hEarlierQuiet
      (fun m hm => (hEarlierBnd m hm).counts) hNonQuiet).1
    have hLinkedA : InitiatesUseCompletedLinks W r a :=
      fun m hm p' l' f' mode' t' sent' => (hEarlierBnd m hm).completedInitiate p' l' f' mode' t' sent'
    obtain ⟨root, stage, hStageLt, abs, hReach, hAbsSplit⟩ :=
      settled_installation_has_zero_sender_or_winning_component run evA headA hLinkedA
    exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨i, p, l, f, u, tail, evA, headA, hSearch, hNonQuiet, root, stage, hStageLt, abs, hReach, hAbsSplit⟩))))
  · -- `BoundaryCertificate W r a` fails.
    rcases BoundaryCertificate.failure_cases hBnd with
      hUpper | hInit | hStage | hCounts | ⟨i, hDeb, hMiss⟩
    · exact Or.inl hUpper
    · exact Or.inr (Or.inl hInit)
    · exact Or.inr (Or.inr (Or.inl hStage))
    · exact Or.inr (Or.inr (Or.inr (Or.inl
        (first_probe_count_failure_is_searching_live_slot_of_quiet_settled_wave
          run distinct onePort hForestsBefore hEarlierBnd hEarlierQuiet hCounts))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨i, first_uncounted_debit_no_settled_of_quiet_settled_wave
          run distinct onePort hDeb hMiss hEarlierBnd hEarlierQuiet hForestA⟩))))

end DistributedAlgorithms.GHS.Protocol

