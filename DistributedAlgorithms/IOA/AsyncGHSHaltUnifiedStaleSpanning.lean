import DistributedAlgorithms.IOA.AsyncGHSHaltStaleLocalReinstall

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Integrates `stale_report_reduces_to_reinstall_off_core_or_exception`
into `aligned_unmarked_halt_spans_or_has_refined_history`: replaces the
raw stale-Report deferral branch with protocol exceptions (level drop,
core-overlap obstruction, strict absorption at `i` or `peer`,
`CoreRankOriginException`, or off-core reciprocal wave), a stale
same-level local reinstallation retaining its earlier physical `hi` witness
(`s < trace.localInstall.sentAt` or `j0 < trace.localInstall.installation`),
or an off-core canonical parent installation at `m < trace.localInstall.sentAt`,
while forwarding unchanged all non-stale arms from
`aligned_unmarked_halt_spans_or_has_refined_history` (parent history
exceptions, level drop, core-overlap obstruction, local strict absorption,
peer-core `CoreRankOriginException` before `trace.peerInstall.sentAt`,
`postBirth` relay, and `preBirth` Connect-then-reinstallation). -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_stale_refined_history
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h n} (trace : HaltReportTrace W r i h)
    (observed : h ≤ n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (aligned : (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (unmarked : ∀ e, (CompletedJoinGraph W r n).Reachable i (W.source e) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) →
      (r.stateAt n (.inl (W.source e))).status e ≠ .branch) :
    (CompletedJoinGraph W r n).Preconnected ∨
    trace.localInstall.HasExceptionInHistory ∨
    trace.peerInstall.HasExceptionInHistory ∨
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ q birth, (q = trace.parent ∨ q = W.reverse trace.parent) ∧ birth < h ∧
      ∃ cert : CertifiedOverlapConnect W r (W.reverse q) birth, ∃ stage < cert.sendAt,
        JoinLevelObstruction W.toLinks r (W.reverse q) cert.tag stage birth) ∨
    (∃ a < h, ∃ tag t tail,
      r.events.get? a = some (.internal i (),t) ∧
      (r.stateAt a (.inl i)).inbox = (trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident i) W.weight
        {r.stateAt a (.inl i) with inbox := tail}).level) ∨
    (∃ b < h, ∃ tag t tail,
      r.events.get? b = some (.internal (W.target trace.parent) (),t) ∧
      (r.stateAt b (.inl (W.target trace.parent))).inbox =
        (W.reverse trace.parent,.connect tag) :: tail ∧
      tag < (wake (W.incident (W.target trace.parent)) W.weight
        {r.stateAt b (.inl (W.target trace.parent)) with inbox := tail}).level) ∨
    (∃ m < trace.localInstall.sentAt, ∃ f,
      CoreRankOriginException W r (m+1) f (r.stateAt h (.inl i)).level) ∨
    (∃ m < trace.localInstall.sentAt, ∃ f, ∃ mode : Mode, ∃ root stage r0,
      r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ((mode = .settled ∧
          Nonempty (SettledAbsorption W.toLinks r root stage
            (r.stateAt h (.inl i)).level f)) ∨
        (mode = .searching ∧
          ∃ last, stage < last ∧ last < m ∧
            SearchingWaveRoot W r root stage (r.stateAt h (.inl i)).level f last)) ∧
      (completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root) ∨
        ∃ cert : CertifiedOverlapConnect W r root r0, ∃ j < cert.sendAt,
          JoinLevelObstruction W.toLinks r root cert.tag j r0)) ∨
    (trace.sendAt < trace.localInstall.sentAt ∧
      (r.stateAt trace.localInstall.installation (.inl i)).level =
        (r.stateAt h (.inl i)).level ∧
      ((∃ s < trace.localInstall.sentAt, ∃ f, ∃ mode : Mode, ∃ v,
          r.events.get? s = some (.send trace.parent
            (.initiate (r.stateAt h (.inl i)).level f mode),v) ∧
          (r.stateAt s (.inl i)).level = (r.stateAt h (.inl i)).level) ∨
        (∃ j0 < trace.localInstall.installation,
          (r.stateAt (j0+1) (.inl i)).level = (r.stateAt h (.inl i)).level))) ∨
    (∃ m, trace.sendAt < m ∧ m < trace.localInstall.sentAt ∧
      ∃ q f mode u tail core birth,
        q ≠ W.reverse trace.parent ∧
        r.events.get? m = some (.internal (W.target trace.parent) (),u) ∧
        (r.stateAt m (.inl (W.target trace.parent))).inbox =
          (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail ∧
        LogicalParticipationCore W r m (W.target trace.parent) core birth ∧
        s(i,W.target trace.parent) ≠ s(W.source core,W.target core) ∧
        (u (.inl (W.target trace.parent))).parent = some q ∧
        (logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
            (W.target q) (W.target trace.parent) ∨
          s(W.target q,W.target trace.parent) = s(W.source core,W.target core))) ∨
    (∃ k < trace.peerInstall.sentAt,
      CoreRankOriginException W r (k+1) trace.peerInstall.core
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∨
    (∃ birth < h, ∃ k, birth < k ∧ k < trace.peerInstall.sentAt ∧ ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      ∃ s d, s < d ∧ d < k ∧ ∃ v w labels,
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
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q)))) ∨
    (∃ birth < h, ∃ c k, c < k ∧ k < birth ∧ ∃ v q u tail, q ≠ trace.parent ∧
      r.events.get? c = some (.send trace.parent
        (.connect (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level),v) ∧
      (r.stateAt c (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      (r.stateAt k (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      completedLevels W r c i =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      completedLevels W r k i =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      ∃ core oldBirth, LogicalParticipationCore W r k i core oldBirth ∧
        W.weight core = trace.peerInstall.core ∧
        W.weight core ≠ W.weight trace.parent ∧
        (CompletedJoinGraph W r birth).Reachable i (W.source core) ∧
        (CompletedJoinGraph W r birth).Reachable i (W.target core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.source core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target core)) := by
  have forestH : (BranchGraph W (r.stateAt h)).IsAcyclic :=
    forest.anti (branch_graph_mono W run.2 observed)
  have earlierH : ∀ k < h, BoundaryCertificate W r k := fun k kh => certified k (kh.le.trans observed)
  have linkedH : InitiatesUseCompletedLinks W r h := fun k kh => (earlierH k kh).completedInitiate
  have frozen := trace.installed_level_preserved_after_halt run observed
  have haltAligned : (r.stateAt h (.inl i)).level = completedLevels W r h i := by
    apply le_antisymm ((certified h observed).upper i)
    rw [← frozen,aligned]
    exact completedLevels_mono W observed i
  rcases trace.aligned_unmarked_halt_spans_or_has_peer_lag_or_parent_exception
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    spans | lag | localExc | peerExc
  · exact Or.inl spans
  · have edge := completed_join_graph_mono W trace.localInstall.installedBeforeObservation.le
      (trace.localInstall.completed_parent_link linkedH)
    rw [trace.owner] at edge
    have same := completedLevels_eq_of_reachable W edge.reachable
    have lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
        (r.stateAt h (.inl i)).level := by
      have below :
          (r.stateAt trace.sendAt (.inl (W.source (W.reverse trace.parent)))).level <
            completedLevels W r h (W.source (W.reverse trace.parent)) := by
        rcases lag with old | ⟨j,_,jh,_,rise,_⟩
        · exact old.trans_le (completedLevels_mono W
            (trace.peerInstall.installedBeforeObservation.trans
              (trace.sendBeforeDelivery.trans trace.beforeHalt)).le _)
        · exact rise.trans_le (completedLevels_mono W jh _)
      rw [W.source_reverse,← same,← haltAligned] at below
      exact below
    rcases trace.aligned_unmarked_halt_spans_or_has_refined_history
        run networkConnected distinct onePort observed forest certified aligned unmarked with
      spans | localExc | peerExc | ⟨older,_⟩ | drop | ⟨q,birth,qDir,birthLtH,cert,stage,stageLt,obs⟩ |
      absI | peerCoreExc | postBirth | preBirth
    · exact Or.inl spans
    · exact Or.inr (Or.inl localExc)
    · exact Or.inr (Or.inr (Or.inl peerExc))
    · rcases trace.stale_report_reduces_to_reinstall_off_core_or_exception run distinct onePort
          older lower haltAligned forestH earlierH with
        drop | obs | absI | absPeer | coreExc | offWave | ⟨sameInst,witness⟩ | offCore
      · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl obs))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl absI)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl absPeer))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl coreExc)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offWave))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inl ⟨older,sameInst,witness⟩)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
          (Or.inr (Or.inl offCore))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨q,birth,qDir.symm,birthLtH,cert,stage,stageLt,obs⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl absI)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl peerCoreExc)))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl postBirth))))))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr preBirth))))))))))))
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))


end DistributedAlgorithms.GHS.Protocol

