import DistributedAlgorithms.IOA.AsyncGHSHaltPostBirthLag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Integrates `HaltReportTrace.post_birth_relay_is_pre_local_and_drop_or_lag`
into `HaltReportTrace.aligned_unmarked_halt_spans_or_has_reduced_history`:
folds the `postBirth` drop arm into the existing `< h` installed-level drop
disjunct and strengthens the remaining `postBirth` lagged-relay residual
with `k < trace.localInstall.installation`, `(r.stateAt k (.inl i)).level ≤ lo`,
and `(r.stateAt (k+1) (.inl i)).level = lo`. -/
theorem HaltReportTrace.aligned_unmarked_halt_spans_or_has_post_birth_reduced_history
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
    (∃ b < h, ∃ q0 tag u' tail',
      r.events.get? b = some (.internal (W.source q0) (),u') ∧
      (r.stateAt b (.inl (W.source q0))).inbox = (q0,.connect tag) :: tail' ∧
      tag < (wake (W.incident (W.source q0)) W.weight
        {r.stateAt b (.inl (W.source q0)) with inbox := tail'}).level) ∨
    (∃ root absorbed, absorbed < h ∧ ∃ lvl f,
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed lvl f)) ∨
    (∃ p k root absorbed tag core, absorbed < k ∧ k < h ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed tag core) ∧
      (CompletedJoinGraph W r k).Reachable (W.source root) (W.source p)) ∨
    (∃ m < h, ∃ lvl f root stage r0, r0 < stage ∧ stage < m ∧ W.weight root ≠ f ∧
      (lvl = (r.stateAt h (.inl i)).level ∨
        lvl = (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∧
      JoinCompletedAt W.toLinks r root r0 ∧
      ¬ (CompletedJoinGraph W r r0).Adj (W.source root) (W.target root) ∧
      ((Nonempty (SettledAbsorption W.toLinks r root stage lvl f)) ∨
        (∃ last, stage < last ∧ last < m ∧
          SearchingWaveRoot W r root stage lvl f last)) ∧
      completedLevels W r (r0+1) (W.source root) < completedLevels W r m (W.source root)) ∨
    (∃ m, trace.sendAt < m ∧ m < trace.localInstall.sentAt ∧
      ∃ core birth,
        LogicalParticipationCore W r m (W.target trace.parent) core birth ∧
        s(i,W.target trace.parent) ≠ s(W.source core,W.target core) ∧
        trace.localInstall.mode = .searching ∧
        logicalCoreChild (CompletedJoinGraph W r h) (W.source core) (W.target core)
          (W.target trace.parent) i ∧
        (∃ b < h, trace.localInstall.installation < b ∧ ∃ t,
          r.events.get? b = some (.send trace.parent (.report none),t)) ∧
        ((birth < trace.sendAt ∧
            (CompletedJoinGraph W r trace.sendAt).Reachable (W.target trace.parent) (W.source core) ∧
            completedLevels W r trace.sendAt (W.target trace.parent) = (r.stateAt h (.inl i)).level) ∨
          (∃ j, trace.sendAt ≤ j ∧ j < m ∧ ∃ e,
            JoinCompletedAt W.toLinks r e j ∧
            ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
            (CompletedJoinGraph W r m).Reachable (W.target trace.parent) (W.source e) ∧
            ((e = core ∧ j = birth) ∨
              (¬ (CompletedJoinGraph W r j).Reachable (W.target trace.parent) (W.source core) ∧
                (CompletedJoinGraph W r (j+1)).Reachable (W.target trace.parent) (W.source core)))))) ∨
    (∃ birth < h, ∃ k, birth < k ∧ k < trace.peerInstall.sentAt ∧
      k < trace.localInstall.installation ∧
      (r.stateAt k (.inl i)).level ≤
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      (r.stateAt (k+1) (.inl i)).level =
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level ∧
      ∃ q u tail, q ≠ trace.parent ∧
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
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q)))) := by
  rcases trace.aligned_unmarked_halt_spans_or_has_reduced_history
      run networkConnected distinct onePort observed forest certified aligned unmarked with
    spans | localExc | peerExc | drop | lowConnect | settledPinned |
    settledAttached | offCoreWave | offCore |
    ⟨birth,birthLtH,k,birthLtK,kLtPeer,q,u,tail,qNe,kEv,kHead,rest⟩
  · exact Or.inl spans
  · exact Or.inr (Or.inl localExc)
  · exact Or.inr (Or.inr (Or.inl peerExc))
  · exact Or.inr (Or.inr (Or.inr (Or.inl drop)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl lowConnect))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl settledPinned)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl settledAttached))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCoreWave)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl offCore))))))))
  · have kLtH : k < h :=
      kLtPeer.trans (trace.peerInstall.sendBeforeInstallation.trans
        (trace.peerInstall.installedBeforeObservation.trans
          (trace.sendBeforeDelivery.trans trace.beforeHalt)))
    rcases trace.post_birth_relay_is_pre_local_and_drop_or_lag run kLtH qNe kEv kHead with
      ⟨kLtLocal,⟨d,dh,dec⟩ | ⟨leLo,eqLo⟩⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨d,dh,i,dec⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨birth,birthLtH,k,birthLtK,kLtPeer,kLtLocal,leLo,eqLo,q,u,tail,qNe,kEv,kHead,rest⟩))))))))


end DistributedAlgorithms.GHS.Protocol

