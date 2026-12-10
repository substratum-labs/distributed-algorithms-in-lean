import DistributedAlgorithms.IOA.AsyncGHSSettledQuietMasterV6
import DistributedAlgorithms.IOA.AsyncGHSRejectedBestQuietElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Upgrades `fair_execution_connected_or_settled_quiet_master_v6`
under global `QuietSettledWaveAt` (`quiet`): on the rejected-`bestHop` residual
(`obs3`), any `LevelDropsBetween` routes to the top-level drop disjunct, and
otherwise `same_core_basic_test_forces_peer_installation_of_quiet_settled_wave`
 sharpens `obs3` (retaining every V6 conjunct) with an explicit
peer-side core-changing `Initiate` installation on `W.target q` strictly before
`k < j''`. -/
theorem fair_execution_connected_or_settled_quiet_master_v7
    [Fintype Node] [Finite Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k, BoundaryCertificate W r k)
    (woken : ∀ i, ∃ k, (r.stateAt k (.inl i)).phase ≠ .asleep)
    (alignedEventually : ∃ a, ∀ k ≥ a, ∀ i,
      (r.stateAt k (.inl i)).level = completedLevels W r k i)
    (haltImpliesConnected : ∀ k i, (r.stateAt k (.inl i)).phase = .halted →
      (CompletedJoinGraph W r k).Preconnected)
    (oneChangeRootPerLevel : ∀ a b, a < b → ∀ p q t u,
      W.source p = W.source q →
      r.events.get? a = some (.send p .changeRoot, t) →
      r.events.get? b = some (.send q .changeRoot, u) →
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level)
    (quiet : ∀ k, QuietSettledWaveAt r k) :
    (∃ k, (CompletedJoinGraph W r k).Preconnected) ∨
      ∃ n i e,
        (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.send p m, t)) ∧
        (∀ k ≥ n, ∀ p m t, r.events.get? k ≠ some (.receive p m, t)) ∧
        (∀ x, (r.stateAt n (.inl x)).phase ≠ .asleep) ∧
        (∀ x p m, (p, m) ∈ (r.stateAt n (.inl x)).inbox →
          DeferredAt (W.incident x) W.weight (r.stateAt n (.inl x)) p m) ∧
        (∀ x, (r.stateAt n (.inl x)).level = completedLevels W r n x) ∧
        (∀ x, (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level) ∧
        0 < (r.stateAt n (.inl i)).level ∧
        (¬ ∃ p, (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
          ¬ (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
          HasBranch (r.stateAt n) (W.source p) p) ∧
        (CompletedJoinGraph W r n).Reachable i (W.source e) ∧
        ¬ (CompletedJoinGraph W r n).Reachable i (W.target e) ∧
        (r.stateAt n (.inl (W.source e))).status e = .basic ∧
        ((∃ x, LevelDropsBetween r x 0 n) ∨
          (∃ p a d j l f t v labels,
            (CompletedJoinGraph W r n).Reachable i (W.source p) ∧
            (CompletedJoinGraph W r n).Reachable i (W.target p) ∧
            (r.stateAt n (.inl (W.source p))).phase = .searching ∧
            a < d ∧ d < j ∧ j < n ∧
            r.events.get? a = some (.send p (.initiate l f .searching), t) ∧
            WireOccurrenceMatch r p a d ∧
            r.events.get? j = some (.internal (W.target p) (), v) ∧
            inboxOccurrences W.toLinks r (W.target p) j =
              (d, W.reverse p, .initiate l f .searching) :: labels ∧
            (∀ h < n, ∀ debit : ReportDebitOccurrence W.toLinks r (W.source p) h,
              ∀ epoch : DebitRequestEpoch debit, epoch.requestSend ≠ a) ∧
            ((r.stateAt a (.inl (W.source p))).parent = some p ∨
              (∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r (W.source p) h q) ∨
              (∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.target p) h q))) ∨
          (∃ core birth, LogicalParticipationCore W r n i core birth ∧
            (∀ x, (CompletedJoinGraph W r n).Reachable i x →
              (r.stateAt n (.inl x)).phase = .settled) ∧
            ∃ a d j tx rx v ltail,
              let announced := (r.stateAt birth (.inl (W.target core))).level + 1
              birth < a ∧ a < d ∧ d < j ∧ j < n ∧
              r.events.get? a =
                some (.send (W.reverse core) (.initiate announced (W.weight core) .searching), tx) ∧
              r.events.get? d =
                some (.receive (W.reverse core) (.initiate announced (W.weight core) .searching), rx) ∧
              WireOccurrenceMatch r (W.reverse core) a d ∧
              r.events.get? j = some (.internal (W.source core) (), v) ∧
              inboxOccurrences W.toLinks r (W.source core) j =
                (d, core, .initiate announced (W.weight core) .searching) :: ltail ∧
              ((∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.source core) h q) ∨
               (NoInstallation r (W.source core) (j + 1) n ∧
                ((∃ r1 e', j < r1 ∧ r1 < n ∧
                    JoinCompletedAt W.toLinks r e' r1 ∧
                    ¬ (CompletedJoinGraph W r r1).Adj (W.source e') (W.target e') ∧
                    (CompletedJoinGraph W r n).Reachable i (W.source e') ∧
                    (CompletedJoinGraph W r n).Reachable i (W.target e') ∧
                    ((completedLevels W r r1 (W.source e') = completedLevels W r n i ∧
                      completedLevels W r r1 (W.target e') < completedLevels W r n i) ∨
                     (completedLevels W r r1 (W.target e') = completedLevels W r n i ∧
                      completedLevels W r r1 (W.source e') < completedLevels W r n i))) ∨
                  (∃ p', (CompletedJoinGraph W r n).Reachable i (W.target p') ∧
                    ((∃ a0 < n, Nonempty (AcceptExchange W.toLinks r a0 (W.source p') p')) ∨
                     (∃ b < n, ∃ wv u,
                       r.events.get? b = some (.send (W.reverse p') (.report (some wv)), u) ∧
                       ∃ k, b ≤ k ∧ k < n ∧ ∃ q, InstallsOn r (W.target p') k q))) ∨
                  (∃ x j'' u'' q k a0 l f t tail, j < j'' ∧ j'' < n ∧ k < j'' ∧ a0 < k ∧
                    r.events.get? j'' = some (.internal x (), u'') ∧
                    (r.stateAt j'' (.inl x)).bestHop = some q ∧
                    (r.stateAt j'' (.inl x)).status q = .rejected ∧
                    (CompletedJoinGraph W r n).Reachable i x ∧
                    Nonempty (AcceptExchange W.toLinks r a0 x q) ∧
                    r.events.get? k = some (.internal x (), t) ∧
                    (r.stateAt k (.inl x)).inbox = (q, .test l f) :: tail ∧
                    (r.stateAt k (.inl x)).bestHop = some q ∧
                    (r.stateAt k (.inl x)).status q = .basic ∧
                    (r.stateAt k (.inl x)).testing = none ∧
                    l ≤ (wake (W.incident x) W.weight {r.stateAt k (.inl x) with inbox := tail}).level ∧
                    f = (wake (W.incident x) W.weight {r.stateAt k (.inl x) with inbox := tail}).core ∧
                    ∃ name j_acc, j_acc < k ∧ f = some name ∧
                      ∃ xchg : AcceptExchange W.toLinks r j_acc x q,
                        ∃ s_t < k, ∃ v_t, r.events.get? s_t = some (.send (W.reverse q) (.test l f), v_t) ∧
                          ((∃ m, s_t ≤ m ∧ m < xchg.replyService ∧ ∃ u_m p_in level core_m mode_m rest_m,
                            core_m ≠ name ∧ r.events.get? m = some (.internal (W.target q) (), u_m) ∧
                            (r.stateAt m (.inl (W.target q))).inbox = (p_in, .initiate level core_m mode_m) :: rest_m ∧
                            (r.stateAt xchg.replyService (.inl (W.target q))).core = some core_m) ∨
                          (∃ m, xchg.replyService ≤ m ∧ m < s_t ∧ ∃ u_m p_in mode_m rest_m,
                            r.events.get? m = some (.internal (W.target q) (), u_m) ∧
                            (r.stateAt m (.inl (W.target q))).inbox = (p_in, .initiate l name mode_m) :: rest_m ∧
                            (r.stateAt m (.inl (W.target q))).core ≠ some name ∧
                            (r.stateAt m (.inl (W.target q))).level = l ∧
                            (u_m (.inl (W.target q))).level = l))) ∨
                  (∃ e_abs stage l_abs f_abs, stage < n ∧
                    Nonempty (SettledAbsorption W.toLinks r e_abs stage l_abs f_abs) ∧
                    (CompletedJoinGraph W r n).Reachable i (W.source e_abs)) ∨
                  (∃ a_tgt d'' j'' v_tgt z_tgt rx'' u'' tail'',
                    birth < a_tgt ∧ a_tgt < d'' ∧ d'' < j'' ∧ j'' < j ∧
                    r.events.get? a_tgt = some (.send (W.reverse core) (.report v_tgt), z_tgt) ∧
                    r.events.get? d'' = some (.receive (W.reverse core) (.report v_tgt), rx'') ∧
                    r.events.get? j'' = some (.internal (W.source core) (), u'') ∧
                    (r.stateAt j'' (.inl (W.source core))).inbox = (core, .report v_tgt) :: tail'') ∨
                  (∃ wt s a_tgt z z_tgt j1 j2 p1 p2,
                    j < s ∧ s < n ∧ birth < a_tgt ∧ a_tgt < n ∧ j1 < s ∧ j2 < a_tgt ∧
                    r.events.get? s = some (.send core (.report (some wt)), z) ∧
                    r.events.get? a_tgt =
                      some (.send (W.reverse core) (.report (some wt)), z_tgt) ∧
                    W.weight p1 = wt ∧ W.weight p2 = wt ∧
                    Nonempty (AcceptExchange W.toLinks r j1 (W.source p1) p1) ∧
                    Nonempty (AcceptExchange W.toLinks r j2 (W.source p2) p2) ∧
                    (BranchGraph W (r.stateAt s)).Reachable (W.source core) (W.source p1) ∧
                    (BranchGraph W (r.stateAt a_tgt)).Reachable (W.target core) (W.source p2) ∧
                    (p1 = p2 ∨ p2 = W.reverse p1))))))) := by
  rcases fair_execution_connected_or_settled_quiet_master_v6 fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n, i, e, noSend, noRecv, awakeN, deferred, aligned, minimal, posLev,
      unmarked, inside, outside, basic, branch⟩
  · exact Or.inl conn
  refine Or.inr ⟨n, i, e, noSend, noRecv, awakeN, deferred, aligned, minimal, posLev,
    unmarked, inside, outside, basic, ?_⟩
  by_cases hDrop : ∃ x, LevelDropsBetween r x 0 n
  · exact Or.inl hDrop
  have noDropN : ∀ m < n, ∀ y : Node,
      (r.stateAt m (.inl y)).level ≤ (r.stateAt (m + 1) (.inl y)).level := by
    intro m hm y
    by_contra hLt
    exact hDrop ⟨y, m, Nat.zero_le m, hm, Nat.lt_of_not_ge hLt⟩
  rcases branch with drop | searchObs | ⟨core, birth, cw, allSettled,
      a, d, j, tx, rx, v, ltail, ba, ad, dj, jn, evA, evD, wm, evJ, headOccJ, rest⟩
  · exact Or.inl drop
  · exact Or.inr (Or.inl searchObs)
  · refine Or.inr (Or.inr ⟨core, birth, cw, allSettled,
      a, d, j, tx, rx, v, ltail, ba, ad, dj, jn, evA, evD, wm, evJ, headOccJ, ?_⟩)
    rcases rest with lateReinst | ⟨steady, obs⟩
    · exact Or.inl lateReinst
    · refine Or.inr ⟨steady, ?_⟩
      rcases obs with obs1 | obs2 |
          ⟨x, j'', u'', q, k, a0, l, f, t, tail, hjlt, hj''n, hkj'', ha0k,
            evJ'', bestJ'', rejJ'', reachX, accX, evK, headK, bestK, basicK, testK, readyK, coreK⟩ |
          obs4 | obs5 | obs6
      · exact Or.inl obs1
      · exact Or.inr (Or.inl obs2)
      · have causeK : RejectedBestCause (W.incident x) W.weight
            {r.stateAt k (.inl x) with inbox := tail} q (.test l f) :=
          RejectedBestCause.test bestK basicK testK readyK coreK
        have hkn : k < n := Nat.lt_trans hkj'' hj''n
        obtain ⟨name, j_acc, hjk, hfName, xchg, s_t, hsk, v_t, sentS, hPeer⟩ :=
          same_core_basic_test_forces_peer_installation_of_quiet_settled_wave fair.1 evK headK causeK
            (fun m hm y => noDropN m (Nat.lt_trans hm hkn) y)
            (fun m _ => (certified m).counts)
            (fun m _ => quiet m)
        exact Or.inr (Or.inr (Or.inl
          ⟨x, j'', u'', q, k, a0, l, f, t, tail, hjlt, hj''n, hkj'', ha0k,
            evJ'', bestJ'', rejJ'', reachX, accX, evK, headK, bestK, basicK, testK, readyK, coreK,
            name, j_acc, hjk, hfName, xchg, s_t, hsk, v_t, sentS, hPeer⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl obs4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl obs5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr obs6))))

end DistributedAlgorithms.GHS.Protocol

