import DistributedAlgorithms.IOA.AsyncGHSSettledQuietRejectedBestReduction

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Master V5 refinement of the positive-level quiet minimum frontier,
plugging `rejected_best_hop_has_accept_and_same_core_test` into
`fair_execution_connected_or_settled_quiet_master_v4`.

In the all-settled branch, the opaque `bestHop = some q ∧ status q = .rejected`
obstruction at `j''` (`j < j'' < n`) is sharpened with an explicit
`AcceptExchange` (`a0 < k < j''`) on `q` and a same-core rejecting-test service
configuration at `k < j''` inside `i`'s component. -/
theorem fair_execution_connected_or_settled_quiet_master_v5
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
      (r.stateAt a (.inl (W.source p))).level < (r.stateAt b (.inl (W.source q))).level) :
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
                    f = (wake (W.incident x) W.weight {r.stateAt k (.inl x) with inbox := tail}).core) ∨
                  (∃ e_abs stage l_abs f_abs, stage < n ∧
                    Nonempty (SettledAbsorption W.toLinks r e_abs stage l_abs f_abs) ∧
                    (CompletedJoinGraph W r n).Reachable i (W.source e_abs)) ∨
                  (∃ a_tgt d'' j'' v_tgt z_tgt rx'' u'' tail'',
                    birth < a_tgt ∧ a_tgt < d'' ∧ d'' < j'' ∧ j'' < j ∧
                    r.events.get? a_tgt = some (.send (W.reverse core) (.report v_tgt), z_tgt) ∧
                    r.events.get? d'' = some (.receive (W.reverse core) (.report v_tgt), rx'') ∧
                    r.events.get? j'' = some (.internal (W.source core) (), u'') ∧
                    (r.stateAt j'' (.inl (W.source core))).inbox = (core, .report v_tgt) :: tail'') ∨
                  (∃ wt s a_tgt z z_tgt, j < s ∧ s < n ∧ birth < a_tgt ∧ a_tgt < n ∧
                    r.events.get? s = some (.send core (.report (some wt)), z) ∧
                    r.events.get? a_tgt =
                      some (.send (W.reverse core) (.report (some wt)), z_tgt))))))) := by
  rcases fair_execution_connected_or_settled_quiet_master_v4 fair networkConnected distinct onePort
      live certified woken alignedEventually haltImpliesConnected oneChangeRootPerLevel with
    conn | ⟨n, i, e, noSend, noRecv, awakeN, deferred, aligned, minimal, posLev,
      unmarked, inside, outside, basic, branch⟩
  · exact Or.inl conn
  refine Or.inr ⟨n, i, e, noSend, noRecv, awakeN, deferred, aligned, minimal, posLev,
    unmarked, inside, outside, basic, ?_⟩
  rcases branch with drop | searchObs | ⟨core, birth, cw, allSettled,
      a, d, j, tx, rx, v, ltail, ba, ad, dj, jn, evA, evD, wm, evJ, headOccJ, rest⟩
  · exact Or.inl drop
  · exact Or.inr (Or.inl searchObs)
  · refine Or.inr (Or.inr ⟨core, birth, cw, allSettled,
      a, d, j, tx, rx, v, ltail, ba, ad, dj, jn, evA, evD, wm, evJ, headOccJ, ?_⟩)
    rcases rest with lateReinst | ⟨steady, obs⟩
    · exact Or.inl lateReinst
    · refine Or.inr ⟨steady, ?_⟩
      rcases obs with obs1 | obs2 | ⟨x, j'', q, u'', jLtJ'', j''n, evJ'', bhJ'', rejJ'', reachX⟩ |
          obs4 | obs5 | obs6
      · exact Or.inl obs1
      · exact Or.inr (Or.inl obs2)
      · obtain ⟨T, minimum⟩ := GHS.exists_minimum_tree networkConnected W.edgeWeight
        have forestJ'' : (BranchGraph W (r.stateAt j'')).IsAcyclic :=
          minimum.1.2.isAcyclic.anti (branch_graph_le_minimum_tree_of_certified_staging fair.1 minimum distinct
            (fun k _ e' tag action state event absent queued missing =>
              ((certified k).staging e' tag ⟨action, state, event, absent, queued, missing⟩).1))
        obtain ⟨k, kLtJ'', a0, a0LtK, l, f, t, tail, acc, evK, headK, bK, basK, qK, lLe, fEq⟩ :=
          rejected_best_hop_has_accept_and_same_core_test fair.1 distinct onePort j''
            forestJ'' (fun m _ p lm fm mm tm sm => (certified m).completedInitiate p lm fm mm tm sm)
            (fun m _ => (certified m).counts) bhJ'' rejJ''
        exact Or.inr (Or.inr (Or.inl ⟨x, j'', u'', q, k, a0, l, f, t, tail, jLtJ'', j''n, kLtJ'', a0LtK,
          evJ'', bhJ'', rejJ'', reachX, acc, evK, headK, bK, basK, qK, lLe, fEq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl obs4)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl obs5))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr obs6))))


end DistributedAlgorithms.GHS.Protocol

