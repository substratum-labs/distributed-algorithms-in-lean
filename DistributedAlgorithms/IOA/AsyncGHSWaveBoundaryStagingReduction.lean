import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryNoException
import DistributedAlgorithms.IOA.AsyncGHSWinningStagingBridge
import DistributedAlgorithms.IOA.AsyncGHSPendingChangeRootAccept
import DistributedAlgorithms.IOA.AsyncGHSTestNamed

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- For an execution `run` on a finite graph (`Fintype Node`, `IsMinimumTree`,
`distinct`, `onePort`), under `0 < a`, `∀ b < a, WaveBoundaryCertificate W r b`,
and `BranchGraph W (r.stateAt a) ≤ T`, any Component 3 (`staging`) failure at
`a` yields at the same time `a` some winning `FreshConnectStaging W r e' tag' a`
with `(r.stateAt a (.inl (W.source e'))).level = tag'` that satisfies either:
1. rank lag `tag' < completedLevels W r a (W.source e')` (the case where
   `W.source e'` and `W.target e'` are already reachable in
   `CompletedJoinGraph W r a` is reduced into this rank-lag arm), or
2. a crossing cut on a `.basic` port (`status e' = .basic`) with a strictly
   lighter completed-cut exit `q` and a `WinningParentReportAt` / pending-join
   route witness. -/
theorem wave_boundary_staging_failure_classified [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {a T e tag}
    (haPos : 0 < a)
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hInTree : BranchGraph W (r.stateAt a) ≤ T)
    (hStaging : FreshConnectStaging W r e tag a)
    (hUnsupported : ¬ (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))) :
    ∃ e' tag', FreshConnectStaging W r e' tag' a ∧
      WinningConnectAt W r e' a ∧
      (r.stateAt a (.inl (W.source e'))).level = tag' ∧
      (tag' < completedLevels W r a (W.source e') ∨
        ((r.stateAt a (.inl (W.source e'))).status e' = .basic ∧
          ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target e') ∧
          (∃ q, (CompletedJoinGraph W r a).Reachable (W.source e') (W.source q) ∧
            ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target q) ∧
            W.weight q < W.weight e') ∧
          ∃ root k, k ≤ a ∧ WinningParentReportAt r root k ∧
            (candidateWeight (r.stateAt a (.inl (W.source e'))).bestWeight ≤
              candidateWeight (r.stateAt k (.inl root)).bestWeight ∨
              ChangeRootWeightObstruction W.toLinks r a a) ∧
            ((CompletedJoinGraph W r a).Reachable (W.source e') root ∨
              ∃ p, PendingJoin W.toLinks (r.stateAt a) p ∧
                MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
                  (W.source p) (W.target p) ∧
                (((CompletedJoinGraph W r a).Reachable (W.source e') (W.source p) ∧
                    ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                    W.weight p < W.weight e') ∨
                 ((CompletedJoinGraph W r a).Reachable (W.source e') (W.target p) ∧
                    ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p)))))) := by
  have hForestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hInTree
  have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
    wave_boundary_upper_impossible run distinct onePort haPos hEarlier hForestA
  have hBounded : ∀ j < a + 1, ∀ v, (r.stateAt j (.inl v)).level ≤ completedLevels W r j v := by
    intro j hj v
    by_cases hja : j < a
    · exact (hEarlier j hja).ext.boundary.upper v
    · have hEq : j = a := by omega
      rw [hEq]; exact hUpperA v
  have hLinked : InitiatesUseCompletedLinks W r (a + 1) := by
    intro j hj p l f mode t hSent
    by_cases hja : j < a
    · exact (hEarlier j hja).ext.boundary.completedInitiate p l f mode t hSent
    · have hEq : j = a := by omega
      rw [hEq] at hSent ⊢
      exact wave_boundary_completed_initiate_impossible run distinct onePort hEarlier hUpperA hForestA hSent
  obtain ⟨a', ha'Lt, ⟨e', tag', hStg', hWin', hLev', hArms⟩, _, _, _, _⟩ :=
    earliest_unsupported_staging_has_lag_winning_route_or_cycle run minimum distinct onePort
      hBounded hLinked ⟨a, Nat.lt_succ_self a, e, tag, hStaging, hUnsupported⟩
  -- Pin `a' = a` using `(hEarlier a' _).ext.boundary.staging`.
  have ha'Eq : a' = a := by
    by_contra hNe
    have ha'LtA : a' < a := by omega
    have hCert := (hEarlier a' ha'LtA).ext.boundary.staging e' tag' hStg'
    rcases hArms with hLag | ⟨hNotReach, ⟨q, hRqSrc, hRqTgt, hWq⟩, _⟩ | ⟨hReach, _⟩
    · omega
    · have hLe := hCert.1.2.2 (W.source q) (W.target q) hRqSrc hRqTgt ((W.adjacent_iff ..).mpr ⟨q, rfl, rfl⟩)
      rw [← W.correct_weight, ← W.correct_weight] at hLe
      omega
    · exact hCert.1.2.1 hReach
  subst a'
  refine ⟨e', tag', hStg', hWin', hLev', ?_⟩
  obtain ⟨actA, stA, evA, hAbsA, hQueA, hFreshA⟩ := hStg'
  have hNotBranchA : (r.stateAt a (.inl (W.source e'))).status e' ≠ .branch :=
    connect_generation_requires_unselected run evA hAbsA hQueA
  rcases hArms with hLag | ⟨hNotReach, hLighter, hRoute⟩ | ⟨hReach, _hCycle⟩
  · exact Or.inl hLag
  · -- Arm 2: crossing cut ⇒ `status e' ≠ .rejected`, hence `.basic`!
    have hBestA : (r.stateAt a (.inl (W.source e'))).bestHop = some e' := hWin'.1
    have hNotRejA : (r.stateAt a (.inl (W.source e'))).status e' ≠ .rejected := fun hRej =>
      hNotReach (wave_boundary_rejected_best_hop_connected run distinct onePort (le_refl a)
        hEarlier hForestA hBestA hRej).1
    have hBasicA : (r.stateAt a (.inl (W.source e'))).status e' = .basic := by
      cases hSt : (r.stateAt a (.inl (W.source e'))).status e' with
      | basic => rfl
      | branch => exact (hNotBranchA hSt).elim
      | rejected => exact (hNotRejA hSt).elim
    exact Or.inr ⟨hBasicA, hNotReach, hLighter, hRoute⟩
  · -- Arm 3: `(CompletedJoinGraph W r a).Reachable (W.source e') (W.target e')` ⇒ force Arm 1 (`tag' < completedLevels`).
    left
    have hLeRank : tag' ≤ completedLevels W r a (W.source e') := by
      rw [← hLev']; exact hUpperA (W.source e')
    by_contra hNotLt
    have hEqRank : tag' = completedLevels W r a (W.source e') := by omega
    have hLinkedA : InitiatesUseCompletedLinks W r a :=
      fun j hj => (hEarlier j hj).ext.boundary.completedInitiate
    obtain ⟨j_acc, hjAccLt, u_acc, tail_acc, _evAcc, headAcc, hNoInstAcc, _hBwAcc, _⟩ :=
      best_hop_on_open_link_has_uninterrupted_accept run (le_refl a) hWin'.1 hFreshA hLinkedA
    -- At `j_acc < a`, `(e', .accept)` is in inbox, so `testing = some e'` (`buffered_test_reply_matches`),
    -- hence `status e' ≠ .rejected` (`active_port_unrejected_invariant`) and `status e' ≠ .branch` (`branch_persists`).
    have hMemAcc : (e', Packet.accept) ∈ (r.stateAt j_acc (.inl (W.source e'))).inbox :=
      headAcc ▸ List.mem_cons_self ..
    have hSlotAcc : (r.stateAt j_acc (.inl (W.source e'))).testing = some e' :=
      (buffered_test_reply_matches W.toLinks run j_acc hMemAcc rfl (hEarlier j_acc hjAccLt).ext.boundary.counts).2
    have hNotRejAcc : (r.stateAt j_acc (.inl (W.source e'))).status e' ≠ .rejected :=
      active_port_unrejected_invariant.stateAt run j_acc (W.source e') e' hSlotAcc
    have hNotBranchAcc : (r.stateAt j_acc (.inl (W.source e'))).status e' ≠ .branch := fun hBr =>
      hNotBranchA (branch_persists run.2 hjAccLt.le hBr)
    have hBasicAcc : (r.stateAt j_acc (.inl (W.source e'))).status e' = .basic := by
      cases hSt : (r.stateAt j_acc (.inl (W.source e'))).status e' with
      | basic => rfl
      | branch => exact (hNotBranchAcc hSt).elim
      | rejected => exact (hNotRejAcc hSt).elim
    obtain ⟨x, _hNoInstX, hLevAccEq, hCoreAccEq⟩ :=
      buffered_basic_accept_tag_preserved_of_quiet_settled_wave run hMemAcc hBasicAcc
        (fun k hk => (hEarlier k (hk.trans_lt hjAccLt)).ext.boundary.counts)
        (fun k hk => (hEarlier k (hk.trans hjAccLt)).ext.quietWave)
    have hLevAccA : (r.stateAt j_acc (.inl (W.source e'))).level = tag' := by
      have hConst : ∀ d, j_acc + d ≤ a →
          (r.stateAt (j_acc + d) (.inl (W.source e'))).level = (r.stateAt j_acc (.inl (W.source e'))).level := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          have hStepEq : (r.stateAt (j_acc + d + 1) (.inl (W.source e'))).level =
              (r.stateAt (j_acc + d) (.inl (W.source e'))).level := by
            cases hEv : r.events.get? (j_acc + d) with
            | none => simp [Path.stateAt, hEv]
            | some next =>
              obtain ⟨act, u⟩ := next
              have hPost : r.stateAt (j_acc + d + 1) = u := by simp only [Path.stateAt, hEv]
              rw [hPost]
              have hP := (run.2 (j_acc + d) act u hEv).2 (.inl (W.source e'))
              unfold Participates at hP
              split at hP
              · rw [← hP]
              · rcases local_level_cases hP
                    (sleeping_core_invariant.stateAt run (j_acc + d) (W.source e'))
                    (coreless_level_invariant.stateAt run (j_acc + d) (W.source e')) with
                  hEq | ⟨p_in, c_in, m_in, tl_in, rfl, hHd⟩
                · exact hEq
                · exact (hNoInstAcc (j_acc + d) (by omega) (by omega) u p_in _ c_in m_in tl_in hEv hHd).elim
          exact hStepEq.trans (ih (by omega))
      have hA := hConst (a - j_acc) (by omega)
      have hSub : j_acc + (a - j_acc) = a := by omega
      rw [hSub, hLev'] at hA
      exact hA.symm
    have hTestLevEq : x.testLevel = tag' := hLevAccEq.symm.trans hLevAccA
    obtain ⟨c1, hCoreC1⟩ := Option.ne_none_iff_exists'.mp
      (sent_test_has_name run x.testSend e' x.testLevel x.testCore x.afterTestSend x.testSendEvent)
    have hCoreAccC1 : (r.stateAt j_acc (.inl (W.source e'))).core = some c1 :=
      hCoreAccEq.trans hCoreC1
    -- At `x.replyService < j_acc < a`, `W.target e'` has `level ≥ x.testLevel = tag'` and `core ≠ some c1`.
    have hReplyLtA : x.replyService < a :=
      (x.timeSend.trans (x.timeDelivery.trans x.timeBuffered)).trans hjAccLt
    have hWakeCore : ∀ (ports : List Port) (w : Port → Nat) (s : State Port),
        (wake ports w s).core = s.core := by
      intro ports w s; unfold wake; split
      · cases least w ports <;> rfl
      · rfl
    have hWakeLev : (wake (W.incident (W.target e')) W.weight
        {r.stateAt x.replyService (.inl (W.target e')) with inbox := x.replyTail}).level =
        (r.stateAt x.replyService (.inl (W.target e'))).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run x.replyService (W.target e')
          (sleeping_core_invariant.stateAt run x.replyService (W.target e') hAsl))
    have hReplyLevGe : tag' ≤ (r.stateAt x.replyService (.inl (W.target e'))).level := by
      have hR := x.replyReady
      rw [hWakeLev] at hR
      omega
    have hReplyLevLe : (r.stateAt x.replyService (.inl (W.target e'))).level ≤ tag' := by
      have hU := (hEarlier x.replyService hReplyLtA).ext.boundary.upper (W.target e')
      have hM := completedLevels_mono (r := r) W hReplyLtA.le (W.target e')
      have hR := completedLevels_eq_of_reachable W hReach
      omega
    have hReplyLevEq : (r.stateAt x.replyService (.inl (W.target e'))).level = tag' :=
      le_antisymm hReplyLevLe hReplyLevGe
    have hTagPos : 0 < tag' := by
      have hEvTest : r.events.get? x.testSend = some (.send e' (.test x.testLevel (some c1)), x.afterTestSend) := by
        rw [← hCoreC1]; exact x.testSendEvent
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLevSucc, _⟩ := sent_test_has_core_seed run hEvTest
      omega
    have hReplyCoreSome : ∃ c2, (r.stateAt x.replyService (.inl (W.target e'))).core = some c2 := by
      cases hC : (r.stateAt x.replyService (.inl (W.target e'))).core with
      | none =>
        have hZ := coreless_level_invariant.stateAt run x.replyService (W.target e') hC
        omega
      | some c2 => exact ⟨c2, rfl⟩
    obtain ⟨c2, hCoreC2⟩ := hReplyCoreSome
    have hC1EqC2 : c1 = c2 :=
      wave_boundary_same_completed_rank_same_core run distinct onePort
        hjAccLt.le hReplyLtA.le (le_refl a) hCoreAccC1 hCoreC2 hLevAccA hReplyLevEq
        hReach hEqRank.symm hEarlier hForestA
    have hForeign := x.replyForeign
    rw [hCoreC1, hWakeCore] at hForeign
    exact hForeign (hC1EqC2 ▸ hCoreC2.symm)


end DistributedAlgorithms.GHS.Protocol

