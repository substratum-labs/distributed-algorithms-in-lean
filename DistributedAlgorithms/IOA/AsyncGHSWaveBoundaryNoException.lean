import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryUpper
import DistributedAlgorithms.IOA.AsyncGHSCoreExceptionObstruction
import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryUpper
import DistributedAlgorithms.IOA.AsyncGHSRejectedBestQuietElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ b < a, WaveBoundaryCertificate W r b` and acyclic
`BranchGraph W (r.stateAt a)`, NO `CoreRankOriginException` can occur at any
time `n ≤ a`. -/
theorem no_core_rank_origin_exception_of_wave_boundary
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a n name level} (hna : n ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (exc : CoreRankOriginException W r n name level) : False := by
  have hForestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hna)
  have hEarlierBndN : ∀ k < n, BoundaryCertificate W r k :=
    fun k hk => (hEarlier k (hk.trans_le hna)).ext.boundary
  rcases exc.prior_drop_or_connect_obstruction run distinct onePort hForestN hEarlierBndN with
    ⟨z, hzn, i, hDrop⟩ | ⟨p, h, s_c, stage, tag, t, _hStLt, _hScLt, hhn, _hName, _hSend, hObs⟩
  · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
      (hEarlier z (hzn.trans_le hna)).wave i))
  · have hQuietSt : ∀ m < stage, QuietSettledWaveAt r m :=
      fun m hm => (hEarlier m (by omega)).ext.quietWave
    rcases hObs.drop_of_quiet_settled_wave hQuietSt with ⟨z, hzh, y, hDrop⟩
    exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
      (hEarlier z (by omega)).wave y))

/-- Under `∀ b < a, WaveBoundaryCertificate W r b` and acyclic
`BranchGraph W (r.stateAt a)`, any stored core `some f` at `(b, x)` (`b ≤ n ≤ a`)
comes from a `CompletedRankOrigin` in `x`'s `CompletedJoinGraph W r n` component
(with zero `CoreRankOriginException` bailout). -/
theorem wave_boundary_stored_core_has_completed_rank_origin
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a n b x name} (hbn : b ≤ n) (hna : n ≤ a)
    (stored : (r.stateAt b (.inl x)).core = some name)
    (hEarlier : ∀ m < a, WaveBoundaryCertificate W r m)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    ∃ p h, W.weight p = name ∧ h < n ∧
      CompletedRankOrigin W r p h (r.stateAt b (.inl x)).level ∧
      (CompletedJoinGraph W r n).Reachable x (W.source p) := by
  have hForestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hna)
  have hEarlierBndN : ∀ k < n, BoundaryCertificate W r k :=
    fun k hk => (hEarlier k (hk.trans_le hna)).ext.boundary
  rcases stored_core_completed_rank_origin_or_exception run distinct onePort hbn stored hForestN hEarlierBndN with
    hOrig | hExc
  · exact hOrig
  · exact (no_core_rank_origin_exception_of_wave_boundary run distinct onePort hna hEarlier forestA hExc).elim

/-- Under `∀ b < a, WaveBoundaryCertificate W r b` and acyclic
`BranchGraph W (r.stateAt a)`, if `x` and `y` are reachable in
`CompletedJoinGraph W r n` (`n ≤ a`), `completedLevels W r n x = level`, and
`(r.stateAt b1 (.inl x))` (`b1 ≤ n`) and `(r.stateAt b2 (.inl y))` (`b2 ≤ n`)
both have stored `.level = level` with stored cores `some first` and
`some second`, then `first = second`. -/
theorem wave_boundary_same_completed_rank_same_core
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a n b1 b2 x y first second level}
    (hb1 : b1 ≤ n) (hb2 : b2 ≤ n) (hna : n ≤ a)
    (firstCore : (r.stateAt b1 (.inl x)).core = some first)
    (secondCore : (r.stateAt b2 (.inl y)).core = some second)
    (firstLevel : (r.stateAt b1 (.inl x)).level = level)
    (secondLevel : (r.stateAt b2 (.inl y)).level = level)
    (connected : (CompletedJoinGraph W r n).Reachable x y)
    (rank : completedLevels W r n x = level)
    (hEarlier : ∀ m < a, WaveBoundaryCertificate W r m)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic) :
    first = second := by
  by_contra hNe
  have hForestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hna)
  have hEarlierBndN : ∀ k < n, BoundaryCertificate W r k :=
    fun k hk => (hEarlier k (hk.trans_le hna)).ext.boundary
  rcases different_stored_cores_at_one_completed_rank_require_prior_exception run distinct onePort
      hb1 hb2 firstCore secondCore firstLevel secondLevel hNe connected rank hForestN hEarlierBndN with
    hExc | hExc
  · exact no_core_rank_origin_exception_of_wave_boundary run distinct onePort hna hEarlier forestA hExc
  · exact no_core_rank_origin_exception_of_wave_boundary run distinct onePort hna hEarlier forestA hExc

/-- Under `∀ b < a, WaveBoundaryCertificate W r b` and acyclic
`BranchGraph W (r.stateAt a)`, any rejected saved `bestHop = some q` at `(n, x)`
(`n ≤ a`) implies `(CompletedJoinGraph W r n).Reachable x (W.target q)` together
with an `AcceptExchange` witness at `j < n`, a peer `.test l (some name)` send at
`s < n`, and an intervening `Initiate` service at `m ∈ [s, xchg.replyService)`
at `W.target q` installing `core ≠ name` (matching `W.target q`'s core at
`xchg.replyService`). -/
theorem wave_boundary_rejected_best_hop_connected
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a n x q} (hna : n ≤ a)
    (hEarlier : ∀ m < a, WaveBoundaryCertificate W r m)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (best : (r.stateAt n (.inl x)).bestHop = some q)
    (rejected : (r.stateAt n (.inl x)).status q = .rejected) :
    (CompletedJoinGraph W r n).Reachable x (W.target q) ∧
      ∃ j < n, ∃ xchg : AcceptExchange W.toLinks r j x q,
        ∃ name core, core ≠ name ∧
          (r.stateAt xchg.replyService (.inl (W.target q))).core = some core ∧
          ∃ s < n, ∃ l v,
            r.events.get? s = some (.send (W.reverse q) (.test l (some name)), v) ∧
            ∃ m, s ≤ m ∧ m < xchg.replyService ∧
              ∃ u p_in level mode rest,
                r.events.get? m = some (.internal (W.target q) (), u) ∧
                (r.stateAt m (.inl (W.target q))).inbox = (p_in, .initiate level core mode) :: rest := by
  have hForestN : (BranchGraph W (r.stateAt n)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hna)
  have hLinkedN : InitiatesUseCompletedLinks W r n :=
    fun m hm => (hEarlier m (hm.trans_le hna)).ext.boundary.completedInitiate
  have hNoDropN : ∀ m < n, ∀ y : Node,
      (r.stateAt m (.inl y)).level ≤ (r.stateAt (m + 1) (.inl y)).level :=
    fun m hm y => strict_initiate_wave_no_level_drop run (hEarlier m (hm.trans_le hna)).wave y
  have hCountsN : ∀ m < n, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
    fun m hm => (hEarlier m (hm.trans_le hna)).ext.boundary.counts
  have hQuietN : ∀ m < n, QuietSettledWaveAt r m :=
    fun m hm => (hEarlier m (hm.trans_le hna)).ext.quietWave
  obtain ⟨k, hkn, _, _, l, f, t, tail, _, evK, headK, bestK, basicK, testK, readyK, coreK⟩ :=
    rejected_best_hop_has_accept_and_same_core_test run distinct onePort n hForestN hLinkedN hCountsN best rejected
  have causeK : RejectedBestCause (W.incident x) W.weight
      {r.stateAt k (.inl x) with inbox := tail} q (.test l f) :=
    RejectedBestCause.test bestK basicK testK readyK coreK
  obtain ⟨name, j, hjk, rfl, xchg, s, hsk, v, hSendS, hPeer⟩ :=
    same_core_basic_test_forces_peer_installation_of_quiet_settled_wave run evK headK causeK
      (fun m hm => hNoDropN m (hm.trans hkn))
      (fun m hm => hCountsN m (hm.trans hkn))
      (fun m hm => hQuietN m (hm.trans hkn))
  rcases hPeer with
    ⟨m, hsm, hmx, u, p_in, level, core, mode, rest, hCoreNe, evM, headM, hCoreReply⟩ |
    ⟨m, _hxm, hms, _u, p_in, mode, rest, _evM, headM, _hCoreNe, hLevPre, _hLevPost⟩
  · -- Arm 1: `(k, x)` has `core = some name`, and `(s, W.target q)` sent `.test l (some name)`.
    -- Both connect in `CompletedJoinGraph W r n` to the unique edge of weight `name`!
    have hLinkedK : InitiatesUseCompletedLinks W r k :=
      fun z hz => hLinkedN z (hz.trans hkn)
    have hLinkedS : InitiatesUseCompletedLinks W r s :=
      fun z hz => hLinkedN z ((hz.trans hsk).trans hkn)
    have hCoreX : (r.stateAt k (.inl x)).core = some name := by
      have hWakeCore : ∀ (ports : List Port) (w : Port → Nat) (s : State Port),
          (wake ports w s).core = s.core := by
        intro ports w s; unfold wake; split
        · cases least w ports <;> rfl
        · rfl
      rw [hWakeCore] at coreK
      exact coreK.symm
    obtain ⟨e1, hW1, _, hR1Src, hR1Tgt⟩ := stored_core_in_completed_component W run hLinkedK hCoreX
    have hCoreS : (r.stateAt s (.inl (W.target q))).core = some name := by
      have hMeta := (sent_test_has_current_metadata run hSendS).2
      rw [W.source_reverse q] at hMeta
      exact hMeta
    obtain ⟨e2, hW2, _, hR2Src, hR2Tgt⟩ := stored_core_in_completed_component W run hLinkedS hCoreS
    have hEdgeMem : ∀ e : Port, s(W.source e, W.target e) ∈ W.graph.edgeSet :=
      fun e => (W.adjacent_iff ..).mpr ⟨e, rfl, rfl⟩
    have hEdgeEq : s(W.source e2, W.target e2) = s(W.source e1, W.target e1) := by
      apply distinct (hEdgeMem e2) (hEdgeMem e1)
      rw [← W.correct_weight, ← W.correct_weight, hW2, hW1]
    have hR2ToE1 : (CompletedJoinGraph W r s).Reachable (W.target q) (W.source e1) := by
      rcases Sym2.eq_iff.mp hEdgeEq with ⟨hEq, _⟩ | ⟨_, hEq⟩
      · exact hEq ▸ hR2Src
      · exact hEq ▸ hR2Tgt
    have hR1 : (CompletedJoinGraph W r n).Reachable x (W.source e1) :=
      hR1Src.mono (completed_join_graph_mono W hkn.le)
    have hR2 : (CompletedJoinGraph W r n).Reachable (W.target q) (W.source e1) :=
      hR2ToE1.mono (completed_join_graph_mono W (hsk.trans hkn).le)
    exact ⟨hR1.trans hR2.symm, j, hjk.trans hkn, xchg, name, core, hCoreNe, hCoreReply,
      s, hsk.trans hkn, l, v, hSendS, m, hsm, hmx, u, p_in, level, mode, rest, evM, headM⟩
  · -- Arm 2: same-level installation at `m < s < k < n`, refuted by `StrictInitiateWave`!
    have hStrict := strict_initiate_wave_strict_install run (hEarlier m (by omega)).wave headM
    omega


end DistributedAlgorithms.GHS.Protocol

