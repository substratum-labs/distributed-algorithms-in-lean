import DistributedAlgorithms.IOA.AsyncGHSTimedComponentConnect
import DistributedAlgorithms.IOA.AsyncGHSFullTimeBound

namespace DistributedAlgorithms.GHS.Protocol

open IOA
open SimpleGraph
open scoped NNReal

section TimedLevelStepGlobal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : IOA.Path (Config Node Port) (Action Node Port)}

/-- Concrete operational per-level elapsed-time cap derived purely from the IOA task caps
`(ell, ellH, d)` and finite network sizes `(N, P)`. Covers both level `0` (`4 * N • Δ`) and
every positive level `l > 0` (`2 * N • Δ` alignment + `(4 * P + 5 * N + 10) • Δ` parallel
component connect + `N * (2 * N + 1) • Δ` weight-ordered join completion). -/
def OperationalLevelStepCap (N P : Nat) (ell ellH d : Duration) : ℝ≥0 :=
  (4 * P + 2 * N * N + 8 * N + 10) • StaticHopCap N P ell ellH d

private lemma awake_persists_global
    (run : r.IsExecution (network W.toLinks)) {i : Node} {a b : Nat}
    (hab : a ≤ b) (hAw : (r.stateAt a (.inl i)).phase ≠ .asleep) :
    (r.stateAt b (.inl i)).phase ≠ .asleep := by
  induction b, hab using Nat.le_induction with
  | base => exact hAw
  | succ k hk ih =>
    cases hEv : r.events.get? k with
    | none => simpa only [Path.stateAt, hEv] using ih
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hPart := (run.2 k act u hEv).2 (.inl i)
      unfold Participates at hPart; split at hPart
      · rw [hPart]; exact ih
      · cases act with
        | respond _ x => exact x.elim
        | stop _ | receive _ _ => obtain ⟨_, hEq⟩ := hPart; rw [hEq]; exact ih
        | send _ _ => obtain ⟨_, _, _, _, hEq⟩ := hPart; rw [hEq]; exact ih
        | invoke _ x =>
          cases x; obtain ⟨_, hEq⟩ := hPart; rw [hEq]
          unfold wakeInput; cases (r.stateAt k (.inl i)).stopped
          · simp [wake, ih]
          · simp [ih]
        | internal j x =>
          cases x; obtain ⟨hEqJ, _, _, hNe, _, hEq⟩ := hPart; subst j
          obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
          rw [hEq]; unfold handle; rw [hInb]; dsimp only
          let s0 : State Port := {r.stateAt k (.inl i) with inbox := tl}
          have hAw0 : s0.phase ≠ .asleep := ih
          have hWk : wake (W.incident i) W.weight s0 = s0 := by unfold wake; simp [hAw0]
          have hRel : ∀ st : State Port, st.phase ≠ .asleep → (relayReport st).phase ≠ .asleep := by
            intro st hA; unfold relayReport; split_ifs
            · cases st.parent <;> simp [emit, hA]
            · exact hA
          have hFol : ∀ st : State Port, st.phase ≠ .asleep → (followBest st).phase ≠ .asleep := by
            intro st hA; unfold followBest; cases st.bestHop with
            | none => exact hA
            | some _ => dsimp only; split_ifs <;> simp [emit, select, hA]
          have hPr : ∀ st : State Port, st.phase ≠ .asleep → (probe (W.incident i) W.weight st).phase ≠ .asleep := by
            intro st hA; unfold probe
            cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident i)) with
            | none => exact hRel {st with testing := none} hA
            | some _ => simp [emit, hA]
          cases pkt with
          | initiate l0 f0 m0 =>
            change (dispatch (W.incident i) W.weight s0 q (.initiate l0 f0 m0)).phase ≠ .asleep
            unfold dispatch receiveInitiate; dsimp only
            cases m0 with
            | settled => simp
            | searching => simp only [↓reduceIte]; exact hPr _ (by simp)
          | connect kc =>
            change (dispatch (W.incident i) W.weight s0 q (.connect kc)).phase ≠ .asleep
            unfold dispatch receiveConnect; dsimp only; rw [hWk]
            by_cases h1 : kc < s0.level
            · rw [ite_eq_left h1]; cases s0.core with
              | none => simp [select, hAw0]
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hAw0]
            · rw [ite_eq_right h1]; by_cases h2 : s0.status q = .basic
              · rw [ite_eq_left h2]; simp [defer, hAw0]
              · rw [ite_eq_right h2]; simp [emit, hAw0]
          | test lt ft =>
            change (dispatch (W.incident i) W.weight s0 q (.test lt ft)).phase ≠ .asleep
            unfold dispatch receiveTest; dsimp only; rw [hWk]
            by_cases h1 : lt > s0.level
            · rw [ite_eq_left h1]; simp [defer, hAw0]
            · rw [ite_eq_right h1]; by_cases h2 : ft ≠ s0.core
              · rw [ite_eq_left h2]; simp [emit, hAw0]
              · rw [ite_eq_right h2]; by_cases h3 : s0.testing = some q
                · rw [ite_eq_left h3]; apply hPr; unfold rejectBasic; split_ifs <;> exact hAw0
                · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hAw0
          | accept =>
            change (dispatch (W.incident i) W.weight s0 q .accept).phase ≠ .asleep
            unfold dispatch; apply hRel; unfold updateBest; split_ifs <;> exact hAw0
          | reject =>
            change (dispatch (W.incident i) W.weight s0 q .reject).phase ≠ .asleep
            unfold dispatch; apply hPr; unfold rejectBasic; split_ifs <;> exact hAw0
          | report w0 =>
            change (dispatch (W.incident i) W.weight s0 q (.report w0)).phase ≠ .asleep
            unfold dispatch receiveReport; dsimp only; split_ifs
            · apply hRel; unfold updateBest; split_ifs <;> exact hAw0
            · simp [defer, hAw0]
            · exact hFol s0 hAw0
            · simp
            · exact hAw0
          | changeRoot =>
            change (dispatch (W.incident i) W.weight s0 q .changeRoot).phase ≠ .asleep
            unfold dispatch; exact hFol s0 hAw0

/-- Any pending `Connect tag` on port `q` at step `t` implies `HasBranch` at `W.source q` and
has an earlier staging step `q_s < t` where `(q, .connect tag)` entered `W.source q`'s outbox. -/
private lemma pending_connect_has_branch_and_staging
    (run : r.IsExecution (network W.toLinks))
    {t tag : Nat} {q : Port}
    (hPend : Packet.connect tag ∈ pendingOn W.toLinks (r.stateAt t) q) :
    HasBranch (r.stateAt t) (W.source q) q ∧
    ∃ q_s < t, ∃ act_s u_s,
      r.events.get? q_s = some (act_s, u_s) ∧
      (q, Packet.connect tag) ∉ (r.stateAt q_s (.inl (W.source q))).outbox ∧
      (q, Packet.connect tag) ∈ (u_s (.inl (W.source q))).outbox := by
  unfold pendingOn at hPend
  rcases List.mem_append.mp hPend with hWI | hOut
  · rcases List.mem_append.mp hWI with hInb | hWire
    · have hMemInb : (W.reverse q, Packet.connect tag) ∈ (r.stateAt t (.inl (W.target q))).inbox :=
        mem_portPayloads.mp hInb
      obtain ⟨_, d, hdLt, _, hRecv⟩ := inbox_packet_has_receive run t hMemInb
      rw [W.reverse_reverse] at hRecv
      obtain ⟨a, haLt, t_a, hSend, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecv
      have hBr : HasBranch (r.stateAt t) (W.source q) q :=
        branch_persists run.2 (haLt.trans hdLt).le (sent_connect_has_branch run hSend)
      obtain ⟨q_s, hqsLt, act_s, u_s, hEv, hAbs, hWin⟩ := sent_connect_has_staging_snapshot run hSend
      have hPost : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEv]
      exact ⟨hBr, q_s, hqsLt.trans (haLt.trans hdLt), act_s, u_s, hEv, hAbs,
        hPost ▸ (hWin (q_s + 1) (Nat.lt_succ_self q_s) hqsLt).1⟩
    · obtain ⟨a, haLt, t_a, hSend⟩ := wire_packet_has_send W.toLinks run t hWire
      have hBr : HasBranch (r.stateAt t) (W.source q) q :=
        branch_persists run.2 haLt.le (sent_connect_has_branch run hSend)
      obtain ⟨q_s, hqsLt, act_s, u_s, hEv, hAbs, hWin⟩ := sent_connect_has_staging_snapshot run hSend
      have hPost : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEv]
      exact ⟨hBr, q_s, hqsLt.trans haLt, act_s, u_s, hEv, hAbs,
        hPost ▸ (hWin (q_s + 1) (Nat.lt_succ_self q_s) hqsLt).1⟩
  · have hMemOut : (q, Packet.connect tag) ∈ (r.stateAt t (.inl (W.source q))).outbox :=
      mem_portPayloads.mp hOut
    have hBr : HasBranch (r.stateAt t) (W.source q) q :=
      (network_connect_sound.stateAt run t (W.source q)) q tag hMemOut
    obtain ⟨q_s, hqsLt, act_s, u_s, hEv, hAbs, hWin⟩ :=
      staged_packet_has_stable_window run t hMemOut
    have hPost : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEv]
    exact ⟨hBr, q_s, hqsLt, act_s, u_s, hEv, hAbs,
      hPost ▸ (hWin (q_s + 1) (Nat.lt_succ_self q_s) hqsLt).1⟩

omit [DecidableEq Node] in
/-- If `JoinCompletedAt W.toLinks r e j` happens while every node has `completedLevels ≥ l`,
and `e` was not yet in `CompletedJoinGraph W r m1` (where `m1 ≤ j`), then at `j + 1` we have
`l + 1 ≤ completedLevels W r (j + 1) (W.source e)`. -/
private lemma join_completed_raises_level_from_cut
    {m1 j l : Nat} {e : Port}
    (hm1j : m1 ≤ j)
    (hAllComp : ∀ y, l ≤ completedLevels W r m1 y)
    (hNotAdj1 : ¬ (CompletedJoinGraph W r m1).Adj (W.source e) (W.target e))
    (hJoin : JoinCompletedAt W.toLinks r e j) :
    l + 1 ≤ completedLevels W r (j + 1) (W.source e) := by
  have hAdjJ1 : (CompletedJoinGraph W r (j + 1)).Adj (W.source e) (W.target e) :=
    Or.inl ⟨e, rfl, rfl, j, Nat.lt_succ_self j, hJoin⟩
  have hEx : ∃ k, m1 ≤ k ∧ k ≤ j ∧
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) ∧
      (CompletedJoinGraph W r (k + 1)).Adj (W.source e) (W.target e) := by
    have hInd : ∀ d, m1 + d ≤ j + 1 →
        (CompletedJoinGraph W r (m1 + d)).Adj (W.source e) (W.target e) →
        ∃ k, m1 ≤ k ∧ k < m1 + d ∧
          ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) ∧
          (CompletedJoinGraph W r (k + 1)).Adj (W.source e) (W.target e) := by
      intro d
      induction d with
      | zero => intro _ hA; exact (hNotAdj1 hA).elim
      | succ d' ih =>
        intro hd hA
        by_cases hPrev : (CompletedJoinGraph W r (m1 + d')).Adj (W.source e) (W.target e)
        · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hPrev
          exact ⟨k, h1, h2.trans (Nat.lt_succ_self _), h3, h4⟩
        · exact ⟨m1 + d', Nat.le_add_right _ _, Nat.lt_succ_self _, hPrev, hA⟩
    obtain ⟨k, h1, h2, h3, h4⟩ := hInd (j + 1 - m1) (by omega) (by convert hAdjJ1 using 2; omega)
    exact ⟨k, h1, by omega, h3, h4⟩
  obtain ⟨k, hm1k, hkj, hNotK, hYesK1⟩ := hEx
  rcases completed_join_graph_step W (r := r) (n := k) with hSame | ⟨e', hDone', hFresh', hStep'⟩
  · rw [hSame] at hYesK1; exact (hNotK hYesK1).elim
  · have hEqK1 := completedLevels_at_fresh_join W hDone' hFresh'
    have hSym : (W.source e = W.source e' ∧ W.target e = W.target e') ∨
        (W.source e = W.target e' ∧ W.target e = W.source e') := by
      rw [hStep'] at hYesK1
      rcases hYesK1 with hOld | hNew
      · exact (hNotK hOld).elim
      · exact Sym2.eq_iff.mp hNew.1
    have hGe1 : l ≤ completedLevels W r k (W.source e') :=
      (hAllComp _).trans (completedLevels_mono (r := r) W hm1k _)
    have hGe2 : l ≤ completedLevels W r k (W.target e') :=
      (hAllComp _).trans (completedLevels_mono (r := r) W hm1k _)
    have hJGe : l + 1 ≤ joinedLevel (completedLevels W r k (W.source e'))
        (completedLevels W r k (W.target e')) := by
      unfold joinedLevel; split_ifs <;> omega
    have hAtK1 : l + 1 ≤ completedLevels W r (k + 1) (W.source e) := by
      rw [hEqK1]; unfold joinedLevels
      rcases hSym with ⟨hS, _⟩ | ⟨hS, _⟩
      · rw [hS, ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _))]; exact hJGe
      · rw [hS, ite_eq_left (Or.inr (SimpleGraph.Reachable.refl _))]; exact hJGe
    exact hAtK1.trans (completedLevels_mono (r := r) W (Nat.succ_le_succ hkj) _)

/-- Global `CompletedJoinCertificate` at every step `k` from `wave_boundary_certificate_global`. -/
private lemma completed_join_certificate_global
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {k : Nat} {e : Port}
    (hDone : JoinCompletedAt W.toLinks r e k)
    (hFresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :
    CompletedJoinCertificate W r k e := by
  have hCert : ∀ n, WaveBoundaryCertificate W r n :=
    fun n => wave_boundary_certificate_global run minimum distinct onePort n
  exact completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun j _ v => (hCert j).ext.boundary.upper v)
    (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort (k + 1)))
    (fun j _ => (hCert j).ext.boundary.completedInitiate)
    (fun j _ q tag act st hEv hAbs hQue hFr => (hCert j).ext.boundary.staging q tag ⟨act, st, hEv, hAbs, hQue, hFr⟩)
    k (Nat.lt_succ_self k) e hDone hFresh

/-- **Operational Level-Step Theorem (discharging `levelStep` unconditionally)**:
From any awake cut `m` where every node has `l ≤ completedLevels W r m x`, either
`CompletedJoinGraph W r m` is already `Preconnected`, or within `OperationalLevelStepCap N P ell ellH d`
of `time m`, the execution reaches a cut `m' ≥ m` that is either `Preconnected` or satisfies
`∀ x, l + 1 ≤ completedLevels W r m' x`. Zero `levelStep`, zero `noHalt`, zero `settled`. -/
theorem ghs_operational_level_step_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {l m : Nat}
    (awake : ∀ z, (r.stateAt m (.inl z)).phase ≠ .asleep)
    (hComp : ∀ x, l ≤ completedLevels W r m x) :
    (CompletedJoinGraph W r m).Preconnected ∨
      ∃ m' ≥ m,
        time m' ≤ time m + OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
        ((CompletedJoinGraph W r m').Preconnected ∨ ∀ x, l + 1 ≤ completedLevels W r m' x) := by
  classical
  let N := Fintype.card Node
  let P := Fintype.card Port
  let Δ := StaticHopCap N P ell ellH d
  have hHop0 : (0 : ℝ≥0) ≤ Δ := zero_le
  by_cases hPre0 : (CompletedJoinGraph W r m).Preconnected
  · exact Or.inl hPre0
  right
  cases l with
  | zero =>
    obtain ⟨m', hmm', hTime', hRes'⟩ := ghs_timed_level_zero_step_global run clock networkConnected
      minimum distinct onePort sendCaps handleCaps wireCaps live awake
    refine ⟨m', hmm', ?_, hRes'⟩
    exact hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega)))
  | succ l0 =>
    let l := l0 + 1
    have hlPos : 0 < l := Nat.succ_pos l0
    have hCert : ∀ n, WaveBoundaryCertificate W r n :=
      fun n => wave_boundary_certificate_global run minimum distinct onePort n
    -- Step A: Global level alignment (`2 * N • Δ`).
    obtain ⟨m1, hmm1, hTime1, hRes1⟩ := ghs_timed_level_alignment_global run clock networkConnected
      minimum distinct onePort sendCaps handleCaps wireCaps live awake hComp
    rcases hRes1 with hPre1 | hAllLe1
    · refine ⟨m1, hmm1, hTime1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPre1⟩
    have hCompM1 : ∀ y, l ≤ completedLevels W r m1 y :=
      fun y => (hComp y).trans (completedLevels_mono (r := r) W hmm1 y)
    have hAwakeM1 : ∀ z, (r.stateAt m1 (.inl z)).phase ≠ .asleep :=
      fun z => awake_persists_global run hmm1 (awake z)
    -- Step B: Parallel component connect across all nodes at `completedLevels m1 = l` (`(4*P + 5*N + 10) • Δ`).
    have hEach : ∀ i : Node,
        ∃ m4 ≥ m1, time m4 ≤ time m1 + (4 * P + 5 * N + 10) • Δ ∧
          (completedLevels W r m1 i = l →
            (CompletedJoinGraph W r m4).Preconnected ∨
            l + 1 ≤ completedLevels W r m4 i ∨
            ∃ z q_f, (CompletedJoinGraph W r m1).Reachable i z ∧
              W.source q_f = z ∧
              ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
              Packet.connect l ∈ pendingOn W.toLinks (r.stateAt m4) q_f) := by
      intro i
      by_cases hCi : completedLevels W r m1 i = l
      · obtain ⟨m4, hm14, hT4, hR4⟩ := ghs_timed_component_connect_global run clock networkConnected
          minimum distinct onePort ell ellH d sendCaps handleCaps wireCaps live hlPos i hAllLe1 hCi
        exact ⟨m4, hm14, hT4, fun _ => hR4⟩
      · exact ⟨m1, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), fun h => (hCi h).elim⟩
    choose m4Of hm1m4 hTime4 hRes4 using hEach
    let m2 := Finset.univ.sup m4Of
    have hm4Le2 : ∀ i : Node, m4Of i ≤ m2 := fun i => Finset.le_sup (Finset.mem_univ i)
    have hm1m2 : m1 ≤ m2 := by
      obtain ⟨x0⟩ := ‹Nonempty Node›
      exact (hm1m4 x0).trans (hm4Le2 x0)
    have hTime2 : time m2 ≤ time m1 + (4 * P + 5 * N + 10) • Δ := by
      obtain ⟨i0, _, hi0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty m4Of
      change time (Finset.univ.sup m4Of) ≤ _
      rw [hi0]; exact hTime4 i0
    by_cases hPre2 : (CompletedJoinGraph W r m2).Preconnected
    · refine ⟨m2, hmm1.trans hm1m2, ?_, Or.inl hPre2⟩
      calc time m2 ≤ time m1 + (4 * P + 5 * N + 10) • Δ := hTime2
        _ ≤ (time m + (2 * N) • Δ) + (4 * P + 5 * N + 10) • Δ := add_le_add hTime1 le_rfl
        _ ≤ time m + OperationalLevelStepCap N P ell ellH d := by
          rw [add_assoc, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
    -- Helper: at any cut `t ≥ m2`, if `completedLevels W r t i = l` and `¬ Preconnected t`,
    -- then `i` STILL has its crossing `Packet.connect l` pending at `t`, with `MinimumFragmentExit` at `t`!
    have hPendingAt : ∀ t ≥ m2, ∀ i : Node,
        completedLevels W r t i = l →
        ∃ z q_f, (CompletedJoinGraph W r m1).Reachable i z ∧
          W.source q_f = z ∧
          ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
          Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q_f ∧
          HasBranch (r.stateAt t) z q_f ∧
          MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r t) z (W.target q_f) := by
      intro t hm2t i hCompTI
      have hComp1I : completedLevels W r m1 i = l := by
        have h1 := hCompM1 i
        have h2 := completedLevels_mono (r := r) W (hm1m2.trans hm2t) i; omega
      have hR := hRes4 i hComp1I
      have hNotPre4 : ¬ (CompletedJoinGraph W r (m4Of i)).Preconnected := fun hP =>
        hPre2 (hP.mono (completed_join_graph_mono W (hm4Le2 i)))
      have hNotUp4 : ¬ l + 1 ≤ completedLevels W r (m4Of i) i := fun hU => by
        have hM := completedLevels_mono (r := r) W ((hm4Le2 i).trans hm2t) i; omega
      rcases hR with hP | hU | ⟨z, q_f, hReach1, hSrcQf, hNotReach1, hPend4⟩
      · exact (hNotPre4 hP).elim
      · exact (hNotUp4 hU).elim
      have hNotAdj1 : ¬ (CompletedJoinGraph W r m1).Adj z (W.target q_f) :=
        fun hA => hNotReach1 (hReach1.trans hA.reachable)
      -- `q_f` is NOT in `CompletedJoinGraph W r t` (otherwise `completedLevels t i ≥ l + 1`).
      have hNotAdjT : ¬ (CompletedJoinGraph W r t).Adj z (W.target q_f) := by
        intro hAdjT
        have hReachT : (CompletedJoinGraph W r t).Reachable i z :=
          hReach1.mono (completed_join_graph_mono W (hm1m2.trans hm2t))
        have hEqIT := completedLevels_eq_of_reachable W hReachT
        -- Find the first step `k ∈ [m1, t)` where `(CompletedJoinGraph W r (k+1)).Adj z (W.target q_f)`:
        have hFirst : ∃ k, m1 ≤ k ∧ k < t ∧
            ¬ (CompletedJoinGraph W r k).Adj z (W.target q_f) ∧
            (CompletedJoinGraph W r (k + 1)).Adj z (W.target q_f) := by
          have hInd : ∀ d, m1 + d ≤ t →
              (CompletedJoinGraph W r (m1 + d)).Adj z (W.target q_f) →
              ∃ k, m1 ≤ k ∧ k < m1 + d ∧
                ¬ (CompletedJoinGraph W r k).Adj z (W.target q_f) ∧
                (CompletedJoinGraph W r (k + 1)).Adj z (W.target q_f) := by
            intro d
            induction d with
            | zero => intro _ hA; exact (hNotAdj1 hA).elim
            | succ d' ih =>
              intro hd hA
              by_cases hPrev : (CompletedJoinGraph W r (m1 + d')).Adj z (W.target q_f)
              · obtain ⟨k, h1, h2, h3, h4⟩ := ih (by omega) hPrev
                exact ⟨k, h1, h2.trans (Nat.lt_succ_self _), h3, h4⟩
              · exact ⟨m1 + d', Nat.le_add_right _ _, Nat.lt_succ_self _, hPrev, hA⟩
          obtain ⟨k, h1, h2, h3, h4⟩ := hInd (t - m1) (by omega) (by convert hAdjT using 2; omega)
          exact ⟨k, h1, by omega, h3, h4⟩
        obtain ⟨k, hm1k, hkt, hNotK, hYesK1⟩ := hFirst
        rcases completed_join_graph_step W (r := r) (n := k) with hSame | ⟨e', hDone', hFresh', hStep'⟩
        · rw [hSame] at hYesK1; exact hNotK hYesK1
        · have hEqK1 := completedLevels_at_fresh_join W hDone' hFresh'
          have hSym : (z = W.source e' ∧ W.target q_f = W.target e') ∨
              (z = W.target e' ∧ W.target q_f = W.source e') := by
            rw [hStep'] at hYesK1; rcases hYesK1 with hOld | hNew
            · exact (hNotK hOld).elim
            · exact Sym2.eq_iff.mp hNew.1
          have hGe1 := (hCompM1 (W.source e')).trans (completedLevels_mono (r := r) W hm1k _)
          have hGe2 := (hCompM1 (W.target e')).trans (completedLevels_mono (r := r) W hm1k _)
          have hJGe : l + 1 ≤ joinedLevel (completedLevels W r k (W.source e'))
              (completedLevels W r k (W.target e')) := by unfold joinedLevel; split_ifs <;> omega
          have hZGe : l + 1 ≤ completedLevels W r (k + 1) z := by
            rw [hEqK1]; unfold joinedLevels
            rcases hSym with ⟨rfl, _⟩ | ⟨rfl, _⟩
            · rw [ite_eq_left (Or.inl (SimpleGraph.Reachable.refl _))]; exact hJGe
            · rw [ite_eq_left (Or.inr (SimpleGraph.Reachable.refl _))]; exact hJGe
          have hZT := hZGe.trans (completedLevels_mono (r := r) W hkt z)
          omega
      -- Since `q_f` is not completed by `t`, `(q_f, .connect l)` is STILL pending at `t`!
      obtain ⟨hBr4, q_s, hqsLt4, act_s, u_s, hEvQs, hAbsQs, hQueQs⟩ :=
        pending_connect_has_branch_and_staging run hPend4
      have hPostQs : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEvQs]
      have hPendT : Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q_f := by
        rcases outbox_packet_nondeferred_serviced_or_pending run (hPostQs ▸ hQueQs)
            (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)) with
          ⟨_, _, j_c, _, _, u_c, tl_c, _, _, _, _, hjcLtT, _, _, _, hEvJc, _, hHdJc, hNDJc⟩ | hPend
        · exfalso
          have hJoinC : JoinCompletedAt W.toLinks r q_f j_c := by
            refine ⟨l, u_c, tl_c, hEvJc, hHdJc, ?_⟩
            have hWkEq : wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c} =
                {wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f))) with inbox := tl_c} := by
              unfold wake; by_cases hAs : (r.stateAt j_c (.inl (W.target q_f))).phase = .asleep
              · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident (W.target q_f)) <;> simp [emit, select]
              · simp [hAs]
            by_cases hLt : l < (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).level
            · exact Or.inl hLt
            · refine Or.inr (fun hBas => hNDJc ?_)
              simp only [DeferredAt, CompletedConnect, not_or]
              have hL0 : ¬ l < (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).level := by
                have h := congrArg State.level hWkEq; rw [h] at hLt; exact hLt
              have hB0 : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).status (W.reverse q_f) = .basic := by
                rw [hWkEq] at hBas; exact hBas
              exact ⟨hL0, not_not.mpr hB0⟩
          have hAdjC : (CompletedJoinGraph W r t).Adj (W.source q_f) (W.target q_f) :=
            completed_join_graph_mono W hjcLtT (Or.inl ⟨q_f, rfl, rfl, j_c, Nat.lt_succ_self j_c, hJoinC⟩)
          rw [hSrcQf] at hAdjC; exact hNotAdjT hAdjC
        · exact hPend
      have hBrT : HasBranch (r.stateAt t) z q_f :=
        hSrcQf ▸ branch_persists run.2 ((hm4Le2 i).trans hm2t) (hSrcQf.symm ▸ hBr4)
      have hFrQs : ¬ (CompletedJoinGraph W r q_s).Adj (W.source q_f) (W.target q_f) := fun hA =>
        hNotAdjT (hSrcQf ▸ completed_join_graph_mono W (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)).le hA)
      have hMinQs : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r q_s) (W.source q_f) (W.target q_f) :=
        ((hCert q_s).ext.boundary.staging q_f l ⟨act_s, u_s, hEvQs, hAbsQs, hQueQs, hFrQs⟩).1
      have hMinT := (pending_minimum_and_level_survive_certified_interval W distinct
        (hqsLt4.trans_le ((hm4Le2 i).trans hm2t)).le hMinQs (hSrcQf.symm ▸ hNotAdjT)
        (fun k _ _ e hD hF => completed_join_certificate_global run minimum distinct onePort hD hF)).1
      exact ⟨z, q_f, hReach1, hSrcQf, hNotReach1, hPendT, hBrT, hSrcQf ▸ hMinT⟩
    -- Step C: Shrink the remaining level-`l` set `R(t) = {x | completedLevels W r t x = l}` by weight-minimal join!
    have hShrink : ∀ rem (t : Nat), m2 ≤ t →
        (Finset.univ.filter (fun x : Node => completedLevels W r t x = l)).card ≤ rem →
        ∃ m' ≥ t, time m' ≤ time t + (rem * (2 * N + 1)) • Δ ∧
          ((CompletedJoinGraph W r m').Preconnected ∨ ∀ x, l + 1 ≤ completedLevels W r m' x) := by
      intro rem
      induction rem with
      | zero =>
        intro t hm2t hCard0
        refine ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (fun x => ?_)⟩
        have hGe := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
        have hNe : completedLevels W r t x ≠ l := fun hEq => by
          have hPos : 0 < (Finset.univ.filter (fun y : Node => completedLevels W r t y = l)).card :=
            Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩⟩
          omega
        omega
      | succ rem' ih =>
        intro t hm2t hCard
        by_cases hPreT : (CompletedJoinGraph W r t).Preconnected
        · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl hPreT⟩
        let R := Finset.univ.filter (fun x : Node => completedLevels W r t x = l)
        by_cases hREmpty : R = ∅
        · refine ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (fun x => ?_)⟩
          have hGe := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
          have hNe : completedLevels W r t x ≠ l := fun hEq => by
            have hIn : x ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hEq⟩
            rw [hREmpty] at hIn; exact Finset.notMem_empty x hIn
          omega
        have hRNonempty : R.Nonempty := Finset.nonempty_iff_ne_empty.mpr hREmpty
        -- Choose a pending `Connect l` port `qOf i` for each `i ∈ R`, and pick `iStar ∈ R` minimizing `W.weight (qOf i)`.
        have hChoice : ∀ i : Node,
            ∃ (q : Port), completedLevels W r t i = l →
              (CompletedJoinGraph W r m1).Reachable i (W.source q) ∧
              ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q) ∧
              Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t) q ∧
              HasBranch (r.stateAt t) (W.source q) q ∧
              MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r t) (W.source q) (W.target q) := by
          intro i
          by_cases hCi : completedLevels W r t i = l
          · obtain ⟨z, q_f, h1, h2, h3, h4, h5, h6⟩ := hPendingAt t hm2t i hCi
            exact ⟨q_f, fun _ => ⟨h2 ▸ h1, h3, h4, h2 ▸ h5, h2 ▸ h6⟩⟩
          · obtain ⟨i0, hi0⟩ := hRNonempty
            obtain ⟨_, q0, _⟩ := hPendingAt t hm2t i0 (Finset.mem_filter.mp hi0).2
            exact ⟨q0, fun h => (hCi h).elim⟩
        choose qOf hqOf using hChoice
        obtain ⟨iStar, hiStarR, hMinStar⟩ := Finset.exists_min_image R (fun i => W.weight (qOf i)) hRNonempty
        have hCompStar : completedLevels W r t iStar = l := (Finset.mem_filter.mp hiStarR).2
        obtain ⟨hReachStar, hNotReachStar, hPendStar, _, hMinExitStar⟩ := hqOf iStar hCompStar
        let qStar := qOf iStar
        let yStar := W.target qStar
        have hNotAdj1Star : ¬ (CompletedJoinGraph W r m1).Adj (W.source qStar) yStar :=
          fun hA => hNotReachStar (hReachStar.trans hA.reachable)
        have hPendDisj : ∀ k ≥ t, Packet.connect l ∈ pendingOn W.toLinks (r.stateAt k) qStar →
            (qStar, Packet.connect l) ∈ (r.stateAt k (.inl (W.source qStar))).outbox ∨
            Packet.connect l ∈ wirePackets (r.stateAt k) qStar ∨
            (W.reverse qStar, Packet.connect l) ∈ (r.stateAt k (.inl yStar)).inbox := by
          intro k _ hPk
          unfold pendingOn at hPk
          rcases List.mem_append.mp hPk with hWI | hO
          · rcases List.mem_append.mp hWI with hI | hW
            · exact Or.inr (Or.inr (mem_portPayloads.mp hI))
            · exact Or.inr (Or.inl hW)
          · exact Or.inl (mem_portPayloads.mp hO)
        -- Advance `iStar` out of `R` (or hit `Preconnected`) within `(2 * N + 1) • Δ` of `t`!
        have hOneStep : ∃ t' ≥ t, time t' ≤ time t + (2 * N + 1) • Δ ∧
            ((CompletedJoinGraph W r t').Preconnected ∨ l + 1 ≤ completedLevels W r t' iStar) := by
          by_cases hYUp : l + 1 ≤ completedLevels W r t yStar
          · -- Case 1: `yStar` is already at `completedLevels ≥ l + 1`: align `yStar` (`2*N • Δ`), then complete `qStar` (`1 • Δ`)!
            obtain ⟨t1, htt1, hTimeT1, hResT1⟩ := ghs_timed_node_level_alignment_global run clock networkConnected
              minimum distinct onePort sendCaps handleCaps wireCaps live yStar
              (fun z => awake_persists_global run (hm1m2.trans hm2t) (hAwakeM1 z)) hYUp
            rcases hResT1 with hPreT1 | hLevY1
            · exact ⟨t1, htt1, hTimeT1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPreT1⟩
            by_cases hUpT1 : l + 1 ≤ completedLevels W r t1 iStar
            · exact ⟨t1, htt1, hTimeT1.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr hUpT1⟩
            have hCompT1Star : completedLevels W r t1 iStar = l := by
              have h1 := completedLevels_mono (r := r) W htt1 iStar; omega
            have hPendT1 : Packet.connect l ∈ pendingOn W.toLinks (r.stateAt t1) qStar := by
              obtain ⟨_, q_s, hqsLtT, act_s, u_s, hEvQs, _, hQueQs⟩ :=
                pending_connect_has_branch_and_staging run hPendStar
              have hPostQs : r.stateAt (q_s + 1) = u_s := by simp only [Path.stateAt, hEvQs]
              rcases outbox_packet_nondeferred_serviced_or_pending run (hPostQs ▸ hQueQs) (hqsLtT.trans_le htt1) with
                ⟨_, _, j_c, _, _, u_c, tl_c, _, _, _, _, hjcLt, _, _, _, hEvJc, _, hHdJc, hNDJc⟩ | hP
              · exfalso
                have hJoinC : JoinCompletedAt W.toLinks r qStar j_c := by
                  refine ⟨l, u_c, tl_c, hEvJc, hHdJc, ?_⟩
                  have hWkEq : wake (W.incident yStar) W.weight {r.stateAt j_c (.inl yStar) with inbox := tl_c} =
                      {wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar)) with inbox := tl_c} := by
                    unfold wake; by_cases hAs : (r.stateAt j_c (.inl yStar)).phase = .asleep
                    · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident yStar) <;> simp [emit, select]
                    · simp [hAs]
                  by_cases hLt : l < (wake (W.incident yStar) W.weight {r.stateAt j_c (.inl yStar) with inbox := tl_c}).level
                  · exact Or.inl hLt
                  · refine Or.inr (fun hBas => hNDJc ?_)
                    simp only [DeferredAt, CompletedConnect, not_or]
                    have hL0 : ¬ l < (wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar))).level := by
                      have h := congrArg State.level hWkEq; rw [h] at hLt; exact hLt
                    have hB0 : (wake (W.incident yStar) W.weight (r.stateAt j_c (.inl yStar))).status (W.reverse qStar) = .basic := by
                      rw [hWkEq] at hBas; exact hBas
                    exact ⟨hL0, not_not.mpr hB0⟩
                have hm1jc : m1 ≤ j_c := by
                  by_contra hLt
                  exact hNotAdj1Star (completed_join_graph_mono W (by omega : j_c + 1 ≤ m1)
                    (Or.inl ⟨qStar, rfl, rfl, j_c, Nat.lt_succ_self j_c, hJoinC⟩))
                have hUpSrc := join_completed_raises_level_from_cut hm1jc hCompM1 hNotAdj1Star hJoinC
                have hUpT1Src := hUpSrc.trans (completedLevels_mono (r := r) W (Nat.succ_le_of_lt hjcLt) _)
                have hEq := completedLevels_eq_of_reachable W (hReachStar.mono (completed_join_graph_mono W ((hm1m2.trans hm2t).trans htt1)))
                dsimp only [qStar] at hUpT1Src; omega
              · exact hP
            rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                sendCaps handleCaps wireCaps live (hPendDisj t1 htt1 hPendT1)
                (Or.inr (by omega : l < (r.stateAt t1 (.inl yStar)).level))
                (fun k hk => awake_persists_global run (((hm1m2.trans hm2t).trans htt1).trans hk) (hAwakeM1 yStar)) with
              ⟨h, ht1h, hTimeH, hHalt⟩ | ⟨j, ht1j, hTimeJ, hJoinJ⟩
            · refine ⟨h, htt1.trans ht1h, ?_, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h yStar hHalt)⟩
              calc time h ≤ time t1 + Δ := hTimeH
                _ ≤ (time t + (2 * N) • Δ) + Δ := add_le_add hTimeT1 le_rfl
                _ = time t + (2 * N + 1) • Δ := by rw [add_assoc, ← succ_nsmul]
            · refine ⟨j + 1, htt1.trans (ht1j.trans (Nat.le_succ j)), ?_, Or.inr ?_⟩
              · calc time (j + 1) ≤ time t1 + Δ := hTimeJ
                  _ ≤ (time t + (2 * N) • Δ) + Δ := add_le_add hTimeT1 le_rfl
                  _ = time t + (2 * N + 1) • Δ := by rw [add_assoc, ← succ_nsmul]
              · have hUpSrc := join_completed_raises_level_from_cut (((hm1m2.trans hm2t).trans htt1).trans ht1j) hCompM1 hNotAdj1Star hJoinJ
                have hEq := completedLevels_eq_of_reachable W
                  (hReachStar.mono (completed_join_graph_mono W (((hm1m2.trans hm2t).trans htt1).trans (ht1j.trans (Nat.le_succ j)))))
                dsimp only [qStar] at hUpSrc; rw [Nat.succ_eq_add_one] at hEq; omega
          · -- Case 2: `completedLevels W r t yStar = l`, so `yStar ∈ R` and by `MinimumFragmentExit` + `distinct` + `onePort`,
            -- `qOf yStar = W.reverse qStar`, hence `yStar` ALREADY marked `W.reverse qStar = .branch` at `t` (`1 • Δ`)!
            have hCompYStar : completedLevels W r t yStar = l := by
              have h1 := (hCompM1 yStar).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) yStar); omega
            have hyStarR : yStar ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_univ yStar, hCompYStar⟩
            obtain ⟨hReachY, _, _, hBrY, hMinExitY⟩ := hqOf yStar hCompYStar
            have hLe1 : W.weight qStar ≤ W.weight (qOf yStar) := hMinStar yStar hyStarR
            have hReachYT : (CompletedJoinGraph W r t).Reachable (W.source (qOf yStar)) yStar :=
              (hReachY.mono (completed_join_graph_mono W (hm1m2.trans hm2t))).symm
            have hNotReachZ : ¬ (CompletedJoinGraph W r t).Reachable (W.source (qOf yStar)) (W.source qStar) := fun hR =>
              hMinExitStar.2.1 (hR.symm.trans hReachYT)
            have hAdjRev : W.graph.Adj yStar (W.source qStar) := hMinExitStar.1.symm
            have hLe2 : W.weight (qOf yStar) ≤ W.weight qStar := by
              have h := hMinExitY.2.2 yStar (W.source qStar) hReachYT hNotReachZ hAdjRev
              rw [← W.correct_weight (qOf yStar), Sym2.eq_swap, ← W.correct_weight qStar] at h
              exact h
            have hWEq : W.weight (qOf yStar) = W.weight qStar := le_antisymm hLe2 hLe1
            have hEdgeY : s(W.source (qOf yStar), W.target (qOf yStar)) ∈ W.graph.edgeSet :=
              (W.adjacent_iff _ _).mpr ⟨qOf yStar, rfl, rfl⟩
            have hEdgeS : s(W.source qStar, W.target qStar) ∈ W.graph.edgeSet :=
              (W.adjacent_iff _ _).mpr ⟨qStar, rfl, rfl⟩
            have hEqEdge : s(W.source (qOf yStar), W.target (qOf yStar)) = s(W.source qStar, W.target qStar) :=
              distinct hEdgeY hEdgeS (by rw [← W.correct_weight, ← W.correct_weight, hWEq])
            have hQEq : qOf yStar = W.reverse qStar := by
              rcases Sym2.eq_iff.mp hEqEdge with ⟨hSS, _⟩ | ⟨hST, hTS⟩
              · exfalso; exact hNotReachZ (hSS ▸ SimpleGraph.Reachable.refl _)
              · exact onePort (hST.trans (W.source_reverse qStar).symm) (hTS.trans (W.target_reverse qStar).symm)
            have hBrRev : (r.stateAt t (.inl yStar)).status (W.reverse qStar) ≠ .basic := by
              have hS : W.source (qOf yStar) = yStar := by rw [hQEq, W.source_reverse]
              have hBrY' : (r.stateAt t (.inl yStar)).status (W.reverse qStar) = .branch := by
                rw [← hQEq]; unfold HasBranch at hBrY; rw [hS] at hBrY; exact hBrY
              rw [hBrY']; decide
            rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                sendCaps handleCaps wireCaps live (hPendDisj t le_rfl hPendStar)
                (Or.inl hBrRev) (fun k hk => awake_persists_global run ((hm1m2.trans hm2t).trans hk) (hAwakeM1 yStar)) with
              ⟨h, hth, hTimeH, hHalt⟩ | ⟨j, htj, hTimeJ, hJoinJ⟩
            · exact ⟨h, hth, hTimeH.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ 2 * N + 1 by omega))),
                Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h yStar hHalt)⟩
            · refine ⟨j + 1, htj.trans (Nat.le_succ j),
                hTimeJ.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ 2 * N + 1 by omega))),
                Or.inr ?_⟩
              have hUpSrc := join_completed_raises_level_from_cut ((hm1m2.trans hm2t).trans htj) hCompM1 hNotAdj1Star hJoinJ
              have hEq := completedLevels_eq_of_reachable W
                (hReachStar.mono (completed_join_graph_mono W ((hm1m2.trans hm2t).trans (htj.trans (Nat.le_succ j)))))
              dsimp only [qStar] at hUpSrc; rw [Nat.succ_eq_add_one] at hEq; omega
        obtain ⟨t', htt', hTimeT', hResT'⟩ := hOneStep
        rcases hResT' with hPreT' | hUpStar
        · refine ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 ?_)), Or.inl hPreT'⟩
          calc 2 * N + 1 = 1 * (2 * N + 1) := (one_mul _).symm
            _ ≤ (rem' + 1) * (2 * N + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
        · have hSub : Finset.univ.filter (fun x : Node => completedLevels W r t' x = l) ⊂ R := by
            rw [Finset.ssubset_iff_of_subset]
            · refine ⟨iStar, hiStarR, ?_⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
            · intro x hx
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, R] at hx ⊢
              have h1 := (hCompM1 x).trans (completedLevels_mono (r := r) W (hm1m2.trans hm2t) x)
              have h2 := completedLevels_mono (r := r) W htt' x; omega
          have hCard' : (Finset.univ.filter (fun x : Node => completedLevels W r t' x = l)).card ≤ rem' := by
            have hLt := Finset.card_lt_card hSub; dsimp only [R] at hLt; omega
          obtain ⟨m', ht'm', hTimeM', hResM'⟩ := ih t' (hm2t.trans htt') hCard'
          refine ⟨m', htt'.trans ht'm', ?_, hResM'⟩
          calc time m' ≤ time t' + (rem' * (2 * N + 1)) • Δ := hTimeM'
            _ ≤ (time t + (2 * N + 1) • Δ) + (rem' * (2 * N + 1)) • Δ := add_le_add hTimeT' le_rfl
            _ = time t + ((rem' + 1) * (2 * N + 1)) • Δ := by
              rw [add_assoc, ← add_nsmul]; congr 2; ring
    obtain ⟨m', hm2m', hTimeM', hResM'⟩ := hShrink N m2 le_rfl (Finset.card_filter_le _ _)
    refine ⟨m', hmm1.trans (hm1m2.trans hm2m'), ?_, hResM'⟩
    calc time m' ≤ time m2 + (N * (2 * N + 1)) • Δ := hTimeM'
      _ ≤ (time m1 + (4 * P + 5 * N + 10) • Δ) + (N * (2 * N + 1)) • Δ := add_le_add hTime2 le_rfl
      _ ≤ ((time m + (2 * N) • Δ) + (4 * P + 5 * N + 10) • Δ) + (N * (2 * N + 1)) • Δ :=
        add_le_add (add_le_add hTime1 le_rfl) le_rfl
      _ ≤ time m + OperationalLevelStepCap N P ell ellH d := by
        rw [add_assoc, add_assoc, ← add_nsmul, ← add_nsmul]
        exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by
          have hMul : N * (2 * N + 1) = 2 * N * N + N := by ring
          omega))

/-- GHS elapsed-time bound and conditional logical core identification from an arbitrary
cut `m0` at which all nodes are awake (`∀ z, (r.stateAt m0 (.inl z)).phase ≠ .asleep`), within
`time m0 + (Nat.log 2 N + 1) • OperationalLevelStepCap N P ell ellH d`. -/
theorem ghs_mst_and_core_leader_elapsed_time_from_awake_cut_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (uid : Node → Nat) (uidInj : Function.Injective uid)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {m0 : Nat}
    (awake : ∀ z, (r.stateAt m0 (.inl z)).phase ≠ .asleep) :
    ∃ m ≥ m0, CompletedJoinGraph W r m = T ∧
      time m ≤ time m0 +
        (Nat.log 2 (Fintype.card Node) + 1) •
          OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ∀ x0, 0 < completedLevels W r m x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r m x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r m x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  let stepCap := OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have hStep0 : (0 : ℝ≥0) ≤ stepCap := zero_le
  have hClimb : ∀ k : Nat,
      ∃ m ≥ m0, time m ≤ time m0 + k • stepCap ∧
        ((CompletedJoinGraph W r m).Preconnected ∨ ∀ x, k ≤ completedLevels W r m x) := by
    intro k
    induction k with
    | zero => exact ⟨m0, le_rfl, by simp, Or.inr (fun _ => Nat.zero_le _)⟩
    | succ k' ih =>
      obtain ⟨mk, hm0k, hTimeK, hResK⟩ := ih
      rcases hResK with hPreK | hCompK
      · exact ⟨mk, hm0k, hTimeK.trans (add_le_add le_rfl (nsmul_le_nsmul_left hStep0 (Nat.le_succ k'))), Or.inl hPreK⟩
      · rcases ghs_operational_level_step_global run clock networkConnected minimum distinct onePort
            sendCaps handleCaps wireCaps live (fun z => awake_persists_global run hm0k (awake z)) hCompK with
          hPreK | ⟨m', hmkm', hTimeM', hResM'⟩
        · exact ⟨mk, hm0k, hTimeK.trans (add_le_add le_rfl (nsmul_le_nsmul_left hStep0 (Nat.le_succ k'))), Or.inl hPreK⟩
        · refine ⟨m', hm0k.trans hmkm', ?_, hResM'⟩
          calc time m' ≤ time mk + stepCap := hTimeM'
            _ ≤ (time m0 + k' • stepCap) + stepCap := add_le_add hTimeK le_rfl
            _ = time m0 + (k' + 1) • stepCap := by rw [add_assoc, ← succ_nsmul]
  obtain ⟨m, hm0m, hTimeM, hResM⟩ := hClimb (Nat.log 2 (Fintype.card Node) + 1)
  have hForest : (BranchGraph W (r.stateAt m)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort m)
  have hSpan : (CompletedJoinGraph W r m).Preconnected := by
    rcases hResM with hPre | hAllHigh
    · exact hPre
    · exfalso
      obtain ⟨x0⟩ := ‹Nonempty Node›
      have hHi := hAllHigh x0
      have hLog := completedLevels_le_log2_card run m hForest x0
      omega
  have hIncl : BranchGraph W (r.stateAt m) ≤ T :=
    branch_graph_le_mst_global run minimum distinct onePort m
  have hEqT : CompletedJoinGraph W r m = T :=
    completed_join_graph_eq_mst_of_spanning run minimum hIncl hSpan
  refine ⟨m, hm0m, hEqT, hTimeM, fun x0 hPos => ?_⟩
  exact (spanning_mst_elects_unique_core_leader run uidInj minimum hIncl hSpan hPos).2

/-! ### Startup Repair for Initialized Executions

In any initialized execution of `network W.toLinks`, every node starts in `initial` with
`phase = .asleep`, so an all-awake-at-step-0 premise is unsatisfiable on nonempty graphs.

**Scope note (external startup deadlines vs. single-initiator message wakeup):**
External `.invoke i ()` actions are inputs (not locally controlled, hence outside `tasks W.toLinks`),
so `Admissible` cannot directly bound when external wakes arrive. The theorem below models
multi-initiator startup where every node receives an external `.invoke i ()` input by a common
nonnegative budget `B` relative to `time 0 = 0` (including `B = 0` when serial `.invoke` inputs
share timestamp `0`). Single-initiator wakeup through messages is supported by `receiveConnect` /
`receiveTest` calling `wake`, and the awake-cut theorem applies once all nodes are awake. The budget below is for schedules
with an external wake input for every node. -/

private lemma wake_phase_ne_asleep (ports : List Port) (weight : Port → Nat) (s : State Port) :
    (wake ports weight s).phase ≠ .asleep := by
  unfold wake
  split_ifs with h
  · cases least weight ports with
    | none => simp
    | some p => simp [emit, select]
  · exact h

/-- An actual `.invoke i ()` event at position `j` leaves node `i` awake at boundary `j + 1`,
provided `i` is not stopped at `j`. -/
theorem invoke_wakes_node_global
    (run : r.IsExecution (network W.toLinks))
    {i : Node} {j : Nat} {u : Config Node Port}
    (hEv : r.events.get? j = some (.invoke i (), u))
    (hLive : (r.stateAt j (.inl i)).stopped = false) :
    (r.stateAt (j + 1) (.inl i)).phase ≠ .asleep := by
  have hPost : r.stateAt (j + 1) = u := by simp only [Path.stateAt, hEv]
  rw [hPost]
  have hPart := (run.2 j (.invoke i ()) u hEv).2 (.inl i)
  unfold Participates at hPart
  split at hPart
  · rename_i hAbs
    rw [PointToPoint.family_role] at hAbs
    simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at hAbs
  · obtain ⟨_, hEq⟩ := hPart
    change u (.inl i) = wakeInput W.toLinks i (r.stateAt j (.inl i)) at hEq
    rw [hEq]
    simpa only [wakeInput, hLive, Bool.false_eq_true, ↓reduceIte] using
      wake_phase_ne_asleep (W.toLinks.incident i) W.toLinks.weight (r.stateAt j (.inl i))

private lemma finset_sup_nat_attained {α : Type*} [DecidableEq α]
    (s : Finset α) (hs : s.Nonempty) (f : α → Nat) :
    ∃ a ∈ s, s.sup f = f a := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hs
    simp at hx
  | @insert a t ha ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · exact ⟨a, Finset.mem_singleton_self a, by simp⟩
    · obtain ⟨b, hb, hEq⟩ := ih ht
      rw [Finset.sup_insert, hEq]
      rcases le_total (f a) (f b) with hle | hle
      · exact ⟨b, Finset.mem_insert_of_mem hb, sup_eq_right.mpr hle⟩
      · exact ⟨a, Finset.mem_insert_self a t, sup_eq_left.mpr hle⟩

/-- Derive a single all-awake cut `m0 = Finset.univ.sup (fun i => j_i + 1)` with `time m0 ≤ B`
from per-node `.invoke` wake events occurring by external startup budget `B`. -/
theorem startup_awake_cut_global
    [Fintype Node] [Nonempty Node]
    {time : Nat → ℝ≥0} {B : ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    (wakes : ∀ i : Node, ∃ j u, r.events.get? j = some (.invoke i (), u) ∧ time (j + 1) ≤ B) :
    ∃ m0, time m0 ≤ B ∧ ∀ z, (r.stateAt m0 (.inl z)).phase ≠ .asleep := by
  classical
  let wakeIdx : Node → Nat := fun i => (wakes i).choose
  have hWake : ∀ i : Node,
      ∃ u, r.events.get? (wakeIdx i) = some (.invoke i (), u) ∧ time (wakeIdx i + 1) ≤ B :=
    fun i => (wakes i).choose_spec
  let m0 : Nat := Finset.univ.sup (fun i : Node => wakeIdx i + 1)
  refine ⟨m0, ?_, ?_⟩
  · obtain ⟨iMax, _, hSupEq⟩ :=
      finset_sup_nat_attained Finset.univ Finset.univ_nonempty (fun i : Node => wakeIdx i + 1)
    obtain ⟨_, _, hTimeMax⟩ := hWake iMax
    change time (Finset.univ.sup (fun i : Node => wakeIdx i + 1)) ≤ B
    rw [hSupEq]
    exact hTimeMax
  · intro z
    obtain ⟨u, hEv, _⟩ := hWake z
    have hAw : (r.stateAt (wakeIdx z + 1) (.inl z)).phase ≠ .asleep :=
      invoke_wakes_node_global run hEv (live (wakeIdx z) z)
    have hLe : wakeIdx z + 1 ≤ m0 :=
      Finset.le_sup (f := fun i : Node => wakeIdx i + 1) (Finset.mem_univ z)
    exact awake_persists_global run hLe hAw

/-- GHS elapsed-time bound from actual external wake inputs.
For every live initialized execution of `network W.toLinks` on a finite connected graph with
distinct edge weights and unique oriented ports, where the schedule is `Admissible` under concrete
task caps `(ell, ellH, d)` and each node receives an actual `.invoke i ()` wake input by a common
nonnegative external startup budget `B` (relative to `time 0 = 0`), the execution reaches exact
MST equality `CompletedJoinGraph W r m = T` within
`B + (Nat.log 2 N + 1) • OperationalLevelStepCap N P ell ellH d`. At positive completed rank it also identifies the unique logical core and its
larger-UID endpoint. -/
theorem ghs_mst_and_core_leader_elapsed_time_from_startup_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (uid : Node → Nat) (uidInj : Function.Injective uid)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {B : ℝ≥0}
    (wakes : ∀ i : Node, ∃ j u, r.events.get? j = some (.invoke i (), u) ∧ time (j + 1) ≤ B) :
    ∃ m, CompletedJoinGraph W r m = T ∧
      time m ≤ B +
        (Nat.log 2 (Fintype.card Node) + 1) •
          OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ∀ x0, 0 < completedLevels W r m x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r m x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r m x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  obtain ⟨m0, hTimeM0, hAwakeM0⟩ := startup_awake_cut_global run live wakes
  obtain ⟨m, _, hEqT, hTimeM, hLeader⟩ :=
    ghs_mst_and_core_leader_elapsed_time_from_awake_cut_global run clock networkConnected minimum
      distinct onePort uid uidInj sendCaps handleCaps wireCaps live hAwakeM0
  refine ⟨m, hEqT, ?_, hLeader⟩
  exact hTimeM.trans (add_le_add hTimeM0 le_rfl)

/-- **Zero-Budget Startup Corollary**: because `Admissible.mono` only requires weak monotonicity,
finitely many serial `.invoke i ()` inputs may all share timestamp `0` (`time (j + 1) = 0`),
yielding zero startup overhead (`B = 0`). -/
theorem ghs_mst_and_core_leader_elapsed_time_from_zero_wakes_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (uid : Node → Nat) (uidInj : Function.Injective uid)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    (wakes0 : ∀ i : Node, ∃ j u, r.events.get? j = some (.invoke i (), u) ∧ time (j + 1) = 0) :
    ∃ m, CompletedJoinGraph W r m = T ∧
      time m ≤
        (Nat.log 2 (Fintype.card Node) + 1) •
          OperationalLevelStepCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ∀ x0, 0 < completedLevels W r m x0 →
        ∃ leader core birth,
          T.Adj (W.source core) (W.target core) ∧
          leader = coreLeader W uid core ∧
          (leader = W.source core ∨ leader = W.target core) ∧
          (∀ x, LogicalParticipationCore W r m x core birth) ∧
          (∀ x core' birth', LogicalParticipationCore W r m x core' birth' →
            birth' = birth ∧ core' = core ∧
              coreLeader W uid core' = leader ∧ coreLeader W uid (W.reverse core') = leader) := by
  obtain ⟨m, hEqT, hTimeM, hLeader⟩ :=
    ghs_mst_and_core_leader_elapsed_time_from_startup_global (B := 0) run clock networkConnected
      minimum distinct onePort uid uidInj sendCaps handleCaps wireCaps live
      (fun i => let ⟨j, u, hEv, hT⟩ := wakes0 i; ⟨j, u, hEv, le_of_eq hT⟩)
  exact ⟨m, hEqT, by simpa only [zero_add] using hTimeM, hLeader⟩

end TimedLevelStepGlobal


end DistributedAlgorithms.GHS.Protocol

