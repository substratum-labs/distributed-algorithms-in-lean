import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveAnnounce

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- For an execution `run` with distinct edge weights (`distinct`) and unique
oriented ports (`onePort`), under `∀ b < a, WaveBoundaryCertificate W r b` and
acyclic `BranchGraph W (r.stateAt a)`, for an internal step at `k` (`k + 1 = a`)
at process `i` servicing `(p, .connect k_c)` with `W.source p = i` and
`k_c < (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level`
(`absorb`), if Clause (V2) holds
(`∃ l' f' m', .initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) p ∧ (r.stateAt k (.inl i)).level ≤ l'`),
then there exist `j0 < s_p < k` where `i` forwarded `(q0, .initiate l' f' m')`
(`q0 ≠ p`, `(r.stateAt j0 (.inl i)).status p = .branch`) with
`l' = (r.stateAt k (.inl i)).level` and
`(CompletedJoinGraph W r j0).Adj i (W.target p)`. -/
theorem wave_boundary_strict_wave_absorb_v2_forces_completed_forward
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p k_c tail}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .connect k_c) :: tail)
    (hSrc : W.source p = i)
    (hLower : k_c < (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level)
    (hV2 : ∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) p ∧
      (r.stateAt k (.inl i)).level ≤ l') :
    ∃ j0 s_p, j0 < s_p ∧ s_p < k ∧
      ∃ u0 q0 f' m' tl0, q0 ≠ p ∧
        r.events.get? j0 = some (.internal i (), u0) ∧
        (r.stateAt j0 (.inl i)).inbox = (q0, .initiate (r.stateAt k (.inl i)).level f' m') :: tl0 ∧
        (r.stateAt j0 (.inl i)).status p = .branch ∧
        (CompletedJoinGraph W r j0).Adj i (W.target p) := by
  have hkLt : k < a := by omega
  have haPos : 0 < a := by omega
  have hLocal : localStep W.toLinks i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    have hP := (run.2 k (.internal i ()) t evK).2 (.inl i)
    unfold Participates at hP
    split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP
  have hOutEmpty : (r.stateAt k (.inl (W.source p))).outbox = [] := by
    rw [hSrc]; exact hLocal.2.2.2.2.1
  obtain ⟨l', f', m', hMem, hLe⟩ := hV2
  obtain ⟨s_p, hspLt, u_p, hSendSp⟩ :=
    pending_packet_has_send_of_empty_outbox run hOutEmpty hMem
  have hMono : ∀ {m1 m2}, m1 ≤ m2 → m2 ≤ k →
      (r.stateAt m1 (.inl i)).level ≤ (r.stateAt m2 (.inl i)).level := by
    intro m1 m2 h12 h2k
    have hInd : ∀ d, m1 + d ≤ k → (r.stateAt m1 (.inl i)).level ≤ (r.stateAt (m1 + d) (.inl i)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (strict_initiate_wave_no_level_drop run (hEarlier (m1 + d) (by omega)).wave i)
    have h1 := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at h1
  -- Extract staging origin `j0 < s_p` of `hSendSp`.
  obtain ⟨j0, hj0Lt, u0, q0, pkt0, tl0, evJ0, headJ0, hOrig0⟩ := sent_initiate_has_origin run hSendSp
  rw [hSrc] at evJ0 headJ0 hOrig0
  cases hOrig0 with
  | absorb hLow0 _ =>
    exfalso
    have hEq := completed_connect_index_unique run evJ0 headJ0 (Or.inl hLow0) evK headK (Or.inl hLower)
    omega
  | announce _ hMk0 =>
    exfalso
    have hEq := completed_connect_index_unique run evJ0 headJ0 (Or.inr hMk0) evK headK (Or.inl hLower)
    omega
  | forward _ hBr0 hDiff0 =>
    have hPostJ0 : (r.stateAt (j0 + 1) (.inl i)).level = l' := by
      have hP : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, evJ0]
      rw [hP, service_head_effect run.2 evJ0 headJ0]
      exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hL'LeK : l' ≤ (r.stateAt k (.inl i)).level := by
      rw [← hPostJ0]
      exact hMono (Nat.succ_le_of_lt (hj0Lt.trans hspLt)) (le_refl k)
    have hL'Eq : l' = (r.stateAt k (.inl i)).level := le_antisymm hL'LeK hLe
    have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
      wave_boundary_upper_impossible run distinct onePort haPos hEarlier forestA
    have hAdjJ0 : (CompletedJoinGraph W r j0).Adj i (W.target p) :=
      wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        (by omega) hSrc evJ0 headJ0 hBr0
    exact ⟨j0, s_p, hj0Lt, hspLt, u0, q0, f', m', tl0, hDiff0.symm, evJ0, hL'Eq ▸ headJ0, hBr0, hAdjJ0⟩

/-- For an execution `run` with distinct edge weights (`distinct`), under
`∀ b < a, WaveBoundaryCertificate W r b` and acyclic
`BranchGraph W (r.stateAt a)`, if `k < a` is a fresh completion of
`(e, .connect k_c)` at `i := W.source e`
(`¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)`) with
`(r.stateAt k (.inl (W.source e))).level ≤ k_c`, then
`k_c = (r.stateAt k (.inl (W.source e))).level`. -/
theorem wave_boundary_fresh_announce_tag_eq
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {a k e k_c u tail}
    (hkLt : k < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal (W.source e) (), u))
    (headK : (r.stateAt k (.inl (W.source e))).inbox = (e, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt k (.inl (W.source e)) with inbox := tail} e k_c)
    (hFresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (hReady : (r.stateAt k (.inl (W.source e))).level ≤ k_c) :
    k_c = (r.stateAt k (.inl (W.source e))).level := by
  -- Extract the physical send `(W.reverse e, .connect k_c)` at `c < k` and its staging `q < c < k`.
  obtain ⟨_, c, hck, u_c, hSendC, _, _⟩ :=
    inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
  obtain ⟨q, hqc, actQ, stQ, evQ, hAbsQ, hWinQ⟩ :=
    sent_connect_has_staging_snapshot run hSendC
  have hQueQ : (W.reverse e, Packet.connect k_c) ∈
      (stQ (.inl (W.source (W.reverse e)))).outbox := by
    have hPost : r.stateAt (q + 1) = stQ := by simp only [Path.stateAt, evQ]
    have hM := (hWinQ (q + 1) (Nat.lt_succ_self q) (Nat.succ_le_of_lt hqc)).1
    rwa [hPost] at hM
  have hqk : q ≤ k := (hqc.trans hck).le
  -- Show `(W.reverse e)` was `.basic` at `q`: neither `.branch` (`connect_generation_requires_unselected`)
  -- nor `.rejected` (`first_completed_edge_cannot_have_prior_rejection` on `JoinCompletedAt (W.reverse e) k`).
  have hNotBr : (r.stateAt q (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .branch :=
    connect_generation_requires_unselected run evQ hAbsQ hQueQ
  have hCompK : JoinCompletedAt W.toLinks r (W.reverse e) k := by
    refine ⟨k_c, ?_⟩
    simpa only [W.target_reverse, W.reverse_reverse] using
      (show ConnectCompletedAt W.toLinks r (W.source e) e k_c k from ⟨u, tail, evK, headK, hDone⟩)
  have hFreshRev : ¬ (CompletedJoinGraph W r k).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse, W.target_reverse]; exact fun h => hFresh h.symm
  have hForestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hkLt.le)
  have hLinkedK : InitiatesUseCompletedLinks W r k :=
    fun z hz => (hEarlier z (hz.trans hkLt)).ext.boundary.completedInitiate
  have hNotRej : (r.stateAt q (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .rejected :=
    (first_completed_edge_cannot_have_prior_rejection W run distinct hqk hCompK hFreshRev hForestK hLinkedK).1
  have hBasic : (r.stateAt q (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
    cases hSt : (r.stateAt q (.inl (W.source (W.reverse e)))).status (W.reverse e) with
    | basic => rfl
    | branch => exact (hNotBr hSt).elim
    | rejected => exact (hNotRej hSt).elim
  rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqk
      evQ hAbsQ hQueQ hBasic
      (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
      (fun z hz => (hEarlier z (by omega)).ext.quietWave) with
    hLeTgt | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
  · rw [W.target_reverse] at hLeTgt
    exact le_antisymm hLeTgt hReady
  · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
      (hEarlier d_drop (by omega)).wave _))


end DistributedAlgorithms.GHS.Protocol

