import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryCountsElim
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveForwardV1

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_of_wave_boundary
    (run : r.IsExecution (network W.toLinks)) {a m1 m2 : Nat} (x : Node)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h12 : m1 ≤ m2) (h2a : m2 ≤ a) :
    (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
  have hInd : ∀ d, m1 + d ≤ a → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
    intro d
    induction d with
    | zero => intro _; exact le_refl _
    | succ d ih =>
      intro hd
      exact (ih (by omega)).trans (strict_initiate_wave_no_level_drop run
        (hEarlier (m1 + d) (by omega)).wave x)
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hRes

private theorem level_core_const_of_no_installation
    (run : r.IsExecution (network W.toLinks)) {x : Node} {m1 m2 : Nat}
    (h12 : m1 ≤ m2) (hNoInst : NoInstallation r x m1 m2) :
    (r.stateAt m2 (.inl x)).level = (r.stateAt m1 (.inl x)).level ∧
      (r.stateAt m2 (.inl x)).core = (r.stateAt m1 (.inl x)).core := by
  have hInd : ∀ d, m1 + d ≤ m2 →
      (r.stateAt (m1 + d) (.inl x)).level = (r.stateAt m1 (.inl x)).level ∧
        (r.stateAt (m1 + d) (.inl x)).core = (r.stateAt m1 (.inl x)).core := by
    intro d
    induction d with
    | zero => intro _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro hd
      have hPrev := ih (by omega)
      cases hEv : r.events.get? (m1 + d) with
      | none =>
        have hEq : r.stateAt (m1 + d + 1) = r.stateAt (m1 + d) := by simp [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hEq]; exact hPrev
      | some next =>
        obtain ⟨act, u⟩ := next
        have hPost : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
        rw [← Nat.add_assoc, hPost]
        have hP := (run.2 (m1 + d) act u hEv).2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [hP]; exact hPrev
        · have hLevStep : (u (.inl x)).level = (r.stateAt (m1 + d) (.inl x)).level := by
            rcases local_level_cases hP
                (sleeping_core_invariant.stateAt run (m1 + d) x)
                (coreless_level_invariant.stateAt run (m1 + d) x) with
              hEq | ⟨p_in, c_in, m_in, tl_in, rfl, hHd⟩
            · exact hEq
            · exact (hNoInst (m1 + d) (by omega) (by omega) u p_in _ c_in m_in tl_in hEv hHd).elim
          have hCoreStep : (u (.inl x)).core = (r.stateAt (m1 + d) (.inl x)).core := by
            cases hUC : (u (.inl x)).core with
            | none =>
              cases hPrevC : (r.stateAt (m1 + d) (.inl x)).core with
              | none => rfl
              | some f_p =>
                exfalso
                have hPres := core_present_persists run (i := x) (Nat.le_succ (m1 + d)) (by rw [hPrevC]; simp)
                have hP1 : r.stateAt (m1 + d + 1) = u := by simp only [Path.stateAt, hEv]
                rw [hP1, hUC] at hPres
                exact hPres rfl
            | some f_u =>
              rcases (local_core_cases hP
                  (sleeping_core_invariant.stateAt run (m1 + d) x)).2 f_u hUC with
                ⟨hOld, _⟩ | ⟨p_in, m_in, tl_in, rfl, hHd⟩
              · exact hOld.symm
              · exact (hNoInst (m1 + d) (by omega) (by omega) u p_in _ f_u m_in tl_in hEv hHd).elim
          exact ⟨hLevStep.trans hPrev.1, hCoreStep.trans hPrev.2⟩
  have hRes := hInd (m2 - m1) (by omega)
  have hSub : m1 + (m2 - m1) = m2 := by omega
  rwa [hSub] at hRes

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_installation_in_range {x : Node} {m1 m2 : Nat}
    (hHas : ∃ z, m1 ≤ z ∧ z < m2 ∧ ∃ u q L f mode tl,
      r.events.get? z = some (.internal x (), u) ∧
      (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl) :
    ∃ z, m1 ≤ z ∧ z < m2 ∧ NoInstallation r x m1 z ∧
      ∃ u q L f mode tl,
        r.events.get? z = some (.internal x (), u) ∧
        (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl := by
  classical
  let P : Nat → Prop := fun z =>
    m1 ≤ z ∧ z < m2 ∧ ∃ u q L f mode tl,
      r.events.get? z = some (.internal x (), u) ∧
      (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl
  let z0 := Nat.find hHas
  have hz0 : P z0 := Nat.find_spec hHas
  refine ⟨z0, hz0.1, hz0.2.1, ?_, hz0.2.2⟩
  intro m hm1 hm2 u q L f mode tl hEv hHd
  exact Nat.find_min hHas hm2 ⟨hm1, hm2.trans hz0.2.1, u, q, L, f, mode, tl, hEv, hHd⟩

private theorem no_installation_of_level_eq
    (run : r.IsExecution (network W.toLinks)) {a m1 m2 : Nat} {x : Node}
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (h2a : m2 ≤ a)
    (hLevEq : (r.stateAt m1 (.inl x)).level = (r.stateAt m2 (.inl x)).level) :
    NoInstallation r x m1 m2 := by
  intro m hm1 hm2 u q L f mode tl hEv hHd
  have hStrict : (r.stateAt m (.inl x)).level < L :=
    strict_initiate_wave_strict_install run (hEarlier m (hm2.trans_le h2a)).wave hHd
  have hPost : (r.stateAt (m + 1) (.inl x)).level = L := by
    have hP : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
    rw [hP, service_head_effect run.2 hEv hHd]
    exact dispatch_initiate_sets_level _ _ _ _ _ _ _
  have h1 : (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m (.inl x)).level :=
    level_mono_le_of_wave_boundary run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 : (r.stateAt (m + 1) (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level :=
    level_mono_le_of_wave_boundary run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  omega

private theorem internal_step_has_empty_outbox
    (run : r.IsExecution (network W.toLinks)) {j : Nat} {x : Node} {u : Config Node Port}
    (evJ : r.events.get? j = some (.internal x (), u)) :
    (r.stateAt j (.inl x)).outbox = [] := by
  have hP := (run.2 j (.internal x ()) u evJ).2 (.inl x)
  unfold Participates at hP
  split at hP
  · rename_i hAbs
    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
  · exact hP.2.2.2.2.1

private theorem completed_connect_marks_branch_of_not_rejected
    (run : r.IsExecution (network W.toLinks)) {j : Nat} {i : Node} {p : Port} {k_c : Nat}
    {u : Config Node Port} {tail : List (Port × Packet)}
    (evJ : r.events.get? j = some (.internal i (), u))
    (headJ : (r.stateAt j (.inl i)).inbox = (p, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident i) W.weight
      {r.stateAt j (.inl i) with inbox := tail} p k_c)
    (hNotRej : (r.stateAt j (.inl i)).status p ≠ .rejected) :
    HasBranch (r.stateAt (j + 1)) i p := by
  have hPost : r.stateAt (j + 1) = u := by simp only [Path.stateAt, evJ]
  rw [HasBranch, hPost, service_head_effect run.2 evJ headJ]
  dsimp [dispatch, receiveConnect]
  set w := wake (W.incident i) W.weight {r.stateAt j (.inl i) with inbox := tail}
  by_cases hLow : k_c < w.level
  · simp only [hLow, ↓reduceIte]
    cases w.core with
    | none => simp [select]
    | some f =>
      by_cases hS : w.phase = .searching <;> simp [hS, emit, select]
  · simp only [hLow, ↓reduceIte]
    have hNotBasic : ¬ w.status p = .basic := by
      rcases hDone with hL | hMk
      · exact (hLow hL).elim
      · exact hMk
    simp only [hNotBasic, ↓reduceIte]
    dsimp [emit]
    cases hSt : w.status p with
    | basic => exact (hNotBasic hSt).elim
    | branch => rfl
    | rejected =>
      exfalso
      apply hNotRej
      dsimp [w, wake] at hSt
      split at hSt
      · split at hSt
        · exact hSt
        · simp only [emit, select, Function.update] at hSt
          split at hSt
          · simp at hSt
          · exact hSt
      · exact hSt

omit [DecidableEq Node] in
private theorem first_edge_completion_before
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {j0 : Nat} {p : Port}
    (hAdj : (CompletedJoinGraph W r j0).Adj (W.source p) (W.target p)) :
    ∃ j_comp < j0,
      (JoinCompletedAt W.toLinks r p j_comp ∨ JoinCompletedAt W.toLinks r (W.reverse p) j_comp) ∧
      ¬ (CompletedJoinGraph W r j_comp).Adj (W.source p) (W.target p) := by
  classical
  have hEx : ∃ j_comp, j_comp < j0 ∧
      (JoinCompletedAt W.toLinks r p j_comp ∨ JoinCompletedAt W.toLinks r (W.reverse p) j_comp) := by
    rcases hAdj with ⟨e, hS, hT, j_c, hjcLt, hAt⟩ | ⟨e, hS, hT, j_c, hjcLt, hAt⟩
    · have hEq : e = p := onePort hS hT
      exact ⟨j_c, hjcLt, Or.inl (hEq ▸ hAt)⟩
    · have hEq : e = W.reverse p := onePort (hS.trans (W.source_reverse p).symm)
        (hT.trans (W.target_reverse p).symm)
      exact ⟨j_c, hjcLt, Or.inr (hEq ▸ hAt)⟩
  let j_min := Nat.find hEx
  have hMin := Nat.find_spec hEx
  refine ⟨j_min, hMin.1, hMin.2, ?_⟩
  intro hAdjMin
  have hOr : ∃ j' < j_min,
      JoinCompletedAt W.toLinks r p j' ∨ JoinCompletedAt W.toLinks r (W.reverse p) j' := by
    rcases hAdjMin with ⟨e, hS, hT, j', hj'Lt, hAt'⟩ | ⟨e, hS, hT, j', hj'Lt, hAt'⟩
    · have hEq : e = p := onePort hS hT
      exact ⟨j', hj'Lt, Or.inl (hEq ▸ hAt')⟩
    · have hEq : e = W.reverse p := onePort (hS.trans (W.source_reverse p).symm)
        (hT.trans (W.target_reverse p).symm)
      exact ⟨j', hj'Lt, Or.inr (hEq ▸ hAt')⟩
  obtain ⟨j', hj'Lt, hAt'⟩ := hOr
  exact Nat.find_min hEx hj'Lt ⟨hj'Lt.trans hMin.1, hAt'⟩

private theorem connect_staging_not_initiate_head
    (run : r.IsExecution (network W.toLinks)) {q : Nat} {x : Node} {e : Port} {k_c : Nat}
    {u : Config Node Port}
    (evQ : r.events.get? q = some (.internal x (), u))
    (hQue : (e, Packet.connect k_c) ∈ (u (.inl x)).outbox)
    {p' l' f' m' tl'}
    (hHd : (r.stateAt q (.inl x)).inbox = (p', .initiate l' f' m') :: tl') : False := by
  have hOutEmpty := internal_step_has_empty_outbox run evQ
  rw [service_head_effect run.2 evQ hHd] at hQue
  dsimp [dispatch, receiveInitiate] at hQue
  by_cases hMode : m' = .searching
  · simp only [hMode, ↓reduceIte] at hQue
    dsimp [probe] at hQue
    cases hMin : least W.weight ((W.incident x).filter fun e => (r.stateAt q (.inl x)).status e == .basic) with
    | none =>
      simp only [hMin, relayReport] at hQue
      split at hQue
      · simp only [emit, hOutEmpty, List.nil_append, List.mem_append, List.mem_map, List.mem_cons,
          List.not_mem_nil, or_false] at hQue
        rcases hQue with ⟨_, _, hEq⟩ | hEq <;> cases hEq
      · simp only [hOutEmpty, List.nil_append, List.mem_map] at hQue
        rcases hQue with ⟨_, _, hEq⟩; cases hEq
    | some bp =>
      simp only [hMin, emit, hOutEmpty, List.nil_append, List.mem_append, List.mem_map, List.mem_cons,
        List.not_mem_nil, or_false] at hQue
      rcases hQue with ⟨_, _, hEq⟩ | hEq <;> cases hEq
  · simp only [hMode, ↓reduceIte, hOutEmpty, List.nil_append, List.mem_map] at hQue
    rcases hQue with ⟨_, _, hEq⟩; cases hEq

private theorem join_completed_at_reverse_eq
    (run : r.IsExecution (network W.toLinks)) {j_c k k_c : Nat} {p : Port}
    {u : Config Node Port} {tail : List (Port × Packet)}
    (hAtI : JoinCompletedAt W.toLinks r (W.reverse p) j_c)
    (evK : r.events.get? k = some (.internal (W.source p) (), u))
    (headK : (r.stateAt k (.inl (W.source p))).inbox = (p, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident (W.source p)) W.weight
      {r.stateAt k (.inl (W.source p)) with inbox := tail} p k_c) :
    j_c = k := by
  obtain ⟨l_c, u_c, tl_c, evC, headC, hDoneC⟩ := hAtI
  have hTgt : W.target (W.reverse p) = W.source p := W.target_reverse p
  have hRev : W.reverse (W.reverse p) = p := W.reverse_reverse p
  generalize W.target (W.reverse p) = x at evC headC hDoneC hTgt
  generalize W.reverse (W.reverse p) = q at headC hDoneC hRev
  subst hTgt; subst hRev
  exact completed_connect_index_unique run evC headC hDoneC evK headK hDone

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and
acyclic `BranchGraph W (r.stateAt a)`, if `i := W.source p` completes
`(p, .connect k_c)` at `k < a` and `v := W.target p` sent
`(W.reverse p, .connect k_c)` at `c_v < k`, then `i` cannot physically send any
`(p, .initiate L_0 f_0 mode_0)` with `k_c < L_0` at any `s_0 < k`. -/
theorem wave_boundary_connect_completion_no_higher_initiate_send
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k c_v k_c : Nat} {p : Port} {u u_v : Config Node Port} {tail : List (Port × Packet)}
    (hkLt : k < a) (hc_vLt : c_v < k)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal (W.source p) (), u))
    (headK : (r.stateAt k (.inl (W.source p))).inbox = (p, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident (W.source p)) W.weight
      {r.stateAt k (.inl (W.source p)) with inbox := tail} p k_c)
    (hSendV : r.events.get? c_v = some (.send (W.reverse p) (.connect k_c), u_v)) :
    ∀ s_0 L_0 f_0 mode_0 u_0, s_0 < k →
      r.events.get? s_0 = some (.send p (.initiate L_0 f_0 mode_0), u_0) →
      L_0 ≤ k_c := by
  classical
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
    wave_boundary_upper_impossible run distinct onePort (Nat.zero_lt_of_lt hkLt) hEarlier forestA
  -- Proof by contradiction on the earliest `s_0 < k` sending `(p, .initiate L_0 f_0 mode_0)` with `k_c < L_0`.
  by_contra hContra
  push Not at hContra
  have hExS0 : ∃ s_0, s_0 < k ∧ ∃ L_0 f_0 mode_0 u_0,
      r.events.get? s_0 = some (.send p (.initiate L_0 f_0 mode_0), u_0) ∧ k_c < L_0 := by
    rcases hContra with ⟨s_0, L_0, f_0, mode_0, u_0, hs0Lt, hSend, hGt⟩
    exact ⟨s_0, hs0Lt, L_0, f_0, mode_0, u_0, hSend, hGt⟩
  let s_0 := Nat.find hExS0
  have hs0Spec := Nat.find_spec hExS0
  obtain ⟨hs0LtK, L_0, f_0, mode_0, u_0, hSendS0, hKcLtL0⟩ := hs0Spec
  have hs0Min : ∀ s' < s_0, ∀ L' f' mode' u',
      r.events.get? s' = some (.send p (.initiate L' f' mode'), u') → L' ≤ k_c := by
    intro s' hs'Lt L' f' mode' u' hSend'
    by_contra hGt'
    exact Nat.find_min hExS0 hs'Lt ⟨hs'Lt.trans hs0LtK, L', f', mode', u', hSend', Nat.lt_of_not_ge hGt'⟩
  -- Staging snapshot `q_v < c_v` of `v`'s `(W.reverse p, .connect k_c)`.
  obtain ⟨q_v, hqvLtCv, actQv, stQv, evQv, hAbsQv, hWinQv⟩ := sent_connect_has_staging_snapshot run hSendV
  have hQueQv : (W.reverse p, Packet.connect k_c) ∈
      (stQv (.inl (W.target p))).outbox := by
    have hPost : r.stateAt (q_v + 1) = stQv := by simp only [Path.stateAt, evQv]
    have hM := (hWinQv (q_v + 1) (Nat.lt_succ_self q_v) (Nat.succ_le_of_lt hqvLtCv)).1
    rw [W.source_reverse] at hM
    rwa [hPost] at hM
  have hNotBrQv : (r.stateAt q_v (.inl (W.target p))).status (W.reverse p) ≠ .branch := by
    have hQueQv' : (W.reverse p, Packet.connect k_c) ∈ (stQv (.inl (W.source (W.reverse p)))).outbox := by
      rwa [W.source_reverse]
    have h := connect_generation_requires_unselected run evQv hAbsQv hQueQv'
    rwa [W.source_reverse] at h
  have hLevCv : (r.stateAt c_v (.inl (W.target p))).level = k_c := by
    have h := (sent_connect_advertises_level run hSendV).symm
    rwa [W.source_reverse] at h
  -- Step 1: `NoInstallation r (W.target p) c_v s_0`.
  have hNoInstV : NoInstallation r (W.target p) c_v s_0 := by
    intro z hcvLeZ hzLtS0 u_z q_z L_z f_z mode_z tl_z evZ headZ
    have hcvLtZ : c_v < z := by
      rcases Nat.eq_or_lt_of_le hcvLeZ with rfl | hLt
      · rw [hSendV] at evZ; cases evZ
      · exact hLt
    obtain ⟨z1, hcvLeZ1, hz1LtS0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, headZ1⟩ :=
      first_installation_in_range ⟨z, hcvLeZ, hzLtS0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, headZ⟩
    have hcvLtZ1 : c_v < z1 := by
      rcases Nat.eq_or_lt_of_le hcvLeZ1 with rfl | hLt
      · rw [hSendV] at evZ1; cases evZ1
      · exact hLt
    have hqZ1Eq : q_z1 = W.reverse p := by
      have h := wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := a) (le_refl a) hcvLtZ1 (hz1LtS0.trans (hs0LtK.trans hkLt))
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendV (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
      exact h
    subst hqZ1Eq
    have hStrictZ1 : (r.stateAt z1 (.inl (W.target p))).level < L_z1 :=
      strict_initiate_wave_strict_install run (hEarlier z1 (hz1LtS0.trans (hs0LtK.trans hkLt))).wave headZ1
    have hLevZ1 : (r.stateAt z1 (.inl (W.target p))).level = k_c :=
      (level_core_const_of_no_installation run hcvLeZ1 hNoInstZ1).1.trans hLevCv
    -- `(W.reverse p, .initiate L_z1 f_z1 mode_z1)` in `v`'s inbox at `z1` was sent on `p` at `s_z < z1 < s_0`.
    obtain ⟨_, d_z, hdzLt, u_dz, hRecvDz⟩ :=
      inbox_packet_has_receive run z1 (headZ1 ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hRecvDz
    obtain ⟨s_z, hszLt, u_sz, hSendSz⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r p run hRecvDz
    have hLe := hs0Min s_z (hszLt.trans (hdzLt.trans hz1LtS0)) L_z1 f_z1 mode_z1 u_sz hSendSz.1
    omega
  -- Also `NoInstallation r (W.target p) q_v c_v` (nonempty outbox on `(q_v, c_v]` + `connect_staging_not_initiate_head` at `q_v`).
  have hNoInstQvCv : NoInstallation r (W.target p) q_v c_v := by
    intro m hqvLeM hmLtCv u_m q_m L_m f_m mode_m tl_m evM headM
    rcases Nat.eq_or_lt_of_le hqvLeM with rfl | hqvLtM
    · rw [evQv] at evM; cases evM
      exact connect_staging_not_initiate_head run evQv hQueQv headM
    · have hOutMem := (hWinQv m hqvLtM hmLtCv.le).1
      rw [W.source_reverse] at hOutMem
      have hOutEmpty := internal_step_has_empty_outbox run evM
      rw [hOutEmpty] at hOutMem; cases hOutMem
  -- Step 2: Staging origin `j_0 < s_0 < k` of `hSendS0` must be `forward` on `p`, giving `(CompletedJoinGraph W r j_0).Adj`.
  obtain ⟨j_0, hj0LtS0, u_j0, q_0, pkt_0, tl_0, evJ0, headJ0, hOrigJ0⟩ := sent_initiate_has_origin run hSendS0
  have hj0LtK : j_0 < k := hj0LtS0.trans hs0LtK
  have hj0LtA : j_0 < a := hj0LtK.trans hkLt
  cases hOrigJ0 with
  | absorb hLow0 _ =>
    have hEq := completed_connect_index_unique run evJ0 headJ0 (Or.inl hLow0) evK headK hDone
    omega
  | announce _ hMk0 =>
    have hEq := completed_connect_index_unique run evJ0 headJ0 (Or.inr hMk0) evK headK hDone
    omega
  | forward _ hBrJ0 hDiffJ0 =>
    have hAdjJ0 : (CompletedJoinGraph W r j_0).Adj (W.source p) (W.target p) :=
      wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hj0LtA rfl evJ0 headJ0 hBrJ0
    -- Step 3: Earliest completion `j_comp < j_0` of `{W.source p, W.target p}`.
    obtain ⟨j_comp, hjCompLtJ0, hCompOr, hFreshComp⟩ := first_edge_completion_before onePort hAdjJ0
    have hCompAtV : JoinCompletedAt W.toLinks r p j_comp := by
      rcases hCompOr with hAtV | hAtI
      · exact hAtV
      · exfalso
        have hEq := join_completed_at_reverse_eq run hAtI evK headK hDone
        omega
    obtain ⟨l_i, u_comp, tl_comp, evComp, headComp, hDoneComp⟩ := hCompAtV
    have hjCompLtA : j_comp < a := (hjCompLtJ0.trans hj0LtA)
    -- `j_comp` cannot precede `q_v`, because `j_comp` marks `W.reverse p` `.branch` at `j_comp + 1`.
    have hNotRejComp : (r.stateAt j_comp (.inl (W.target p))).status (W.reverse p) ≠ .rejected := by
      have hLinkedComp : InitiatesUseCompletedLinks W r j_comp :=
        fun z hz => (hEarlier z (hz.trans hjCompLtA)).ext.boundary.completedInitiate
      have hForestComp : (BranchGraph W (r.stateAt j_comp)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 hjCompLtA.le)
      exact (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_comp)
        ⟨l_i, u_comp, tl_comp, evComp, headComp, hDoneComp⟩ hFreshComp hForestComp hLinkedComp).2
    have hBrComp1 : HasBranch (r.stateAt (j_comp + 1)) (W.target p) (W.reverse p) :=
      completed_connect_marks_branch_of_not_rejected run evComp headComp hDoneComp hNotRejComp
    have hqvLeComp : q_v ≤ j_comp := by
      by_contra hLt
      have hBrQv : HasBranch (r.stateAt q_v) (W.target p) (W.reverse p) :=
        branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrComp1
      exact hNotBrQv hBrQv
    -- Combined `NoInstallation r (W.target p) q_v s_0`.
    have hNoInstQvS0 : NoInstallation r (W.target p) q_v s_0 := by
      intro m hqvLeM hmLtS0 u_m q_m L_m f_m mode_m tl_m evM headM
      by_cases hmLtCv : m < c_v
      · exact hNoInstQvCv m hqvLeM hmLtCv u_m q_m L_m f_m mode_m tl_m evM headM
      · exact hNoInstV m (Nat.le_of_not_lt hmLtCv) hmLtS0 u_m q_m L_m f_m mode_m tl_m evM headM
    have hLevComp : (r.stateAt j_comp (.inl (W.target p))).level = k_c := by
      have h1 := (level_core_const_of_no_installation run hqvLeComp
        (fun m h1 h2 => hNoInstQvS0 m h1 (h2.trans (hjCompLtJ0.trans hj0LtS0)))).1
      have h2 := (level_core_const_of_no_installation run hqvLtCv.le hNoInstQvCv).1
      omega
    have hCoreComp : (r.stateAt j_comp (.inl (W.target p))).core =
        (r.stateAt c_v (.inl (W.target p))).core := by
      have h1 := (level_core_const_of_no_installation run hqvLeComp
        (fun m h1 h2 => hNoInstQvS0 m h1 (h2.trans (hjCompLtJ0.trans hj0LtS0)))).2
      have h2 := (level_core_const_of_no_installation run hqvLtCv.le hNoInstQvCv).2
      exact h1.trans h2.symm
    -- Step 4: `i` sent `(p, .connect l_i)` at `c_i < j_comp < j_0`, and `j_0` is an installation at `i`.
    obtain ⟨_, c_i, hciLtComp, u_ci, hSendCi, _, _⟩ :=
      inbox_connect_has_level_witness run (headComp ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hSendCi
    have hciLtJ0 : c_i < j_0 := hciLtComp.trans hjCompLtJ0
    -- Take the FIRST installation `z_i` at `i` in `[c_i, j_0 + 1)`.
    obtain ⟨z_i, hciLeZi, hziLtJ01, hNoInstCiZi, u_zi, q_zi, L_zi, f_zi, mode_zi, tl_zi, evZi, headZi⟩ :=
      first_installation_in_range ⟨j_0, hciLtJ0.le, Nat.lt_succ_self j_0, u_j0, q_0, L_0, f_0, mode_0, tl_0, evJ0, headJ0⟩
    have hciLtZi : c_i < z_i := by
      rcases Nat.eq_or_lt_of_le hciLeZi with rfl | hLt
      · rw [hSendCi] at evZi; cases evZi
      · exact hLt
    have hqZiEq : q_zi = p :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := a) (le_refl a) hciLtZi (Nat.lt_of_lt_of_le hziLtJ01 hj0LtA)
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendCi hNoInstCiZi evZi headZi
    subst q_zi
    -- Since `j_0` arrives on `q_0 ≠ p` (`hDiffJ0 : p ≠ q_0`), we have `z_i < j_0`.
    have hziLtJ0 : z_i < j_0 := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hziLtJ01) with hLt | rfl
      · exact hLt
      · rw [headJ0] at headZi; cases headZi; exact (hDiffJ0 rfl).elim
    -- Trace `(p, .initiate L_zi f_zi mode_zi)` back to `v`'s physical send `s_v < z_i` and staging `j_v < s_v`.
    obtain ⟨_, d_zi, hdziLt, u_dzi, hRecvDzi⟩ :=
      inbox_packet_has_receive run z_i (headZi ▸ List.mem_cons_self ..)
    obtain ⟨s_v, hsvLt, u_sv, hSendSv⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse p) run hRecvDzi
    obtain ⟨j_v, hjvLtSv, u_jv, q_v0, pkt_v0, tl_v0, evJv, headJv, hOrigJv⟩ :=
      sent_initiate_has_origin run hSendSv.1
    rw [W.source_reverse] at evJv headJv hOrigJv
    have hjvLtS0 : j_v < s_0 := hjvLtSv.trans (hsvLt.trans (hdziLt.trans (hziLtJ0.trans hj0LtS0)))
    -- `j_v` cannot be `forward` (if `j_v < q_v`, contradicts `hNotBrQv`; if `q_v ≤ j_v`, contradicts `hNoInstQvS0`).
    have hjvEqComp : j_v = j_comp := by
      cases hOrigJv with
      | forward _ hBrJv _ =>
        exfalso
        by_cases hjvLtQv : j_v < q_v
        · exact hNotBrQv (branch_persists run.2 hjvLtQv.le hBrJv)
        · exact hNoInstQvS0 j_v (Nat.le_of_not_lt hjvLtQv) hjvLtS0 u_jv q_v0 L_zi f_zi mode_zi tl_v0 evJv headJv
      | absorb hLowV _ =>
        exact completed_connect_index_unique run evJv headJv (Or.inl hLowV) evComp headComp hDoneComp
      | announce _ hMkV =>
        exact completed_connect_index_unique run evJv headJv (Or.inr hMkV) evComp headComp hDoneComp
    -- `i` installs `(L_zi, some f_zi)` at `z_i < j_0`, and exits it at some `m_i` with `z_i < m_i ≤ j_0 < s_0`.
    have hPostZi : (r.stateAt (z_i + 1) (.inl (W.source p))).level = L_zi ∧
        (r.stateAt (z_i + 1) (.inl (W.source p))).core = some f_zi := by
      have hP : r.stateAt (z_i + 1) = u_zi := by simp only [Path.stateAt, evZi]
      rw [hP, service_head_effect run.2 evZi headZi]
      exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
        dsimp [dispatch, receiveInitiate]
        split
        · dsimp [probe]; split
          · dsimp [relayReport]; split <;> rfl
          · rfl
        · rfl⟩
    -- Take the FIRST installation `m_i` at `i` in `[z_i + 1, j_0 + 1)` (exists since `j_0` is one).
    obtain ⟨m_i, hzi1LeMi, hmiLtJ01, hNoInstZiMi, u_mi, q_mi, L_mi, f_mi, mode_mi, tl_mi, evMi, headMi⟩ :=
      first_installation_in_range ⟨j_0, Nat.succ_le_of_lt hziLtJ0, Nat.lt_succ_self j_0,
        u_j0, q_0, L_0, f_0, mode_0, tl_0, evJ0, headJ0⟩
    have hMiState : (r.stateAt m_i (.inl (W.source p))).level = L_zi ∧
        (r.stateAt m_i (.inl (W.source p))).core = some f_zi := by
      have hC := level_core_const_of_no_installation run hzi1LeMi hNoInstZiMi
      exact ⟨hC.1.trans hPostZi.1, hC.2.trans hPostZi.2⟩
    have hmiLtS0 : m_i < s_0 := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hmiLtJ01) hj0LtS0
    -- Take the MINIMUM exit `m_min ≤ m_i` of `(L_zi, some f_zi)` across all nodes.
    have hExMin : ∃ m, m < s_0 ∧ ∃ w u_m q_m L_m f_m mode_m tl_m,
        (r.stateAt m (.inl w)).level = L_zi ∧
        (r.stateAt m (.inl w)).core = some f_zi ∧
        r.events.get? m = some (.internal w (), u_m) ∧
        (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m :=
      ⟨m_i, hmiLtS0, W.source p, u_mi, q_mi, L_mi, f_mi, mode_mi, tl_mi,
        hMiState.1, hMiState.2, evMi, headMi⟩
    let m_min := Nat.find hExMin
    obtain ⟨hmMinLtS0, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min,
      hLevMin, hCoreMin, evMin, headMin⟩ := Nat.find_spec hExMin
    have hMinimal : ∀ m' < m_min, ∀ w' u' q' L' f'' mode'' tl',
        (r.stateAt m' (.inl w')).level = L_zi →
        (r.stateAt m' (.inl w')).core = some f_zi →
        r.events.get? m' = some (.internal w' (), u') →
        (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' → False := by
      intro m' hm'Lt w' u' q' L' f'' mode'' tl' hL' hC' ev' hd'
      exact Nat.find_min hExMin hm'Lt ⟨hm'Lt.trans hmMinLtS0, w', u', q', L', f'', mode'', tl', hL', hC', ev', hd'⟩
    -- Now split `hOrigJv` (knowing `j_v = j_comp`): `absorb` vs `announce`!
    subst j_v
    cases hOrigJv with
    | forward _ _ _ =>
      exfalso
      by_cases hjCompLtQv : j_comp < q_v
      · exact hNotBrQv (branch_persists run.2 (Nat.succ_le_of_lt hjCompLtQv) hBrComp1)
      · exact hNoInstQvS0 j_comp (Nat.le_of_not_lt hjCompLtQv) hjvLtS0 u_jv q_v0 L_zi f_zi mode_zi tl_v0 evJv headJv
    | absorb hLowV hCoreV =>
      have hWakeLev : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j_comp (.inl (W.target p)) with inbox := tl_v0}).level =
          (r.stateAt j_comp (.inl (W.target p))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_comp (W.target p)
            (sleeping_core_invariant.stateAt run j_comp (W.target p) hAsl))
      have hWakeCore : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j_comp (.inl (W.target p)) with inbox := tl_v0}).core =
          (r.stateAt j_comp (.inl (W.target p))).core := by
        dsimp [wake]
        split
        · split <;> rfl
        · rfl
      rw [hWakeLev, hLevComp] at hLowV
      have hLziEqKc : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j_comp (.inl (W.target p)) with inbox := tl_v0}).level = k_c := by
        rw [hWakeLev, hLevComp]
      have hKcPos : 0 < k_c := Nat.zero_lt_of_lt hLowV
      have hCoreCv : (r.stateAt c_v (.inl (W.target p))).core = some f_zi := by
        rw [← hCoreComp, ← hWakeCore]; exact hCoreV
      obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
        wave_boundary_minimal_fragment_exit_at_connect run distinct onePort
          (j := a) (le_refl a) hEarlier forestA hNoDoubleA hCRParA hFreshA
          k_c hKcPos f_zi m_min w_min q_min u_min L_min f_min mode_min tl_min
          (hmMinLtS0.trans (hs0LtK.trans hkLt))
          (hLziEqKc ▸ hLevMin) hCoreMin evMin headMin
          (fun m' hm' w' u' q' L' f'' mode'' tl' hL' hC' ev' hd' =>
            hMinimal m' hm' w' u' q' L' f'' mode'' tl' (hLziEqKc.symm ▸ hL') hC' ev' hd')
      have hUniqC := wave_boundary_at_most_one_connect_per_core run distinct onePort
        (j := a) (le_refl a) (hscLtMin.trans (hmMinLtS0.trans (hs0LtK.trans hkLt)))
        (hc_vLt.trans hkLt) hKcPos hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendSc hSendV (by
          have hSrcQ : W.source q_min = w_min :=
            (inbox_packet_has_receive run m_min (headMin ▸ List.mem_cons_self ..)).1
          rwa [hSrcQ]) (by rwa [W.source_reverse])
      have hSrcQ : W.source q_min = w_min :=
        (inbox_packet_has_receive run m_min (headMin ▸ List.mem_cons_self ..)).1
      have hwMinEqV : w_min = W.target p := by
        rw [← hSrcQ, hUniqC.2, W.source_reverse]
      subst hwMinEqV
      exact hNoInstV m_min (hUniqC.1 ▸ hscLtMin.le) hmMinLtS0
        u_min q_min L_min f_min mode_min tl_min evMin headMin
    | announce _ _ =>
      have hWakeLev : (wake (W.incident (W.target p)) W.weight
          {r.stateAt j_comp (.inl (W.target p)) with inbox := tl_v0}).level =
          (r.stateAt j_comp (.inl (W.target p))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_comp (W.target p)
            (sleeping_core_invariant.stateAt run j_comp (W.target p) hAsl))
      set L_ann := (wake (W.incident (W.target p)) W.weight
          {r.stateAt j_comp (.inl (W.target p)) with inbox := tl_v0}).level + 1
      have hLziEq : L_ann = k_c + 1 := by dsimp [L_ann]; rw [hWakeLev, hLevComp]
      have hLziPos : 0 < L_ann := by omega
      have hFziEq : W.weight (W.reverse p) = W.weight p := W.weight_reverse p
      obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
        wave_boundary_minimal_fragment_exit_at_connect run distinct onePort
          (j := a) (le_refl a) hEarlier forestA hNoDoubleA hCRParA hFreshA
          L_ann hLziPos (W.weight (W.reverse p)) m_min w_min q_min u_min L_min f_min mode_min tl_min
          (hmMinLtS0.trans (hs0LtK.trans hkLt))
          hLevMin hCoreMin evMin headMin hMinimal
      have hSrcQ : W.source q_min = w_min :=
        (inbox_packet_has_receive run m_min (headMin ▸ List.mem_cons_self ..)).1
      obtain ⟨k_w, hkwLtSc, x_w, hWinW, hLevW, hCoreW⟩ :=
        wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a)
          (hscLtMin.trans (hmMinLtS0.trans (hs0LtK.trans hkLt))) hLziPos hEarlier hCRParA
          hSendSc (by rwa [hSrcQ])
      have hkwLtS0 : k_w < s_0 := hkwLtSc.trans (hscLtMin.trans hmMinLtS0)
      have hkwLtA : k_w < a := hkwLtS0.trans (hs0LtK.trans hkLt)
      obtain ⟨trace, _, _⟩ := wave_boundary_winning_report_both_searching run hkwLtA hEarlier hWinW
      have hCoreEdge := wave_boundary_winning_report_is_core_edge run distinct onePort
        hkwLtA hEarlier forestA (hFreshA k_w hkwLtA) trace
      have hTraceCore : trace.localInstall.core = W.weight (W.reverse p) := by
        have hEq := trace.localInstall.coreAtObservation
        rw [trace.owner, hCoreW] at hEq
        exact Option.some.inj hEq.symm
      have hGraphEdge (q : Port) : s(W.source q, W.target q) ∈ W.graph.edgeSet :=
        (W.adjacent_iff _ _).mpr ⟨q, rfl, rfl⟩
      have hEdgeEq : s(W.source trace.parent, W.target trace.parent) = s(W.source p, W.target p) :=
        distinct (hGraphEdge _) (hGraphEdge _)
          (by simpa only [← W.correct_weight] using (hCoreEdge.trans hTraceCore).trans hFziEq)
      have hPeerLev := (wave_boundary_winning_report_peer_level_core run distinct onePort
        hkwLtA hEarlier forestA (hFreshA k_w hkwLtA) trace).1
      have hSrcTrEq : W.source trace.parent = x_w := trace.owner
      rw [hSrcTrEq, hLevW] at hPeerLev
      have hPeerSendLtS0 : trace.peerSend < s_0 :=
        trace.sendBeforeDelivery.trans (trace.deliveryBeforeComparison.trans hkwLtS0)
      have hVLevGe : L_ann ≤ (r.stateAt s_0 (.inl (W.target p))).level := by
        rw [Sym2.eq_iff] at hEdgeEq
        rcases hEdgeEq with ⟨_, hTgtEq⟩ | ⟨hST, _⟩
        · rw [← hTgtEq, ← hPeerLev]
          exact level_mono_le_of_wave_boundary run (W.target trace.parent) hEarlier
            hPeerSendLtS0.le (hs0LtK.trans hkLt).le
        · rw [← hST, hSrcTrEq, ← hLevW]
          exact level_mono_le_of_wave_boundary run x_w hEarlier
            hkwLtS0.le (hs0LtK.trans hkLt).le
      have hqvLeS0 : q_v ≤ s_0 := hqvLeComp.trans (hjCompLtJ0.trans hj0LtS0).le
      have hA := (level_core_const_of_no_installation run hqvLeS0 hNoInstQvS0).1
      have hB := (level_core_const_of_no_installation run hqvLtCv.le hNoInstQvCv).1
      omega

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and
acyclic `BranchGraph W (r.stateAt a)`, if `i := W.source p` completes
`(p, .connect k_c)` at `k < a` and `v := W.target p` sent
`(W.reverse p, .connect k_c)` at `c_v < k`, then `v` has no installation in
`[c_v, k + 1)` and `(r.stateAt (k + 1) (.inl (W.target p))).level = k_c`. -/
theorem wave_boundary_connect_sender_no_installation_before_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k c_v k_c : Nat} {p : Port} {u u_v : Config Node Port} {tail : List (Port × Packet)}
    (hkLt : k < a) (hc_vLt : c_v < k)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal (W.source p) (), u))
    (headK : (r.stateAt k (.inl (W.source p))).inbox = (p, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident (W.source p)) W.weight
      {r.stateAt k (.inl (W.source p)) with inbox := tail} p k_c)
    (hSendV : r.events.get? c_v = some (.send (W.reverse p) (.connect k_c), u_v)) :
    NoInstallation r (W.target p) c_v (k + 1) ∧
      (r.stateAt (k + 1) (.inl (W.target p))).level = k_c := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hNoHigh := wave_boundary_connect_completion_no_higher_initiate_send run distinct onePort
    hkLt hc_vLt hEarlier forestA evK headK hDone hSendV
  have hLevCv : (r.stateAt c_v (.inl (W.target p))).level = k_c := by
    have h := (sent_connect_advertises_level run hSendV).symm
    rwa [W.source_reverse] at h
  have hNoInst : NoInstallation r (W.target p) c_v (k + 1) := by
    intro z hcvLeZ hzLtK1 u_z q_z L_z f_z mode_z tl_z evZ headZ
    obtain ⟨z1, hcvLeZ1, hz1LtK1, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, headZ1⟩ :=
      first_installation_in_range ⟨z, hcvLeZ, hzLtK1, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, headZ⟩
    have hcvLtZ1 : c_v < z1 := by
      rcases Nat.eq_or_lt_of_le hcvLeZ1 with rfl | hLt
      · rw [hSendV] at evZ1; cases evZ1
      · exact hLt
    have hz1LtK : z1 < k := by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz1LtK1) with hLt | rfl
      · exact hLt
      · rw [evK] at evZ1
        injection evZ1 with hPair
        injection hPair with hAct _
        injection hAct with hNode _
        exact (((W.adjacent_iff (W.source p) (W.target p)).mpr ⟨p, rfl, rfl⟩).ne hNode).elim
    have hqZ1Eq : q_z1 = W.reverse p :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := a) (le_refl a) hcvLtZ1 (hz1LtK.trans hkLt)
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendV (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
    subst q_z1
    have hStrictZ1 : (r.stateAt z1 (.inl (W.target p))).level < L_z1 :=
      strict_initiate_wave_strict_install run (hEarlier z1 (hz1LtK.trans hkLt)).wave headZ1
    have hLevZ1 : (r.stateAt z1 (.inl (W.target p))).level = k_c :=
      (level_core_const_of_no_installation run hcvLeZ1 hNoInstZ1).1.trans hLevCv
    obtain ⟨_, d_z, hdzLt, u_dz, hRecvDz⟩ :=
      inbox_packet_has_receive run z1 (headZ1 ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hRecvDz
    obtain ⟨s_z, hszLt, u_sz, hSendSz⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r p run hRecvDz
    have hLe := hNoHigh s_z L_z1 f_z1 mode_z1 u_sz (hszLt.trans (hdzLt.trans hz1LtK)) hSendSz.1
    omega
  exact ⟨hNoInst, (level_core_const_of_no_installation run (Nat.le_succ_of_le hc_vLt.le) hNoInst).1.trans hLevCv⟩

/-- Under `distinct`, `onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and
acyclic `BranchGraph W (r.stateAt a)`, any non-deferring `CompletedConnect` at
`k < a` with `(r.stateAt k (.inl (W.source e))).level ≤ k_c` satisfies
`k_c = (r.stateAt k (.inl (W.source e))).level` (even if `{W.source e, W.target e}`
was already completed at `W.target e` before `k`). -/
theorem wave_boundary_announce_tag_eq
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k e k_c u tail}
    (hkLt : k < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal (W.source e) (), u))
    (headK : (r.stateAt k (.inl (W.source e))).inbox = (e, .connect k_c) :: tail)
    (hDone : CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt k (.inl (W.source e)) with inbox := tail} e k_c)
    (hReady : (r.stateAt k (.inl (W.source e))).level ≤ k_c) :
    k_c = (r.stateAt k (.inl (W.source e))).level := by
  by_cases hFresh : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)
  · exact wave_boundary_fresh_announce_tag_eq run distinct hkLt hEarlier forestA evK headK hDone hFresh hReady
  · push Not at hFresh
    obtain ⟨_, c_v, hcvLt, u_v, hSendV, _, _⟩ :=
      inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
    obtain ⟨q_v, hqvLtCv, actQv, stQv, evQv, hAbsQv, hWinQv⟩ :=
      sent_connect_has_staging_snapshot run hSendV
    have hQueQv : (W.reverse e, Packet.connect k_c) ∈
        (stQv (.inl (W.source (W.reverse e)))).outbox := by
      have hPost : r.stateAt (q_v + 1) = stQv := by simp only [Path.stateAt, evQv]
      have hM := (hWinQv (q_v + 1) (Nat.lt_succ_self q_v) (Nat.succ_le_of_lt hqvLtCv)).1
      rwa [hPost] at hM
    have hNotBrQv : (r.stateAt q_v (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .branch :=
      connect_generation_requires_unselected run evQv hAbsQv hQueQv
    -- Earliest completion `j_comp < k` of `{W.source e, W.target e}` must be at `W.target e`.
    obtain ⟨j_comp, hjCompLtK, hCompOr, hFreshComp⟩ := first_edge_completion_before onePort hFresh
    have hCompAtV : JoinCompletedAt W.toLinks r e j_comp := by
      rcases hCompOr with hAtV | hAtI
      · exact hAtV
      · exfalso
        have hEq := join_completed_at_reverse_eq run hAtI evK headK hDone
        omega
    obtain ⟨l_i, u_comp, tl_comp, evComp, headComp, hDoneComp⟩ := hCompAtV
    have hjCompLtA : j_comp < a := hjCompLtK.trans hkLt
    have hLinkedComp : InitiatesUseCompletedLinks W r j_comp :=
      fun z hz => (hEarlier z (hz.trans hjCompLtA)).ext.boundary.completedInitiate
    have hForestComp : (BranchGraph W (r.stateAt j_comp)).IsAcyclic :=
      forestA.anti (branch_graph_mono W run.2 hjCompLtA.le)
    have hNotRejComp := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_comp)
      ⟨l_i, u_comp, tl_comp, evComp, headComp, hDoneComp⟩ hFreshComp hForestComp hLinkedComp).2
    have hBrComp1 := completed_connect_marks_branch_of_not_rejected run evComp headComp hDoneComp hNotRejComp
    have hqvLeComp : q_v ≤ j_comp := by
      by_contra hLt
      have hBrQv : HasBranch (r.stateAt q_v) (W.target e) (W.reverse e) :=
        branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrComp1
      rw [W.source_reverse] at hNotBrQv
      exact hNotBrQv hBrQv
    -- Apply `first_completed_edge_cannot_have_prior_rejection` at `q_v ≤ j_comp` to get `status ≠ .rejected`.
    have hNotRejQv : (r.stateAt q_v (.inl (W.source (W.reverse e)))).status (W.reverse e) ≠ .rejected := by
      rw [W.source_reverse]
      exact (first_completed_edge_cannot_have_prior_rejection W run distinct hqvLeComp
        ⟨l_i, u_comp, tl_comp, evComp, headComp, hDoneComp⟩ hFreshComp hForestComp hLinkedComp).2
    have hBasicQv : (r.stateAt q_v (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
      cases hSt : (r.stateAt q_v (.inl (W.source (W.reverse e)))).status (W.reverse e) with
      | basic => rfl
      | branch => exact (hNotBrQv hSt).elim
      | rejected => exact (hNotRejQv hSt).elim
    rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run (hqvLtCv.trans hcvLt).le
        evQv hAbsQv hQueQv hBasicQv
        (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
        (fun z hz => (hEarlier z (by omega)).ext.quietWave) with
      hLeTgt | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
    · rw [W.target_reverse] at hLeTgt
      exact le_antisymm hLeTgt hReady
    · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
        (hEarlier d_drop (by omega)).wave _))

/-- Component 7 (`announce` × `V1`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_announce_v1_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p k_c tail l}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .connect k_c) :: tail)
    (hSrc : W.source p = i)
    (hReady : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level ≤ k_c)
    (hMarked : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).status p ≠ .basic)
    (hLev : l = (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level + 1)
    (hV1 : l ≤ (r.stateAt a (.inl (W.target p))).level) : False := by
  subst hSrc; subst hka
  have hWakeLev : (wake (W.incident (W.source p)) W.weight
      {r.stateAt k (.inl (W.source p)) with inbox := tail}).level =
      (r.stateAt k (.inl (W.source p))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run k (W.source p)
        (sleeping_core_invariant.stateAt run k (W.source p) hAsl))
  rw [hWakeLev] at hReady hLev
  obtain ⟨_, c_v, hcvLt, u_v, hSendV, _, _⟩ :=
    inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
  have hTgtLev := (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
    (Nat.lt_succ_self k) hcvLt hEarlier forestA evK headK (Or.inr hMarked) hSendV).2
  have hTagEq := wave_boundary_announce_tag_eq run distinct onePort
    (Nat.lt_succ_self k) hEarlier forestA evK headK (Or.inr hMarked) hReady
  omega

/-- Component 7 (`absorb` × `V1`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_absorb_v1_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p k_c tail l}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .connect k_c) :: tail)
    (hSrc : W.source p = i)
    (hLower : k_c < (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level)
    (hLev : l = (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level)
    (hV1 : l ≤ (r.stateAt a (.inl (W.target p))).level) : False := by
  subst hSrc; subst hka
  obtain ⟨_, c_v, hcvLt, u_v, hSendV, _, _⟩ :=
    inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
  have hTgtLev := (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
    (Nat.lt_succ_self k) hcvLt hEarlier forestA evK headK (Or.inl hLower) hSendV).2
  omega

/-- Component 7 (`absorb` × `V2`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_absorb_v2_impossible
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
      (r.stateAt k (.inl i)).level ≤ l') : False := by
  subst hSrc; subst hka
  have hWakeLev : (wake (W.incident (W.source p)) W.weight
      {r.stateAt k (.inl (W.source p)) with inbox := tail}).level =
      (r.stateAt k (.inl (W.source p))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run k (W.source p)
        (sleeping_core_invariant.stateAt run k (W.source p) hAsl))
  obtain ⟨_, c_v, hcvLt, u_v, hSendV, _, _⟩ :=
    inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
  have hNoHigh := wave_boundary_connect_completion_no_higher_initiate_send run distinct onePort
    (Nat.lt_succ_self k) hcvLt hEarlier forestA evK headK (Or.inl hLower) hSendV
  obtain ⟨l', f', m', hMem, hLe⟩ := hV2
  have hOutEmpty := internal_step_has_empty_outbox run evK
  obtain ⟨s_p, hspLt, u_p, hSendSp⟩ := pending_packet_has_send_of_empty_outbox run hOutEmpty hMem
  have hL'Le := hNoHigh s_p l' f' m' u_p hspLt hSendSp
  omega

/-- Helper: refutes the common `CoreAnnouncementAt` witness produced by both
`forward` × `V1` and `forward` × `V2`. -/
theorem wave_boundary_strict_wave_forward_announcement_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k j0 i t p e l f mode tail}
    (hka : k + 1 = a) (hj0LtK : j0 < k)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hSrc : W.source e = i)
    (hDiff : e ≠ p)
    (hPos : 0 < (r.stateAt k (.inl i)).level)
    (hAnnJ0 : CoreAnnouncementAt W.toLinks r e j0 l)
    (hLevEq : (r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level) : False := by
  subst hSrc; subst hka
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < k + 1, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < k + 1, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < k + 1, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hj0LtA : j0 < k + 1 := hj0LtK.trans (Nat.lt_succ_self k)
  obtain ⟨k_0, tl0, u0, evJ0, headJ0, hMarked0, hReady0, _hLev0⟩ := hAnnJ0
  have hWakeLev0 : (wake (W.incident (W.source e)) W.weight
      {r.stateAt j0 (.inl (W.source e)) with inbox := tl0}).level =
      (r.stateAt j0 (.inl (W.source e))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run j0 (W.source e)
        (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl))
  rw [hWakeLev0] at hReady0
  obtain ⟨_, c_v, hcvLtJ0, u_v, hSendV, _, _⟩ :=
    inbox_connect_has_level_witness run (headJ0 ▸ List.mem_cons_self ..)
  have hTagEq := wave_boundary_announce_tag_eq run distinct onePort
    hj0LtA hEarlier forestA evJ0 headJ0 (Or.inr hMarked0) hReady0
  -- First, extract a physical send `s_i < j0` of `(e, .connect l_i)` by `W.source e`.
  have hExSi : ∃ s_i < j0, ∃ l_i u_i, r.events.get? s_i = some (.send e (.connect l_i), u_i) := by
    by_cases hAdjJ0 : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e)
    · obtain ⟨j_comp, hjCompLt, hCompOr, _⟩ := first_edge_completion_before onePort hAdjJ0
      rcases hCompOr with hAtV | hAtI
      · obtain ⟨l_i, u_c, tl_c, evC, headC, _⟩ := hAtV
        obtain ⟨_, s_i, hsiLt, u_i, hSendI, _, _⟩ :=
          inbox_connect_has_level_witness run (headC ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendI
        exact ⟨s_i, hsiLt.trans hjCompLt, l_i, u_i, hSendI⟩
      · exfalso
        have hEq := join_completed_at_reverse_eq run hAtI evJ0 headJ0 (Or.inr hMarked0)
        omega
    · -- Fresh at `j0`, so `status(j0, W.source e, e) ≠ .rejected` (`first_completed_edge_cannot_have_prior_rejection`).
      have hLinkedJ0 : InitiatesUseCompletedLinks W r j0 :=
        fun z hz => (hEarlier z (hz.trans hj0LtA)).ext.boundary.completedInitiate
      have hForestJ0 : (BranchGraph W (r.stateAt j0)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 hj0LtA.le)
      have hNotRejJ0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .rejected := by
        have hCompJ0 : JoinCompletedAt W.toLinks r (W.reverse e) j0 := by
          refine ⟨k_0, ?_⟩
          simpa only [W.target_reverse, W.reverse_reverse] using
            (show ConnectCompletedAt W.toLinks r (W.source e) e k_0 j0 from ⟨u0, tl0, evJ0, headJ0, Or.inr hMarked0⟩)
        have hFreshRev : ¬ (CompletedJoinGraph W r j0).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
          rw [W.source_reverse, W.target_reverse]; exact fun h => hAdjJ0 h.symm
        have h := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j0)
          hCompJ0 hFreshRev hForestJ0 hLinkedJ0).2
        rwa [W.target_reverse, W.reverse_reverse] at h
      have hBrJ0 : (r.stateAt j0 (.inl (W.source e))).status e = .branch := by
        have hNotAsl : (r.stateAt j0 (.inl (W.source e))).phase ≠ .asleep := by
          intro hAsl
          have hLevZ := coreless_level_invariant.stateAt run j0 (W.source e)
            (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl)
          omega
        have hNotBasicJ0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .basic := by
          intro hBas
          apply hMarked0
          dsimp [wake]
          simp only [hNotAsl, ↓reduceIte]
          exact hBas
        cases hSt : (r.stateAt j0 (.inl (W.source e))).status e with
        | branch => rfl
        | rejected => exact (hNotRejJ0 hSt).elim
        | basic => exact (hNotBasicJ0 hSt).elim
      obtain ⟨q_i, hqiLtJ0, actQi, stQi, pktQi, evQi, hCtrlQi, hInQi⟩ :=
        branch_mark_has_control_staging run j0 hBrJ0
      -- Since `i`'s outbox is empty at `j0`, `(e, pktQi)` was physically sent at some `s_i < j0`.
      have hOutEmptyJ0 := internal_step_has_empty_outbox run evJ0
      have hPostQi : (e, pktQi) ∈ (r.stateAt (q_i + 1) (.inl (W.source e))).outbox := by
        have hP : r.stateAt (q_i + 1) = stQi := by simp only [Path.stateAt, evQi]
        rwa [hP]
      obtain ⟨s_i, _, hsiLtJ0, u_i, hSendSi⟩ := outgoing_disappearance_has_send run (Nat.succ_le_of_lt hqiLtJ0)
        hPostQi (by rw [hOutEmptyJ0]; simp)
      cases pktQi with
      | connect l_i => exact ⟨s_i, hsiLtJ0, l_i, u_i, hSendSi⟩
      | initiate L_i f_i mode_i =>
        exfalso
        exact hAdjJ0 (completed_join_graph_mono W hsiLtJ0.le
          ((hEarlier s_i (hsiLtJ0.trans hj0LtA)).ext.boundary.completedInitiate e L_i f_i mode_i u_i hSendSi))
      | _ => cases hCtrlQi
  -- Now show `NoInstallation r (W.source e) s_i j0`.
  obtain ⟨s_i, hsiLtJ0, l_i, u_i, hSendSi⟩ := hExSi
  have hNoInstSiJ0 : NoInstallation r (W.source e) s_i j0 := by
    intro z hsiLeZ hzLtJ0 u_z q_z L_z f_z mode_z tl_z evZ headZ
    obtain ⟨z1, hsiLeZ1, hz1LtJ0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, headZ1⟩ :=
      first_installation_in_range ⟨z, hsiLeZ, hzLtJ0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, headZ⟩
    have hsiLtZ1 : s_i < z1 := by
      rcases Nat.eq_or_lt_of_le hsiLeZ1 with rfl | hLt
      · rw [hSendSi] at evZ1; cases evZ1
      · exact hLt
    have hqZ1Eq : q_z1 = e :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := k + 1) (le_refl (k + 1)) hsiLtZ1 (hz1LtJ0.trans hj0LtA)
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendSi hNoInstZ1 evZ1 headZ1
    subst q_z1
    -- `(e, .initiate L_z1 f_z1 mode_z1)` was sent by `W.target e` at `s_v < z1 < j0`.
    obtain ⟨_, d_z, hdzLt, u_dz, hRecvDz⟩ :=
      inbox_packet_has_receive run z1 (headZ1 ▸ List.mem_cons_self ..)
    obtain ⟨s_v, hsvLt, u_sv, hSendSv⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse e) run hRecvDz
    obtain ⟨j_v, hjvLtSv, u_jv, q_v0, pkt_v0, tl_v0, evJv, headJv, hOrigJv⟩ :=
      sent_initiate_has_origin run hSendSv.1
    rw [W.source_reverse] at evJv headJv hOrigJv
    have hjvLtJ0 : j_v < j0 := hjvLtSv.trans (hsvLt.trans (hdzLt.trans hz1LtJ0))
    -- Staging snapshot `q_v < c_v` of `v`'s `(W.reverse e, .connect k_0)`.
    obtain ⟨q_v, hqvLtCv, actQv, stQv, evQv, hAbsQv, hWinQv⟩ := sent_connect_has_staging_snapshot run hSendV
    have hQueQv : (W.reverse e, Packet.connect k_0) ∈ (stQv (.inl (W.target e))).outbox := by
      have hPost : r.stateAt (q_v + 1) = stQv := by simp only [Path.stateAt, evQv]
      have hM := (hWinQv (q_v + 1) (Nat.lt_succ_self q_v) (Nat.succ_le_of_lt hqvLtCv)).1
      rw [W.source_reverse] at hM; rwa [hPost] at hM
    have hNotBrQv : (r.stateAt q_v (.inl (W.target e))).status (W.reverse e) ≠ .branch := by
      have hQueQv' : (W.reverse e, Packet.connect k_0) ∈ (stQv (.inl (W.source (W.reverse e)))).outbox := by
        rwa [W.source_reverse]
      have h := connect_generation_requires_unselected run evQv hAbsQv hQueQv'
      rwa [W.source_reverse] at h
    have hNoInstV := (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hj0LtA hcvLtJ0 hEarlier forestA evJ0 headJ0 (Or.inr hMarked0) hSendV).1
    have hNoInstQvCv : NoInstallation r (W.target e) q_v c_v := by
      intro m hqvLeM hmLtCv u_m q_m L_m f_m mode_m tl_m evM headM
      rcases Nat.eq_or_lt_of_le hqvLeM with rfl | hqvLtM
      · rw [evQv] at evM; cases evM
        exact connect_staging_not_initiate_head run evQv hQueQv headM
      · have hOutMem := (hWinQv m hqvLtM hmLtCv.le).1
        rw [W.source_reverse] at hOutMem
        have hOutEmpty := internal_step_has_empty_outbox run evM
        rw [hOutEmpty] at hOutMem; cases hOutMem
    have hNoInstQvJ01 : NoInstallation r (W.target e) q_v (j0 + 1) := by
      intro m hqvLeM hmLt u_m q_m L_m f_m mode_m tl_m evM headM
      by_cases hmLtCv : m < c_v
      · exact hNoInstQvCv m hqvLeM hmLtCv u_m q_m L_m f_m mode_m tl_m evM headM
      · exact hNoInstV m (Nat.le_of_not_lt hmLtCv) hmLt u_m q_m L_m f_m mode_m tl_m evM headM
    have hLevCv : (r.stateAt c_v (.inl (W.target e))).level = k_0 := by
      have h := (sent_connect_advertises_level run hSendV).symm; rwa [W.source_reverse] at h
    -- Analyze `hOrigJv`.
    cases hOrigJv with
    | forward _ hBrJv _ =>
      by_cases hjvLtQv : j_v < q_v
      · exact hNotBrQv (branch_persists run.2 hjvLtQv.le hBrJv)
      · exact hNoInstQvJ01 j_v (Nat.le_of_not_lt hjvLtQv) (hjvLtJ0.trans (Nat.lt_succ_self j0))
          u_jv q_v0 L_z1 f_z1 mode_z1 tl_v0 evJv headJv
    | announce _ _ =>
      have hqvLeJv : q_v ≤ j_v := by
        by_contra hLt
        have hAdjV : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e, rfl, rfl, j_v, hjvLtJ0, _, u_jv, tl_v0, evJv, headJv, Or.inr (by assumption)⟩
        obtain ⟨j_c, hjcLt, hCompOr, hFreshC⟩ := first_edge_completion_before onePort hAdjV
        have hjcEqJv : j_c = j_v := by
          rcases hCompOr with hAtV | hAtI
          · obtain ⟨_, u_c, tl_c, evC, headC, hDoneC⟩ := hAtV
            exact completed_connect_index_unique run evC headC hDoneC evJv headJv (Or.inr (by assumption))
          · exfalso
            have hEq := join_completed_at_reverse_eq run hAtI evJ0 headJ0 (Or.inr hMarked0)
            omega
        subst j_c
        have hLinkedC : InitiatesUseCompletedLinks W r j_v :=
          fun z hz => (hEarlier z (hz.trans (hjvLtJ0.trans hj0LtA))).ext.boundary.completedInitiate
        have hForestC : (BranchGraph W (r.stateAt j_v)).IsAcyclic :=
          forestA.anti (branch_graph_mono W run.2 (hjvLtJ0.trans hj0LtA).le)
        have hNotRejC := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_v)
          ⟨_, u_jv, tl_v0, evJv, headJv, Or.inr (by assumption)⟩ hFreshC hForestC hLinkedC).2
        have hBrC1 := completed_connect_marks_branch_of_not_rejected run evJv headJv (Or.inr (by assumption)) hNotRejC
        exact hNotBrQv (branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrC1)
      have hLevJv : (r.stateAt j_v (.inl (W.target e))).level = k_0 := by
        have h1 := (level_core_const_of_no_installation run hqvLeJv
          (fun m h1 h2 => hNoInstQvJ01 m h1 (h2.trans (hjvLtJ0.trans (Nat.lt_succ_self j0))))).1
        have h2 := (level_core_const_of_no_installation run hqvLtCv.le hNoInstQvCv).1
        omega
      have hWakeLevJv : (wake (W.incident (W.target e)) W.weight
          {r.stateAt j_v (.inl (W.target e)) with inbox := tl_v0}).level =
          (r.stateAt j_v (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v (W.target e)
            (sleeping_core_invariant.stateAt run j_v (W.target e) hAsl))
      have hPostZ1 : (r.stateAt (z1 + 1) (.inl (W.source e))).level = k_0 + 1 := by
        have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
        rw [hP, service_head_effect run.2 evZ1 headZ1, dispatch_initiate_sets_level, hWakeLevJv, hLevJv]
      have hMono := level_mono_le_of_wave_boundary run (W.source e) hEarlier
        (Nat.succ_le_of_lt hz1LtJ0) hj0LtA.le
      change (r.stateAt (z1 + 1) (.inl (W.source e))).level ≤ _ at hMono
      omega
    | absorb hLowV hCoreV =>
      classical
      have hBrJv1 : HasBranch (r.stateAt (j_v + 1)) (W.target e) (W.reverse e) := by
        have hP : r.stateAt (j_v + 1) = u_jv := by simp only [Path.stateAt, evJv]
        rw [HasBranch, hP, service_head_effect run.2 evJv headJv]
        dsimp [dispatch, receiveConnect]; simp only [hLowV, ↓reduceIte]
        cases (wake (W.incident (W.target e)) W.weight {r.stateAt j_v (.inl (W.target e)) with inbox := tl_v0}).core with
        | none => simp [select]
        | some f_c =>
          by_cases hS : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v (.inl (W.target e)) with inbox := tl_v0}).phase = .searching <;>
            simp [hS, emit, select]
      have hqvLeJv : q_v ≤ j_v := by
        by_contra hLt
        exact hNotBrQv (branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrJv1)
      have hLevJv : (r.stateAt j_v (.inl (W.target e))).level = k_0 := by
        have h1 := (level_core_const_of_no_installation run hqvLeJv
          (fun m h1 h2 => hNoInstQvJ01 m h1 (h2.trans (hjvLtJ0.trans (Nat.lt_succ_self j0))))).1
        have h2 := (level_core_const_of_no_installation run hqvLtCv.le hNoInstQvCv).1
        omega
      have hWakeLevJv : (wake (W.incident (W.target e)) W.weight
          {r.stateAt j_v (.inl (W.target e)) with inbox := tl_v0}).level =
          (r.stateAt j_v (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v (W.target e)
            (sleeping_core_invariant.stateAt run j_v (W.target e) hAsl))
      rw [hWakeLevJv, hLevJv] at hLowV
      have hLinkedJv : InitiatesUseCompletedLinks W r j_v :=
        fun z hz => (hEarlier z (hz.trans (hjvLtJ0.trans hj0LtA))).ext.boundary.completedInitiate
      have hForestJv : (BranchGraph W (r.stateAt j_v)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 (hjvLtJ0.trans hj0LtA).le)
      have hAdjJ0' : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e, rfl, rfl, j_v, hjvLtJ0, _, u_jv, tl_v0, evJv, headJv, Or.inl (by rwa [hWakeLevJv, hLevJv])⟩
      obtain ⟨j_c, hjcLt, hCompOr, hFreshC⟩ := first_edge_completion_before onePort hAdjJ0'
      have hjcEqJv : j_c = j_v := by
        rcases hCompOr with hAtV | hAtI
        · obtain ⟨_, u_c, tl_c, evC, headC, hDoneC⟩ := hAtV
          exact completed_connect_index_unique run evC headC hDoneC evJv headJv
            (Or.inl (by rwa [hWakeLevJv, hLevJv]))
        · exfalso
          have hEq := join_completed_at_reverse_eq run hAtI evJ0 headJ0 (Or.inr hMarked0)
          omega
      subst j_c
      have hNotRejQv : (r.stateAt q_v (.inl (W.target e))).status (W.reverse e) ≠ .rejected :=
        (first_completed_edge_cannot_have_prior_rejection W run distinct hqvLeJv
          ⟨_, u_jv, tl_v0, evJv, headJv, Or.inl (by rwa [hWakeLevJv, hLevJv])⟩ hFreshC hForestJv hLinkedJv).2
      have hBasicQv : (r.stateAt q_v (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
        rw [W.source_reverse]
        cases hSt : (r.stateAt q_v (.inl (W.target e))).status (W.reverse e) with
        | basic => rfl
        | branch => exact (hNotBrQv hSt).elim
        | rejected => exact (hNotRejQv hSt).elim
      rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqvLeJv
          evQv hAbsQv (by rwa [W.source_reverse]) hBasicQv
          (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
          (fun z hz => (hEarlier z (by omega)).ext.quietWave) with
        hLeTgt | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
      · rw [W.target_reverse] at hLeTgt
        have hLevSi : (r.stateAt s_i (.inl (W.source e))).level = l_i :=
          (sent_connect_advertises_level run hSendSi).symm
        obtain ⟨_, c_i', hci'LtJv, u_ci', hSendCi', _, _⟩ :=
          inbox_connect_has_level_witness run (headJv ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendCi'
        have hEqS := connect_send_index_unique run hSendSi hSendCi'
        rw [hEqS] at hSendSi
        rw [hSendCi'] at hSendSi
        injection hSendSi with hP1
        injection hP1 with hAct _
        injection hAct with _ hPkt
        injection hPkt with hL
        have hLevZ1Eq : (r.stateAt z1 (.inl (W.source e))).level = l_i :=
          (level_core_const_of_no_installation run hsiLeZ1 hNoInstZ1).1.trans hLevSi
        have hMonoJvZ1 := level_mono_le_of_wave_boundary run (W.source e) hEarlier
          (hjvLtSv.trans (hsvLt.trans hdzLt)).le (hz1LtJ0.trans hj0LtA).le
        omega
      · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
          (hEarlier d_drop (by omega)).wave _))
  -- Combine `NoInstallation r i s_i j0` with `NoInstallation r i j0 k` (from `hLevEq`).
  have hNoInstJ0K : NoInstallation r (W.source e) j0 k :=
    no_installation_of_level_eq run hEarlier (Nat.le_succ k) hLevEq
  have hNoInstSiK : NoInstallation r (W.source e) s_i k := by
    intro m hsiLeM hmLtK u_m q_m L_m f_m mode_m tl_m evM headM
    by_cases hmLtJ0 : m < j0
    · exact hNoInstSiJ0 m hsiLeM hmLtJ0 u_m q_m L_m f_m mode_m tl_m evM headM
    · exact hNoInstJ0K m (Nat.le_of_not_lt hmLtJ0) hmLtK u_m q_m L_m f_m mode_m tl_m evM headM
  have hpEqE : p = e :=
    wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
      (j := k + 1) (le_refl (k + 1)) (hsiLtJ0.trans hj0LtK) (Nat.lt_succ_self k)
      hEarlier forestA hNoDoubleA hCRParA hFreshA
      hSendSi hNoInstSiK evK headK
  exact hDiff hpEqE.symm

/-- Component 7 (`forward` × `V1`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_forward_v1_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p e l f mode tail}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hSrc : W.source e = i)
    (hBranch : (r.stateAt k (.inl i)).status e = .branch)
    (hDiff : e ≠ p)
    (hV1 : l ≤ (r.stateAt a (.inl (W.target e))).level) : False := by
  obtain ⟨hPos, _, j0, s_m, m, hj0LtSm, hsmLtM, hmLtK, hAnnJ0, hLevEq⟩ :=
    wave_boundary_strict_wave_forward_v1_forces_positive_announcement run distinct onePort
      hka hEarlier forestA evK headK hSrc hBranch hDiff hV1
  exact wave_boundary_strict_wave_forward_announcement_impossible run distinct onePort
    hka (hj0LtSm.trans (hsmLtM.trans hmLtK)) hEarlier forestA evK headK hSrc hDiff hPos hAnnJ0 hLevEq

/-- Component 7 (`forward` × `V2`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_forward_v2_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p e l f mode tail}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hSrc : W.source e = i)
    (hBranch : (r.stateAt k (.inl i)).status e = .branch)
    (hDiff : e ≠ p)
    (hV2 : ∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') : False := by
  obtain ⟨hPos, _, j0, s_p, hj0LtSp, hspLtK, hAnnJ0, hLevEq⟩ :=
    wave_boundary_strict_wave_forward_v2_forces_positive_announcement run onePort
      hka hEarlier evK headK hSrc hBranch hDiff hV2
  exact wave_boundary_strict_wave_forward_announcement_impossible run distinct onePort
    hka (hj0LtSp.trans hspLtK) hEarlier forestA evK headK hSrc hDiff hPos hAnnJ0 hLevEq


end DistributedAlgorithms.GHS.Protocol

