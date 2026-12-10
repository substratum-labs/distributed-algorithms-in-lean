import DistributedAlgorithms.IOA.AsyncGHSWaveBoundarySideExit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_elim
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

private theorem level_core_const_elim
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

private theorem no_installation_of_level_eq_elim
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
    level_mono_le_elim run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 : (r.stateAt (m + 1) (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level :=
    level_mono_le_elim run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  omega

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_installation_elim {x : Node} {m1 m2 : Nat}
    (hHas : ∃ z, m1 ≤ z ∧ z < m2 ∧ ∃ u q L f mode tl,
      r.events.get? z = some (.internal x (), u) ∧
      (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl) :
    ∃ z, m1 ≤ z ∧ z < m2 ∧ NoInstallation r x m1 z ∧
      ∃ u q L f mode tl,
        r.events.get? z = some (.internal x (), u) ∧
        (r.stateAt z (.inl x)).inbox = (q, .initiate L f mode) :: tl := by
  classical
  let z0 := Nat.find hHas
  have hz0 := Nat.find_spec hHas
  refine ⟨z0, hz0.1, hz0.2.1, ?_, hz0.2.2⟩
  intro m hm1 hm2 u q L f mode tl hEv hHd
  exact Nat.find_min hHas hm2 ⟨hm1, hm2.trans hz0.2.1, u, q, L, f, mode, tl, hEv, hHd⟩

private theorem last_installation_elim
    (run : r.IsExecution (network W.toLinks)) {x : Node} {m l f : Nat}
    (hLev : (r.stateAt m (.inl x)).level = l) (hCore : (r.stateAt m (.inl x)).core = some f)
    (hlPos : 0 < l) :
    ∃ s < m, ∃ u_s p_s mode_s tl_s,
      r.events.get? s = some (.internal x (), u_s) ∧
      (r.stateAt s (.inl x)).inbox = (p_s, .initiate l f mode_s) :: tl_s ∧
      NoInstallation r x (s + 1) m := by
  induction m with
  | zero =>
    have hInit := run.1 (.inl x)
    simp [PointToPoint.family, endpoints, process] at hInit
    change (r.start (.inl x)).level = l at hLev
    rw [hInit] at hLev; simp [initial] at hLev; omega
  | succ m ih =>
    by_cases hInstM : ∃ u_m p_m L_m f_m mode_m tl_m,
        r.events.get? m = some (.internal x (), u_m) ∧
        (r.stateAt m (.inl x)).inbox = (p_m, .initiate L_m f_m mode_m) :: tl_m
    · obtain ⟨u_m, p_m, L_m, f_m, mode_m, tl_m, evM, hdM⟩ := hInstM
      have hPost : r.stateAt (m + 1) = u_m := by simp only [Path.stateAt, evM]
      have hLevEq : L_m = l := by
        rw [hPost, service_head_effect run.2 evM hdM, dispatch_initiate_sets_level] at hLev
        exact hLev
      have hCoreEq : f_m = f := by
        rw [hPost, service_head_effect run.2 evM hdM] at hCore
        have hC : (dispatch (W.incident x) W.weight {r.stateAt m (.inl x) with inbox := tl_m} p_m
            (.initiate L_m f_m mode_m)).core = some f_m := by
          dsimp [dispatch, receiveInitiate]; split
          · dsimp [probe]; split
            · dsimp [relayReport]; split <;> rfl
            · rfl
          · rfl
        rw [hC] at hCore; exact Option.some.inj hCore
      subst hLevEq; subst hCoreEq
      exact ⟨m, Nat.lt_succ_self m, u_m, p_m, mode_m, tl_m, evM, hdM, fun z hz1 hz2 => by omega⟩
    · cases hEv : r.events.get? m with
      | none =>
        have hEq : r.stateAt (m + 1) = r.stateAt m := by simp [Path.stateAt, hEv]
        obtain ⟨s, hsLt, u_s, p_s, mode_s, tl_s, evS, hdS, hNo⟩ := ih (hEq ▸ hLev) (hEq ▸ hCore)
        refine ⟨s, hsLt.trans (Nat.lt_succ_self m), u_s, p_s, mode_s, tl_s, evS, hdS, ?_⟩
        intro z hz1 hz2 u' q L f' mode' tl' evZ hdZ
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz2) with hLt | rfl
        · exact hNo z hz1 hLt u' q L f' mode' tl' evZ hdZ
        · exact hInstM ⟨u', q, L, f', mode', tl', evZ, hdZ⟩
      | some next =>
        obtain ⟨act, u⟩ := next
        have hPost : r.stateAt (m + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost] at hLev hCore
        have hP := (run.2 m act u hEv).2 (.inl x)
        unfold Participates at hP
        split at hP
        · rw [hP] at hLev hCore
          obtain ⟨s, hsLt, u_s, p_s, mode_s, tl_s, evS, hdS, hNo⟩ := ih hLev hCore
          refine ⟨s, hsLt.trans (Nat.lt_succ_self m), u_s, p_s, mode_s, tl_s, evS, hdS, ?_⟩
          intro z hz1 hz2 u' q L f' mode' tl' evZ hdZ
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz2) with hLt | rfl
          · exact hNo z hz1 hLt u' q L f' mode' tl' evZ hdZ
          · exact hInstM ⟨u', q, L, f', mode', tl', evZ, hdZ⟩
        · rcases (local_core_cases hP (sleeping_core_invariant.stateAt run m x)).2 f hCore with
            ⟨hOldCore, hOldLev⟩ | ⟨p_s, mode_s, tl_s, rfl, hHd⟩
          · obtain ⟨s, hsLt, u_s, p_s, mode_s, tl_s, evS, hdS, hNo⟩ :=
              ih (hOldLev.symm.trans hLev) hOldCore
            refine ⟨s, hsLt.trans (Nat.lt_succ_self m), u_s, p_s, mode_s, tl_s, evS, hdS, ?_⟩
            intro z hz1 hz2 u' q L f' mode' tl' evZ hdZ
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hz2) with hLt | rfl
            · exact hNo z hz1 hLt u' q L f' mode' tl' evZ hdZ
            · exact hInstM ⟨u', q, L, f', mode', tl', evZ, hdZ⟩
          · exact (hInstM ⟨u, p_s, l, f, mode_s, tl_s, hEv, hLev ▸ hHd⟩).elim

omit [DecidableEq Node] in
private theorem first_edge_completion_elim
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

private theorem receiveInitiate_forward_mem_outbox_elim
    (ports : List Port) (weight : Port → Nat) (s : State Port)
    {p e : Port} {l f : Nat} {mode : Mode}
    (hInc : e ∈ ports) (hBr : s.status e = .branch) (hDiff : e ≠ p) :
    (e, Packet.initiate l f mode) ∈ (receiveInitiate ports weight s p l f mode).outbox := by
  dsimp [receiveInitiate]
  have hInMap : (e, Packet.initiate l f mode) ∈
      s.outbox ++ (ports.filter fun q => q != p && s.status q == .branch).map
        (fun q => (q, Packet.initiate l f mode)) := by
    apply List.mem_append_right
    rw [List.mem_map]
    exact ⟨e, by rw [List.mem_filter]; exact ⟨hInc, by simp [hDiff, hBr]⟩, rfl⟩
  cases mode with
  | settled => simpa using hInMap
  | searching =>
    simp only [↓reduceIte]
    dsimp [probe]
    cases least weight (ports.filter fun q => s.status q == .basic) with
    | none =>
      dsimp [relayReport]
      split
      · dsimp [emit]; exact List.mem_append_left _ hInMap
      · exact hInMap
    | some _ =>
      dsimp [emit]; exact List.mem_append_left _ hInMap

private theorem internal_step_empty_outbox_elim
    (run : r.IsExecution (network W.toLinks)) {j : Nat} {x : Node} {u : Config Node Port}
    (evJ : r.events.get? j = some (.internal x (), u)) :
    (r.stateAt j (.inl x)).outbox = [] := by
  have hP := (run.2 j (.internal x ()) u evJ).2 (.inl x)
  unfold Participates at hP
  split at hP
  · rename_i hAbs
    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
  · exact hP.2.2.2.2.1

omit [DecidableEq Node] in
private theorem completed_connect_of_node_eq_elim
    {x y : Node} {p : Port} {k_c j : Nat} {tl : List (Port × Packet)}
    (hEq : x = y)
    (hDone : CompletedConnect (W.incident x) W.weight
      {r.stateAt j (.inl x) with inbox := tl} p k_c) :
    CompletedConnect (W.incident y) W.weight
      {r.stateAt j (.inl y) with inbox := tl} p k_c := by
  subst hEq; exact hDone

private theorem announce_forces_exit_port
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j0 z_i k_0 L_zi f_zi : Nat} {i : Node} {e q_zi : Port}
    {mode_zi : Mode} {u0 u_zi : Config Node Port} {tl0 tl_zi : List (Port × Packet)}
    (hj0LtZi : j0 < z_i) (hziLtA : z_i < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hSrcE : W.source e = i)
    (evJ0 : r.events.get? j0 = some (.internal i (), u0))
    (headJ0 : (r.stateAt j0 (.inl i)).inbox = (e, .connect k_0) :: tl0)
    (hReady0 : (wake (W.incident i) W.weight {r.stateAt j0 (.inl i) with inbox := tl0}).level ≤ k_0)
    (hMk0 : (wake (W.incident i) W.weight {r.stateAt j0 (.inl i) with inbox := tl0}).status e ≠ .basic)
    (evZi : r.events.get? z_i = some (.internal i (), u_zi))
    (hdZi : (r.stateAt z_i (.inl i)).inbox = (q_zi, .initiate L_zi f_zi mode_zi) :: tl_zi)
    (hLevEq : (r.stateAt j0 (.inl i)).level = (r.stateAt z_i (.inl i)).level)
    (hPos : 0 < (r.stateAt z_i (.inl i)).level) :
    q_zi = e := by
  subst hSrcE
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hj0LtA : j0 < a := hj0LtZi.trans hziLtA
  have hWL0 : (wake (W.incident (W.source e)) W.weight {r.stateAt j0 (.inl (W.source e)) with inbox := tl0}).level =
      (r.stateAt j0 (.inl (W.source e))).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run j0 (W.source e)
        (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl))
  have hTagEq := wave_boundary_announce_tag_eq run distinct onePort
    hj0LtA hEarlier forestA evJ0 headJ0 (Or.inr hMk0) (hWL0 ▸ hReady0)
  -- Extract `s_ic < j0` where `W.source e` sent `(e, .connect l_ic)`.
  have hExSic : ∃ s_ic < j0, ∃ l_ic u_ic, r.events.get? s_ic = some (.send e (.connect l_ic), u_ic) := by
    by_cases hAdj0 : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e)
    · obtain ⟨j_c0, hjc0Lt, hCompOr0, _⟩ := first_edge_completion_elim onePort hAdj0
      rcases hCompOr0 with hAtV0 | hAtI0
      · obtain ⟨l_ic, u_c0, tl_c0, evC0, headC0, _⟩ := hAtV0
        obtain ⟨_, s_ic, hsicLt, u_ic, hSendIc, _, _⟩ :=
          inbox_connect_has_level_witness run (headC0 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendIc
        exact ⟨s_ic, hsicLt.trans hjc0Lt, l_ic, u_ic, hSendIc⟩
      · exfalso
        obtain ⟨_, u_c0, tl_c0, evC0, headC0, hDoneC0⟩ := hAtI0
        have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
        have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
        generalize W.target (W.reverse e) = x at evC0 headC0 hDoneC0 h1
        generalize W.reverse (W.reverse e) = p0 at headC0 hDoneC0 h2
        subst h1; subst h2
        have hEq := completed_connect_index_unique run evC0 headC0 hDoneC0 evJ0 headJ0 (Or.inr hMk0)
        omega
    · have hNotAsl0 : (r.stateAt j0 (.inl (W.source e))).phase ≠ .asleep := by
        intro hAsl
        have hL0 := coreless_level_invariant.stateAt run j0 (W.source e)
          (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl)
        omega
      have hNotBasic0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .basic := by
        intro hB; apply hMk0; dsimp [wake]; simp only [hNotAsl0, ↓reduceIte]; exact hB
      have hLinked0 : InitiatesUseCompletedLinks W r j0 :=
        fun z hz => (hEarlier z (hz.trans hj0LtA)).ext.boundary.completedInitiate
      have hForest0 : (BranchGraph W (r.stateAt j0)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 hj0LtA.le)
      have hFreshRev0 : ¬ (CompletedJoinGraph W r j0).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
        rw [W.source_reverse, W.target_reverse]; exact fun h => hAdj0 h.symm
      have hCompJ0 : JoinCompletedAt W.toLinks r (W.reverse e) j0 := by
        refine ⟨k_0, u0, tl0, by rwa [W.target_reverse], by rwa [W.target_reverse, W.reverse_reverse], ?_⟩
        have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
        have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
        generalize W.target (W.reverse e) = x at h1 ⊢
        generalize W.reverse (W.reverse e) = p0 at h2 ⊢
        subst h1; subst h2; exact Or.inr hMk0
      have hNotRej0 : (r.stateAt j0 (.inl (W.source e))).status e ≠ .rejected := by
        have h := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j0)
          hCompJ0 hFreshRev0 hForest0 hLinked0).2
        rwa [W.target_reverse, W.reverse_reverse] at h
      have hBr0 : (r.stateAt j0 (.inl (W.source e))).status e = .branch := by
        cases hSt : (r.stateAt j0 (.inl (W.source e))).status e with
        | branch => rfl
        | basic => exact (hNotBasic0 hSt).elim
        | rejected => exact (hNotRej0 hSt).elim
      obtain ⟨q_c, hqcLt, actQc, stQc, pktQc, evQc, hCtrlQc, hInQc⟩ :=
        branch_mark_has_control_staging run j0 hBr0
      have hOutEmpty0 := internal_step_empty_outbox_elim run evJ0
      have hPostQc : (e, pktQc) ∈ (r.stateAt (q_c + 1) (.inl (W.source e))).outbox := by
        have hP : r.stateAt (q_c + 1) = stQc := by simp only [Path.stateAt, evQc]
        rwa [hP]
      obtain ⟨s_ic, _, hsicLt, u_ic, hSendIc⟩ :=
        outgoing_disappearance_has_send run (Nat.succ_le_of_lt hqcLt) hPostQc
          (by rw [hOutEmpty0]; simp)
      cases pktQc with
      | connect l_ic => exact ⟨s_ic, hsicLt, l_ic, u_ic, hSendIc⟩
      | initiate L_i f_i mode_i =>
        exfalso
        exact hAdj0 (completed_join_graph_mono W hsicLt.le
          ((hEarlier s_ic (hsicLt.trans hj0LtA)).ext.boundary.completedInitiate e L_i f_i mode_i u_ic hSendIc))
      | _ => cases hCtrlQc
  obtain ⟨s_ic, hsicLtJ0, l_ic, u_ic, hSendIc⟩ := hExSic
  -- Show `NoInstallation r (W.source e) s_ic j0`.
  have hNoInstSicJ0 : NoInstallation r (W.source e) s_ic j0 := by
    intro z hsicLeZ hzLtJ0 u_z q_z L_z f_z mode_z tl_z evZ hdZ
    obtain ⟨z1, hsicLeZ1, hz1LtJ0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
      first_installation_elim ⟨z, hsicLeZ, hzLtJ0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
    have hsicLtZ1 : s_ic < z1 := by
      rcases Nat.eq_or_lt_of_le hsicLeZ1 with rfl | hLt
      · rw [hSendIc] at evZ1; cases evZ1
      · exact hLt
    have hqZ1Eq : q_z1 = e :=
      wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
        (j := a) (le_refl a) hsicLtZ1 (hz1LtJ0.trans hj0LtA)
        hEarlier forestA hNoDoubleA hCRParA hFreshA
        hSendIc hNoInstZ1 evZ1 hdZ1
    subst q_z1
    obtain ⟨_, c_v0, hcv0LtJ0, u_cv0, hSendCv0, _, _⟩ :=
      inbox_connect_has_level_witness run (headJ0 ▸ List.mem_cons_self ..)
    have hNoExitV0 := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hj0LtA hcv0LtJ0 hEarlier forestA evJ0 headJ0 (Or.inr hMk0) hSendCv0
    obtain ⟨_, d_z1, hdz1Lt, _, hRecvZ1⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
    obtain ⟨s_v1, hsv1Lt, u_sv1, hSendSv1, _⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse e) run hRecvZ1
    obtain ⟨j_v1, hjv1LtSv1, u_jv1, q_v1, pkt_v1, tl_v1, evJv1, headJv1, hOrigJv1⟩ :=
      sent_initiate_has_origin run hSendSv1
    rw [W.source_reverse] at evJv1 headJv1 hOrigJv1
    obtain ⟨q_v0, hqv0LtCv0, actQv0, stQv0, evQv0, hAbsQv0, hWinQv0⟩ :=
      sent_connect_has_staging_snapshot run hSendCv0
    have hNotBrQv0 : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) ≠ .branch := by
      have hPost : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
      have hM := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
      rw [hPost] at hM
      have h := connect_generation_requires_unselected run evQv0 hAbsQv0 hM
      rwa [W.source_reverse] at h
    have hjv1LtJ0 : j_v1 < j0 := hjv1LtSv1.trans (hsv1Lt.trans (hdz1Lt.trans hz1LtJ0))
    have hjv1LtA : j_v1 < a := hjv1LtJ0.trans hj0LtA
    have hBrJv1 : HasBranch (r.stateAt (j_v1 + 1)) (W.target e) (W.reverse e) := by
      cases hOrigJv1 with
      | forward _ hBr _ => exact branch_persists run.2 (Nat.le_succ j_v1) hBr
      | absorb hLow _ =>
        have hP : r.stateAt (j_v1 + 1) = u_jv1 := by simp only [Path.stateAt, evJv1]
        rw [HasBranch, hP, service_head_effect run.2 evJv1 headJv1]
        dsimp [dispatch, receiveConnect]; simp only [hLow, ↓reduceIte]
        cases (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).core with
        | none => simp [select]
        | some _ =>
          by_cases hS : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).phase = .searching <;>
            simp [hS, emit, select]
      | announce _ hMk =>
        have hAdj1 : (CompletedJoinGraph W r (j_v1 + 1)).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e, rfl, rfl, j_v1, Nat.lt_succ_self j_v1, _, u_jv1, tl_v1, evJv1, headJv1, Or.inr hMk⟩
        have hF1 := forestA.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt hjv1LtA))
        have hL1 : InitiatesUseCompletedLinks W r (j_v1 + 1) :=
          fun t0 ht0 => (hEarlier t0 (ht0.trans_le (Nat.succ_le_of_lt hjv1LtA))).ext.boundary.completedInitiate
        exact (completed_link_marks_both_ends run distinct onePort hAdj1 hF1 hL1).2
    have hqv0LeJv1 : q_v0 ≤ j_v1 := by
      by_contra hLt
      exact hNotBrQv0 (branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrJv1)
    have hLevVJv1 : (r.stateAt j_v1 (.inl (W.target e))).level = k_0 := by
      have hLevCv0 : (r.stateAt c_v0 (.inl (W.target e))).level = k_0 := by
        have h := (sent_connect_advertises_level run hSendCv0).symm
        rwa [W.source_reverse] at h
      by_cases hLe : j_v1 ≤ c_v0
      · rcases Nat.eq_or_lt_of_le hqv0LeJv1 with rfl | hLt
        · have hNoQ : NoInstallation r (W.target e) q_v0 c_v0 := by
            intro t0 ht1 ht2 u0 p0 L0 f0 m0 tl0 ev0 hd0
            rcases Nat.eq_or_lt_of_le ht1 with rfl | hLt0
            · have hPost : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
              have hMem := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
              rw [hPost, W.source_reverse] at hMem
              rw [evQv0] at ev0; cases ev0
              have hOutE := internal_step_empty_outbox_elim run evQv0
              rw [service_head_effect run.2 evQv0 hd0] at hMem
              dsimp [dispatch, receiveInitiate] at hMem
              cases m0 with
              | settled =>
                simp only [hOutE, List.nil_append] at hMem
                rcases List.mem_map.mp hMem with ⟨_, _, hEq⟩; cases hEq
              | searching =>
                simp only [↓reduceIte] at hMem; dsimp [probe] at hMem
                cases hMin : least W.weight ((W.incident (W.target e)).filter fun p => (r.stateAt q_v0 (.inl (W.target e))).status p == .basic) with
                | none =>
                  simp only [hMin, relayReport] at hMem; split at hMem
                  · dsimp [emit] at hMem; rw [hOutE, List.nil_append] at hMem
                    rcases List.mem_append.mp hMem with h1 | h2
                    · rcases List.mem_map.mp h1 with ⟨_, _, hEq⟩; cases hEq
                    · simp at h2
                  · rw [hOutE, List.nil_append] at hMem
                    rcases List.mem_map.mp hMem with ⟨_, _, hEq⟩; cases hEq
                | some bp =>
                  simp only [hMin, emit] at hMem; rw [hOutE, List.nil_append] at hMem
                  rcases List.mem_append.mp hMem with h1 | h2
                  · rcases List.mem_map.mp h1 with ⟨_, _, hEq⟩; cases hEq
                  · simp at h2
            · have hMem := (hWinQv0 t0 hLt0 ht2.le).1
              rw [W.source_reverse, internal_step_empty_outbox_elim run ev0] at hMem; cases hMem
          exact (level_core_const_elim run hqv0LtCv0.le hNoQ).1.symm.trans hLevCv0
        · have hM2 := (hWinQv0 j_v1 hLt hLe).2.2.1
          rwa [W.source_reverse] at hM2
      · have hC := (level_core_const_elim run (Nat.le_of_not_ge hLe)
          (fun t0 ht1 ht2 => hNoExitV0.1 t0 ht1 (ht2.trans (hjv1LtJ0.trans (Nat.lt_succ_self j0))))).1
        exact hC.trans hLevCv0
    have hLz1LeJ0 : L_z1 ≤ k_0 := by
      have hPost : (r.stateAt (z1 + 1) (.inl (W.source e))).level = L_z1 := by
        have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
        rw [hP, service_head_effect run.2 evZ1 hdZ1]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have hM := level_mono_le_elim run (W.source e) hEarlier (Nat.succ_le_of_lt hz1LtJ0) hj0LtA.le
      change (r.stateAt (z1 + 1) (.inl (W.source e))).level ≤ _ at hM
      omega
    cases hOrigJv1 with
    | forward _ _ _ =>
      have hStr := strict_initiate_wave_strict_install run (hEarlier j_v1 hjv1LtA).wave headJv1
      omega
    | announce _ _ =>
      have hWL1 : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).level =
          (r.stateAt j_v1 (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v1 (W.target e)
            (sleeping_core_invariant.stateAt run j_v1 (W.target e) hAsl))
      omega
    | absorb hLow1 _ =>
      have hWL1 : (wake (W.incident (W.target e)) W.weight {r.stateAt j_v1 (.inl (W.target e)) with inbox := tl_v1}).level =
          (r.stateAt j_v1 (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run j_v1 (W.target e)
            (sleeping_core_invariant.stateAt run j_v1 (W.target e) hAsl))
      rw [hWL1, hLevVJv1] at hLow1
      have hDoneV1 : JoinCompletedAt W.toLinks r e j_v1 :=
        ⟨_, u_jv1, tl_v1, evJv1, headJv1, Or.inl (by rwa [hWL1, hLevVJv1])⟩
      have hAdjJ0' : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e) :=
        Or.inl ⟨e, rfl, rfl, j_v1, hjv1LtJ0, hDoneV1⟩
      obtain ⟨j_c1, hjc1Lt, hCompOr1, hFreshC1⟩ := first_edge_completion_elim onePort hAdjJ0'
      have hjc1Eq : j_c1 = j_v1 := by
        rcases hCompOr1 with hAtV1 | hAtI1
        · obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtV1
          exact completed_connect_index_unique run evC1 headC1 hDoneC1 evJv1 headJv1
            (Or.inl (by rwa [hWL1, hLevVJv1]))
        · exfalso
          obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtI1
          have h1 : W.target (W.reverse e) = W.source e := W.target_reverse e
          have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
          generalize W.target (W.reverse e) = x at evC1 headC1 hDoneC1 h1
          generalize W.reverse (W.reverse e) = p0 at headC1 hDoneC1 h2
          subst h1; subst h2
          have hEq := completed_connect_index_unique run evC1 headC1 hDoneC1 evJ0 headJ0 (Or.inr hMk0)
          omega
      subst j_c1
      have hNotRejQv0 : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) ≠ .rejected :=
        (first_completed_edge_cannot_have_prior_rejection W run distinct hqv0LeJv1
          hDoneV1 hFreshC1 (forestA.anti (branch_graph_mono W run.2 hjv1LtA.le))
          (fun t0 ht0 => (hEarlier t0 (ht0.trans hjv1LtA)).ext.boundary.completedInitiate)).2
      have hBasicQv0 : (r.stateAt q_v0 (.inl (W.source (W.reverse e)))).status (W.reverse e) = .basic := by
        rw [W.source_reverse]
        cases hSt : (r.stateAt q_v0 (.inl (W.target e))).status (W.reverse e) with
        | basic => rfl
        | branch => exact (hNotBrQv0 hSt).elim
        | rejected => exact (hNotRejQv0 hSt).elim
      have hPostQv0 : r.stateAt (q_v0 + 1) = stQv0 := by simp only [Path.stateAt, evQv0]
      have hMemQv0 := (hWinQv0 (q_v0 + 1) (Nat.lt_succ_self q_v0) (Nat.succ_le_of_lt hqv0LtCv0)).1
      rw [hPostQv0] at hMemQv0
      rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqv0LeJv1
          evQv0 hAbsQv0 hMemQv0 hBasicQv0
          (fun t0 ht0 => (hEarlier t0 (by omega)).ext.boundary.counts)
          (fun t0 ht0 => (hEarlier t0 (by omega)).ext.quietWave) with
        hLeI | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
      · rw [W.target_reverse] at hLeI
        obtain ⟨_, c_i1, _, u_ci1, hSendCi1, _, _⟩ :=
          inbox_connect_has_level_witness run (headJv1 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendCi1
        have hEqS := connect_send_index_unique run hSendIc hSendCi1
        rw [hEqS, hSendCi1] at hSendIc
        injection hSendIc with hP1; injection hP1 with hA1 _; injection hA1 with _ hPk1
        injection hPk1 with hLicEq
        have hLevSic : (r.stateAt s_ic (.inl (W.source e))).level = l_ic := by
          have h := (sent_connect_advertises_level run (hEqS.symm ▸ hSendCi1)).symm
          omega
        have hLevZ1Eq : (r.stateAt z1 (.inl (W.source e))).level = l_ic :=
          (level_core_const_elim run hsicLeZ1 hNoInstZ1).1.trans hLevSic
        have hMonoJv1Z1 := level_mono_le_elim run (W.source e) hEarlier
          (hjv1LtSv1.trans (hsv1Lt.trans hdz1Lt)).le (hz1LtJ0.trans hj0LtA).le
        omega
      · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
          (hEarlier d_drop (by omega)).wave _))
  have hNoInstJ0Zi : NoInstallation r (W.source e) j0 z_i :=
    no_installation_of_level_eq_elim run hEarlier hziLtA.le hLevEq
  have hNoInstSicZi : NoInstallation r (W.source e) s_ic z_i := by
    intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
    by_cases htLt : t0 < j0
    · exact hNoInstSicJ0 t0 ht1 htLt u0 q0 L0 f0 m0 tl0 ev0 hd0
    · exact hNoInstJ0Zi t0 (Nat.le_of_not_lt htLt) ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
  exact wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
    (j := a) (le_refl a) (hsicLtJ0.trans hj0LtZi) hziLtA
    hEarlier forestA hNoDoubleA hCRParA hFreshA
    hSendIc hNoInstSicZi evZi hdZi

/-- Forest-side Connect extraction: at `a = k + 1`, if `v := W.target e` is in
`(l_v, some f_v)` (`0 < l_v`) at `k` and does not exit at `k` (i.e., `level(a, v) = l_v`),
while neighbor `i := W.source e` is adjacent to `v` in `CompletedJoinGraph W r k`
and reaches `l_v < level(a, i)`, then there is a physical `Connect l_v` send
`s_c < a` in `(l_v, some f_v)` either at a node `w` on `i`'s side of
`cut := (CompletedJoinGraph W r a).deleteEdges {s(i, v)}` OR on `W.reverse e` at `v`. -/
theorem wave_boundary_neighbor_above_forces_side_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k l_v f_v : Nat} {e : Port}
    (hka : k + 1 = a) (hlPos : 0 < l_v)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLevVK : (r.stateAt k (.inl (W.target e))).level = l_v)
    (hCoreVK : (r.stateAt k (.inl (W.target e))).core = some f_v)
    (hLevVA : (r.stateAt a (.inl (W.target e))).level = l_v)
    (hAdjK : (CompletedJoinGraph W r k).Adj (W.source e) (W.target e))
    (hAboveI : l_v < (r.stateAt a (.inl (W.source e))).level) :
    let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source e, W.target e)}
    (∃ w q_w s_c t_c, cut.Reachable (W.source e) w ∧ s_c < a ∧
      r.events.get? s_c = some (.send q_w (.connect l_v), t_c) ∧
      W.source q_w = w ∧ (r.stateAt s_c (.inl w)).core = some f_v) ∨
    (∃ s_c < a, ∃ t_c,
      r.events.get? s_c = some (.send (W.reverse e) (.connect l_v), t_c) ∧
      (r.stateAt s_c (.inl (W.target e))).core = some f_v) := by
  classical
  set i := W.source e
  set v := W.target e
  set H := CompletedJoinGraph W r a
  set cut := H.deleteEdges {s(i, v)}
  have hkLtA : k < a := by omega
  have hAdjA : H.Adj i v := completed_join_graph_mono W hkLtA.le hAdjK
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hLinkedA : InitiatesUseCompletedLinks W r a :=
    fun z hz => (hEarlier z hz).ext.boundary.completedInitiate
  have hVNoExit : ∀ m' < a, ∀ u' q' L' f'' mode'' tl',
      (r.stateAt m' (.inl v)).level = l_v →
      (r.stateAt m' (.inl v)).core = some f_v →
      r.events.get? m' = some (.internal v (), u') →
      (r.stateAt m' (.inl v)).inbox = (q', .initiate L' f'' mode'') :: tl' → False := by
    intro m' hm'Lt u' q' L' f'' mode'' tl' hL' _ ev' hd'
    have hStr := strict_initiate_wave_strict_install run (hEarlier m' hm'Lt).wave hd'
    have hPost : (r.stateAt (m' + 1) (.inl v)).level = L' := by
      have hP : r.stateAt (m' + 1) = u' := by simp only [Path.stateAt, ev']
      rw [hP, service_head_effect run.2 ev' hd']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hM := level_mono_le_elim run v hEarlier (Nat.succ_le_of_lt hm'Lt) (le_refl a)
    change (r.stateAt (m' + 1) (.inl v)).level ≤ _ at hM
    omega
  have hOfSideExit : (∃ m < a, ∃ w u_m q_m L_m f_m mode_m tl_m,
      cut.Reachable i w ∧
      (r.stateAt m (.inl w)).level = l_v ∧
      (r.stateAt m (.inl w)).core = some f_v ∧
      r.events.get? m = some (.internal w (), u_m) ∧
      (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m) →
      (∃ w q_w s_c t_c, cut.Reachable i w ∧ s_c < a ∧
        r.events.get? s_c = some (.send q_w (.connect l_v), t_c) ∧
        W.source q_w = w ∧ (r.stateAt s_c (.inl w)).core = some f_v) := by
    intro hEx
    let m_min := Nat.find hEx
    obtain ⟨hmMinLt, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min,
      hReachMin, hLevMin, hCoreMin, evMin, headMin⟩ := Nat.find_spec hEx
    have hSrcQmin : W.source q_min = w_min :=
      (inbox_packet_has_receive run m_min (headMin ▸ List.mem_cons_self ..)).1
    have hAdjQmin : H.Adj w_min (W.target q_min) := by
      obtain ⟨_, d_m, hdmLt, _, hRecvM⟩ := inbox_packet_has_receive run m_min (headMin ▸ List.mem_cons_self ..)
      obtain ⟨s_m, hsmLt, u_sm, hSendSm, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q_min) run hRecvM
      have hA := hLinkedA s_m (hsmLt.trans (hdmLt.trans hmMinLt)) (W.reverse q_min) L_min f_min mode_min u_sm hSendSm
      rw [W.source_reverse, W.target_reverse, hSrcQmin] at hA
      exact (completed_join_graph_mono W (hsmLt.trans (hdmLt.trans hmMinLt)).le hA).symm
    have hMinPeer : ∀ m' < m_min, ∀ u' q' L' f'' mode'' tl',
        (r.stateAt m' (.inl (W.target q_min))).level = l_v →
        (r.stateAt m' (.inl (W.target q_min))).core = some f_v →
        r.events.get? m' = some (.internal (W.target q_min) (), u') →
        (r.stateAt m' (.inl (W.target q_min))).inbox = (q', .initiate L' f'' mode'') :: tl' → False := by
      by_cases hTgtEqV : W.target q_min = v
      · rw [hTgtEqV]; exact fun m' hm' => hVNoExit m' (hm'.trans hmMinLt)
      · have hCutAdj : cut.Adj w_min (W.target q_min) := by
          refine ⟨hAdjQmin, ?_⟩
          intro hMem
          rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hMem
          rcases hMem.1 with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hTgtEqV h2
          · have hAcycH : H.IsAcyclic := forestA.anti (completed_join_graph_le_branch W run a)
            have hBridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH hAdjA
            rw [SimpleGraph.isBridge_iff] at hBridge
            rw [h1] at hReachMin
            exact hBridge hReachMin
        have hReachTgt : cut.Reachable i (W.target q_min) := hReachMin.trans hCutAdj.reachable
        intro m' hm' u' q' L' f'' mode'' tl' hL' hC' ev' hd'
        exact Nat.find_min hEx hm' ⟨hm'.trans hmMinLt, W.target q_min, u', q', L', f'', mode'', tl',
          hReachTgt, hL', hC', ev', hd'⟩
    obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
      wave_boundary_exit_at_connect_of_peer_no_exit run distinct onePort hlPos hmMinLt
        hEarlier forestA hLevMin hCoreMin evMin headMin hMinPeer
    exact ⟨w_min, q_min, s_c, t_c, hReachMin, hscLtMin.trans hmMinLt, hSendSc, hSrcQmin, hCoreSc⟩
  have hOfIInFrag : ∀ {t}, t < a →
      (r.stateAt t (.inl i)).level = l_v → (r.stateAt t (.inl i)).core = some f_v →
      (∃ w q_w s_c t_c, cut.Reachable i w ∧ s_c < a ∧
        r.events.get? s_c = some (.send q_w (.connect l_v), t_c) ∧
        W.source q_w = w ∧ (r.stateAt s_c (.inl w)).core = some f_v) := by
    intro t htLt hLt hCt
    have hHasExit : ∃ z, t ≤ z ∧ z < a ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
        r.events.get? z = some (.internal i (), u_z) ∧
        (r.stateAt z (.inl i)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
      by_contra hNo
      have hNoI : NoInstallation r i t a := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
        hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
      have hEq := (level_core_const_elim run htLt.le hNoI).1
      omega
    obtain ⟨z, htLeZ, hzLtA, hNoInstZ, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩ :=
      first_installation_elim hHasExit
    have hC := level_core_const_elim run htLeZ hNoInstZ
    exact hOfSideExit ⟨z, hzLtA, i, u_z, q_z, L_z, f_z, mode_z, tl_z,
      SimpleGraph.Reachable.refl i, hC.1.trans hLt, hC.2.trans hCt, evZ, hdZ⟩
  -- Helper: if `v` staged `(W.reverse e, .initiate l_v f_v mode_0)` at `s_st + 1 ≤ k`, then `i` consumed it `< k`!
  have hOfVStagedBeforeK : ∀ {s_st : Nat} {mode_0 : Mode}, s_st < k →
      (W.reverse e, Packet.initiate l_v f_v mode_0) ∈ (r.stateAt (s_st + 1) (.inl v)).outbox →
      (∃ w q_w s_c t_c, cut.Reachable i w ∧ s_c < a ∧
        r.events.get? s_c = some (.send q_w (.connect l_v), t_c) ∧
        W.source q_w = w ∧ (r.stateAt s_c (.inl w)).core = some f_v) := by
    intro s_st mode_0 hsLtK hOut
    rcases staged_initiate_pending_or_consumed run (Nat.succ_le_of_lt hsLtK) (by rwa [W.source_reverse]) with
      hPendK | ⟨z_i, _, hziLtK, u_zi, tl_zi, evZi, hdZi⟩
    · -- Pending at `k < a`: `strictPending` gives `level(k, i) < l_v`, yet `l_v < level(a, i)`,
      -- so step `k` MUST be an `.internal i ()` installation `(p_k, .initiate L_k f_k mode_k) :: tl_k` with `L_k > l_v`!
      exfalso
      have hLevIKLt : (r.stateAt k (.inl i)).level < l_v := by
        have h := (hEarlier k hkLtA).wave.strictPending (W.reverse e) l_v f_v mode_0 hPendK
        rwa [W.target_reverse] at h
      -- Extract the installation at `k` on `i`.
      cases hEvK : r.events.get? k with
      | none =>
        have hEq : r.stateAt a = r.stateAt k := by rw [← hka]; simp [Path.stateAt, hEvK]
        rw [hEq] at hAboveI; omega
      | some next =>
        obtain ⟨actK, uK⟩ := next
        have hPostK : r.stateAt a = uK := by rw [← hka]; simp only [Path.stateAt, hEvK]
        rw [hPostK] at hAboveI
        have hP := (run.2 k actK uK hEvK).2 (.inl i)
        unfold Participates at hP
        split at hP
        · rw [hP] at hAboveI; omega
        · rcases local_level_cases hP (sleeping_core_invariant.stateAt run k i)
              (coreless_level_invariant.stateAt run k i) with
            hEq | ⟨p_k, f_k, mode_k, tl_k, rfl, hHdK⟩
          · rw [hEq] at hAboveI; omega
          · -- At `k`, `i` services `(p_k, .initiate L_k f_k mode_k)` with `L_k = (uK (.inl i)).level > l_v`!
            set L_k := (uK (.inl i)).level
            have hpKSrc : W.source p_k = i :=
              (inbox_packet_has_receive run k (hHdK ▸ List.mem_cons_self ..)).1
            have hpKPend : Packet.initiate L_k f_k mode_k ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse p_k) := by
              unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
              rw [W.target_reverse, hpKSrc, W.reverse_reverse, hHdK]; simp [portPayloads]
            have hEqRev := (hEarlier k hkLtA).wave.uniqueIncoming (W.reverse e) (W.reverse p_k)
              l_v f_v mode_0 L_k f_k mode_k
              ((W.target_reverse e).trans ((W.target_reverse p_k).trans hpKSrc).symm) hPendK hpKPend
            have hpKEq : p_k = e := by
              have h := congrArg W.reverse hEqRev
              rw [W.reverse_reverse, W.reverse_reverse] at h
              exact h.symm
            subst p_k
            -- Now `increasingWire` on `W.reverse e` at `k`: `L_k` is the HEAD of `pendingOn k (W.reverse e)`,
            -- while `l_v` is ALSO in `pendingOn k (W.reverse e)`! So `L_k ≤ l_v`, contradicting `l_v < L_k`!
            have hInc := (hEarlier k hkLtA).wave.increasingWire (W.reverse e)
            unfold pendingOn at hInc hPendK
            rw [W.target_reverse, W.reverse_reverse, hHdK] at hInc hPendK
            simp only [portPayloads, List.filterMap_cons, List.cons_append, ↓reduceIte,
              initiateLevel?] at hInc hPendK
            rw [List.pairwise_cons] at hInc
            rcases List.mem_cons.mp hPendK with hHead | hTail
            · injection hHead with hEqL; omega
            · have hLt := hInc.1 l_v (List.mem_filterMap.mpr ⟨Packet.initiate l_v f_v mode_0, hTail, rfl⟩)
              omega
    · rw [W.target_reverse] at evZi
      rw [W.target_reverse, W.reverse_reverse] at hdZi
      have hPostZi : (r.stateAt (z_i + 1) (.inl i)).level = l_v ∧
          (r.stateAt (z_i + 1) (.inl i)).core = some f_v := by
        have hP : r.stateAt (z_i + 1) = u_zi := by simp only [Path.stateAt, evZi]
        rw [hP, service_head_effect run.2 evZi hdZi]
        exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
          dsimp [dispatch, receiveInitiate]; split
          · dsimp [probe]; split
            · dsimp [relayReport]; split <;> rfl
            · rfl
          · rfl⟩
      exact hOfIInFrag (Nat.succ_le_of_lt hziLtK |>.trans_lt hkLtA) hPostZi.1 hPostZi.2
  -- Now extract `v`'s last installation `s_v < k` of `(l_v, some f_v)` and earliest completion `j_comp < k` of `{i, v}`!
  obtain ⟨s_v, hsvLtK, u_sv, p_v, mode_v, tl_v, evSv, headSv, hNoInstSvK⟩ :=
    last_installation_elim run hLevVK hCoreVK hlPos
  obtain ⟨j_comp, hjCompLtK, hCompOr, hFreshComp⟩ := first_edge_completion_elim onePort hAdjK
  have hjCompLtA : j_comp < a := hjCompLtK.trans hkLtA
  by_cases hjCompLtSv : j_comp < s_v
  · -- Subcase A: `{i, v}` completed BEFORE `s_v`.
    by_cases hpvEq : p_v = W.reverse e
    · -- `v` received `(l_v, some f_v)` from `i` on `W.reverse e` at `s_v < k`.
      left
      subst p_v
      obtain ⟨_, d_sv, hdsvLt, _, hRecvSv⟩ := inbox_packet_has_receive run s_v (headSv ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse] at hRecvSv
      obtain ⟨s_i0, hsi0Lt, u_si0, hSendSi0, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r e run hRecvSv
      obtain ⟨j_i0, hji0LtSi0, u_ji0, q_i0, pkt_i0, tl_i0, evJi0, headJi0, hOrigJi0⟩ :=
        sent_initiate_has_origin run hSendSi0
      have hji0LtK : j_i0 < k := hji0LtSi0.trans (hsi0Lt.trans (hdsvLt.trans hsvLtK))
      have hji0LtA : j_i0 < a := hji0LtK.trans hkLtA
      cases hOrigJi0 with
      | forward _ _ _ =>
        have hPostJi0 : (r.stateAt (j_i0 + 1) (.inl i)).level = l_v ∧
            (r.stateAt (j_i0 + 1) (.inl i)).core = some f_v := by
          have hP : r.stateAt (j_i0 + 1) = u_ji0 := by simp only [Path.stateAt, evJi0]
          rw [hP, service_head_effect run.2 evJi0 headJi0]
          exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
            dsimp [dispatch, receiveInitiate]; split
            · dsimp [probe]; split
              · dsimp [relayReport]; split <;> rfl
              · rfl
            · rfl⟩
        exact hOfIInFrag (Nat.succ_le_of_lt hji0LtK |>.trans_lt hkLtA) hPostJi0.1 hPostJi0.2
      | absorb _ hCoreI0 =>
        have hWL : (wake (W.incident i) W.weight {r.stateAt j_i0 (.inl i) with inbox := tl_i0}).level =
            (r.stateAt j_i0 (.inl i)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run j_i0 i (sleeping_core_invariant.stateAt run j_i0 i hAsl))
        have hWC : (wake (W.incident i) W.weight {r.stateAt j_i0 (.inl i) with inbox := tl_i0}).core =
            (r.stateAt j_i0 (.inl i)).core := by
          dsimp [wake]; split; · split <;> rfl
          · rfl
        exact hOfIInFrag hji0LtA hWL.symm (hWC.symm.trans hCoreI0)
      | announce hReadyI0 hMkI0 =>
        -- `i` announced `(l_v, W.weight e)` at `j_i0 < s_v < k`, so `level(j_i0, i) = l_v - 1 < level(a, i)`.
        -- Take `i`'s FIRST installation `z_i` in `[j_i0, a)`.
        set l_ann := (wake (W.incident i) W.weight {r.stateAt j_i0 (.inl i) with inbox := tl_i0}).level + 1
        have hWL : (wake (W.incident i) W.weight {r.stateAt j_i0 (.inl i) with inbox := tl_i0}).level =
            (r.stateAt j_i0 (.inl i)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run j_i0 i (sleeping_core_invariant.stateAt run j_i0 i hAsl))
        have hLevJi0 : (r.stateAt j_i0 (.inl i)).level + 1 = l_ann := by dsimp [l_ann]; rw [hWL]
        -- Since `v` is in `(l_ann, some (W.weight e))` at `k` and NEVER exits `< a`, `i` must enter `(l_ann, some (W.weight e))` at `z_i < a`
        -- (unless `z_i` arrives on `e` from `v`, which can ONLY install `(l_ann, some (W.weight e))` since `level(a, v) = l_ann`!).
        -- Wait: `i` sent `(e, .connect (l_ann - 1))` at `s_ic < j_i0`, so `i`'s first exit `z_i` after `j_i0` arrives on `e`!
        -- Even simpler: if `v` had `j_i0 < s_v < k`, `z_i < a` arrives on `e` from `v` at `s_vz < z_i < a`!
        -- Since `v` has `level ≤ l_ann` for ALL `t ≤ a`, any `Initiate` sent by `v` on `W.reverse e` at `s_vz < a`
        -- has level `≤ l_ann` (unless `v` announced `l_ann + 1` on `W.reverse e` at `j_vz > s_v`, which requires `i` to have
        -- sent `(e, .connect l_ann)` at `s_c < j_vz < a` with `core = some (W.weight e)` — ALREADY giving Left!!)!
        have hHasZi : ∃ z, j_i0 ≤ z ∧ z < a ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
            r.events.get? z = some (.internal i (), u_z) ∧
            (r.stateAt z (.inl i)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
          by_contra hNo
          have hNoI : NoInstallation r i j_i0 a := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
            hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
          have hEq := (level_core_const_elim run hji0LtA.le hNoI).1
          omega
        obtain ⟨z_i, hji0LeZi, hziLtA, hNoInstJi0Zi, u_zi, q_zi, L_zi, f_zi, mode_zi, tl_zi, evZi, hdZi⟩ :=
          first_installation_elim hHasZi
        have hji0LtZi : j_i0 < z_i := by
          rcases Nat.eq_or_lt_of_le hji0LeZi with rfl | hLt
          · rw [evJi0] at evZi; injection evZi with hP; injection hP with _ hU; subst hU
            rw [headJi0] at hdZi; cases hdZi
          · exact hLt
        have hLevZi : (r.stateAt z_i (.inl i)).level = (r.stateAt j_i0 (.inl i)).level :=
          (level_core_const_elim run hji0LeZi hNoInstJi0Zi).1
        -- Show `q_zi = e`!
        have hqZiEq : q_zi = e := by
          by_cases hLev0I : (r.stateAt z_i (.inl i)).level = 0
          · obtain ⟨s_ic, hsicLt, t_ic, hSendIc⟩ :=
              wave_boundary_zero_exit_at_connect run distinct onePort hziLtA hEarlier forestA hLev0I evZi hdZi
            have hCoreNoneZi : (r.stateAt z_i (.inl i)).core = none := by
              cases hC : (r.stateAt z_i (.inl i)).core with
              | none => rfl
              | some f_c =>
                exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
            have hBrZiE : HasBranch (r.stateAt z_i) i e := by
              have hAdjZi : (CompletedJoinGraph W r z_i).Adj (W.source e) (W.target e) :=
                Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, j_i0, hji0LtZi, _, u_ji0, tl_i0,
                  by rwa [W.target_reverse], by rwa [W.target_reverse, W.reverse_reverse],
                  by
                    have h1 : W.target (W.reverse e) = i := W.target_reverse e
                    have h2 : W.reverse (W.reverse e) = e := W.reverse_reverse e
                    generalize W.target (W.reverse e) = x at h1 ⊢
                    generalize W.reverse (W.reverse e) = p0 at h2 ⊢
                    subst h1; subst h2; exact Or.inr hMkI0⟩
              have hF := forestA.anti (branch_graph_mono W run.2 hziLtA.le)
              have hL : InitiatesUseCompletedLinks W r z_i :=
                fun z hz => (hEarlier z (hz.trans hziLtA)).ext.boundary.completedInitiate
              exact (completed_link_marks_both_ends run distinct onePort hAdjZi hF hL).1
            have hBrZiQzi : HasBranch (r.stateAt z_i) i q_zi := by
              have hSrcQzi : W.source q_zi = i :=
                (inbox_packet_has_receive run z_i (hdZi ▸ List.mem_cons_self ..)).1
              have hB := branch_persists run.2 hsicLt.le (sent_connect_has_branch run hSendIc)
              rwa [hSrcQzi] at hB
            have h1 := coreless_branch_is_wake_choice run hCoreNoneZi hBrZiQzi
            have h2 := coreless_branch_is_wake_choice run hCoreNoneZi hBrZiE
            exact Option.some.inj (h1.symm.trans h2)
          · exact announce_forces_exit_port run distinct onePort hji0LtZi hziLtA hEarlier forestA
              rfl evJi0 headJi0 hReadyI0 hMkI0 evZi hdZi hLevZi.symm (Nat.pos_of_ne_zero hLev0I)
        subst q_zi
        -- Now `z_i < a` arrives on `e` from `v`, sent at `s_vz < z_i < a` and staged at `j_vz < s_vz < a`!
        obtain ⟨_, d_zi, hdziLt, _, hRecvZi⟩ := inbox_packet_has_receive run z_i (hdZi ▸ List.mem_cons_self ..)
        obtain ⟨s_vz, hsvzLt, u_svz, hSendSvz, _⟩ :=
          PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse e) run hRecvZi
        obtain ⟨j_vz, hjvzLtSvz, u_jvz, q_vz, pkt_vz, tl_vz, evJvz, headJvz, hOrigJvz⟩ :=
          sent_initiate_has_origin run hSendSvz
        rw [W.source_reverse] at evJvz headJvz hOrigJvz
        have hjvzLtA : j_vz < a := hjvzLtSvz.trans (hsvzLt.trans (hdziLt.trans hziLtA))
        have hStrictZi : (r.stateAt z_i (.inl i)).level < L_zi :=
          strict_initiate_wave_strict_install run (hEarlier z_i hziLtA).wave hdZi
        -- Check `hOrigJvz` at `v`:
        have hLevSvStrict : (r.stateAt s_v (.inl v)).level < l_ann :=
          strict_initiate_wave_strict_install run (hEarlier s_v (hsvLtK.trans hkLtA)).wave headSv
        have hNoInstSvA : NoInstallation r v (s_v + 1) a := by
          intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
          have hP : (r.stateAt (s_v + 1) (.inl v)).level = l_ann ∧ (r.stateAt (s_v + 1) (.inl v)).core = some (W.weight e) := by
            have hEq : r.stateAt (s_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
            rw [hEq, service_head_effect run.2 evSv headSv]
            exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
              dsimp [dispatch, receiveInitiate, probe]; split
              · dsimp [relayReport]; split <;> rfl
              · rfl⟩
          have hC := level_core_const_elim run ht1
            (fun t1 h1 h2 u1 q1 L1 f1 m1 tl1 ev1 hd1 => by
              by_cases hLt : t1 < k
              · exact hNoInstSvK t1 h1 hLt u1 q1 L1 f1 m1 tl1 ev1 hd1
              · exfalso
                have hEqK : t1 = k := by omega
                subst hEqK
                have hStr := strict_initiate_wave_strict_install run (hEarlier t1 hkLtA).wave hd1
                have hPost : (r.stateAt a (.inl v)).level = L1 := by
                  have hEq : r.stateAt a = u1 := by rw [← hka]; simp only [Path.stateAt, ev1]
                  rw [hEq, service_head_effect run.2 ev1 hd1]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                omega)
          exact hVNoExit t0 ht2 u0 q0 L0 f0 m0 tl0 (hC.1.trans hP.1) (hC.2.trans hP.2) ev0 hd0
        -- Split `hOrigJvz`: `forward` impossible; `absorb` installs `(l_ann, some (W.weight e))`; `announce` either installs `(l_ann, some (W.weight e))` OR gives `i` sending `(e, .connect l_ann)`!
        cases hOrigJvz with
        | forward _ _ hDiffVz =>
          exfalso
          rcases lt_trichotomy j_vz s_v with hLt | rfl | hGt
          · have hPost : (r.stateAt (j_vz + 1) (.inl v)).level = L_zi := by
              have hP : r.stateAt (j_vz + 1) = u_jvz := by simp only [Path.stateAt, evJvz]
              rw [hP, service_head_effect run.2 evJvz headJvz]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
            have hM := level_mono_le_elim run v hEarlier (Nat.succ_le_of_lt hLt) (hsvLtK.trans hkLtA).le
            change (r.stateAt (j_vz + 1) (.inl v)).level ≤ _ at hM
            omega
          · rw [evSv] at evJvz; injection evJvz with hP; injection hP with _ hU; subst hU
            rw [headSv] at headJvz; injection headJvz with hPair _; injection hPair with hQ _
            exact hDiffVz hQ
          · exact hNoInstSvA j_vz (Nat.succ_le_of_lt hGt) hjvzLtA u_jvz q_vz L_zi f_zi mode_zi tl_vz evJvz headJvz
        | absorb hLowVz hCoreVz =>
          have hWLv : (wake (W.incident v) W.weight {r.stateAt j_vz (.inl v) with inbox := tl_vz}).level =
              (r.stateAt j_vz (.inl v)).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run j_vz v (sleeping_core_invariant.stateAt run j_vz v hAsl))
          have hWCv : (wake (W.incident v) W.weight {r.stateAt j_vz (.inl v) with inbox := tl_vz}).core =
              (r.stateAt j_vz (.inl v)).core := by
            dsimp [wake]; split; · split <;> rfl
            · rfl
          have hsvLtJvz : s_v < j_vz := by
            by_contra hLe
            have hM := level_mono_le_elim run v hEarlier (Nat.le_of_not_lt hLe) (hsvLtK.trans hkLtA).le
            rw [hWLv] at hStrictZi
            omega
          have hPostSv : (r.stateAt (s_v + 1) (.inl v)).level = l_ann ∧
              (r.stateAt (s_v + 1) (.inl v)).core = some (W.weight e) := by
            have hP : r.stateAt (s_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
            rw [hP, service_head_effect run.2 evSv headSv]
            exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
              dsimp [dispatch, receiveInitiate, probe]; split
              · dsimp [relayReport]; split <;> rfl
              · rfl⟩
          have hConst := level_core_const_elim run (Nat.succ_le_of_lt hsvLtJvz)
            (fun t0 h1 h2 => hNoInstSvA t0 h1 (h2.trans hjvzLtA))
          change _ = (r.stateAt (s_v + 1) (.inl v)).level ∧ _ = (r.stateAt (s_v + 1) (.inl v)).core at hConst
          have hPostZi : (r.stateAt (z_i + 1) (.inl i)).level = l_ann ∧
              (r.stateAt (z_i + 1) (.inl i)).core = some (W.weight e) := by
            have hP : r.stateAt (z_i + 1) = u_zi := by simp only [Path.stateAt, evZi]
            rw [hP, service_head_effect run.2 evZi hdZi]
            have hF : f_zi = W.weight e := by
              rw [hConst.2, hPostSv.2] at hWCv; rw [hWCv] at hCoreVz; exact Option.some.inj hCoreVz.symm
            exact ⟨by rw [dispatch_initiate_sets_level, hWLv, hConst.1, hPostSv.1], by
              rw [hF]; dsimp [dispatch, receiveInitiate]; split
              · dsimp [probe]; split
                · dsimp [relayReport]; split <;> rfl
                · rfl
              · rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hziLtA) with hLt | hEq
          · exact hOfIInFrag hLt hPostZi.1 hPostZi.2
          · have hEq' : z_i + 1 = a := hEq; rw [hEq'] at hPostZi; omega
        | announce hReadyVz hMkVz =>
          have hWLv : (wake (W.incident v) W.weight {r.stateAt j_vz (.inl v) with inbox := tl_vz}).level =
              (r.stateAt j_vz (.inl v)).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run j_vz v (sleeping_core_invariant.stateAt run j_vz v hAsl))
          by_cases hjvzLeSv : j_vz ≤ s_v
          · have hM := level_mono_le_elim run v hEarlier hjvzLeSv (hsvLtK.trans hkLtA).le
            have hPostZi : (r.stateAt (z_i + 1) (.inl i)).level = l_ann ∧
                (r.stateAt (z_i + 1) (.inl i)).core = some (W.weight e) := by
              have hP : r.stateAt (z_i + 1) = u_zi := by simp only [Path.stateAt, evZi]
              rw [hP, service_head_effect run.2 evZi hdZi]
              rw [hWLv] at hStrictZi
              exact ⟨by rw [dispatch_initiate_sets_level, hWLv]; omega, by
                rw [W.weight_reverse]; dsimp [dispatch, receiveInitiate, probe]; split
                · dsimp [relayReport]; split <;> rfl
                · rfl⟩
            rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hziLtA) with hLt | hEq
            · exact hOfIInFrag hLt hPostZi.1 hPostZi.2
            · have hEq' : z_i + 1 = a := hEq; rw [hEq'] at hPostZi; omega
          · -- `s_v < j_vz < z_i`: `v` is at `l_ann` at `j_vz`, so `i` sent `(e, .connect l_ann)` before `j_vz < z_i`,
            -- contradicting `level(z_i, i) = l_ann - 1`!
            exfalso
            have hPostSv : (r.stateAt (s_v + 1) (.inl v)).level = l_ann := by
              have hP : r.stateAt (s_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
              rw [hP, service_head_effect run.2 evSv headSv]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
            have hConst := (level_core_const_elim run (Nat.succ_le_of_lt (Nat.lt_of_not_ge hjvzLeSv))
              (fun t0 h1 h2 => hNoInstSvA t0 h1 (h2.trans hjvzLtA))).1
            change _ = (r.stateAt (s_v + 1) (.inl v)).level at hConst
            have hTagEqV := wave_boundary_announce_tag_eq run distinct onePort
              hjvzLtA hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
              (completed_connect_of_node_eq_elim (W.source_reverse e).symm (Or.inr hMkVz))
              (by rw [W.source_reverse]; rwa [hWLv] at hReadyVz)
            obtain ⟨_, c_i', hci'Lt, u_ci', hSendCi', _, _⟩ :=
              inbox_connect_has_level_witness run (headJvz ▸ List.mem_cons_self ..)
            rw [W.reverse_reverse] at hSendCi'
            have hAdv := (sent_connect_advertises_level run hSendCi').symm
            have hMonoCiZi := level_mono_le_elim run i hEarlier
              (hci'Lt.trans (hjvzLtSvz.trans (hsvzLt.trans hdziLt))).le hziLtA.le
            rw [W.source_reverse] at hTagEqV
            rw [hWLv] at hReadyVz
            change (r.stateAt c_i' (.inl i)).level = _ at hAdv
            change _ = (r.stateAt j_vz (.inl v)).level at hTagEqV
            omega
    · -- `p_v ≠ W.reverse e`: at `s_v > j_comp`, `v` had `status(s_v, v, W.reverse e) = .branch`, so `v` forwarded `(W.reverse e, .initiate l_v f_v mode_v)` to `i`!
      left
      have hAdjSv : (CompletedJoinGraph W r s_v).Adj i v := by
        rcases hCompOr with hAtV | hAtI
        · exact Or.inl ⟨e, rfl, rfl, j_comp, hjCompLtSv, hAtV⟩
        · exact Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, j_comp, hjCompLtSv, hAtI⟩
      have hForestSv : (BranchGraph W (r.stateAt s_v)).IsAcyclic :=
        forestA.anti (branch_graph_mono W run.2 (hsvLtK.trans hkLtA).le)
      have hLinkedSv : InitiatesUseCompletedLinks W r s_v :=
        fun z hz => (hEarlier z (hz.trans (hsvLtK.trans hkLtA))).ext.boundary.completedInitiate
      have hBrSv : (r.stateAt s_v (.inl v)).status (W.reverse e) = .branch :=
        (completed_link_marks_both_ends run distinct onePort hAdjSv hForestSv hLinkedSv).2
      have hOutSv : (W.reverse e, Packet.initiate l_v f_v mode_v) ∈ (r.stateAt (s_v + 1) (.inl v)).outbox := by
        have hP : r.stateAt (s_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
        rw [hP, service_head_effect run.2 evSv headSv]
        exact receiveInitiate_forward_mem_outbox_elim (W.incident v) W.weight
          {r.stateAt s_v (.inl v) with inbox := tl_v} ((W.incident_exact v (W.reverse e)).2 (W.source_reverse e))
          hBrSv (Ne.symm hpvEq)
      exact hOfVStagedBeforeK hsvLtK hOutSv
  · -- Subcase B: `s_v ≤ j_comp < k` (`v` is in `(l_v, some f_v)` at `j_comp`!).
    have hsvLtComp : s_v < j_comp := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hjCompLtSv) with rfl | hLt
      · exfalso
        rcases hCompOr with ⟨_, u_c, tl_c, evC, headC, _⟩ | ⟨_, u_c, tl_c, evC, _, _⟩
        · rw [evSv] at evC; injection evC with hP; injection hP with _ hU; subst hU
          rw [headSv] at headC; cases headC
        · rw [W.target_reverse] at evC
          rw [evSv] at evC; injection evC with hP; injection hP with hA _; injection hA with hN _
          exact ((W.adjacent_iff i v).mpr ⟨e, rfl, rfl⟩).ne hN.symm
      · exact hLt
    have hCompStateV : (r.stateAt j_comp (.inl v)).level = l_v ∧
        (r.stateAt j_comp (.inl v)).core = some f_v := by
      have hC := level_core_const_elim run hjCompLtK.le (fun z h1 h2 => hNoInstSvK z (hsvLtComp.trans_le h1) h2)
      exact ⟨hLevVK ▸ hC.1.symm, hCoreVK ▸ hC.2.symm⟩
    rcases hCompOr with hAtV | hAtI
    · -- `j_comp` was at `v` completing `i`'s `(e, .connect l_i)`.
      obtain ⟨l_i, u_c, tl_c, evC, headC, hDoneC⟩ := hAtV
      have hWLc : (wake (W.incident v) W.weight {r.stateAt j_comp (.inl v) with inbox := tl_c}).level = l_v :=
        (wake_keeps_level_of_sleep_zero (s := {r.stateAt j_comp (.inl v) with inbox := tl_c}) (fun hAsl =>
          coreless_level_invariant.stateAt run j_comp v (sleeping_core_invariant.stateAt run j_comp v hAsl))).trans hCompStateV.1
      have hWCc : (wake (W.incident v) W.weight {r.stateAt j_comp (.inl v) with inbox := tl_c}).core = some f_v := by
        dsimp [wake]; split; · split <;> exact hCompStateV.2
        · exact hCompStateV.2
      by_cases hLowC : l_i < l_v
      · -- `absorb` at `j_comp`: `v` staged `(W.reverse e, .initiate l_v f_v _)` to `i` at `j_comp + 1 ≤ k`!
        left
        have hOutComp : ∃ mode_0, (W.reverse e, Packet.initiate l_v f_v mode_0) ∈ (r.stateAt (j_comp + 1) (.inl v)).outbox := by
          have hP : r.stateAt (j_comp + 1) = u_c := by simp only [Path.stateAt, evC]
          rw [hP, service_head_effect run.2 evC headC]
          dsimp [dispatch, receiveConnect]
          change ∃ mode_0, (W.reverse e, Packet.initiate l_v f_v mode_0) ∈
            (let s := wake (W.incident v) W.weight {r.stateAt j_comp (.inl v) with inbox := tl_c};
             if l_i < s.level then
               let joined := select s (W.reverse e)
               match s.core with
               | none => joined
               | some f =>
                 if s.phase = .searching then
                   emit {joined with reportsDue := s.reportsDue + 1} (W.reverse e) (.initiate s.level f .searching)
                 else emit joined (W.reverse e) (.initiate s.level f .settled)
             else if s.status (W.reverse e) = .basic then defer s (W.reverse e) (.connect l_i)
             else emit s (W.reverse e) (.initiate (s.level + 1) (W.weight (W.reverse e)) .searching)).outbox
          dsimp only []
          rw [hWLc, hWCc]; simp only [hLowC, ↓reduceIte]
          by_cases hS : (wake (W.incident v) W.weight {r.stateAt j_comp (.inl v) with inbox := tl_c}).phase = .searching
          · simp only [hS, ↓reduceIte, emit]; exact ⟨.searching, by simp⟩
          · simp only [hS, ↓reduceIte, emit]; exact ⟨.settled, by simp⟩
        obtain ⟨mode_0, hOut0⟩ := hOutComp
        exact hOfVStagedBeforeK hjCompLtK hOut0
      · -- `announce` at `j_comp` (fresh!): `v` had `status(j_comp, v, W.reverse e) = .branch`, so `v` sent `(W.reverse e, .connect l_v)`!
        right
        have hNotBasicC : (wake (W.incident v) W.weight {r.stateAt j_comp (.inl v) with inbox := tl_c}).status (W.reverse e) ≠ .basic := by
          rcases hDoneC with hL | hM
          · rw [hWLc] at hL; omega
          · exact hM
        have hNotAslC : (r.stateAt j_comp (.inl v)).phase ≠ .asleep := by
          intro hAsl
          have hL0 := coreless_level_invariant.stateAt run j_comp v (sleeping_core_invariant.stateAt run j_comp v hAsl)
          omega
        have hNotBasicRaw : (r.stateAt j_comp (.inl v)).status (W.reverse e) ≠ .basic := by
          intro hB; apply hNotBasicC; dsimp [wake]; simp only [hNotAslC, ↓reduceIte]; exact hB
        have hLinkedComp : InitiatesUseCompletedLinks W r j_comp :=
          fun z hz => (hEarlier z (hz.trans hjCompLtA)).ext.boundary.completedInitiate
        have hForestComp : (BranchGraph W (r.stateAt j_comp)).IsAcyclic :=
          forestA.anti (branch_graph_mono W run.2 hjCompLtA.le)
        have hNotRejRaw : (r.stateAt j_comp (.inl v)).status (W.reverse e) ≠ .rejected :=
          (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_comp)
            ⟨l_i, u_c, tl_c, evC, headC, hDoneC⟩ hFreshComp hForestComp hLinkedComp).2
        have hBrRaw : (r.stateAt j_comp (.inl v)).status (W.reverse e) = .branch := by
          cases hSt : (r.stateAt j_comp (.inl v)).status (W.reverse e) with
          | branch => rfl
          | basic => exact (hNotBasicRaw hSt).elim
          | rejected => exact (hNotRejRaw hSt).elim
        obtain ⟨q_c, hqcLtComp, actQc, stQc, pktQc, evQc, hCtrlQc, hInQc⟩ :=
          branch_mark_has_control_staging run j_comp hBrRaw
        have hOutEmptyComp := internal_step_empty_outbox_elim run evC
        have hPostQc : (W.reverse e, pktQc) ∈ (r.stateAt (q_c + 1) (.inl v)).outbox := by
          have hP : r.stateAt (q_c + 1) = stQc := by simp only [Path.stateAt, evQc]
          rwa [hP]
        obtain ⟨s_c, _, hscLtComp, t_c, hSendSc⟩ :=
          outgoing_disappearance_has_send (i := v) (p := W.reverse e) (packet := pktQc) run
            (Nat.succ_le_of_lt hqcLtComp) hPostQc
            (by rw [hOutEmptyComp]; simp)
        cases pktQc with
        | initiate L_i f_i mode_i =>
          exfalso
          have hA := (hEarlier s_c (hscLtComp.trans hjCompLtA)).ext.boundary.completedInitiate
            (W.reverse e) L_i f_i mode_i t_c hSendSc
          rw [W.source_reverse, W.target_reverse] at hA
          exact hFreshComp (completed_join_graph_mono W hscLtComp.le hA.symm)
        | connect l_c =>
          have hsvLtSc : s_v < s_c := by
            by_contra hLe
            have hscLeSv : s_c ≤ s_v := Nat.le_of_not_lt hLe
            obtain ⟨z1, hscLeZ1, hz1LtSv1, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
              first_installation_elim ⟨s_v, hscLeSv, Nat.lt_succ_self s_v, u_sv, p_v, l_v, f_v, mode_v, tl_v, evSv, headSv⟩
            have hscLtZ1 : s_c < z1 := by
              rcases Nat.eq_or_lt_of_le hscLeZ1 with rfl | hLt
              · rw [hSendSc] at evZ1; cases evZ1
              · exact hLt
            have hqZ1Eq : q_z1 = W.reverse e :=
              wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
                (j := a) (le_refl a) hscLtZ1 (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSv1) (hsvLtK.trans hkLtA))
                hEarlier forestA hNoDoubleA hCRParA hFreshA
                hSendSc (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
            subst q_z1
            obtain ⟨_, d_z1, hdz1Lt, _, hRecvZ1⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
            rw [W.reverse_reverse] at hRecvZ1
            obtain ⟨s_i1, hsi1Lt, u_si1, hSendSi1, _⟩ :=
              PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r e run hRecvZ1
            have hAdjSi1 := (hEarlier s_i1 (hsi1Lt.trans (hdz1Lt.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSv1) (hsvLtK.trans hkLtA))))).ext.boundary.completedInitiate
              e L_z1 f_z1 mode_z1 u_si1 hSendSi1
            have hsi1LtComp : s_i1 < j_comp := hsi1Lt.trans (hdz1Lt.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSv1) hsvLtComp))
            exact hFreshComp (completed_join_graph_mono W hsi1LtComp.le hAdjSi1)
          have hConst := level_core_const_elim run (hscLtComp.trans hjCompLtK).le
            (fun z h1 h2 => hNoInstSvK z (hsvLtSc.trans_le h1) h2)
          have hTagL : l_c = l_v := by
            have hAdv := (sent_connect_advertises_level run hSendSc).symm
            rw [W.source_reverse] at hAdv; change (r.stateAt s_c (.inl v)).level = l_c at hAdv; omega
          exact ⟨s_c, hscLtComp.trans hjCompLtA, t_c, hTagL ▸ hSendSc, hConst.2.symm.trans hCoreVK⟩
        | _ => cases hCtrlQc
    · -- `j_comp` was at `i` completing `v`'s `(W.reverse e, .connect l_v')` sent at `s_c < j_comp < k`!
      right
      obtain ⟨l_v', u_c, tl_c, evC, headC, hDoneC⟩ := hAtI
      have hTgtRev : W.target (W.reverse e) = i := W.target_reverse e
      have hRevRev : W.reverse (W.reverse e) = e := W.reverse_reverse e
      have evC' : r.events.get? j_comp = some (.internal i (), u_c) := hTgtRev ▸ evC
      have headC' : (r.stateAt j_comp (.inl i)).inbox = (e, .connect l_v') :: tl_c := by
        generalize W.target (W.reverse e) = x at headC hTgtRev
        generalize W.reverse (W.reverse e) = p0 at headC hRevRev
        subst hTgtRev; subst hRevRev; exact headC
      have hDoneC' : CompletedConnect (W.incident i) W.weight
          {r.stateAt j_comp (.inl i) with inbox := tl_c} e l_v' := by
        generalize W.target (W.reverse e) = x at hDoneC hTgtRev
        generalize W.reverse (W.reverse e) = p0 at hDoneC hRevRev
        subst hTgtRev; subst hRevRev; exact hDoneC
      obtain ⟨_, s_c, hscLtComp, t_c, hSendSc, _, _⟩ :=
        inbox_connect_has_level_witness run (headC' ▸ List.mem_cons_self ..)
      have hNoExitV := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
        hjCompLtA hscLtComp hEarlier forestA evC' headC' hDoneC' hSendSc
      have hNoInstScK : NoInstallation r v s_c k := by
        intro z h1 h2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        by_cases hzLt : z < j_comp + 1
        · exact hNoExitV.1 z h1 hzLt u_z q_z L_z f_z mode_z tl_z evZ hdZ
        · exact hNoInstSvK z (hsvLtComp.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self j_comp) (Nat.le_of_not_lt hzLt))) h2
            u_z q_z L_z f_z mode_z tl_z evZ hdZ
      have hConst := level_core_const_elim run (hscLtComp.trans hjCompLtK).le hNoInstScK
      have hTagL : l_v' = l_v := by
        have hAdv := (sent_connect_advertises_level run hSendSc).symm
        rw [W.source_reverse] at hAdv; change (r.stateAt s_c (.inl v)).level = l_v' at hAdv; omega
      exact ⟨s_c, hscLtComp.trans hjCompLtA, t_c, hTagL ▸ hSendSc, hConst.2.symm.trans hCoreVK⟩

/-- Helper: if `e'` has a pending `Initiate l' f' mode'` at `k < a` staged at
`m' < k` by `absorb` or `announce` on `e'`, where `v := W.target e'` sent
`(W.reverse e', .connect k_c')` at `c_v' < m'`, then `NoInstallation r v c_v' k`
and `(r.stateAt k (.inl v)).level = k_c'`. -/
private theorem pending_connect_origin_no_exit_before_k
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k m' c_v' k_c' l' f' : Nat} {e' : Port} {mode' : Mode}
    {u' u_v' : Config Node Port} {tl' : List (Port × Packet)}
    (hkLtA : k < a) (hm'LtK : m' < k) (hcv'LtM' : c_v' < m')
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evM' : r.events.get? m' = some (.internal (W.source e') (), u'))
    (headM' : (r.stateAt m' (.inl (W.source e'))).inbox = (e', .connect k_c') :: tl')
    (hDoneM' : CompletedConnect (W.incident (W.source e')) W.weight
      {r.stateAt m' (.inl (W.source e')) with inbox := tl'} e' k_c')
    (hSendV' : r.events.get? c_v' = some (.send (W.reverse e') (.connect k_c'), u_v'))
    (hPendK : Packet.initiate l' f' mode' ∈ pendingOn W.toLinks (r.stateAt k) e')
    (hOrigM' : InitiateOrigin (W.incident (W.source e')) W.weight
      {r.stateAt m' (.inl (W.source e')) with inbox := tl'} e' (.connect k_c') e' l' f' mode') :
    NoInstallation r (W.target e') c_v' k ∧ (r.stateAt k (.inl (W.target e'))).level = k_c' := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hm'LtA : m' < a := hm'LtK.trans hkLtA
  have hStrictK' : (r.stateAt k (.inl (W.target e'))).level < l' :=
    (hEarlier k hkLtA).wave.strictPending e' l' f' mode' hPendK
  have hNoExitM' := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
    hm'LtA hcv'LtM' hEarlier forestA evM' headM' hDoneM' hSendV'
  have hNoHighM' := wave_boundary_connect_completion_no_higher_initiate_send run distinct onePort
    hm'LtA hcv'LtM' hEarlier forestA evM' headM' hDoneM' hSendV'
  have hNoInstK : NoInstallation r (W.target e') c_v' k := by
    intro z hcvLeZ hzLtK u_z q_z L_z f_z mode_z tl_z evZ hdZ
    by_cases hzLtM1 : z < m' + 1
    · exact hNoExitM'.1 z hcvLeZ hzLtM1 u_z q_z L_z f_z mode_z tl_z evZ hdZ
    · obtain ⟨z1, hm'1LeZ1, hz1LtK, hNoInstM'Z1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
        first_installation_elim ⟨z, Nat.le_of_not_lt hzLtM1, hzLtK, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
      have hNoInstCvZ1 : NoInstallation r (W.target e') c_v' z1 := by
        intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
        by_cases htLt : t0 < m' + 1
        · exact hNoExitM'.1 t0 ht1 htLt u0 q0 L0 f0 m0 tl0 ev0 hd0
        · exact hNoInstM'Z1 t0 (Nat.le_of_not_lt htLt) ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
      have hqZ1Eq : q_z1 = W.reverse e' :=
        wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
          (j := a) (le_refl a) (hcv'LtM'.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self m') hm'1LeZ1))
          (hz1LtK.trans hkLtA) hEarlier forestA hNoDoubleA hCRParA hFreshA
          hSendV' (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
      subst q_z1
      have hStrictZ1 : (r.stateAt z1 (.inl (W.target e'))).level < L_z1 :=
        strict_initiate_wave_strict_install run (hEarlier z1 (hz1LtK.trans hkLtA)).wave hdZ1
      have hLevZ1 : (r.stateAt z1 (.inl (W.target e'))).level = k_c' :=
        (level_core_const_elim run hm'1LeZ1 hNoInstM'Z1).1.trans hNoExitM'.2
      have hLz1LtL' : L_z1 < l' := by
        have hPost : (r.stateAt (z1 + 1) (.inl (W.target e'))).level = L_z1 := by
          have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
          rw [hP, service_head_effect run.2 evZ1 hdZ1]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hM := level_mono_le_elim run (W.target e') hEarlier (Nat.succ_le_of_lt hz1LtK) hkLtA.le
        change (r.stateAt (z1 + 1) (.inl (W.target e'))).level ≤ _ at hM
        omega
      -- Split `hOrigM'`: `announce` immediately gives `l' = k_c' + 1 ≤ L_z1`, contradicting `L_z1 < l'`!
      cases hOrigM' with
      | announce hReadyM' hMkM' =>
        have hWL : (wake (W.incident (W.source e')) W.weight {r.stateAt m' (.inl (W.source e')) with inbox := tl'}).level =
            (r.stateAt m' (.inl (W.source e'))).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run m' (W.source e')
              (sleeping_core_invariant.stateAt run m' (W.source e') hAsl))
        have hTag := wave_boundary_announce_tag_eq run distinct onePort hm'LtA hEarlier forestA evM' headM'
          (Or.inr hMkM') (hWL ▸ hReadyM')
        omega
      | absorb hLowM' _ =>
        -- `L_z1 > k_c'` was sent by `W.source e'` on `e'` at `s_z < z1 < k`, staged at `j_z < s_z < z1 < k`.
        obtain ⟨_, d_z, hdzLt, _, hRecvZ⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hRecvZ
        obtain ⟨s_z, hszLt, u_sz, hSendSz, _⟩ :=
          PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r e' run hRecvZ
        have hm'LeSz : m' ≤ s_z := by
          by_contra hLt
          have hLe := hNoHighM' s_z L_z1 f_z1 mode_z1 u_sz (Nat.lt_of_not_ge hLt) hSendSz
          omega
        obtain ⟨j_z, hjzLtSz, u_jz, q_jz, pkt_jz, tl_jz, evJz, headJz, hOrigJz⟩ :=
          sent_initiate_has_origin run hSendSz
        have hm'LeJz : m' ≤ j_z := by
          by_contra hLt
          have hOutE := internal_step_empty_outbox_elim run evM'
          have hStagedJz : (e', Packet.initiate L_z1 f_z1 mode_z1) ∈
              (r.stateAt (j_z + 1) (.inl (W.source e'))).outbox := by
            have hP : r.stateAt (j_z + 1) = u_jz := by simp only [Path.stateAt, evJz]
            rw [hP, service_head_effect run.2 evJz headJz]
            cases hOrigJz with
            | forward hInc hBr hDiff =>
              exact receiveInitiate_forward_mem_outbox_elim (W.incident (W.source e')) W.weight
                {r.stateAt j_z (.inl (W.source e')) with inbox := tl_jz} hInc hBr hDiff
            | absorb hL0 hC0 =>
              dsimp [dispatch, receiveConnect]; simp only [hL0, ↓reduceIte, hC0]
              split <;> (dsimp [emit]; simp)
            | announce hR0 hM0 =>
              dsimp [dispatch, receiveConnect]
              have hNL : ¬ _ < _ := Nat.not_lt.mpr hR0
              simp only [hNL, ↓reduceIte, hM0, emit]; simp
          obtain ⟨s', _, hs'LtM', u', hSend'⟩ := outgoing_disappearance_has_send run
            (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hStagedJz (by rw [hOutE]; simp)
          have hLe := hNoHighM' s' L_z1 f_z1 mode_z1 u' hs'LtM' hSend'
          omega
        have hWLm' : (wake (W.incident (W.source e')) W.weight {r.stateAt m' (.inl (W.source e')) with inbox := tl'}).level =
            (r.stateAt m' (.inl (W.source e'))).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run m' (W.source e')
              (sleeping_core_invariant.stateAt run m' (W.source e') hAsl))
        have hMonoU := level_mono_le_elim run (W.source e') hEarlier hm'LeJz
          (hjzLtSz.trans (hszLt.trans (hdzLt.trans (hz1LtK.trans hkLtA)))).le
        have hLevGe : (r.stateAt j_z (.inl (W.source e'))).level ≤ L_z1 := by
          cases hOrigJz with
          | forward _ _ _ =>
            exact (strict_initiate_wave_strict_install run
              (hEarlier j_z (hjzLtSz.trans (hszLt.trans (hdzLt.trans (hz1LtK.trans hkLtA))))).wave headJz).le
          | absorb _ _ =>
            have hWLz : (wake (W.incident (W.source e')) W.weight {r.stateAt j_z (.inl (W.source e')) with inbox := tl_jz}).level =
                (r.stateAt j_z (.inl (W.source e'))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_z (W.source e')
                  (sleeping_core_invariant.stateAt run j_z (W.source e') hAsl))
            omega
          | announce _ _ =>
            have hWLz : (wake (W.incident (W.source e')) W.weight {r.stateAt j_z (.inl (W.source e')) with inbox := tl_jz}).level =
                (r.stateAt j_z (.inl (W.source e'))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_z (W.source e')
                  (sleeping_core_invariant.stateAt run j_z (W.source e') hAsl))
            omega
        omega
  have hLevCv' : (r.stateAt c_v' (.inl (W.target e'))).level = k_c' := by
    have h := (sent_connect_advertises_level run hSendV').symm
    rwa [W.source_reverse] at h
  exact ⟨hNoInstK, (level_core_const_elim run (hcv'LtM'.trans hm'LtK).le hNoInstK).1.trans hLevCv'⟩

/-- Component 7 (`V3` across all three `InitiateOrigin` constructors `announce`,
`absorb`, `forward`): impossible under `WaveBoundaryCertificate < a`. -/
theorem wave_boundary_strict_wave_v3_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p m tail e l f mode e' l' f' mode'}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, m) :: tail)
    (hSrc : W.source e = i)
    (hOrig : InitiateOrigin (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode)
    (hNe : e' ≠ e) (hSameTgt : W.target e' = W.target e)
    (hPendA : Packet.initiate l' f' mode' ∈ pendingOn W.toLinks (r.stateAt a) e') : False := by
  have hkLtA : k < a := by omega
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
    wave_boundary_upper_impossible run distinct onePort (by omega) hEarlier forestA
  set v := W.target e
  -- Since `e' ≠ e` and `W.target e' = v = W.target e`, `W.source e' ≠ i` (by `onePort`) and `v ≠ i` (loopless).
  have hSrcNeI : W.source e' ≠ i := fun hEq => hNe (onePort (hEq.trans hSrc.symm) hSameTgt)
  have hvNeI : v ≠ i := fun hEq => ((W.adjacent_iff (W.source e) v).mpr ⟨e, rfl, rfl⟩).ne (hSrc.trans hEq.symm)
  -- Therefore `pendingOn (r.stateAt a) e' = pendingOn (r.stateAt k) e'`, and `level(a, v) = level(k, v)`!
  have hStepK : (network W.toLinks).step (r.stateAt k) (.internal i ()) t := run.2 k (.internal i ()) t evK
  have hPostK : r.stateAt a = t := by rw [← hka]; simp only [Path.stateAt, evK]
  have hNodeEqOfNe : ∀ x, x ≠ i → t (.inl x) = r.stateAt k (.inl x) := by
    intro x hxNe
    have hP := hStepK.2 (.inl x); unfold Participates at hP; split at hP
    · exact hP
    · rename_i hNotAbs
      exfalso; apply hNotAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, PointToPoint.listener,
        endpoints, process, hxNe.symm]
  have hWireEq : t (.inr e') = r.stateAt k (.inr e') := by
    have hP := hStepK.2 (.inr e')
    simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
      PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
  have hPendK : Packet.initiate l' f' mode' ∈ pendingOn W.toLinks (r.stateAt k) e' := by
    unfold pendingOn at hPendA ⊢
    rw [hPostK, hSameTgt, hNodeEqOfNe v hvNeI, hNodeEqOfNe (W.source e') hSrcNeI] at hPendA
    unfold wirePackets at hPendA ⊢
    rw [hWireEq] at hPendA
    rwa [hSameTgt]
  have hLevVA : (r.stateAt a (.inl v)).level = (r.stateAt k (.inl v)).level := by
    rw [hPostK, hNodeEqOfNe v hvNeI]
  have hStrictK' : (r.stateAt k (.inl v)).level < l' := by
    have h := (hEarlier k hkLtA).wave.strictPending e' l' f' mode' hPendK
    rwa [hSameTgt] at h
  -- Trace `hPendK` to its staging `m' < k` via `pending_packet_was_staged` + `queued_initiate_has_origin`!
  obtain ⟨j_q, hjqLeK, hOutJq⟩ := pending_packet_was_staged W.toLinks run k hPendK
  obtain ⟨m', hm'LtJq, u', p', pkt', tl', evM', headM', hOrigM'⟩ := queued_initiate_has_origin run j_q hOutJq
  have hm'LtK : m' < k := hm'LtJq.trans_le hjqLeK
  have hm'LtA : m' < a := hm'LtK.trans hkLtA
  -- Helper: given `v` sent `(W.reverse e_c, .connect k_c)` at `c_v < a` with `NoInstallation r v c_v k`,
  -- `level(k, v) = k_c`, AND a distinct neighbor `e_f ≠ e_c` (`W.target e_f = v`) with
  -- `(CompletedJoinGraph W r k).Adj (W.source e_f) v` and `k_c < level(a, W.source e_f)`, derive `False`!
  have hConnectVsForward : ∀ {e_c e_f : Port} {c_v k_c : Nat} {u_v : Config Node Port},
      e_f ≠ e_c → W.target e_c = v → W.target e_f = v → c_v < k →
      r.events.get? c_v = some (.send (W.reverse e_c) (.connect k_c), u_v) →
      NoInstallation r v c_v k →
      (r.stateAt k (.inl v)).level = k_c →
      (CompletedJoinGraph W r k).Adj (W.source e_f) v →
      k_c < (r.stateAt a (.inl (W.source e_f))).level → False := by
    intro e_c e_f c_v k_c u_v hDiffT hTc hTf hcvLtK hSendC hNoI hLevKc hAdjF hAboveF
    rcases Nat.eq_zero_or_pos k_c with rfl | hkcPos
    · -- Level 0: `core(k, v) = none`, both `W.reverse e_c` and `W.reverse e_f` are `.branch` at `v`!
      have hCoreNone : (r.stateAt k (.inl v)).core = none := by
        cases hC : (r.stateAt k (.inl v)).core with
        | none => rfl
        | some f0 => exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
      have hBrC : HasBranch (r.stateAt k) v (W.reverse e_c) := by
        have hB := branch_persists run.2 hcvLtK.le (sent_connect_has_branch run hSendC)
        rwa [W.source_reverse, hTc] at hB
      have hBrF : HasBranch (r.stateAt k) v (W.reverse e_f) := by
        have hF := forestA.anti (branch_graph_mono W run.2 hkLtA.le)
        have hL : InitiatesUseCompletedLinks W r k := fun z hz => (hEarlier z (hz.trans hkLtA)).ext.boundary.completedInitiate
        have hB := (completed_link_marks_both_ends run distinct onePort (hTf.symm ▸ hAdjF) hF hL).2
        rwa [hTf] at hB
      have h1 := coreless_branch_is_wake_choice run hCoreNone hBrF
      have h2 := coreless_branch_is_wake_choice run hCoreNone hBrC
      have hRevEq : W.reverse e_f = W.reverse e_c := Option.some.inj (h1.symm.trans h2)
      exact hDiffT (by have h := congrArg W.reverse hRevEq; rwa [W.reverse_reverse, W.reverse_reverse] at h)
    · -- Positive level `0 < k_c`: `v` has `core(k, v) = some f_v`, and `c_v` sent `(W.reverse e_c, .connect k_c)` in `(k_c, some f_v)`!
      have hCoreEx : ∃ f_v, (r.stateAt k (.inl v)).core = some f_v := by
        cases hC : (r.stateAt k (.inl v)).core with
        | some f_v => exact ⟨f_v, rfl⟩
        | none => exfalso; have h0 := coreless_level_invariant.stateAt run k v hC; omega
      obtain ⟨f_v, hCoreV⟩ := hCoreEx
      have hCoreCv : (r.stateAt c_v (.inl (W.source (W.reverse e_c)))).core = some f_v := by
        rw [W.source_reverse, hTc]
        exact (level_core_const_elim run hcvLtK.le hNoI).2.symm.trans hCoreV
      rcases wave_boundary_neighbor_above_forces_side_connect run distinct onePort hka hkcPos
          hEarlier forestA (hTf.symm ▸ hLevKc) (hTf.symm ▸ hCoreV) (hTf.symm ▸ (hLevVA.trans hLevKc))
          (hTf.symm ▸ hAdjF) hAboveF with
        ⟨w, q_w, s_c, t_c, hReachW, hscLtA, hSendSc, hSrcQw, hCoreSc⟩ | ⟨s_c, hscLtA, t_c, hSendSc, hCoreSc⟩
      · have hUniq := wave_boundary_at_most_one_connect_per_core run distinct onePort
          (j := a) (le_refl a) hscLtA (hcvLtK.trans hkLtA) hkcPos
          hEarlier forestA hNoDoubleA hCRParA hFreshA hSendSc hSendC (by rwa [hSrcQw]) hCoreCv
        have hwEqV : w = v := by rw [← hSrcQw, hUniq.2, W.source_reverse, hTc]
        subst hwEqV
        have hAcycH : (CompletedJoinGraph W r a).IsAcyclic := forestA.anti (completed_join_graph_le_branch W run a)
        have hBridge := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH (completed_join_graph_mono W hkLtA.le (hTf.symm ▸ hAdjF))
        rw [SimpleGraph.isBridge_iff] at hBridge
        exact hBridge (hTf ▸ hReachW)
      · have hUniq := wave_boundary_at_most_one_connect_per_core run distinct onePort
          (j := a) (le_refl a) hscLtA (hcvLtK.trans hkLtA) hkcPos
          hEarlier forestA hNoDoubleA hCRParA hFreshA hSendSc hSendC (by rwa [W.source_reverse]) hCoreCv
        have hEq := congrArg W.reverse hUniq.2
        rw [W.reverse_reverse, W.reverse_reverse] at hEq
        exact hDiffT hEq
  -- Helper: two `Connect` sends by `v` on `W.reverse e` and `W.reverse e'` (`e' ≠ e`), both with `NoInstallation` up to `k`, contradict uniqueness!
  have hConnectVsConnect : ∀ {c_v c_v' k_c k_c' : Nat} {u_v u_v' : Config Node Port},
      c_v < k → c_v' < k →
      r.events.get? c_v = some (.send (W.reverse e) (.connect k_c), u_v) →
      r.events.get? c_v' = some (.send (W.reverse e') (.connect k_c'), u_v') →
      NoInstallation r v c_v k → NoInstallation r v c_v' k →
      (r.stateAt k (.inl v)).level = k_c → (r.stateAt k (.inl v)).level = k_c' → False := by
    intro c_v c_v' k_c k_c' u_v u_v' hcvLt hcv'Lt hSend1 hSend2 hNo1 hNo2 hL1 hL2
    have hkEq : k_c' = k_c := hL2.symm.trans hL1
    rw [hkEq] at hSend2
    rcases Nat.eq_zero_or_pos k_c with rfl | hkcPos
    · have hU := wave_boundary_zero_connect_port_unique run
        ((W.source_reverse e).trans ((W.source_reverse e').trans hSameTgt).symm) hSend1 hSend2
      have hEq := congrArg W.reverse hU.2
      rw [W.reverse_reverse, W.reverse_reverse] at hEq
      exact hNe hEq.symm
    · have hCoreEx : ∃ f_v, (r.stateAt k (.inl v)).core = some f_v := by
        cases hC : (r.stateAt k (.inl v)).core with
        | some f_v => exact ⟨f_v, rfl⟩
        | none => exfalso; have h0 := coreless_level_invariant.stateAt run k v hC; omega
      obtain ⟨f_v, hCoreV⟩ := hCoreEx
      have hC1 : (r.stateAt c_v (.inl (W.source (W.reverse e)))).core = some f_v := by
        rw [W.source_reverse]; exact (level_core_const_elim run hcvLt.le hNo1).2.symm.trans hCoreV
      have hC2 : (r.stateAt c_v' (.inl (W.source (W.reverse e')))).core = some f_v := by
        rw [W.source_reverse, hSameTgt]; exact (level_core_const_elim run hcv'Lt.le hNo2).2.symm.trans hCoreV
      have hU := wave_boundary_at_most_one_connect_per_core run distinct onePort
        (j := a) (le_refl a) (hcvLt.trans hkLtA) (hcv'Lt.trans hkLtA) hkcPos
        hEarlier forestA hNoDoubleA hCRParA hFreshA hSend1 hSend2 hC1 hC2
      have hEq := congrArg W.reverse hU.2
      rw [W.reverse_reverse, W.reverse_reverse] at hEq
      exact hNe hEq.symm
  -- Now dispatch all 9 combinations of `(hOrig, hOrigM')`!
  cases hOrig with
  | absorb hLowK _ =>
    subst hSrc
    obtain ⟨_, c_v, hcvLtK, u_v, hSendV, _, _⟩ := inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
    have hNoV := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hkLtA hcvLtK hEarlier forestA evK headK (Or.inl hLowK) hSendV
    have hNoVK : NoInstallation r v c_v k := fun z h1 h2 => hNoV.1 z h1 (h2.trans (Nat.lt_succ_self k))
    have hLevVK : (r.stateAt k (.inl v)).level = _ := hLevVA.symm.trans (hka ▸ hNoV.2)
    cases hOrigM' with
    | absorb hLow' hCore' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inl hLow') hSendV' hPendK (InitiateOrigin.absorb hLow' hCore')
      exact hConnectVsConnect hcvLtK (hcv'LtM'.trans hm'LtK) hSendV hSendV' hNoVK (hSameTgt ▸ hNoV'.1) hLevVK (hSameTgt ▸ hNoV'.2)
    | announce hReady' hMk' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inr hMk') hSendV' hPendK (InitiateOrigin.announce hReady' hMk')
      exact hConnectVsConnect hcvLtK (hcv'LtM'.trans hm'LtK) hSendV hSendV' hNoVK (hSameTgt ▸ hNoV'.1) hLevVK (hSameTgt ▸ hNoV'.2)
    | forward _ hBr' _ =>
      have hAdjM' := wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hm'LtA rfl evM' headM' hBr'
      have hAdjK' : (CompletedJoinGraph W r k).Adj (W.source e') v :=
        hSameTgt ▸ completed_join_graph_mono W hm'LtK.le hAdjM'
      have hPostM' : (r.stateAt (m' + 1) (.inl (W.source e'))).level = l' := by
        have hP : r.stateAt (m' + 1) = u' := by simp only [Path.stateAt, evM']
        rw [hP, service_head_effect run.2 evM' headM']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have hMonoU := level_mono_le_elim run (W.source e') hEarlier (Nat.succ_le_of_lt hm'LtA) (le_refl a)
      change (r.stateAt (m' + 1) (.inl (W.source e'))).level ≤ _ at hMonoU
      exact hConnectVsForward hNe rfl hSameTgt hcvLtK hSendV hNoVK hLevVK hAdjK' (by omega)
  | announce hReadyK hMkK =>
    subst hSrc
    obtain ⟨_, c_v, hcvLtK, u_v, hSendV, _, _⟩ := inbox_connect_has_level_witness run (headK ▸ List.mem_cons_self ..)
    have hNoV := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hkLtA hcvLtK hEarlier forestA evK headK (Or.inr hMkK) hSendV
    have hNoVK : NoInstallation r v c_v k := fun z h1 h2 => hNoV.1 z h1 (h2.trans (Nat.lt_succ_self k))
    have hLevVK : (r.stateAt k (.inl v)).level = _ := hLevVA.symm.trans (hka ▸ hNoV.2)
    cases hOrigM' with
    | absorb hLow' hCore' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inl hLow') hSendV' hPendK (InitiateOrigin.absorb hLow' hCore')
      exact hConnectVsConnect hcvLtK (hcv'LtM'.trans hm'LtK) hSendV hSendV' hNoVK (hSameTgt ▸ hNoV'.1) hLevVK (hSameTgt ▸ hNoV'.2)
    | announce hReady' hMk' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inr hMk') hSendV' hPendK (InitiateOrigin.announce hReady' hMk')
      exact hConnectVsConnect hcvLtK (hcv'LtM'.trans hm'LtK) hSendV hSendV' hNoVK (hSameTgt ▸ hNoV'.1) hLevVK (hSameTgt ▸ hNoV'.2)
    | forward _ hBr' _ =>
      have hAdjM' := wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hm'LtA rfl evM' headM' hBr'
      have hAdjK' : (CompletedJoinGraph W r k).Adj (W.source e') v :=
        hSameTgt ▸ completed_join_graph_mono W hm'LtK.le hAdjM'
      have hPostM' : (r.stateAt (m' + 1) (.inl (W.source e'))).level = l' := by
        have hP : r.stateAt (m' + 1) = u' := by simp only [Path.stateAt, evM']
        rw [hP, service_head_effect run.2 evM' headM']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have hMonoU := level_mono_le_elim run (W.source e') hEarlier (Nat.succ_le_of_lt hm'LtA) (le_refl a)
      change (r.stateAt (m' + 1) (.inl (W.source e'))).level ≤ _ at hMonoU
      exact hConnectVsForward hNe rfl hSameTgt hcvLtK hSendV hNoVK hLevVK hAdjK' (by omega)
  | forward _ hBrK hDiffK =>
    have hAdjK : (CompletedJoinGraph W r k).Adj (W.source e) v :=
      hSrc ▸ wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hkLtA hSrc evK headK hBrK
    -- By earlier GHS (`forward × V1` impossible), `(r.stateAt k (.inl v)).level < l = (r.stateAt a (.inl (W.source e))).level`!
    have hLevVKltL : (r.stateAt k (.inl v)).level < l := by
      by_contra hGe
      exact wave_boundary_strict_wave_forward_v1_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hBrK hDiffK (by change l ≤ (r.stateAt a (.inl v)).level; omega)
    have hLevIA : (r.stateAt a (.inl (W.source e))).level = l := by
      rw [hPostK, hSrc, service_head_effect run.2 evK headK]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    cases hOrigM' with
    | absorb hLow' hCore' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inl hLow') hSendV' hPendK (InitiateOrigin.absorb hLow' hCore')
      have hLkc' : (r.stateAt k (.inl v)).level = _ := hSameTgt ▸ hNoV'.2
      exact hConnectVsForward hNe.symm hSameTgt rfl (hcv'LtM'.trans hm'LtK) hSendV'
        (hSameTgt ▸ hNoV'.1) hLkc' hAdjK (by omega)
    | announce hReady' hMk' =>
      obtain ⟨_, c_v', hcv'LtM', u_v', hSendV', _, _⟩ := inbox_connect_has_level_witness run (headM' ▸ List.mem_cons_self ..)
      have hNoV' := pending_connect_origin_no_exit_before_k run distinct onePort hkLtA hm'LtK hcv'LtM'
        hEarlier forestA evM' headM' (Or.inr hMk') hSendV' hPendK (InitiateOrigin.announce hReady' hMk')
      have hLkc' : (r.stateAt k (.inl v)).level = _ := hSameTgt ▸ hNoV'.2
      exact hConnectVsForward hNe.symm hSameTgt rfl (hcv'LtM'.trans hm'LtK) hSendV'
        (hSameTgt ▸ hNoV'.1) hLkc' hAdjK (by omega)
    | forward _ hBr' _ =>
      have hAdjM' := wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hm'LtA rfl evM' headM' hBr'
      have hAdjK' : (CompletedJoinGraph W r k).Adj (W.source e') v :=
        hSameTgt ▸ completed_join_graph_mono W hm'LtK.le hAdjM'
      have hPostM' : (r.stateAt (m' + 1) (.inl (W.source e'))).level = l' := by
        have hP : r.stateAt (m' + 1) = u' := by simp only [Path.stateAt, evM']
        rw [hP, service_head_effect run.2 evM' headM']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have hMonoU := level_mono_le_elim run (W.source e') hEarlier (Nat.succ_le_of_lt hm'LtA) (le_refl a)
      change (r.stateAt (m' + 1) (.inl (W.source e'))).level ≤ _ at hMonoU
      rcases Nat.eq_zero_or_pos (r.stateAt k (.inl v)).level with hLev0 | hLevPos
      · -- Level 0: `wave_boundary_coreless_completed_port_unique` gives `W.reverse e = W.reverse e'`!
        have hEqRev := wave_boundary_coreless_completed_port_unique run distinct onePort hkLtA hEarlier forestA hLev0
          (W.source_reverse e) ((W.source_reverse e').trans hSameTgt)
          (by rw [W.target_reverse]; exact hAdjK.symm)
          (by rw [W.target_reverse]; exact hAdjK'.symm)
        have hEq := congrArg W.reverse hEqRev
        rw [W.reverse_reverse, W.reverse_reverse] at hEq
        exact hNe hEq.symm
      · -- Positive level: apply `wave_boundary_neighbor_above_forces_side_connect` to BOTH `e` and `e'`!
        have hCoreEx : ∃ f_v, (r.stateAt k (.inl v)).core = some f_v := by
          cases hC : (r.stateAt k (.inl v)).core with
          | some f_v => exact ⟨f_v, rfl⟩
          | none => exfalso; have h0 := coreless_level_invariant.stateAt run k v hC; omega
        obtain ⟨f_v, hCoreV⟩ := hCoreEx
        set l_v := (r.stateAt k (.inl v)).level
        have hSide1 := wave_boundary_neighbor_above_forces_side_connect run distinct onePort hka hLevPos
          hEarlier forestA rfl hCoreV hLevVA hAdjK (by omega)
        have hSide2 := wave_boundary_neighbor_above_forces_side_connect run distinct onePort hka hLevPos
          hEarlier forestA (hSameTgt.symm ▸ rfl) (hSameTgt.symm ▸ hCoreV) (hSameTgt.symm ▸ hLevVA)
          (hSameTgt.symm ▸ hAdjK') (by omega)
        have hAcycH : (CompletedJoinGraph W r a).IsAcyclic := forestA.anti (completed_join_graph_le_branch W run a)
        have hAdjA1 : (CompletedJoinGraph W r a).Adj (W.source e) v := completed_join_graph_mono W hkLtA.le hAdjK
        have hAdjA2 : (CompletedJoinGraph W r a).Adj (W.source e') v := completed_join_graph_mono W hkLtA.le hAdjK'
        rcases hSide1 with ⟨w1, q1, s1, t1, hR1, hs1Lt, hSend1, hSrc1, hC1⟩ | ⟨s1, hs1Lt, t1, hSend1, hC1⟩
        · rcases hSide2 with ⟨w2, q2, s2, t2, hR2, hs2Lt, hSend2, hSrc2, hC2⟩ | ⟨s2, hs2Lt, t2, hSend2, hC2⟩
          · have hU := wave_boundary_at_most_one_connect_per_core run distinct onePort
              (j := a) (le_refl a) hs1Lt hs2Lt hLevPos hEarlier forestA hNoDoubleA hCRParA hFreshA
              hSend1 hSend2 (by rwa [hSrc1]) (by rwa [hSrc2])
            have hwEq : w1 = w2 := by rw [← hSrc1, ← hSrc2, hU.2]
            subst hwEq
            -- `w1` is reachable from `W.source e` without `s(W.source e, v)` AND from `W.source e'` without `s(W.source e', v)`.
            -- Since `W.source e ≠ W.source e'` (`onePort` + `e' ≠ e`), concatenating gives a path in `H.deleteEdges {s(W.source e, v)}`
            -- from `W.source e` to `W.source e'` to `v`! (Because `s(W.source e', v) ≠ s(W.source e, v)`!)
            have hSrcNe : W.source e ≠ W.source e' := fun hEq => hNe (onePort hEq.symm hSameTgt)
            have hEdgeNe : s(W.source e', v) ≠ s(W.source e, v) := by
              intro hEq; rw [Sym2.eq_iff] at hEq
              rcases hEq with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact hSrcNe h1.symm
              · exact ((W.adjacent_iff (W.source e) v).mpr ⟨e, rfl, rfl⟩).ne h2.symm
            -- `hR2` in `cut2` yields a walk from `w1` to `W.source e'`; if it avoids `s(W.source e, v)`, it stays in `cut1`!
            -- Even simpler: if `hR2` uses `s(W.source e, v)`, then `cut2.Reachable (W.source e') v` (stopping at `v`!), contradicting `s(W.source e', v)` is a bridge!
            have hReachInCut1 : ((CompletedJoinGraph W r a).deleteEdges {s(W.source e, v)}).Reachable w1 (W.source e') := by
              have hBridge2 := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH (hSameTgt.symm ▸ hAdjA2)
              rw [SimpleGraph.isBridge_iff] at hBridge2
              have hNotReachV : ¬ ((CompletedJoinGraph W r a).deleteEdges {s(W.source e', v)}).Reachable (W.source e') v :=
                hSameTgt ▸ hBridge2
              have hWalkLift : ∀ {x y : Node} (p : ((CompletedJoinGraph W r a).deleteEdges {s(W.source e', v)}).Walk x y),
                  ((CompletedJoinGraph W r a).deleteEdges {s(W.source e', v)}).Reachable (W.source e') x →
                  ((CompletedJoinGraph W r a).deleteEdges {s(W.source e, v)}).Reachable x y := by
                intro x y p
                induction p with
                | nil => intro _; exact SimpleGraph.Reachable.refl _
                | @cons x y z hAdj rest ih =>
                  intro hRx
                  have hRy : ((CompletedJoinGraph W r a).deleteEdges {s(W.source e', v)}).Reachable (W.source e') y :=
                    hRx.trans hAdj.reachable
                  have hCut1 : ((CompletedJoinGraph W r a).deleteEdges {s(W.source e, v)}).Adj x y := by
                    refine ⟨hAdj.1, ?_⟩
                    intro hMem
                    rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at hMem
                    rcases hMem.1 with ⟨_, rfl⟩ | ⟨rfl, _⟩
                    · exact hNotReachV hRy
                    · exact hNotReachV hRx
                  exact hCut1.reachable.trans (ih hRy)
              obtain ⟨walk⟩ := hSameTgt ▸ hR2
              exact (hWalkLift walk (SimpleGraph.Reachable.refl _)).symm
            have hCut1Edge : ((CompletedJoinGraph W r a).deleteEdges {s(W.source e, v)}).Adj (W.source e') v :=
              ⟨hAdjA2, by rw [SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff]; exact fun h => hEdgeNe h.1⟩
            have hBridge1 := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH hAdjA1
            rw [SimpleGraph.isBridge_iff] at hBridge1
            exact hBridge1 ((hR1.trans hReachInCut1).trans hCut1Edge.reachable)
          · have hU := wave_boundary_at_most_one_connect_per_core run distinct onePort
              (j := a) (le_refl a) hs1Lt hs2Lt hLevPos hEarlier forestA hNoDoubleA hCRParA hFreshA
              hSend1 hSend2 (by rwa [hSrc1]) (by rwa [W.source_reverse])
            have hw1Eq : w1 = v := by rw [← hSrc1, hU.2, W.source_reverse, hSameTgt]
            subst hw1Eq
            have hBridge1 := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH hAdjA1
            rw [SimpleGraph.isBridge_iff] at hBridge1
            exact hBridge1 hR1
        · rcases hSide2 with ⟨w2, q2, s2, t2, hR2, hs2Lt, hSend2, hSrc2, hC2⟩ | ⟨s2, hs2Lt, t2, hSend2, hC2⟩
          · have hU := wave_boundary_at_most_one_connect_per_core run distinct onePort
              (j := a) (le_refl a) hs1Lt hs2Lt hLevPos hEarlier forestA hNoDoubleA hCRParA hFreshA
              hSend1 hSend2 (by rwa [W.source_reverse]) (by rwa [hSrc2])
            have hw2Eq : w2 = v := by rw [← hSrc2, ← hU.2, W.source_reverse]
            subst hw2Eq
            have hBridge2 := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hAcycH (hSameTgt.symm ▸ hAdjA2)
            rw [SimpleGraph.isBridge_iff] at hBridge2
            exact hBridge2 (hSameTgt.symm ▸ hR2)
          · have hU := wave_boundary_at_most_one_connect_per_core run distinct onePort
              (j := a) (le_refl a) hs1Lt hs2Lt hLevPos hEarlier forestA hNoDoubleA hCRParA hFreshA
              hSend1 hSend2 (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
            have hEq := congrArg W.reverse hU.2
            rw [W.reverse_reverse, W.reverse_reverse] at hEq
            exact hNe hEq.symm

/-- Unconditional refutation of Component 7 (`StrictInitiateWave`) of
`WaveBoundaryCertificate` at the minimal failure index `a`. -/
theorem wave_boundary_strict_wave_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p m tail e l f mode}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, m) :: tail)
    (hSrc : W.source e = i)
    (hOrig : InitiateOrigin (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail} p m e l f mode)
    (hViol : l ≤ (r.stateAt a (.inl (W.target e))).level ∨
      (∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') ∨
      (∃ e' l' f' m', e' ≠ e ∧ W.target e' = W.target e ∧
        Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt a) e')) : False := by
  rcases hViol with hV1 | hV2 | ⟨e', l', f', mode', hNe, hSameTgt, hPendA⟩
  · cases hOrig with
    | forward _ hBr hDiff =>
      exact wave_boundary_strict_wave_forward_v1_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hBr hDiff hV1
    | absorb hLow _ =>
      exact wave_boundary_strict_wave_absorb_v1_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hLow rfl hV1
    | announce hReady hMk =>
      exact wave_boundary_strict_wave_announce_v1_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hReady hMk rfl hV1
  · cases hOrig with
    | forward _ hBr hDiff =>
      exact wave_boundary_strict_wave_forward_v2_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hBr hDiff hV2
    | absorb hLow _ =>
      have hWL : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level =
          (r.stateAt k (.inl i)).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run k i (sleeping_core_invariant.stateAt run k i hAsl))
      exact wave_boundary_strict_wave_absorb_v2_impossible run distinct onePort hka hEarlier forestA
        evK headK hSrc hLow (by rwa [hWL] at hV2)
    | announce hReady hMk =>
      exact wave_boundary_strict_wave_announce_v2_impossible run hka hEarlier evK headK hSrc
        (InitiateOrigin.announce hReady hMk) hReady hMk hV2
  · exact wave_boundary_strict_wave_v3_impossible run distinct onePort hka hEarlier forestA
      evK headK hSrc hOrig hNe hSameTgt hPendA

/-- Master Wave-Boundary Failure Reduction V6: eliminates Component 7
(`StrictInitiateWave`) losslessly from `first_wave_boundary_failure_v5`,
leaving only 3 residual arms: Component 3 (`staging`), Component 5 (`origins`
Case 2), and Component 6 (`quietWave`). -/
theorem first_wave_boundary_failure_v6 [Fintype Node]
    (run : r.IsExecution (network W.toLinks)) {n T}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (fails : ¬ WaveBoundaryCertificate W r n) :
    ∃ a, 0 < a ∧ a ≤ n ∧
      (∀ b < a, WaveBoundaryCertificate W r b) ∧
      BranchGraph W (r.stateAt a) ≤ T ∧
      ((∃ e' tag', FreshConnectStaging W r e' tag' a ∧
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
                        ¬ (CompletedJoinGraph W r a).Reachable (W.source e') (W.source p))))))) ∨
        (∃ i, ∃ debit : ReportDebitOccurrence W.toLinks r i a, ∃ epoch : DebitRequestEpoch debit,
          let cut := (CompletedJoinGraph W r a).deleteEdges {s(W.source debit.port, W.target debit.port)}
          ∃ a0 < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a0 epoch.level ∧
            ∃ q, W.source q = i ∧ q ≠ debit.port ∧
              ∃ replacement : ParentInstallation W.toLinks r a q,
                cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
                epoch.requestSend < replacement.installation) ∨
        (∃ i p l f u tail,
          r.events.get? a = some (.internal i (), u) ∧
          (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail ∧
          (r.stateAt a (.inl i)).phase = .searching ∧
          ((r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) ∧
          ∃ root stage, stage < a ∧
            ∃ abs : SettledAbsorption W.toLinks r root stage l f,
              0 < abs.incomingLevel ∧
              ∃ j_c < abs.connectSend,
                (r.stateAt j_c (.inl (W.target root))).bestHop = some (W.reverse root) ∧
                ¬ HasBranch (r.stateAt j_c) (W.target root) (W.reverse root) ∧
                ∃ root_w k_w, k_w ≤ j_c ∧ WinningParentReportAt r root_w k_w ∧
                  (BranchGraph W (r.stateAt j_c)).Reachable root_w (W.target root))) := by
  obtain ⟨a, haPos, haLe, hEarlier, hSubT, hArms⟩ :=
    first_wave_boundary_failure_v5 run minimum distinct onePort fails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hSubT
  refine ⟨a, haPos, haLe, hEarlier, hSubT, ?_⟩
  rcases hArms with hC3 | hC5 | hC6 | ⟨k, hka, i, t, p, m, tail, evK, headK, e, l, f, mode, hSrc, hOrig, _, hViol⟩
  · exact Or.inl hC3
  · exact Or.inr (Or.inl hC5)
  · exact Or.inr (Or.inr hC6)
  · exact (wave_boundary_strict_wave_impossible run distinct onePort hka hEarlier forestA
      evK headK hSrc hOrig hViol).elim


end DistributedAlgorithms.GHS.Protocol

