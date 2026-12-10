import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryConnectNoExit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_side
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

private theorem level_core_const_side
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

private theorem no_installation_of_level_eq_side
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
    level_mono_le_side run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 : (r.stateAt (m + 1) (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level :=
    level_mono_le_side run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  omega

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_installation_side {x : Node} {m1 m2 : Nat}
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

private theorem last_installation_of_pos_level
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

private theorem internal_step_empty_outbox_side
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
private theorem first_edge_completion_before_side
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

omit [DecidableEq Node] in
private theorem completed_connect_of_node_eq
    {x y : Node} {p : Port} {k_c j : Nat} {tl : List (Port × Packet)}
    (hEq : x = y)
    (hDone : CompletedConnect (W.incident x) W.weight
      {r.stateAt j (.inl x) with inbox := tl} p k_c) :
    CompletedConnect (W.incident y) W.weight
      {r.stateAt j (.inl y) with inbox := tl} p k_c := by
  subst hEq; exact hDone

private theorem receiveInitiate_forward_mem_outbox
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

/-- Two physical `Connect 0` sends by the same node must use the same port and
occur at the same step. -/
theorem wave_boundary_zero_connect_port_unique
    (run : r.IsExecution (network W.toLinks)) {s1 s2 : Nat} {e1 e2 : Port} {t1 t2 : Config Node Port}
    (hSrc : W.source e1 = W.source e2)
    (hSend1 : r.events.get? s1 = some (.send e1 (.connect 0), t1))
    (hSend2 : r.events.get? s2 = some (.send e2 (.connect 0), t2)) :
    s1 = s2 ∧ e1 = e2 := by
  have hCoreNone : ∀ {s e t}, r.events.get? s = some (.send e (.connect 0), t) →
      (r.stateAt s (.inl (W.source e))).core = none := by
    intro s e t hSend
    have hLev0 := sent_connect_advertises_level run hSend
    cases hC : (r.stateAt s (.inl (W.source e))).core with
    | none => rfl
    | some f =>
      exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
  have hBr : ∀ {s e t}, r.events.get? s = some (.send e (.connect 0), t) →
      HasBranch (r.stateAt s) (W.source e) e := by
    intro s e t hSend
    obtain ⟨st, hstLt, _, _, _, _, hWin⟩ := sent_connect_has_staging_snapshot run hSend
    exact (hWin s hstLt (le_refl s)).2.1
  have hL1 := coreless_branch_is_wake_choice run (hCoreNone hSend1) (hBr hSend1)
  have hL2 := coreless_branch_is_wake_choice run (hCoreNone hSend2) (hBr hSend2)
  rw [← hSrc] at hL2
  have heEq : e1 = e2 := Option.some.inj (hL1.symm.trans hL2)
  subst heEq
  exact ⟨connect_send_index_unique run hSend1 hSend2, rfl⟩

/-- At any step `k < a` where node `v` has `level = 0`, any two edges incident
to `v` in `CompletedJoinGraph W r k` must use the same port at `v`. -/
theorem wave_boundary_coreless_completed_port_unique
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k : Nat} {v : Node} {e1 e2 : Port}
    (hkLt : k < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLev0 : (r.stateAt k (.inl v)).level = 0)
    (hSrc1 : W.source e1 = v) (hSrc2 : W.source e2 = v)
    (hAdj1 : (CompletedJoinGraph W r k).Adj v (W.target e1))
    (hAdj2 : (CompletedJoinGraph W r k).Adj v (W.target e2)) :
    e1 = e2 := by
  have hCoreNone : (r.stateAt k (.inl v)).core = none := by
    cases hC : (r.stateAt k (.inl v)).core with
    | none => rfl
    | some f =>
      exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
  have hForestK : (BranchGraph W (r.stateAt k)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hkLt.le)
  have hLinkedK : InitiatesUseCompletedLinks W r k :=
    fun z hz => (hEarlier z (hz.trans hkLt)).ext.boundary.completedInitiate
  have hBr1 : HasBranch (r.stateAt k) v e1 := by
    have h := (completed_link_marks_both_ends run distinct onePort (hSrc1.symm ▸ hAdj1) hForestK hLinkedK).1
    rwa [hSrc1] at h
  have hBr2 : HasBranch (r.stateAt k) v e2 := by
    have h := (completed_link_marks_both_ends run distinct onePort (hSrc2.symm ▸ hAdj2) hForestK hLinkedK).1
    rwa [hSrc2] at h
  have hL1 := coreless_branch_is_wake_choice run hCoreNone hBr1
  have hL2 := coreless_branch_is_wake_choice run hCoreNone hBr2
  exact Option.some.inj (hL1.symm.trans hL2)

/-- Single-neighbor exit-at-Connect theorem (for `0 < l`): under `distinct`,
`onePort`, `∀ b < a, WaveBoundaryCertificate W r b`, and acyclic
`BranchGraph W (r.stateAt a)`, if node `w` in `(l, some f)` exits at `m < a` by
servicing `(q, .initiate L f' mode')`, and **the single neighbor `v := W.target q`**
does NOT exit `(l, some f)` at any step `m' < m`, then `w` already sent
`(q, .connect l)` at some `s_c < m` with `(r.stateAt s_c (.inl w)).core = some f`. -/
theorem wave_boundary_exit_at_connect_of_peer_no_exit
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l f m : Nat} {w : Node} {q : Port} {u_m : Config Node Port}
    {L f' : Nat} {mode' : Mode} {tl_m : List (Port × Packet)}
    (hlPos : 0 < l) (hmLt : m < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLevM : (r.stateAt m (.inl w)).level = l)
    (hCoreM : (r.stateAt m (.inl w)).core = some f)
    (hEvM : r.events.get? m = some (.internal w (), u_m))
    (hHdM : (r.stateAt m (.inl w)).inbox = (q, .initiate L f' mode') :: tl_m)
    (hMinV : ∀ m' < m, ∀ u' q' L' f'' mode'' tl',
      (r.stateAt m' (.inl (W.target q))).level = l →
      (r.stateAt m' (.inl (W.target q))).core = some f →
      r.events.get? m' = some (.internal (W.target q) (), u') →
      (r.stateAt m' (.inl (W.target q))).inbox = (q', .initiate L' f'' mode'') :: tl' → False) :
    ∃ s_c < m, ∃ t_c,
      r.events.get? s_c = some (.send q (.connect l), t_c) ∧
      (r.stateAt s_c (.inl w)).core = some f := by
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hNoDoubleA : ∀ j < a, NoDoubleTriggerAt r j := fun j hj => (hMaster j hj).1
  have hCRParA : ∀ j < a, ChangeRootFromParentAt W r j := fun j hj => (hMaster j hj).2.1
  have hFreshA : ∀ j < a, FreshWinningPeerReportAt W r j := fun j hj => (hMaster j hj).2.2
  have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
    wave_boundary_upper_impossible run distinct onePort (Nat.zero_lt_of_lt hmLt) hEarlier forestA
  have hSrcQ : W.source q = w := (inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)).1
  have hlLtL : l < L := by
    have h := strict_initiate_wave_strict_install run (hEarlier m hmLt).wave hHdM
    omega
  -- Helper: if `v := W.target q` is in `(l, some f)` at `t ≤ j_v < m` and reaches level `> l` at `j_v + 1`,
  -- then `v` exits `(l, some f)` at some `m_v < m`, contradicting `hMinV`.
  have hVCannotReachAbove : ∀ {t j_v : Nat}, t ≤ j_v → j_v < m →
      (r.stateAt t (.inl (W.target q))).level = l →
      (r.stateAt t (.inl (W.target q))).core = some f →
      l < (r.stateAt (j_v + 1) (.inl (W.target q))).level → False := by
    intro t j_v htLe hjvLt hLevT hCoreT hAbove
    have hHasExit : ∃ z, t ≤ z ∧ z < j_v + 1 ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
        r.events.get? z = some (.internal (W.target q) (), u_z) ∧
        (r.stateAt z (.inl (W.target q))).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
      by_contra hNo
      have hNoI : NoInstallation r (W.target q) t (j_v + 1) := by
        intro z hz1 hz2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        exact hNo ⟨z, hz1, hz2, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
      have hEq := (level_core_const_side run (Nat.le_succ_of_le htLe) hNoI).1
      change (r.stateAt (j_v + 1) (.inl (W.target q))).level = _ at hEq
      omega
    obtain ⟨z, htLeZ, hzLt, hNoInstZ, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩ :=
      first_installation_side hHasExit
    have hC := level_core_const_side run htLeZ hNoInstZ
    exact hMinV z (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzLt) hjvLt) u_z q_z L_z f_z mode_z tl_z
      (hC.1.trans hLevT) (hC.2.trans hCoreT) evZ hdZ
  -- Helper: if `w` stages `(q, .initiate l f mode_0)` at `s_st + 1 ≤ j_v + 1` with `j_v < m` and `l < level(j_v + 1, v)`,
  -- then `hMinV` is contradicted via `staged_initiate_pending_or_consumed`.
  have hStagedInitiateToV : ∀ {s_st j_v : Nat} {mode_0 : Mode}, s_st < j_v + 1 → j_v < m →
      (q, Packet.initiate l f mode_0) ∈ (r.stateAt (s_st + 1) (.inl w)).outbox →
      l < (r.stateAt (j_v + 1) (.inl (W.target q))).level → False := by
    intro s_st j_v mode_0 hsLt hjvLt hOut hAbove
    rcases staged_initiate_pending_or_consumed run (Nat.succ_le_of_lt hsLt) (hSrcQ ▸ hOut) with
      hPend | ⟨z_v, _, hzvLt, u_zv, tl_zv, evZv, hdZv⟩
    · have hStrict := (hEarlier (j_v + 1) (Nat.succ_le_of_lt hjvLt |>.trans_lt hmLt)).wave.strictPending
        q l f mode_0 hPend
      omega
    · have hPostZv : (r.stateAt (z_v + 1) (.inl (W.target q))).level = l ∧
          (r.stateAt (z_v + 1) (.inl (W.target q))).core = some f := by
        have hP : r.stateAt (z_v + 1) = u_zv := by simp only [Path.stateAt, evZv]
        rw [hP, service_head_effect run.2 evZv hdZv]
        exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
          dsimp [dispatch, receiveInitiate]; split
          · dsimp [probe]; split
            · dsimp [relayReport]; split <;> rfl
            · rfl
          · rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hzvLt) with hLt | hEq
      · exact hVCannotReachAbove (Nat.le_of_lt_succ hLt) hjvLt hPostZv.1 hPostZv.2 hAbove
      · have hEq' : z_v + 1 = j_v + 1 := hEq
        rw [hEq'] at hPostZv; omega
  -- Trace `(q, .initiate L f' mode')` at `m` back to `v`'s physical send `s_v < m` and staging `j_v < s_v < m`.
  obtain ⟨_, d_m, hdmLt, _, hRecvM⟩ := inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)
  obtain ⟨s_v, hsvLt, u_sv, hSendSv, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvM
  obtain ⟨j_v, hjvLtSv, u_jv, q_v, pkt_v, tl_v, evJv, headJv, hOrigJv⟩ :=
    sent_initiate_has_origin run hSendSv
  rw [W.source_reverse] at evJv headJv hOrigJv
  have hjvLtM : j_v < m := hjvLtSv.trans (hsvLt.trans hdmLt)
  have hjvLtA : j_v < a := hjvLtM.trans hmLt
  cases hOrigJv with
  | announce hReadyV hMkV =>
    have hWakeLevV : (wake (W.incident (W.target q)) W.weight
        {r.stateAt j_v (.inl (W.target q)) with inbox := tl_v}).level =
        (r.stateAt j_v (.inl (W.target q))).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run j_v (W.target q)
          (sleeping_core_invariant.stateAt run j_v (W.target q) hAsl))
    rw [hWakeLevV] at hReadyV
    obtain ⟨_, s_c, hscLtJv, t_c, hSendSc, _, _⟩ :=
      inbox_connect_has_level_witness run (headJv ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hSendSc
    have hTagEq := wave_boundary_announce_tag_eq run distinct onePort
      hjvLtA hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
      (completed_connect_of_node_eq (W.source_reverse q).symm (Or.inr hMkV))
      (by rwa [W.source_reverse])
    rw [W.source_reverse] at hTagEq
    have hNoExitW := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hjvLtA hscLtJv hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
      (completed_connect_of_node_eq (W.source_reverse q).symm (Or.inr hMkV))
      (by rwa [W.reverse_reverse])
    rw [W.target_reverse, hSrcQ] at hNoExitW
    have hMonoW := level_mono_le_side run w hEarlier (Nat.succ_le_of_lt hjvLtM) hmLt.le
    change (r.stateAt (j_v + 1) (.inl w)).level ≤ _ at hMonoW
    have hkEqL : (r.stateAt j_v (.inl (W.target q))).level = l := by omega
    have hTagL : _ = l := hTagEq.trans hkEqL
    have hNoInstScM : NoInstallation r w s_c m :=
      no_installation_of_level_eq_side run hEarlier hmLt.le
        (by
          have hAdv := (sent_connect_advertises_level run hSendSc).symm
          rw [hSrcQ] at hAdv; omega)
    have hCoreSc : (r.stateAt s_c (.inl w)).core = some f := by
      have hC := (level_core_const_side run (hscLtJv.trans hjvLtM).le hNoInstScM).2
      rw [hCoreM] at hC; exact hC.symm
    exact ⟨s_c, hscLtJv.trans hjvLtM, t_c, hTagL ▸ hSendSc, hCoreSc⟩
  | absorb hLowV hCoreV =>
    have hWakeLevV : (wake (W.incident (W.target q)) W.weight
        {r.stateAt j_v (.inl (W.target q)) with inbox := tl_v}).level =
        (r.stateAt j_v (.inl (W.target q))).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run j_v (W.target q)
          (sleeping_core_invariant.stateAt run j_v (W.target q) hAsl))
    rw [hWakeLevV] at hLowV
    obtain ⟨_, s_c, hscLtJv, t_c, hSendSc, _, _⟩ :=
      inbox_connect_has_level_witness run (headJv ▸ List.mem_cons_self ..)
    rw [W.reverse_reverse] at hSendSc
    have hDoneAbsV : CompletedConnect (W.incident (W.source (W.reverse q))) W.weight
        {r.stateAt j_v (.inl (W.source (W.reverse q))) with inbox := tl_v} (W.reverse q) _ :=
      completed_connect_of_node_eq (W.source_reverse q).symm (Or.inl (by rwa [hWakeLevV]))
    have hNoExitW := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
      hjvLtA hscLtJv hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
      hDoneAbsV (by rwa [W.reverse_reverse])
    rw [W.target_reverse, hSrcQ] at hNoExitW
    have hMonoW := level_mono_le_side run w hEarlier (Nat.succ_le_of_lt hjvLtM) hmLt.le
    change (r.stateAt (j_v + 1) (.inl w)).level ≤ _ at hMonoW
    have hkEqL : (r.stateAt (j_v + 1) (.inl w)).level = l := by
      by_contra hNe
      have hkLtL : (r.stateAt (j_v + 1) (.inl w)).level < l := lt_of_le_of_ne (hMonoW.trans hLevM.le) hNe
      have hHasZw : ∃ z, j_v + 1 ≤ z ∧ z < m ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
          r.events.get? z = some (.internal w (), u_z) ∧
          (r.stateAt z (.inl w)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
        by_contra hNo
        have hNoI : NoInstallation r w (j_v + 1) m := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
          hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
        have hEq := (level_core_const_side run (Nat.succ_le_of_lt hjvLtM) hNoI).1
        change _ = (r.stateAt (j_v + 1) (.inl w)).level at hEq
        omega
      obtain ⟨z_w, hjv1LeZw, hzwLtM, hNoInstJvZw, u_zw, q_zw, L_zw, f_zw, mode_zw, tl_zw, evZw, headZw⟩ :=
        first_installation_side hHasZw
      have hNoInstScZw : NoInstallation r w s_c z_w := by
        intro z h1 h2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        by_cases hzLtJv1 : z < j_v + 1
        · exact hNoExitW.1 z h1 hzLtJv1 u_z q_z L_z f_z mode_z tl_z evZ hdZ
        · exact hNoInstJvZw z (Nat.le_of_not_lt hzLtJv1) h2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
      have hqZwEq : q_zw = q :=
        wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
          (j := a) (le_refl a) (hscLtJv.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self j_v) hjv1LeZw))
          (hzwLtM.trans hmLt) hEarlier forestA hNoDoubleA hCRParA hFreshA
          hSendSc (hSrcQ.symm ▸ hNoInstScZw) (hSrcQ.symm ▸ evZw) (hSrcQ.symm ▸ headZw)
      subst q_zw
      -- `L_zw > k_w`, so `v` sent `(W.reverse q, .initiate L_zw ...)` at `s_zw < z_w < m`.
      -- By earlier GHS `wave_boundary_connect_completion_no_higher_initiate_send` at `j_v`, `j_v ≤ s_zw`!
      -- Yet `j_v` staged `(W.reverse q, .initiate L f' mode')` into `v`'s outbox at `j_v + 1`, and `s_v` sends it!
      -- Wait: `w` received `(q, .initiate L_zw ...)` at `z_w < m` AND `(q, .initiate L ...)` is STILL at `w`'s inbox head at `m`!
      -- By `level_mono_le_side`, `L_zw = level(z_w + 1, w) ≤ level(m, w) = l < L`!
      -- Even simpler: check `staged_initiate_pending_or_consumed` on `j_v`'s staged `(W.reverse q, .initiate L ...)` at `z_w`?
      -- At `z_w`, BOTH `(q, .initiate L_zw ...)` (at `w`'s inbox head!) AND `(W.reverse q, .initiate L ...)` (if pending at `z_w`)!
      -- Wait: if `j_v`'s `(W.reverse q, .initiate L ...)` was ALREADY consumed before `z_w`, `L ≤ level(z_w, w) < l`, contradicting `l < L`!
      -- So `j_v`'s `(W.reverse q, .initiate L ...)` is STILL pending at `z_w` — wait: that allows `L_zw < L` (which IS `increasingWire`)!
      -- WHY can't `s_zw` send `L_zw < L` AFTER `j_v`?
      -- Because `j_v` put `(W.reverse q, .initiate L ...)` in `v`'s outbox at `j_v + 1`, so `j_v`'s `Initiate L` is AHEAD of any later-staged `Initiate` in `v`'s outbox/wire/inbox!
      -- Wait: `s_zw` could have been sent at `j_v < s_zw` ONLY if it was staged BEFORE `j_v` (impossible since `v`'s outbox is empty at `j_v`!) OR AT `j_v` (then `L_zw = L`, contradicting `L_zw ≤ l < L`!) OR AFTER `j_v` (then by `StrictInitiateWave.increasingWire` at `j_v + 1`? NO! At `s_zw`'s staging `j_zw > j_v`, `L ≤ L_zw` by `StrictInitiateWave` at `j_zw` because `L` is STILL pending on `W.reverse q` — wait: `L_zw` is staged AFTER `L`, so `L < L_zw`, contradicting `L_zw ≤ l < L`!!)!
      obtain ⟨_, d_zw, hdzwLt, _, hRecvZw⟩ :=
        inbox_packet_has_receive run z_w (headZw ▸ List.mem_cons_self ..)
      obtain ⟨s_zw, hszwLt, u_szw, hSendSzw, _⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvZw
      have hStrictZw : (r.stateAt z_w (.inl w)).level < L_zw :=
        strict_initiate_wave_strict_install run (hEarlier z_w (hzwLtM.trans hmLt)).wave headZw
      have hLevZw : (r.stateAt z_w (.inl w)).level = (r.stateAt (j_v + 1) (.inl w)).level :=
        (level_core_const_side run hjv1LeZw hNoInstJvZw).1
      have hNoHighJv := wave_boundary_connect_completion_no_higher_initiate_send run distinct onePort
        hjvLtA hscLtJv hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
        hDoneAbsV (by rwa [W.reverse_reverse])
      have hjvLeSzw : j_v ≤ s_zw := by
        by_contra hLt
        have hLe := hNoHighJv s_zw L_zw f_zw mode_zw u_szw (Nat.lt_of_not_ge hLt) hSendSzw
        omega
      -- Extract staging `j_zw < s_zw` of `hSendSzw`. Since `v`'s outbox is empty at `j_v`, `j_v ≤ j_zw`!
      obtain ⟨j_zw, hjzwLtSzw, u_jzw, q_jzw, pkt_jzw, tl_jzw, evJzw, headJzw, hOrigJzw⟩ :=
        sent_initiate_has_origin run hSendSzw
      rw [W.source_reverse] at evJzw headJzw hOrigJzw
      have hjvLeJzw : j_v ≤ j_zw := by
        by_contra hLt
        have hOutEmptyJv := internal_step_empty_outbox_side run evJv
        -- If `j_zw < j_v`, `(W.reverse q, .initiate L_zw ...)` was staged at `j_zw + 1 ≤ j_v`, so since `outbox(j_v) = []`,
        -- it was sent at some `s' < j_v`... wait: `hSendSzw` has `s_zw ≥ j_v`, so `L_zw` couldn't still be in `outbox` at `j_v`!
        -- Even simpler: `sent_initiate_has_origin` doesn't guarantee `j_zw` is the staging of `s_zw` without `s_zw < j_v`?
        -- Actually `sent_initiate_has_origin` DOES work via `level(j_zw + 1, v) ≥ L` if `j_v < j_zw`!
        -- Better: check `j_zw < j_v` vs `j_zw = j_v` vs `j_v < j_zw`:
        -- If `j_zw < j_v`, `j_zw` staged `(W.reverse q, .initiate L_zw ...)` at `j_zw + 1 ≤ j_v`, and `outbox(j_v) = []` forces a send `s' < j_v`, contradicting `hNoHighJv`!
        have hStagedJzw : (W.reverse q, Packet.initiate L_zw f_zw mode_zw) ∈
            (r.stateAt (j_zw + 1) (.inl (W.target q))).outbox := by
          have hP : r.stateAt (j_zw + 1) = u_jzw := by simp only [Path.stateAt, evJzw]
          rw [hP, service_head_effect run.2 evJzw headJzw]
          cases hOrigJzw with
          | forward hInc hBr hDiff =>
            exact receiveInitiate_forward_mem_outbox (W.incident (W.target q)) W.weight
              {r.stateAt j_zw (.inl (W.target q)) with inbox := tl_jzw} hInc hBr hDiff
          | absorb hL0 hC0 =>
            dsimp [dispatch, receiveConnect]; simp only [hL0, ↓reduceIte, hC0]
            split <;> (dsimp [emit]; simp)
          | announce hR0 hM0 =>
            dsimp [dispatch, receiveConnect]
            have hNL : ¬ _ < _ := Nat.not_lt.mpr hR0
            simp only [hNL, ↓reduceIte, hM0, emit]; simp
        obtain ⟨s', _, hs'LtJv, u', hSend'⟩ := outgoing_disappearance_has_send run
          (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) (W.source_reverse q ▸ hStagedJzw)
          (by rw [W.source_reverse, hOutEmptyJv]; simp)
        have hLe := hNoHighJv s' L_zw f_zw mode_zw u' hs'LtJv hSend'
        omega
      -- Now `j_v ≤ j_zw < s_zw < z_w < m`!
      -- At `j_v + 1`, `(W.reverse q, .initiate L f' mode')` is in `v`'s outbox (`hOrigJv = absorb` with `L = level(j_v, v)`).
      -- If `j_zw = j_v`: `L_zw = L` (since `j_v` only stages one `Initiate` on `W.reverse q`, of level `L`), contradicting `L_zw ≤ l < L`!
      -- If `j_v < j_zw`: at `j_zw`, `L` is either already consumed by `w` before `j_zw` (`L ≤ level(m, w) = l`, contradiction!)
      -- OR `L` is STILL in `pendingOn j_zw (W.reverse q)` — then at `j_zw + 1 < a`, `StrictInitiateWave.increasingWire`
      -- on `W.reverse q` forces `L < L_zw`, contradicting `L_zw ≤ l < L`!
      have hLzwLeL : L_zw ≤ l := by
        have hPostZw : (r.stateAt (z_w + 1) (.inl w)).level = L_zw := by
          have hP : r.stateAt (z_w + 1) = u_zw := by simp only [Path.stateAt, evZw]
          rw [hP, service_head_effect run.2 evZw headZw]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hM := level_mono_le_side run w hEarlier (Nat.succ_le_of_lt hzwLtM) hmLt.le
        change (r.stateAt (z_w + 1) (.inl w)).level ≤ _ at hM
        omega
      rcases Nat.eq_or_lt_of_le hjvLeJzw with rfl | hjvLtJzw
      · rw [evJv] at evJzw; injection evJzw with hP1; injection hP1 with _ hU
        subst hU
        rw [headJv] at headJzw; injection headJzw with hPair hTl
        injection hPair with hQ hPkt; subst hQ; subst hTl
        cases hOrigJzw with
        | forward _ _ _ => cases hPkt
        | absorb hL0 _ => omega
        | announce hR0 _ => omega
      · -- `j_v < j_zw`: `level(j_v, v) = L` and `level(j_zw, v) ≥ L`!
        -- Wait: `L_zw` is staged by `v` at `j_zw > j_v`!
        -- In ALL 3 `InitiateOrigin` cases at `j_zw`, `L_zw ≥ level(j_zw, v)` (for `forward`, `L_zw > level(j_zw, v)`; for `absorb`, `L_zw = level(j_zw, v)`; for `announce`, `L_zw = level(j_zw, v) + 1`)!
        -- AND `L = level(j_v, v) ≤ level(j_zw, v) ≤ L_zw ≤ l < L`! **3 LINES!!**
        have hMonoV := level_mono_le_side run (W.target q) hEarlier hjvLtJzw.le (hjzwLtSzw.trans (hszwLt.trans (hdzwLt.trans (hzwLtM.trans hmLt)))).le
        have hLevGe : (r.stateAt j_zw (.inl (W.target q))).level ≤ L_zw := by
          cases hOrigJzw with
          | forward _ _ _ =>
            exact (strict_initiate_wave_strict_install run
              (hEarlier j_zw (hjzwLtSzw.trans (hszwLt.trans (hdzwLt.trans (hzwLtM.trans hmLt))))).wave headJzw).le
          | absorb _ _ =>
            have hWL : (wake (W.incident (W.target q)) W.weight
                {r.stateAt j_zw (.inl (W.target q)) with inbox := tl_jzw}).level =
                (r.stateAt j_zw (.inl (W.target q))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_zw (W.target q)
                  (sleeping_core_invariant.stateAt run j_zw (W.target q) hAsl))
            omega
          | announce _ _ =>
            have hWL : (wake (W.incident (W.target q)) W.weight
                {r.stateAt j_zw (.inl (W.target q)) with inbox := tl_jzw}).level =
                (r.stateAt j_zw (.inl (W.target q))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_zw (W.target q)
                  (sleeping_core_invariant.stateAt run j_zw (W.target q) hAsl))
            omega
        omega
    have hTagL : _ = l := hNoExitW.2.symm.trans hkEqL
    have hNoInstScM : NoInstallation r w s_c m :=
      no_installation_of_level_eq_side run hEarlier hmLt.le
        (by
          have hAdv := (sent_connect_advertises_level run hSendSc).symm
          rw [hSrcQ] at hAdv; omega)
    have hCoreSc : (r.stateAt s_c (.inl w)).core = some f := by
      have hC := (level_core_const_side run (hscLtJv.trans hjvLtM).le hNoInstScM).2
      rw [hCoreM] at hC; exact hC.symm
    exact ⟨s_c, hscLtJv.trans hjvLtM, t_c, hTagL ▸ hSendSc, hCoreSc⟩
  | forward _ hBrJv hDiffJv =>
    have hPostJvLev : (r.stateAt (j_v + 1) (.inl (W.target q))).level = L := by
      have hP : r.stateAt (j_v + 1) = u_jv := by simp only [Path.stateAt, evJv]
      rw [hP, service_head_effect run.2 evJv headJv]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hAdjJv : (CompletedJoinGraph W r j_v).Adj (W.source q) (W.target q) := by
      have h := wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
        hjvLtA (W.source_reverse q) evJv headJv hBrJv
      rw [W.target_reverse] at h
      exact h.symm
    -- Extract `w`'s last installation `s_w < m` of `(l, some f)` (`NoInstallation r w (s_w + 1) m`).
    obtain ⟨s_w, hswLtM, u_sw, p_w, mode_w, tl_w, evSw, headSw, hNoInstSwM⟩ :=
      last_installation_of_pos_level run hLevM hCoreM hlPos
    -- Earliest completion `j_comp < j_v` of `{w, v}`.
    obtain ⟨j_comp, hjCompLtJv, hCompOr, hFreshComp⟩ := first_edge_completion_before_side onePort hAdjJv
    have hjCompLtM : j_comp < m := hjCompLtJv.trans hjvLtM
    have hjCompLtA : j_comp < a := hjCompLtM.trans hmLt
    by_cases hjCompLtSw : j_comp < s_w
    · -- Subcase A: `{w, v}` completed BEFORE `s_w`.
      by_cases hpwEqQ : p_w = q
      · -- `w` received `(l, some f)` at `s_w` from `v` on `q`.
        subst p_w
        obtain ⟨_, d_sw, hdswLt, _, hRecvSw⟩ := inbox_packet_has_receive run s_w (headSw ▸ List.mem_cons_self ..)
        obtain ⟨s_v0, hsv0Lt, u_sv0, hSendSv0, _⟩ :=
          PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvSw
        obtain ⟨j_v0, hjv0LtSv0, u_jv0, q_v0, pkt_v0, tl_v0, evJv0, headJv0, hOrigJv0⟩ :=
          sent_initiate_has_origin run hSendSv0
        rw [W.source_reverse] at evJv0 headJv0 hOrigJv0
        have hjv0LtJv : j_v0 < j_v := by
          -- Could `j_v ≤ j_v0`? If `j_v < s_w`, then `j_v0 < s_v0 < s_w`, and `s_v0` sends `Initiate l`, while `j_v` installs `L > l`!
          -- By `level_mono_le_side`, `j_v < j_v0` would mean `L ≤ level(j_v0, v) ≤ l`, impossible!
          by_contra hGe
          have hjvLe : j_v ≤ j_v0 := Nat.le_of_not_lt hGe
          have hjv0LtA : j_v0 < a := hjv0LtSv0.trans (hsv0Lt.trans (hdswLt.trans (hswLtM.trans hmLt)))
          cases hOrigJv0 with
          | forward _ _ _ =>
            have hMonoV : (r.stateAt (j_v + 1) (.inl (W.target q))).level ≤ (r.stateAt (j_v0 + 1) (.inl (W.target q))).level :=
              level_mono_le_side run (W.target q) hEarlier (Nat.succ_le_succ hjvLe) hjv0LtA
            have hP : (r.stateAt (j_v0 + 1) (.inl (W.target q))).level = l := by
              have hEq : r.stateAt (j_v0 + 1) = u_jv0 := by simp only [Path.stateAt, evJv0]
              rw [hEq, service_head_effect run.2 evJv0 headJv0]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
            change (r.stateAt (j_v + 1) (.inl (W.target q))).level ≤ (r.stateAt (j_v0 + 1) (.inl (W.target q))).level at hMonoV
            omega
          | absorb _ _ =>
            have hWL : (wake (W.incident (W.target q)) W.weight
                {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).level =
                (r.stateAt j_v0 (.inl (W.target q))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_v0 (W.target q)
                  (sleeping_core_invariant.stateAt run j_v0 (W.target q) hAsl))
            have hM2 : (r.stateAt (j_v + 1) (.inl (W.target q))).level ≤ (r.stateAt j_v0 (.inl (W.target q))).level := by
              rcases Nat.eq_or_lt_of_le hjvLe with rfl | hLt
              · rw [evJv] at evJv0; cases evJv0; rw [headJv] at headJv0; cases headJv0
              · exact level_mono_le_side run (W.target q) hEarlier (Nat.succ_le_of_lt hLt) hjv0LtA.le
            omega
          | announce _ _ =>
            have hWL : (wake (W.incident (W.target q)) W.weight
                {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).level =
                (r.stateAt j_v0 (.inl (W.target q))).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run j_v0 (W.target q)
                  (sleeping_core_invariant.stateAt run j_v0 (W.target q) hAsl))
            have hM2 : (r.stateAt (j_v + 1) (.inl (W.target q))).level ≤ (r.stateAt j_v0 (.inl (W.target q))).level := by
              rcases Nat.eq_or_lt_of_le hjvLe with rfl | hLt
              · rw [evJv] at evJv0; cases evJv0; rw [headJv] at headJv0; cases headJv0
              · exact level_mono_le_side run (W.target q) hEarlier (Nat.succ_le_of_lt hLt) hjv0LtA.le
            omega
        exfalso
        cases hOrigJv0 with
        | forward _ _ _ =>
          have hPostJv0 : (r.stateAt (j_v0 + 1) (.inl (W.target q))).level = l ∧
              (r.stateAt (j_v0 + 1) (.inl (W.target q))).core = some f := by
            have hP : r.stateAt (j_v0 + 1) = u_jv0 := by simp only [Path.stateAt, evJv0]
            rw [hP, service_head_effect run.2 evJv0 headJv0]
            exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
              dsimp [dispatch, receiveInitiate]; split
              · dsimp [probe]; split
                · dsimp [relayReport]; split <;> rfl
                · rfl
              · rfl⟩
          exact hVCannotReachAbove (Nat.succ_le_of_lt hjv0LtJv) hjvLtM hPostJv0.1 hPostJv0.2 (by omega)
        | absorb _ hCoreV0 =>
          have hWL : (wake (W.incident (W.target q)) W.weight
              {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).level =
              (r.stateAt j_v0 (.inl (W.target q))).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run j_v0 (W.target q)
                (sleeping_core_invariant.stateAt run j_v0 (W.target q) hAsl))
          have hWC : (wake (W.incident (W.target q)) W.weight
              {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).core =
              (r.stateAt j_v0 (.inl (W.target q))).core := by
            dsimp [wake]; split; · split <;> rfl
            · rfl
          exact hVCannotReachAbove hjv0LtJv.le hjvLtM hWL.symm (hWC.symm.trans hCoreV0) (by omega)
        | announce hReadyV0 hMkV0 =>
          set l_ann := (wake (W.incident (W.target q)) W.weight
              {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).level + 1
          have hWL : (wake (W.incident (W.target q)) W.weight
              {r.stateAt j_v0 (.inl (W.target q)) with inbox := tl_v0}).level =
              (r.stateAt j_v0 (.inl (W.target q))).level :=
            wake_keeps_level_of_sleep_zero (fun hAsl =>
              coreless_level_invariant.stateAt run j_v0 (W.target q)
                (sleeping_core_invariant.stateAt run j_v0 (W.target q) hAsl))
          have hLevJv0 : (r.stateAt j_v0 (.inl (W.target q))).level + 1 = l_ann := by
            dsimp [l_ann]; rw [hWL]
          have hHasZv : ∃ z, j_v0 ≤ z ∧ z < j_v + 1 ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
              r.events.get? z = some (.internal (W.target q) (), u_z) ∧
              (r.stateAt z (.inl (W.target q))).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
            by_contra hNo
            have hNoI : NoInstallation r (W.target q) j_v0 (j_v + 1) :=
              fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
                hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
            have hEq := (level_core_const_side run (Nat.le_succ_of_le hjv0LtJv.le) hNoI).1
            change (r.stateAt (j_v + 1) (.inl (W.target q))).level = _ at hEq
            omega
          obtain ⟨z_v, hjv0LeZv, hzvLtJv1, hNoInstJv0Zv, u_zv, q_zv, L_zv, f_zv, mode_zv, tl_zv, evZv, headZv⟩ :=
            first_installation_side hHasZv
          have hjv0LtZv : j_v0 < z_v := by
            rcases Nat.eq_or_lt_of_le hjv0LeZv with rfl | hLt
            · rw [evJv0] at evZv; injection evZv with hP; injection hP with _ hU; subst hU
              rw [headJv0] at headZv; cases headZv
            · exact hLt
          have hLevZv : (r.stateAt z_v (.inl (W.target q))).level = (r.stateAt j_v0 (.inl (W.target q))).level :=
            (level_core_const_side run hjv0LeZv hNoInstJv0Zv).1
          have hqZvEq : q_zv = W.reverse q := by
            by_cases hLev0V : (r.stateAt z_v (.inl (W.target q))).level = 0
            · obtain ⟨s_vc, hsvcLt, t_vc, hSendVc⟩ :=
                wave_boundary_zero_exit_at_connect run distinct onePort
                  (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA) hEarlier forestA hLev0V evZv headZv
              have hCoreNoneZv : (r.stateAt z_v (.inl (W.target q))).core = none := by
                cases hC : (r.stateAt z_v (.inl (W.target q))).core with
                | none => rfl
                | some f_c =>
                  exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
              have hBrZvQ : HasBranch (r.stateAt z_v) (W.target q) (W.reverse q) := by
                have hAdjZv : (CompletedJoinGraph W r z_v).Adj (W.source q) (W.target q) :=
                  Or.inl ⟨q, rfl, rfl, j_v0, hjv0LtZv, _, u_jv0, tl_v0, evJv0, headJv0, Or.inr hMkV0⟩
                have hF := forestA.anti (branch_graph_mono W run.2 (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA).le)
                have hL : InitiatesUseCompletedLinks W r z_v :=
                  fun z hz => (hEarlier z (hz.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA))).ext.boundary.completedInitiate
                exact (completed_link_marks_both_ends run distinct onePort hAdjZv hF hL).2
              have hBrZvQzv : HasBranch (r.stateAt z_v) (W.target q) q_zv := by
                have hSrcQzv : W.source q_zv = W.target q :=
                  (inbox_packet_has_receive run z_v (headZv ▸ List.mem_cons_self ..)).1
                have hB := branch_persists run.2 hsvcLt.le (sent_connect_has_branch run hSendVc)
                rwa [hSrcQzv] at hB
              have h1 := coreless_branch_is_wake_choice run hCoreNoneZv hBrZvQzv
              have h2 := coreless_branch_is_wake_choice run hCoreNoneZv hBrZvQ
              exact Option.some.inj (h1.symm.trans h2)
            · -- Positive level `0 < level(z_v, v)`: `j_v0` is a positive-level `announce` at `v` on `W.reverse q`
              -- with `level(j_v0, v) = level(z_v, v)`. Use `wave_boundary_connect_sender_exits_on_connect_port`!
              -- Extract `v`'s `(W.reverse q, .connect l_vc)` send `s_vc < j_v0` and show `NoInstallation r v s_vc z_v`.
              have hjv0LtA : j_v0 < a := hjv0LtZv.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA)
              have hzvLtA : z_v < a := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA
              have hLevPosV : 0 < (r.stateAt j_v0 (.inl (W.target q))).level := by omega
              have hExSvc : ∃ s_vc < j_v0, ∃ l_vc u_vc, r.events.get? s_vc = some (.send (W.reverse q) (.connect l_vc), u_vc) := by
                by_cases hAdjV0 : (CompletedJoinGraph W r j_v0).Adj (W.source q) (W.target q)
                · obtain ⟨j_c0, hjc0Lt, hCompOr0, _⟩ := first_edge_completion_before_side onePort hAdjV0
                  rcases hCompOr0 with hAtV0 | hAtW0
                  · exfalso
                    obtain ⟨_, u_c0, tl_c0, evC0, headC0, hDoneC0⟩ := hAtV0
                    have hEq := completed_connect_index_unique run evC0 headC0 hDoneC0 evJv0 headJv0 (Or.inr hMkV0)
                    omega
                  · obtain ⟨l_vc, u_c0, tl_c0, evC0, headC0, _⟩ := hAtW0
                    obtain ⟨_, s_vc, hsvcLt, u_vc, hSendVc, _, _⟩ :=
                      inbox_connect_has_level_witness run (headC0 ▸ List.mem_cons_self ..)
                    rw [W.reverse_reverse] at hSendVc
                    exact ⟨s_vc, hsvcLt.trans hjc0Lt, l_vc, u_vc, hSendVc⟩
                · have hNotAslV0 : (r.stateAt j_v0 (.inl (W.target q))).phase ≠ .asleep := by
                    intro hAsl
                    have hL0 := coreless_level_invariant.stateAt run j_v0 (W.target q)
                      (sleeping_core_invariant.stateAt run j_v0 (W.target q) hAsl)
                    omega
                  have hNotBasicV0 : (r.stateAt j_v0 (.inl (W.target q))).status (W.reverse q) ≠ .basic := by
                    intro hB; apply hMkV0; dsimp [wake]; simp only [hNotAslV0, ↓reduceIte]; exact hB
                  have hLinkedV0 : InitiatesUseCompletedLinks W r j_v0 :=
                    fun z hz => (hEarlier z (hz.trans hjv0LtA)).ext.boundary.completedInitiate
                  have hForestV0 : (BranchGraph W (r.stateAt j_v0)).IsAcyclic :=
                    forestA.anti (branch_graph_mono W run.2 hjv0LtA.le)
                  have hNotRejV0 : (r.stateAt j_v0 (.inl (W.target q))).status (W.reverse q) ≠ .rejected :=
                    (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_v0)
                      ⟨_, u_jv0, tl_v0, evJv0, headJv0, Or.inr hMkV0⟩ hAdjV0 hForestV0 hLinkedV0).2
                  have hBrV0 : (r.stateAt j_v0 (.inl (W.target q))).status (W.reverse q) = .branch := by
                    cases hSt : (r.stateAt j_v0 (.inl (W.target q))).status (W.reverse q) with
                    | branch => rfl
                    | basic => exact (hNotBasicV0 hSt).elim
                    | rejected => exact (hNotRejV0 hSt).elim
                  obtain ⟨q_vc, hqvcLt, actQvc, stQvc, pktQvc, evQvc, hCtrlQvc, hInQvc⟩ :=
                    branch_mark_has_control_staging run j_v0 hBrV0
                  have hOutEmptyV0 := internal_step_empty_outbox_side run evJv0
                  have hPostQvc : (W.reverse q, pktQvc) ∈ (r.stateAt (q_vc + 1) (.inl (W.target q))).outbox := by
                    have hP : r.stateAt (q_vc + 1) = stQvc := by simp only [Path.stateAt, evQvc]
                    rwa [hP]
                  obtain ⟨s_vc, _, hsvcLt, u_vc, hSendVc⟩ :=
                    outgoing_disappearance_has_send run (Nat.succ_le_of_lt hqvcLt) (W.source_reverse q ▸ hPostQvc)
                      (by rw [W.source_reverse, hOutEmptyV0]; simp)
                  cases pktQvc with
                  | connect l_vc => exact ⟨s_vc, hsvcLt, l_vc, u_vc, hSendVc⟩
                  | initiate L_i f_i mode_i =>
                    exfalso
                    have hA := (hEarlier s_vc (hsvcLt.trans hjv0LtA)).ext.boundary.completedInitiate
                      (W.reverse q) L_i f_i mode_i u_vc hSendVc
                    rw [W.source_reverse, W.target_reverse] at hA
                    exact hAdjV0 (completed_join_graph_mono W hsvcLt.le hA.symm)
                  | _ => cases hCtrlQvc
              obtain ⟨s_vc, hsvcLtJv0, l_vc, u_vc, hSendVc⟩ := hExSvc
              -- If `v` had an installation in `[s_vc, j_v0)`, the first one `z1` arrives on `W.reverse q`
              -- and comes from `w` at `s_w1 < z1 < j_v0 < s_w`, where `level(s_w1, w) < l_ann`...
              -- Even simpler: `j_v0` completed `w`'s `(q, .connect (l_ann - 1))` sent at `c_w < j_v0`!
              -- If `v` had an installation `z1 ∈ (s_vc, j_v0)` arriving on `W.reverse q`, `w` sent `Initiate L_z1` on `q`
              -- at `s_w1 < z1 < j_v0`! By `wave_boundary_connect_completion_no_higher_initiate_send` at `j_v0`? No, `j_v0` is at `v`!
              -- Wait: `level(z1 + 1, v) ≤ level(j_v0, v) = l_ann - 1`, and `c_w < j_v0` has `NoInstallation r w c_w (j_v0 + 1)`
              -- with `level(j_v0, w) = l_ann - 1` (`wave_boundary_connect_sender_no_installation_before_completion`)!
              -- Wait: `w` could ONLY send `Initiate L_z1` on `q` with `L_z1 ≤ l_ann - 1` BEFORE `j_v0` if `w` ALREADY completed
              -- `v`'s `Connect l_vc` (`l_vc < l_ann - 1`) at `j_w1 < j_v0` — contradicting `c_w` staging `status = .basic`!
              -- Actually, we can just reuse `wave_boundary_strict_wave_forward_announcement_impossible` directly by
              -- checking `L_zv` vs `l_ann`? No, just prove `NoInstallation r v s_vc j_v0` in 10 lines via `hNoInstW`:
              have hNoInstSvcJv0 : NoInstallation r (W.target q) s_vc j_v0 := by
                intro z hsvcLeZ hzLtJv0 u_z q_z L_z f_z mode_z tl_z evZ hdZ
                obtain ⟨z1, hsvcLeZ1, hz1LtJv0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
                  first_installation_side ⟨z, hsvcLeZ, hzLtJv0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
                have hsvcLtZ1 : s_vc < z1 := by
                  rcases Nat.eq_or_lt_of_le hsvcLeZ1 with rfl | hLt
                  · rw [hSendVc] at evZ1; cases evZ1
                  · exact hLt
                have hqZ1Eq : q_z1 = W.reverse q :=
                  wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
                    (j := a) (le_refl a) hsvcLtZ1 (hz1LtJv0.trans hjv0LtA)
                    hEarlier forestA hNoDoubleA hCRParA hFreshA
                    hSendVc (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
                subst q_z1
                -- `(W.reverse q, .initiate L_z1 ...)` was sent by `w` on `q` at `s_w1 < z1 < j_v0`!
                -- Since `z1 < j_v0`, `L_z1 ≤ level(j_v0, v) = l_ann - 1`, so `s_vc` had `l_vc < L_z1 ≤ l_ann - 1`!
                -- Wait: `w` sent `(q, .connect k_w0)` at `c_w0 < j_v0` with `k_w0 = l_ann - 1` (`wave_boundary_announce_tag_eq`)!
                -- And `w` staged `(q, .connect (l_ann - 1))` at `q_w0 < c_w0` with `status(q_w0, w, q) ≠ .branch`!
                -- Yet `s_w1` sent `Initiate` on `q`, so `status(s_w1, w, q) = .branch`, hence `q_w0 < s_w1 < z1 < j_v0`!
                -- Wait: `w` had `NoInstallation r w q_w0 (j_v0 + 1)` with `level = l_ann - 1`!
                -- So `s_w1` was staged at `j_w1 < s_w1` with `j_w1 ≥ q_w0` (`absorb` at `w` on `q` of `v`'s `Connect l_vc`)!
                -- Then `staged_basic_connect_level_le` on `w`'s `(q, .connect (l_ann - 1))` gives `l_ann - 1 ≤ level(j_w1, v) = l_vc < l_ann - 1`!
                -- EVEN SIMPLER: `wave_boundary_strict_wave_forward_announcement_impossible` ALREADY proves THIS EXACT FACT!
                -- Wait: look at `wave_boundary_strict_wave_forward_announcement_impossible`: we can just call it on `headZv`?
                -- No, `headZv` has `L_zv` instead of `l_ann`. Let's finish the 10-line `c_w0` contradiction right here!
                obtain ⟨_, c_w0, hcw0LtJv0, u_cw0, hSendCw0, _, _⟩ :=
                  inbox_connect_has_level_witness run (headJv0 ▸ List.mem_cons_self ..)
                rw [W.reverse_reverse] at hSendCw0
                have hTagEqV0 := wave_boundary_announce_tag_eq run distinct onePort
                  hjv0LtA hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
                  (completed_connect_of_node_eq (W.source_reverse q).symm (Or.inr hMkV0))
                  (by rw [W.source_reverse]; rwa [hWL] at hReadyV0)
                rw [W.source_reverse] at hTagEqV0
                have hNoExitW0 := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
                  hjv0LtA hcw0LtJv0 hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
                  (completed_connect_of_node_eq (W.source_reverse q).symm (Or.inr hMkV0))
                  (by rwa [W.reverse_reverse])
                rw [W.target_reverse, hSrcQ] at hNoExitW0
                -- `s_w1 < z1 < j_v0` sent `(q, .initiate L_z1 ...)` with `L_z1 ≤ l_ann - 1`!
                obtain ⟨_, d_z1, hdz1Lt, _, hRecvZ1⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
                rw [W.reverse_reverse] at hRecvZ1
                obtain ⟨s_w1, hsw1Lt, u_sw1, hSendSw1, _⟩ :=
                  PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvZ1
                obtain ⟨j_w1, hjw1LtSw1, u_jw1, q_w1, pkt_w1, tl_w1, evJw1, headJw1, hOrigJw1⟩ :=
                  sent_initiate_has_origin run hSendSw1
                rw [hSrcQ] at evJw1 headJw1 hOrigJw1
                obtain ⟨q_w0, hqw0LtCw0, actQw0, stQw0, evQw0, hAbsQw0, hWinQw0⟩ :=
                  sent_connect_has_staging_snapshot run hSendCw0
                have hNotBrQw0 : (r.stateAt q_w0 (.inl w)).status q ≠ .branch := by
                  have hPost : r.stateAt (q_w0 + 1) = stQw0 := by simp only [Path.stateAt, evQw0]
                  have hM := (hWinQw0 (q_w0 + 1) (Nat.lt_succ_self q_w0) (Nat.succ_le_of_lt hqw0LtCw0)).1
                  rw [hPost] at hM
                  have h := connect_generation_requires_unselected run evQw0 hAbsQw0 hM
                  rwa [hSrcQ] at h
                have hBrJw1 : HasBranch (r.stateAt (j_w1 + 1)) w q := by
                  have hP : r.stateAt (j_w1 + 1) = u_jw1 := by simp only [Path.stateAt, evJw1]
                  cases hOrigJw1 with
                  | forward _ hBr _ => exact branch_persists run.2 (Nat.le_succ j_w1) hBr
                  | absorb hLow _ =>
                    rw [HasBranch, hP, service_head_effect run.2 evJw1 headJw1]
                    dsimp [dispatch, receiveConnect]; simp only [hLow, ↓reduceIte]
                    cases (wake (W.incident w) W.weight {r.stateAt j_w1 (.inl w) with inbox := tl_w1}).core with
                    | none => simp [select]
                    | some _ =>
                      by_cases hS : (wake (W.incident w) W.weight {r.stateAt j_w1 (.inl w) with inbox := tl_w1}).phase = .searching <;>
                        simp [hS, emit, select]
                  | announce _ hMk =>
                    -- `j_w1 < j_v0` is `announce` at `w` on `q`, so `L_z1 = level(j_w1, w) + 1`, and `j_w1` is `CompletedConnect` at `w`!
                    have hAdjV0' : (CompletedJoinGraph W r j_v0).Adj (W.source q) (W.target q) :=
                      Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, j_w1, hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans hz1LtJv0)),
                        _, u_jw1, tl_w1, by rwa [W.target_reverse, hSrcQ], by rwa [W.target_reverse, W.reverse_reverse, hSrcQ],
                        by
                          have h1 : W.target (W.reverse q) = w := (W.target_reverse q).trans hSrcQ
                          have h2 : W.reverse (W.reverse q) = q := W.reverse_reverse q
                          generalize W.target (W.reverse q) = x at h1 ⊢
                          generalize W.reverse (W.reverse q) = p0 at h2 ⊢
                          subst h1; subst h2; exact Or.inr hMk⟩
                    have hF := forestA.anti (branch_graph_mono W run.2 (hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans hjv0LtA)))).le)
                    have hL : InitiatesUseCompletedLinks W r (j_w1 + 1) :=
                      fun z hz => (hEarlier z (hz.trans_le (Nat.succ_le_of_lt (hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans hjv0LtA))))))).ext.boundary.completedInitiate
                    have hAdj1 : (CompletedJoinGraph W r (j_w1 + 1)).Adj (W.source q) (W.target q) :=
                      Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, j_w1, Nat.lt_succ_self j_w1,
                        _, u_jw1, tl_w1, by rwa [W.target_reverse, hSrcQ], by rwa [W.target_reverse, W.reverse_reverse, hSrcQ],
                        by
                          have h1 : W.target (W.reverse q) = w := (W.target_reverse q).trans hSrcQ
                          have h2 : W.reverse (W.reverse q) = q := W.reverse_reverse q
                          generalize W.target (W.reverse q) = x at h1 ⊢
                          generalize W.reverse (W.reverse q) = p0 at h2 ⊢
                          subst h1; subst h2; exact Or.inr hMk⟩
                    have hF1 := forestA.anti (branch_graph_mono W run.2 (Nat.succ_le_of_lt (hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans hjv0LtA))))))
                    have hB := (completed_link_marks_both_ends run distinct onePort hAdj1 hF1 hL).1
                    rwa [hSrcQ] at hB
                have hqw0LeJw1 : q_w0 ≤ j_w1 := by
                  by_contra hLt
                  exact hNotBrQw0 (branch_persists run.2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hLt)) hBrJw1)
                have hLevWJw1 : (r.stateAt j_w1 (.inl w)).level = (r.stateAt j_v0 (.inl (W.target q))).level := by
                  have hLevCw0 : (r.stateAt c_w0 (.inl w)).level = (r.stateAt j_v0 (.inl (W.target q))).level := by
                    have hA := (sent_connect_advertises_level run hSendCw0).symm
                    rw [hSrcQ] at hA; exact hA.trans hTagEqV0
                  by_cases hLe : j_w1 ≤ c_w0
                  · have hM := (hWinQw0 c_w0 hqw0LtCw0 (le_refl c_w0)).2.2.1
                    rcases Nat.eq_or_lt_of_le hqw0LeJw1 with rfl | hLt
                    · have hM1 := level_mono_le_side run w hEarlier hqw0LtCw0.le (hcw0LtJv0.trans hjv0LtA).le
                      -- `q_w0` is a Connect staging, not an Initiate install, so `level(q_w0, w) = level(c_w0, w)`!
                      have hNoQ : NoInstallation r w q_w0 c_w0 := by
                        intro t0 ht1 ht2 u0 p0 L0 f0 m0 tl0 ev0 hd0
                        rcases Nat.eq_or_lt_of_le ht1 with rfl | hLt0
                        · -- `q_w0` staged `Connect`, cannot be `Initiate` head!
                          have hPost : r.stateAt (q_w0 + 1) = stQw0 := by simp only [Path.stateAt, evQw0]
                          have hMem := (hWinQw0 (q_w0 + 1) (Nat.lt_succ_self q_w0) (Nat.succ_le_of_lt hqw0LtCw0)).1
                          rw [hPost, hSrcQ] at hMem
                          rw [evQw0] at ev0; cases ev0
                          have hOutE := internal_step_empty_outbox_side run evQw0
                          rw [service_head_effect run.2 evQw0 hd0] at hMem
                          dsimp [dispatch, receiveInitiate] at hMem
                          cases m0 with
                          | settled =>
                            simp only [hOutE, List.nil_append] at hMem
                            rcases List.mem_map.mp hMem with ⟨_, _, hEq⟩; cases hEq
                          | searching =>
                            simp only [↓reduceIte] at hMem; dsimp [probe] at hMem
                            cases hMin : least W.weight ((W.incident w).filter fun e => (r.stateAt q_w0 (.inl w)).status e == .basic) with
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
                        · have hMem := (hWinQw0 t0 hLt0 ht2.le).1
                          rw [hSrcQ, internal_step_empty_outbox_side run ev0] at hMem; cases hMem
                      exact (level_core_const_side run hqw0LtCw0.le hNoQ).1.symm.trans hLevCw0
                    · have hM2 := (hWinQw0 j_w1 hLt hLe).2.2.1
                      rw [hSrcQ] at hM2; exact hM2.trans hTagEqV0
                  · have hC := (level_core_const_side run (Nat.le_of_not_ge hLe)
                      (fun t0 ht1 ht2 => hNoExitW0.1 t0 ht1 (ht2.trans (hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans (Nat.lt_succ_self j_v0)))))))).1
                    exact hC.trans hLevCw0
                -- Now `j_w1` staged `(q, .initiate L_z1 ...)` with `L_z1 ≤ level(j_v0, v) = level(j_w1, w)`!
                have hLz1LeJv0 : L_z1 ≤ (r.stateAt j_v0 (.inl (W.target q))).level := by
                  have hPost : (r.stateAt (z1 + 1) (.inl (W.target q))).level = L_z1 := by
                    have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
                    rw [hP, service_head_effect run.2 evZ1 hdZ1]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                  have hM := level_mono_le_side run (W.target q) hEarlier (Nat.succ_le_of_lt hz1LtJv0) hjv0LtA.le
                  change (r.stateAt (z1 + 1) (.inl (W.target q))).level ≤ _ at hM
                  omega
                cases hOrigJw1 with
                | forward _ _ _ =>
                  have hStr := strict_initiate_wave_strict_install run
                    (hEarlier j_w1 (hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans hjv0LtA))))).wave headJw1
                  omega
                | announce _ _ =>
                  have hWL1 : (wake (W.incident w) W.weight {r.stateAt j_w1 (.inl w) with inbox := tl_w1}).level =
                      (r.stateAt j_w1 (.inl w)).level :=
                    wake_keeps_level_of_sleep_zero (fun hAsl =>
                      coreless_level_invariant.stateAt run j_w1 w (sleeping_core_invariant.stateAt run j_w1 w hAsl))
                  omega
                | absorb hLow1 _ =>
                  -- `j_w1` absorbed `v`'s `Connect k_v1` (`k_v1 < level(j_w1, w)`), so `v` sent `Connect k_v1` at `c_v1 < j_w1`!
                  -- By `connect_send_index_unique`, `c_v1 = s_vc` and `k_v1 = l_vc < level(j_w1, w)`.
                  -- Wait: `w` staged `(q, .connect (l_ann - 1))` at `q_w0 ≤ j_w1` with `status(q_w0, w, q) = .basic`,
                  -- so `staged_basic_connect_level_le` gives `l_ann - 1 ≤ level(j_w1, v) = l_vc < l_ann - 1`, contradiction!
                  have hWL1 : (wake (W.incident w) W.weight {r.stateAt j_w1 (.inl w) with inbox := tl_w1}).level =
                      (r.stateAt j_w1 (.inl w)).level :=
                    wake_keeps_level_of_sleep_zero (fun hAsl =>
                      coreless_level_invariant.stateAt run j_w1 w (sleeping_core_invariant.stateAt run j_w1 w hAsl))
                  rw [hWL1, hLevWJw1] at hLow1
                  have hDoneW1 : JoinCompletedAt W.toLinks r (W.reverse q) j_w1 := by
                    refine ⟨_, u_jw1, tl_w1, by rwa [W.target_reverse, hSrcQ], by rwa [W.target_reverse, W.reverse_reverse, hSrcQ], ?_⟩
                    have h1 : W.target (W.reverse q) = w := (W.target_reverse q).trans hSrcQ
                    have h2 : W.reverse (W.reverse q) = q := W.reverse_reverse q
                    generalize W.target (W.reverse q) = x at h1 ⊢
                    generalize W.reverse (W.reverse q) = p0 at h2 ⊢
                    subst h1; subst h2; exact Or.inl (by rwa [hWL1, hLevWJw1])
                  have hAdjJw1 : (CompletedJoinGraph W r j_v0).Adj (W.source q) (W.target q) :=
                    Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, j_w1,
                      hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans hz1LtJv0)), hDoneW1⟩
                  obtain ⟨j_c1, hjc1Lt, hCompOr1, hFreshC1⟩ := first_edge_completion_before_side onePort hAdjJw1
                  have hjc1Eq : j_c1 = j_w1 := by
                    rcases hCompOr1 with hAtV1 | hAtW1
                    · exfalso
                      obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtV1
                      have hEq := completed_connect_index_unique run evC1 headC1 hDoneC1 evJv0 headJv0 (Or.inr hMkV0)
                      omega
                    · obtain ⟨_, u_c1, tl_c1, evC1, headC1, hDoneC1⟩ := hAtW1
                      have h1 : W.target (W.reverse q) = w := (W.target_reverse q).trans hSrcQ
                      have h2 : W.reverse (W.reverse q) = q := W.reverse_reverse q
                      generalize W.target (W.reverse q) = x at evC1 headC1 hDoneC1 h1
                      generalize W.reverse (W.reverse q) = p0 at headC1 hDoneC1 h2
                      subst h1; subst h2
                      exact completed_connect_index_unique run evC1 headC1 hDoneC1 evJw1 headJw1
                        (Or.inl (by rwa [hWL1, hLevWJw1]))
                  subst j_c1
                  have hjw1LtA : j_w1 < a := hjw1LtSw1.trans (hsw1Lt.trans (hdz1Lt.trans (hz1LtJv0.trans hjv0LtA)))
                  have hFreshRev1 : ¬ (CompletedJoinGraph W r j_w1).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
                    rw [W.source_reverse, W.target_reverse]; exact fun h => hFreshC1 h.symm
                  have hNotRejQw0 : (r.stateAt q_w0 (.inl w)).status q ≠ .rejected := by
                    have h := (first_completed_edge_cannot_have_prior_rejection W run distinct hqw0LeJw1
                      hDoneW1 hFreshRev1 (forestA.anti (branch_graph_mono W run.2 hjw1LtA.le))
                      (fun z hz => (hEarlier z (hz.trans hjw1LtA)).ext.boundary.completedInitiate)).2
                    rwa [W.target_reverse, W.reverse_reverse, hSrcQ] at h
                  have hBasicQw0 : (r.stateAt q_w0 (.inl (W.source q))).status q = .basic := by
                    rw [hSrcQ]
                    cases hSt : (r.stateAt q_w0 (.inl w)).status q with
                    | basic => rfl
                    | branch => exact (hNotBrQw0 hSt).elim
                    | rejected => exact (hNotRejQw0 hSt).elim
                  have hPostQw0 : r.stateAt (q_w0 + 1) = stQw0 := by simp only [Path.stateAt, evQw0]
                  have hMemQw0 := (hWinQw0 (q_w0 + 1) (Nat.lt_succ_self q_w0) (Nat.succ_le_of_lt hqw0LtCw0)).1
                  rw [hPostQw0] at hMemQw0
                  rcases staged_basic_connect_level_le_or_target_drop_of_quiet_settled_wave W run hqw0LeJw1
                      evQw0 hAbsQw0 hMemQw0 hBasicQw0
                      (fun z hz => (hEarlier z (by omega)).ext.boundary.counts)
                      (fun z hz => (hEarlier z (by omega)).ext.quietWave) with
                    hLeV | ⟨_, _, _, d_drop, _, hdLt, hDrop⟩
                  · obtain ⟨_, c_v1, _, u_cv1, hSendCv1, _, _⟩ :=
                      inbox_connect_has_level_witness run (headJw1 ▸ List.mem_cons_self ..)
                    have hEqS := connect_send_index_unique run hSendVc hSendCv1
                    rw [hEqS, hSendCv1] at hSendVc
                    injection hSendVc with hP1; injection hP1 with hA1 _; injection hA1 with _ hPk1
                    injection hPk1 with hLvcEq
                    have hLevSvc : (r.stateAt s_vc (.inl (W.target q))).level = l_vc := by
                      have h := (sent_connect_advertises_level run (hEqS.symm ▸ hSendCv1)).symm
                      rw [W.source_reverse] at h
                      omega
                    have hLevZ1Eq : (r.stateAt z1 (.inl (W.target q))).level = l_vc :=
                      (level_core_const_side run hsvcLeZ1 hNoInstZ1).1.trans hLevSvc
                    have hMonoJw1Z1 := level_mono_le_side run (W.target q) hEarlier
                      (hjw1LtSw1.trans (hsw1Lt.trans hdz1Lt)).le (hz1LtJv0.trans hjv0LtA).le
                    omega
                  · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
                      (hEarlier d_drop (by omega)).wave _))
              have hNoInstSvcZv : NoInstallation r (W.target q) s_vc z_v := by
                intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
                by_cases htLt : t0 < j_v0
                · exact hNoInstSvcJv0 t0 ht1 htLt u0 q0 L0 f0 m0 tl0 ev0 hd0
                · exact hNoInstJv0Zv t0 (Nat.le_of_not_lt htLt) ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
              exact wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
                (j := a) (le_refl a) (hsvcLtJv0.trans hjv0LtZv) hzvLtA
                hEarlier forestA hNoDoubleA hCRParA hFreshA
                hSendVc (by rwa [W.source_reverse]) (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
          subst q_zv
          obtain ⟨_, d_zv, hdzvLt, _, hRecvZv⟩ := inbox_packet_has_receive run z_v (headZv ▸ List.mem_cons_self ..)
          rw [W.reverse_reverse] at hRecvZv
          obtain ⟨s_wz, hswzLt, u_swz, hSendSwz, _⟩ :=
            PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvZv
          obtain ⟨j_wz, hjwzLtSwz, u_jwz, q_wz, pkt_wz, tl_wz, evJwz, headJwz, hOrigJwz⟩ :=
            sent_initiate_has_origin run hSendSwz
          rw [hSrcQ] at evJwz headJwz hOrigJwz
          have hStrictZv : (r.stateAt z_v (.inl (W.target q))).level < L_zv :=
            strict_initiate_wave_strict_install run
              (hEarlier z_v (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA)).wave headZv
          have hjwzLtM : j_wz < m := hjwzLtSwz.trans (hswzLt.trans (hdzvLt.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtM)))
          have hLevSwStrict : (r.stateAt s_w (.inl w)).level < l_ann :=
            strict_initiate_wave_strict_install run (hEarlier s_w (hswLtM.trans hmLt)).wave headSw
          have hInstallEq : L_zv = l_ann ∧ f_zv = W.weight (W.reverse q) := by
            cases hOrigJwz with
            | forward _ _ hDiffWz =>
              exfalso
              rcases lt_trichotomy j_wz s_w with hLt | rfl | hGt
              · have hPost : (r.stateAt (j_wz + 1) (.inl w)).level = L_zv := by
                  have hP : r.stateAt (j_wz + 1) = u_jwz := by simp only [Path.stateAt, evJwz]
                  rw [hP, service_head_effect run.2 evJwz headJwz]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                have hM := level_mono_le_side run w hEarlier (Nat.succ_le_of_lt hLt) (hswLtM.trans hmLt).le
                change (r.stateAt (j_wz + 1) (.inl w)).level ≤ _ at hM
                omega
              · rw [evSw] at evJwz; injection evJwz with hP; injection hP with _ hU; subst hU
                rw [headSw] at headJwz; injection headJwz with hPair _; injection hPair with hQ _
                exact hDiffWz hQ
              · exact hNoInstSwM j_wz (Nat.succ_le_of_lt hGt) hjwzLtM u_jwz q_wz L_zv f_zv mode_zv tl_wz evJwz headJwz
            | absorb hLowWz hCoreWz =>
              have hWLw : (wake (W.incident w) W.weight {r.stateAt j_wz (.inl w) with inbox := tl_wz}).level =
                  (r.stateAt j_wz (.inl w)).level :=
                wake_keeps_level_of_sleep_zero (fun hAsl =>
                  coreless_level_invariant.stateAt run j_wz w (sleeping_core_invariant.stateAt run j_wz w hAsl))
              have hWCw : (wake (W.incident w) W.weight {r.stateAt j_wz (.inl w) with inbox := tl_wz}).core =
                  (r.stateAt j_wz (.inl w)).core := by
                dsimp [wake]; split; · split <;> rfl
                · rfl
              have hswLtJwz : s_w < j_wz := by
                by_contra hLe
                have hM := level_mono_le_side run w hEarlier (Nat.le_of_not_lt hLe) (hswLtM.trans hmLt).le
                omega
              have hConst := level_core_const_side run (Nat.succ_le_of_lt hswLtJwz)
                (fun z h1 h2 => hNoInstSwM z h1 (h2.trans hjwzLtM))
              have hPostSw : (r.stateAt (s_w + 1) (.inl w)).level = l_ann ∧
                  (r.stateAt (s_w + 1) (.inl w)).core = some (W.weight (W.reverse q)) := by
                have hP : r.stateAt (s_w + 1) = u_sw := by simp only [Path.stateAt, evSw]
                rw [hP, service_head_effect run.2 evSw headSw]
                exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
                  dsimp [dispatch, receiveInitiate, probe]; split
                  · dsimp [relayReport]; split <;> rfl
                  · rfl⟩
              change _ = (r.stateAt (s_w + 1) (.inl w)).level ∧ _ = (r.stateAt (s_w + 1) (.inl w)).core at hConst
              rw [hConst.2, hPostSw.2] at hWCw
              rw [hWCw] at hCoreWz
              exact ⟨by rw [hWLw, hConst.1, hPostSw.1], Option.some.inj hCoreWz.symm⟩
            | announce hReadyWz hMkWz =>
              have hWLw : (wake (W.incident w) W.weight {r.stateAt j_wz (.inl w) with inbox := tl_wz}).level =
                  (r.stateAt j_wz (.inl w)).level :=
                wake_keeps_level_of_sleep_zero (fun hAsl =>
                  coreless_level_invariant.stateAt run j_wz w (sleeping_core_invariant.stateAt run j_wz w hAsl))
              by_cases hJwzLeSw : j_wz ≤ s_w
              · have hM := level_mono_le_side run w hEarlier hJwzLeSw (hswLtM.trans hmLt).le
                exact ⟨by omega, (W.weight_reverse q).symm⟩
              · exfalso
                have hConst := (level_core_const_side run (Nat.succ_le_of_lt (Nat.lt_of_not_ge hJwzLeSw))
                  (fun z h1 h2 => hNoInstSwM z h1 (h2.trans hjwzLtM))).1
                change _ = (r.stateAt (s_w + 1) (.inl w)).level at hConst
                have hPostSw : (r.stateAt (s_w + 1) (.inl w)).level = l_ann := by
                  have hP : r.stateAt (s_w + 1) = u_sw := by simp only [Path.stateAt, evSw]
                  rw [hP, service_head_effect run.2 evSw headSw]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                have hTagEqW := wave_boundary_announce_tag_eq run distinct onePort
                  (hjwzLtM.trans hmLt) hEarlier forestA (hSrcQ.symm ▸ evJwz) (hSrcQ.symm ▸ headJwz)
                  (completed_connect_of_node_eq hSrcQ.symm (Or.inr hMkWz))
                  (by rwa [hSrcQ, ← hWLw])
                obtain ⟨_, c_v', hcv'Lt, u_cv', hSendCv', _, _⟩ :=
                  inbox_connect_has_level_witness run (headJwz ▸ List.mem_cons_self ..)
                have hAdv := (sent_connect_advertises_level run hSendCv').symm
                rw [W.source_reverse] at hAdv
                have hMonoCvZv := level_mono_le_side run (W.target q) hEarlier
                  (hcv'Lt.trans (hjwzLtSwz.trans (hswzLt.trans hdzvLt))).le
                  (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hzvLtJv1) hjvLtA).le
                rw [hSrcQ] at hTagEqW
                omega
          have hPostZv : (r.stateAt (z_v + 1) (.inl (W.target q))).level = l_ann ∧
              (r.stateAt (z_v + 1) (.inl (W.target q))).core = some (W.weight (W.reverse q)) := by
            have hP : r.stateAt (z_v + 1) = u_zv := by simp only [Path.stateAt, evZv]
            rw [hP, service_head_effect run.2 evZv headZv]
            exact ⟨by rw [dispatch_initiate_sets_level, hInstallEq.1], by
              rw [hInstallEq.2]
              dsimp [dispatch, receiveInitiate]; split
              · dsimp [probe]; split
                · dsimp [relayReport]; split <;> rfl
                · rfl
              · rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hzvLtJv1) with hLt | hEq
          · exact hVCannotReachAbove (Nat.succ_le_of_lt hLt) hjvLtM hPostZv.1 hPostZv.2 (by omega)
          · rw [hEq] at hPostZv; omega
      · -- `p_w ≠ q`: at `s_w > j_comp`, `w` has `status(s_w, w, q) = .branch`, so `w` forwarded `(q, .initiate l f mode_w)` to `v`!
        exfalso
        have hAdjSw : (CompletedJoinGraph W r s_w).Adj (W.source q) (W.target q) := by
          rcases hCompOr with hAtV | hAtW
          · exact Or.inl ⟨q, rfl, rfl, j_comp, hjCompLtSw, hAtV⟩
          · exact Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, j_comp, hjCompLtSw, hAtW⟩
        have hForestSw : (BranchGraph W (r.stateAt s_w)).IsAcyclic :=
          forestA.anti (branch_graph_mono W run.2 (hswLtM.trans hmLt).le)
        have hLinkedSw : InitiatesUseCompletedLinks W r s_w :=
          fun z hz => (hEarlier z (hz.trans (hswLtM.trans hmLt))).ext.boundary.completedInitiate
        have hBrSw : (r.stateAt s_w (.inl w)).status q = .branch := by
          have h := (completed_link_marks_both_ends run distinct onePort hAdjSw hForestSw hLinkedSw).1
          rwa [hSrcQ] at h
        -- Show `s_w < j_v + 1` (since `j_comp < s_w`, wait: could `s_w > j_v`?
        -- If `j_v < s_w`, `w` was at `< l` at `j_v` and `v` was at `L > l` at `j_v + 1 ≤ s_w`, still `s_w < m`!
        -- Wait: `hStagedInitiateToV` only needs `s_w < m` and `l < level(m, v)`!
        -- Let's check: at `m < a`, `level(m, v) ≥ level(j_v + 1, v) = L > l`, so use `j_v' := m - 1` (so `j_v' + 1 = m`)!)
        have hOutSw : (q, Packet.initiate l f mode_w) ∈ (r.stateAt (s_w + 1) (.inl w)).outbox := by
          have hP : r.stateAt (s_w + 1) = u_sw := by simp only [Path.stateAt, evSw]
          rw [hP, service_head_effect run.2 evSw headSw]
          exact receiveInitiate_forward_mem_outbox (W.incident w) W.weight
            {r.stateAt s_w (.inl w) with inbox := tl_w} ((W.incident_exact w q).2 hSrcQ) hBrSw (Ne.symm hpwEqQ)
        have hLevMV : l < (r.stateAt m (.inl (W.target q))).level := by
          have hM := level_mono_le_side run (W.target q) hEarlier (Nat.succ_le_of_lt hjvLtM) hmLt.le
          change (r.stateAt (j_v + 1) (.inl (W.target q))).level ≤ _ at hM
          omega
        rcases staged_initiate_pending_or_consumed run (Nat.succ_le_of_lt hswLtM) (hSrcQ ▸ hOutSw) with
          hPend | ⟨z_v, _, hzvLtM, u_zv, tl_zv, evZv, hdZv⟩
        · have hStrict := (hEarlier m hmLt).wave.strictPending q l f mode_w hPend
          omega
        · have hPostZv : (r.stateAt (z_v + 1) (.inl (W.target q))).level = l ∧
              (r.stateAt (z_v + 1) (.inl (W.target q))).core = some f := by
            have hP : r.stateAt (z_v + 1) = u_zv := by simp only [Path.stateAt, evZv]
            rw [hP, service_head_effect run.2 evZv hdZv]
            exact ⟨dispatch_initiate_sets_level _ _ _ _ _ _ _, by
              dsimp [dispatch, receiveInitiate]; split
              · dsimp [probe]; split
                · dsimp [relayReport]; split <;> rfl
                · rfl
              · rfl⟩
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hzvLtM) with hLt | hEq
          · exact hVCannotReachAbove (Nat.le_sub_one_of_lt hLt) (Nat.sub_lt (Nat.zero_lt_of_lt hzvLtM) Nat.one_pos)
              hPostZv.1 hPostZv.2 (by rwa [Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.zero_lt_of_lt hzvLtM))])
          · have hEq' : z_v + 1 = m := hEq
            rw [hEq'] at hPostZv; omega
    · -- Subcase B: `s_w ≤ j_comp < j_v < m` (`w` is in `(l, some f)` at `j_comp`!).
      have hswLtComp : s_w < j_comp := by
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hjCompLtSw) with rfl | hLt
        · exfalso
          rcases hCompOr with ⟨_, u_c, tl_c, evC, _, _⟩ | ⟨_, u_c, tl_c, evC, headC, _⟩
          · rw [evSw] at evC; injection evC with hP; injection hP with hA _; injection hA with hN _
            exact ((W.adjacent_iff (W.source q) (W.target q)).mpr ⟨q, rfl, rfl⟩).ne (hSrcQ.trans hN)
          · rw [W.target_reverse, hSrcQ] at evC headC
            rw [evSw] at evC; injection evC with hP; injection hP with _ hU; subst hU
            rw [headSw] at headC; cases headC
        · exact hLt
      have hCompStateW : (r.stateAt j_comp (.inl w)).level = l ∧
          (r.stateAt j_comp (.inl w)).core = some f := by
        have hC := level_core_const_side run hjCompLtM.le (fun z h1 h2 => hNoInstSwM z (hswLtComp.trans_le h1) h2)
        exact ⟨hLevM ▸ hC.1.symm, hCoreM ▸ hC.2.symm⟩
      rcases hCompOr with hAtV | hAtW
      · -- `j_comp` was at `v` completing `w`'s `(q, .connect l_w)` sent at `s_c < j_comp < m`.
        obtain ⟨l_w, u_c, tl_c, evC, headC, hDoneC⟩ := hAtV
        obtain ⟨_, s_c, hscLtComp, t_c, hSendSc, _, _⟩ :=
          inbox_connect_has_level_witness run (headC ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendSc
        have hDoneC' := completed_connect_of_node_eq (W.source_reverse q).symm hDoneC
        have hNoExitW := wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
          hjCompLtA hscLtComp hEarlier forestA (by rwa [W.source_reverse]) (by rwa [W.source_reverse])
          hDoneC' (by rwa [W.reverse_reverse])
        rw [W.target_reverse, hSrcQ] at hNoExitW
        have hNoInstScM : NoInstallation r w s_c m := by
          intro z h1 h2 u_z q_z L_z f_z mode_z tl_z evZ hdZ
          by_cases hzLt : z < j_comp + 1
          · exact hNoExitW.1 z h1 hzLt u_z q_z L_z f_z mode_z tl_z evZ hdZ
          · exact hNoInstSwM z (hswLtComp.trans (Nat.lt_of_lt_of_le (Nat.lt_succ_self j_comp) (Nat.le_of_not_lt hzLt))) h2
              u_z q_z L_z f_z mode_z tl_z evZ hdZ
        have hConst := level_core_const_side run (hscLtComp.trans hjCompLtM).le hNoInstScM
        have hTagL : l_w = l := by
          have hAdv := (sent_connect_advertises_level run hSendSc).symm
          rw [hSrcQ] at hAdv; omega
        exact ⟨s_c, hscLtComp.trans hjCompLtM, t_c, hTagL ▸ hSendSc, hConst.2.symm.trans hCoreM⟩
      · -- `j_comp` was at `w` completing `v`'s `(W.reverse q, .connect l_v)`.
        obtain ⟨l_v, u_c, tl_c, evC, headC, hDoneC⟩ := hAtW
        have hTgtRev : W.target (W.reverse q) = w := (W.target_reverse q).trans hSrcQ
        have hRevRev : W.reverse (W.reverse q) = q := W.reverse_reverse q
        have evC' : r.events.get? j_comp = some (.internal w (), u_c) := hTgtRev ▸ evC
        have headC' : (r.stateAt j_comp (.inl w)).inbox = (q, .connect l_v) :: tl_c := by
          generalize W.target (W.reverse q) = x at headC hTgtRev
          generalize W.reverse (W.reverse q) = p0 at headC hRevRev
          subst hTgtRev; subst hRevRev; exact headC
        have hDoneC' : CompletedConnect (W.incident w) W.weight
            {r.stateAt j_comp (.inl w) with inbox := tl_c} q l_v := by
          generalize W.target (W.reverse q) = x at hDoneC hTgtRev
          generalize W.reverse (W.reverse q) = p0 at hDoneC hRevRev
          subst hTgtRev; subst hRevRev; exact hDoneC
        have hWLc : (wake (W.incident w) W.weight {r.stateAt j_comp (.inl w) with inbox := tl_c}).level = l :=
          (wake_keeps_level_of_sleep_zero (s := {r.stateAt j_comp (.inl w) with inbox := tl_c}) (fun hAsl =>
            coreless_level_invariant.stateAt run j_comp w (sleeping_core_invariant.stateAt run j_comp w hAsl))).trans hCompStateW.1
        have hWCc : (wake (W.incident w) W.weight {r.stateAt j_comp (.inl w) with inbox := tl_c}).core = some f := by
          dsimp [wake]; split
          · split <;> exact hCompStateW.2
          · exact hCompStateW.2
        by_cases hLowC : l_v < l
        · -- `absorb` at `j_comp`: `w` staged `(q, .initiate l f _)` to `v` at `j_comp + 1`!
          exfalso
          have hOutComp : ∃ mode_0, (q, Packet.initiate l f mode_0) ∈ (r.stateAt (j_comp + 1) (.inl w)).outbox := by
            have hP : r.stateAt (j_comp + 1) = u_c := by simp only [Path.stateAt, evC']
            rw [hP, service_head_effect run.2 evC' headC']
            dsimp [dispatch, receiveConnect]
            rw [hWLc, hWCc]
            simp only [hLowC, ↓reduceIte]
            by_cases hS : (wake (W.incident w) W.weight {r.stateAt j_comp (.inl w) with inbox := tl_c}).phase = .searching
            · simp only [hS, ↓reduceIte, emit]; exact ⟨.searching, by simp⟩
            · simp only [hS, ↓reduceIte, emit]; exact ⟨.settled, by simp⟩
          obtain ⟨mode_0, hOut0⟩ := hOutComp
          exact hStagedInitiateToV (hjCompLtJv.trans (Nat.lt_succ_self j_v)) hjvLtM hOut0 (by omega)
        · -- `announce` at `j_comp` (fresh!): `w` had `status(j_comp, w, q) = .branch`, so `w` sent `(q, .connect l)`!
          have hNotBasicC : (wake (W.incident w) W.weight {r.stateAt j_comp (.inl w) with inbox := tl_c}).status q ≠ .basic := by
            rcases hDoneC' with hL | hM
            · omega
            · exact hM
          have hNotAslC : (r.stateAt j_comp (.inl w)).phase ≠ .asleep := by
            intro hAsl
            have hL0 := coreless_level_invariant.stateAt run j_comp w
              (sleeping_core_invariant.stateAt run j_comp w hAsl)
            omega
          have hNotBasicRaw : (r.stateAt j_comp (.inl w)).status q ≠ .basic := by
            intro hB; apply hNotBasicC; dsimp [wake]; simp only [hNotAslC, ↓reduceIte]; exact hB
          have hLinkedComp : InitiatesUseCompletedLinks W r j_comp :=
            fun z hz => (hEarlier z (hz.trans hjCompLtA)).ext.boundary.completedInitiate
          have hForestComp : (BranchGraph W (r.stateAt j_comp)).IsAcyclic :=
            forestA.anti (branch_graph_mono W run.2 hjCompLtA.le)
          have hNotRejRaw : (r.stateAt j_comp (.inl w)).status q ≠ .rejected := by
            have hFreshRev : ¬ (CompletedJoinGraph W r j_comp).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
              rw [W.source_reverse, W.target_reverse]; exact fun h => hFreshComp h.symm
            have h := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl j_comp)
              ⟨l_v, u_c, tl_c, evC, headC, hDoneC⟩ hFreshRev hForestComp hLinkedComp).2
            rwa [W.target_reverse, W.reverse_reverse, hSrcQ] at h
          have hBrRaw : (r.stateAt j_comp (.inl w)).status q = .branch := by
            cases hSt : (r.stateAt j_comp (.inl w)).status q with
            | branch => rfl
            | basic => exact (hNotBasicRaw hSt).elim
            | rejected => exact (hNotRejRaw hSt).elim
          obtain ⟨q_c, hqcLtComp, actQc, stQc, pktQc, evQc, hCtrlQc, hInQc⟩ :=
            branch_mark_has_control_staging run j_comp hBrRaw
          have hOutEmptyComp := internal_step_empty_outbox_side run evC'
          have hPostQc : (q, pktQc) ∈ (r.stateAt (q_c + 1) (.inl w)).outbox := by
            have hP : r.stateAt (q_c + 1) = stQc := by simp only [Path.stateAt, evQc]
            rwa [hP]
          obtain ⟨s_c, _, hscLtComp, t_c, hSendSc⟩ :=
            outgoing_disappearance_has_send run (Nat.succ_le_of_lt hqcLtComp) (hSrcQ.symm ▸ hPostQc)
              (by rw [hSrcQ, hOutEmptyComp]; simp)
          cases pktQc with
          | initiate L_i f_i mode_i =>
            exfalso
            exact hFreshComp (completed_join_graph_mono W hscLtComp.le
              ((hEarlier s_c (hscLtComp.trans hjCompLtA)).ext.boundary.completedInitiate q L_i f_i mode_i t_c hSendSc))
          | connect l_c =>
            -- Show `s_w < s_c` (otherwise `w`'s first exit after `s_c` arrives on `q` before `j_comp`, contradicting `hFreshComp`!).
            have hswLtSc : s_w < s_c := by
              by_contra hLe
              have hscLeSw : s_c ≤ s_w := Nat.le_of_not_lt hLe
              have hscLtSw : s_c < s_w := by
                rcases Nat.eq_or_lt_of_le hscLeSw with rfl | hLt
                · rw [hSendSc] at evSw; cases evSw
                · exact hLt
              obtain ⟨z1, hscLeZ1, hz1LtSw1, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
                first_installation_side ⟨s_w, hscLeSw, Nat.lt_succ_self s_w, u_sw, p_w, l, f, mode_w, tl_w, evSw, headSw⟩
              have hscLtZ1 : s_c < z1 := by
                rcases Nat.eq_or_lt_of_le hscLeZ1 with rfl | hLt
                · rw [hSendSc] at evZ1; cases evZ1
                · exact hLt
              have hqZ1Eq : q_z1 = q :=
                wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
                  (j := a) (le_refl a) hscLtZ1 (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSw1) (hswLtM.trans hmLt))
                  hEarlier forestA hNoDoubleA hCRParA hFreshA
                  hSendSc (hSrcQ.symm ▸ hNoInstZ1) (hSrcQ.symm ▸ evZ1) (hSrcQ.symm ▸ hdZ1)
              subst q_z1
              obtain ⟨_, d_z1, hdz1Lt, _, hRecvZ1⟩ := inbox_packet_has_receive run z1 (hdZ1 ▸ List.mem_cons_self ..)
              obtain ⟨s_v1, hsv1Lt, u_sv1, hSendSv1, _⟩ :=
                PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvZ1
              have hAdjSv1 := (hEarlier s_v1 (hsv1Lt.trans (hdz1Lt.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSw1) (hswLtM.trans hmLt))))).ext.boundary.completedInitiate
                (W.reverse q) L_z1 f_z1 mode_z1 u_sv1 hSendSv1
              rw [W.source_reverse, W.target_reverse] at hAdjSv1
              have hsv1LtComp : s_v1 < j_comp := hsv1Lt.trans (hdz1Lt.trans (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hz1LtSw1) hswLtComp))
              exact hFreshComp (completed_join_graph_mono W hsv1LtComp.le hAdjSv1.symm)
            have hConst := level_core_const_side run (hscLtComp.trans hjCompLtM).le
              (fun z h1 h2 => hNoInstSwM z (hswLtSc.trans_le h1) h2)
            have hTagL : l_c = l := by
              have hAdv := (sent_connect_advertises_level run hSendSc).symm
              rw [hSrcQ] at hAdv; omega
            exact ⟨s_c, hscLtComp.trans hjCompLtM, t_c, hTagL ▸ hSendSc, hConst.2.symm.trans hCoreM⟩
          | _ => cases hCtrlQc


end DistributedAlgorithms.GHS.Protocol

