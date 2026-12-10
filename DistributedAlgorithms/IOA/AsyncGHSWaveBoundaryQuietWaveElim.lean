import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveElim
import DistributedAlgorithms.IOA.AsyncGHSPositiveSettledWaveEpoch
import DistributedAlgorithms.IOA.AsyncGHSSettledWaveSenderQuiet

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private theorem level_mono_le_qw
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

private theorem level_core_const_qw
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

private theorem dispatch_initiate_sets_level_qw
    (inc : List Port) (w : Port → Nat) (s : State Port) (p : Port) (l f : Nat) (mode : Mode) :
    (dispatch inc w s p (.initiate l f mode)).level = l := by
  dsimp [dispatch, receiveInitiate]
  split
  · dsimp [probe]; split
    · dsimp [relayReport]; split <;> rfl
    · rfl
  · rfl

private theorem dispatch_initiate_sets_core_qw
    (inc : List Port) (w : Port → Nat) (s : State Port) (p : Port) (l f : Nat) (mode : Mode) :
    (dispatch inc w s p (.initiate l f mode)).core = some f := by
  dsimp [dispatch, receiveInitiate]
  split
  · dsimp [probe]; split
    · dsimp [relayReport]; split <;> rfl
    · rfl
  · rfl

private theorem no_installation_of_level_eq_qw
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
    exact dispatch_initiate_sets_level_qw _ _ _ _ _ _ _
  have h1 := level_mono_le_qw run x hEarlier hm1 (hm2.le.trans h2a)
  have h2 := level_mono_le_qw run x hEarlier (Nat.succ_le_of_lt hm2) h2a
  change (r.stateAt (m + 1) (.inl x)).level ≤ _ at h2
  omega

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_installation_qw {x : Node} {m1 m2 : Nat}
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

private theorem internal_step_empty_outbox_qw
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
private theorem first_edge_completion_qw
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e : Port} {m : Nat}
    (hAdj : (CompletedJoinGraph W r m).Adj (W.source e) (W.target e)) :
    ∃ j_c < m,
      (JoinCompletedAt W.toLinks r e j_c ∨ JoinCompletedAt W.toLinks r (W.reverse e) j_c) ∧
      ¬ (CompletedJoinGraph W r j_c).Adj (W.source e) (W.target e) := by
  classical
  have hEx : ∃ j, j < m ∧ (JoinCompletedAt W.toLinks r e j ∨ JoinCompletedAt W.toLinks r (W.reverse e) j) := by
    rcases hAdj with ⟨e', hS, hT, j, hjLt, hC⟩ | ⟨e', hS, hT, j, hjLt, hC⟩
    · have he' : e' = e := onePort hS hT; subst he'; exact ⟨j, hjLt, Or.inl hC⟩
    · have he' : e' = W.reverse e := onePort (hS.trans (W.source_reverse e).symm) (hT.trans (W.target_reverse e).symm)
      subst he'; exact ⟨j, hjLt, Or.inr hC⟩
  let j_c := Nat.find hEx
  obtain ⟨hjcLt, hComp⟩ := Nat.find_spec hEx
  refine ⟨j_c, hjcLt, hComp, ?_⟩
  intro hEar
  rcases hEar with ⟨e', hS, hT, j', hj'Lt, hC⟩ | ⟨e', hS, hT, j', hj'Lt, hC⟩
  · have he' : e' = e := onePort hS hT; subst he'
    exact Nat.find_min hEx hj'Lt ⟨hj'Lt.trans hjcLt, Or.inl hC⟩
  · have he' : e' = W.reverse e := onePort (hS.trans (W.source_reverse e).symm) (hT.trans (W.target_reverse e).symm)
    subst he'
    exact Nat.find_min hEx hj'Lt ⟨hj'Lt.trans hjcLt, Or.inr hC⟩

private theorem inbox_packet_has_send_and_receive_qw
    (run : r.IsExecution (network W.toLinks)) {n : Nat} {i : Node} {p : Port} {msg : Packet}
    (hInb : (p, msg) ∈ (r.stateAt n (.inl i)).inbox) :
    ∃ s d, s < d ∧ d < n ∧ ∃ u_s u_d,
      r.events.get? s = some (.send (W.reverse p) msg, u_s) ∧
      r.events.get? d = some (.receive (W.reverse p) msg, u_d) := by
  obtain ⟨_, d, hdLt, u_d, hRec⟩ := inbox_packet_has_receive run n hInb
  obtain ⟨s, hsLt, u_s, hSend, _⟩ := receive_has_ordered_send_prefix run hRec
  exact ⟨s, d, hsLt, hdLt, u_s, u_d, hSend, hRec⟩

/-- If `(p, msg)` is in `i`'s inbox at `k + 1`, then `msg ∈ pendingOn (stateAt k) (W.reverse p)`. -/
private theorem inbox_mem_succ_implies_pending_qw
    (run : r.IsExecution (network W.toLinks)) {k : Nat} {i : Node} {p : Port} {msg : Packet}
    (hpSrc : W.source p = i)
    (hMem : (p, msg) ∈ (r.stateAt (k + 1) (.inl i)).inbox) :
    msg ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse p) := by
  have hOfInbox : (p, msg) ∈ (r.stateAt k (.inl i)).inbox →
      msg ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse p) := by
    intro hIn
    unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
    rw [W.target_reverse, hpSrc, W.reverse_reverse]
    simp [portPayloads]; exact hIn
  cases hEvK : r.events.get? k with
  | none =>
    have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEvK]
    rw [hEq] at hMem; exact hOfInbox hMem
  | some next =>
    obtain ⟨actK, uK⟩ := next
    have hPostK : r.stateAt (k + 1) = uK := by simp only [Path.stateAt, hEvK]
    rw [hPostK] at hMem
    have hP := (run.2 k actK uK hEvK).2 (.inl i)
    unfold Participates at hP
    split at hP
    · rw [hP] at hMem; exact hOfInbox hMem
    · cases actK with
      | receive q_k pkt_k =>
        rcases hP with ⟨_, hEqU⟩
        rw [hEqU] at hMem
        simp only [List.mem_append, List.mem_singleton] at hMem
        rcases hMem with hOld | hNew
        · exact hOfInbox hOld
        · obtain ⟨hRev, rfl⟩ := Prod.mk.inj hNew
          have hqEq : q_k = W.reverse p := by
            have h := congrArg W.reverse hRev; rw [W.reverse_reverse] at h; exact h.symm
          subst hqEq
          obtain ⟨s_w, hsLtK, _, _, hWire⟩ := receive_has_wire_residence run hEvK
          unfold pendingOn; apply List.mem_append_left; apply List.mem_append_right
          exact hWire k hsLtK (le_refl k)
      | send q_k pkt_k =>
        rcases hP with ⟨_, _, _, _, hEqU⟩
        rw [hEqU] at hMem; exact hOfInbox hMem
      | invoke x_k _ =>
        rcases hP with ⟨_, hEqU⟩
        rw [hEqU] at hMem
        unfold wakeInput at hMem
        have hWakeInb : ∀ s : State Port, (wake (W.incident i) W.weight s).inbox = s.inbox := by
          intro s; dsimp [wake]; split
          · split <;> rfl
          · rfl
        by_cases hSt : (r.stateAt k (.inl i)).stopped = true
        · simp only [hSt, ↓reduceIte] at hMem; exact hOfInbox hMem
        · simp [hSt] at hMem; exact hOfInbox (hWakeInb (r.stateAt k (.inl i)) ▸ hMem)
      | respond _ y_k => cases y_k
      | stop x_k =>
        rcases hP with ⟨_, hEqU⟩
        rw [hEqU] at hMem; exact hOfInbox hMem
      | internal x_k _ =>
        rcases hP with ⟨_, _, _, _, _, hEqU⟩
        dsimp [handle] at hEqU
        cases hHdK : (r.stateAt k (.inl i)).inbox with
        | nil =>
          rw [hHdK] at hEqU; dsimp only [] at hEqU; rw [hEqU] at hMem; exact hOfInbox hMem
        | cons hd tl_k =>
          obtain ⟨p_k, m_k⟩ := hd
          rw [hHdK] at hEqU; dsimp only [] at hEqU; rw [hEqU] at hMem
          have hSub : (p, msg) ∈ (p_k, m_k) :: tl_k := by
            have hSub2 : ∀ s' q' m', (p, msg) ∈ (dispatch (W.incident i) W.weight s' q' m').inbox →
                (p, msg) ∈ (q', m') :: s'.inbox := by
              have hEmit : ∀ (s : State Port) e pkt, (emit s e pkt).inbox = s.inbox := fun _ _ _ => rfl
              have hSel : ∀ (s : State Port) e, (select s e).inbox = s.inbox := fun _ _ => rfl
              have hUpd : ∀ (s : State Port) e v, (updateBest s e v).inbox = s.inbox := by
                intro s e v; dsimp [updateBest]; split <;> rfl
              have hRej : ∀ (s : State Port) e, (rejectBasic s e).inbox = s.inbox := by
                intro s e; dsimp [rejectBasic]; split <;> rfl
              have hRelay : ∀ (s : State Port), (relayReport s).inbox = s.inbox := by
                intro s; dsimp [relayReport]; split; · split <;> rfl
                · rfl
              have hFollow : ∀ (s : State Port), (followBest s).inbox = s.inbox := by
                intro s; dsimp [followBest]; split; · rfl
                · split <;> rfl
              have hProbe : ∀ (s : State Port), (probe (W.incident i) W.weight s).inbox = s.inbox := by
                intro s; dsimp [probe]; split; · exact hRelay _
                · rfl
              have hWake : ∀ (s : State Port), (wake (W.incident i) W.weight s).inbox = s.inbox := by
                intro s; dsimp [wake]; split; · split <;> rfl
                · rfl
              intro s' q' m' hm
              cases m' with
              | connect l =>
                dsimp [dispatch, receiveConnect] at hm
                split at hm
                · split at hm
                  · rw [hSel, hWake] at hm; exact List.mem_cons_of_mem _ hm
                  · split at hm <;> rw [hEmit, hSel, hWake] at hm <;> exact List.mem_cons_of_mem _ hm
                · split at hm
                  · dsimp [defer] at hm; rw [hWake, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · exact List.mem_cons_of_mem _ h1
                    · rw [h2]; exact List.mem_cons_self ..
                  · rw [hEmit, hWake] at hm; exact List.mem_cons_of_mem _ hm
              | initiate l f mode =>
                dsimp [dispatch, receiveInitiate] at hm
                split at hm
                · rw [hProbe] at hm; exact List.mem_cons_of_mem _ hm
                · exact List.mem_cons_of_mem _ hm
              | test l f =>
                dsimp [dispatch, receiveTest] at hm
                split at hm
                · dsimp [defer] at hm; rw [hWake, List.mem_append, List.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · exact List.mem_cons_of_mem _ h1
                  · rw [h2]; exact List.mem_cons_self ..
                · split at hm
                  · rw [hEmit, hWake] at hm; exact List.mem_cons_of_mem _ hm
                  · split at hm
                    · rw [hProbe, hRej, hWake] at hm; exact List.mem_cons_of_mem _ hm
                    · rw [hEmit, hRej, hWake] at hm; exact List.mem_cons_of_mem _ hm
              | accept =>
                dsimp [dispatch] at hm; rw [hRelay, hUpd] at hm; exact List.mem_cons_of_mem _ hm
              | reject =>
                dsimp [dispatch] at hm; rw [hProbe, hRej] at hm; exact List.mem_cons_of_mem _ hm
              | report best =>
                dsimp [dispatch, receiveReport] at hm
                split at hm
                · rw [hRelay, hUpd] at hm; exact List.mem_cons_of_mem _ hm
                · split at hm
                  · dsimp [defer] at hm; rw [List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · exact List.mem_cons_of_mem _ h1
                    · rw [h2]; exact List.mem_cons_self ..
                  · split at hm
                    · rw [hFollow] at hm; exact List.mem_cons_of_mem _ hm
                    · split at hm <;> exact List.mem_cons_of_mem _ hm
              | changeRoot =>
                dsimp [dispatch] at hm; rw [hFollow] at hm; exact List.mem_cons_of_mem _ hm
            exact hSub2 {r.stateAt k (.inl i) with inbox := tl_k} p_k m_k hMem
          exact hOfInbox (hHdK ▸ hSub)

/-- Positive-level announcement forces the announcer to exit on the announced port
(same clean proof as earlier GHS `announce_forces_exit_port`). -/
private theorem announce_forces_exit_port_qw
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
  have hExSic : ∃ s_ic < j0, ∃ l_ic u_ic, r.events.get? s_ic = some (.send e (.connect l_ic), u_ic) := by
    by_cases hAdj0 : (CompletedJoinGraph W r j0).Adj (W.source e) (W.target e)
    · obtain ⟨j_c0, hjc0Lt, hCompOr0, _⟩ := first_edge_completion_qw onePort hAdj0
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
      have hOutEmpty0 := internal_step_empty_outbox_qw run evJ0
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
  have hNoInstSicJ0 : NoInstallation r (W.source e) s_ic j0 := by
    intro z hsicLeZ hzLtJ0 u_z q_z L_z f_z mode_z tl_z evZ hdZ
    obtain ⟨z1, hsicLeZ1, hz1LtJ0, hNoInstZ1, u_z1, q_z1, L_z1, f_z1, mode_z1, tl_z1, evZ1, hdZ1⟩ :=
      first_installation_qw ⟨z, hsicLeZ, hzLtJ0, u_z, q_z, L_z, f_z, mode_z, tl_z, evZ, hdZ⟩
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
              have hOutE := internal_step_empty_outbox_qw run evQv0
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
              rw [W.source_reverse, internal_step_empty_outbox_qw run ev0] at hMem; cases hMem
          exact (level_core_const_qw run hqv0LtCv0.le hNoQ).1.symm.trans hLevCv0
        · have hM2 := (hWinQv0 j_v1 hLt hLe).2.2.1
          rwa [W.source_reverse] at hM2
      · have hC := (level_core_const_qw run (Nat.le_of_not_ge hLe)
          (fun t0 ht1 ht2 => hNoExitV0.1 t0 ht1 (ht2.trans (hjv1LtJ0.trans (Nat.lt_succ_self j0))))).1
        exact hC.trans hLevCv0
    have hLz1LeJ0 : L_z1 ≤ k_0 := by
      have hPost : (r.stateAt (z1 + 1) (.inl (W.source e))).level = L_z1 := by
        have hP : r.stateAt (z1 + 1) = u_z1 := by simp only [Path.stateAt, evZ1]
        rw [hP, service_head_effect run.2 evZ1 hdZ1]; exact dispatch_initiate_sets_level_qw _ _ _ _ _ _ _
      have hM := level_mono_le_qw run (W.source e) hEarlier (Nat.succ_le_of_lt hz1LtJ0) hj0LtA.le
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
      obtain ⟨j_c1, hjc1Lt, hCompOr1, hFreshC1⟩ := first_edge_completion_qw onePort hAdjJ0'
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
          (level_core_const_qw run hsicLeZ1 hNoInstZ1).1.trans hLevSic
        have hMonoJv1Z1 := level_mono_le_qw run (W.source e) hEarlier
          (hjv1LtSv1.trans (hsv1Lt.trans hdz1Lt)).le (hz1LtJ0.trans hj0LtA).le
        omega
      · exact absurd hDrop (Nat.not_lt.mpr (strict_initiate_wave_no_level_drop run
          (hEarlier d_drop (by omega)).wave _))
  have hNoInstJ0Zi : NoInstallation r (W.source e) j0 z_i :=
    no_installation_of_level_eq_qw run hEarlier hziLtA.le hLevEq
  have hNoInstSicZi : NoInstallation r (W.source e) s_ic z_i := by
    intro t0 ht1 ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
    by_cases htLt : t0 < j0
    · exact hNoInstSicJ0 t0 ht1 htLt u0 q0 L0 f0 m0 tl0 ev0 hd0
    · exact hNoInstJ0Zi t0 (Nat.le_of_not_lt htLt) ht2 u0 q0 L0 f0 m0 tl0 ev0 hd0
  exact wave_boundary_connect_sender_exits_on_connect_port run distinct onePort
    (j := a) (le_refl a) (hsicLtJ0.trans hj0LtZi) hziLtA
    hEarlier forestA hNoDoubleA hCRParA hFreshA
    hSendIc hNoInstSicZi evZi hdZi

/-- Helper: if `m_v < a` is an exit from `(l_s, some f_s)` (`0 < l_s`), then
there exists `k_w < m_v` and `x_w` with `WinningParentReportAt r x_w k_w` in `(l_s, some f_s)`. -/
private theorem exit_gives_winning_report_qw
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a l_s f_s m_v : Nat} {v : Node} {u_v : Config Node Port}
    {q_v : Port} {L_v f_v' : Nat} {mode_v' : Mode} {tl_v : List (Port × Packet)}
    (hlPos : 0 < l_s) (hmLt : m_v < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLev : (r.stateAt m_v (.inl v)).level = l_s)
    (hCore : (r.stateAt m_v (.inl v)).core = some f_s)
    (hEv : r.events.get? m_v = some (.internal v (), u_v))
    (hHd : (r.stateAt m_v (.inl v)).inbox = (q_v, .initiate L_v f_v' mode_v') :: tl_v) :
    ∃ k_w < m_v, ∃ x_w, WinningParentReportAt r x_w k_w ∧
      (r.stateAt k_w (.inl x_w)).level = l_s ∧ (r.stateAt k_w (.inl x_w)).core = some f_s := by
  classical
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hEx : ∃ m, m ≤ m_v ∧ ∃ w u_m q_m L_m f_m mode_m tl_m,
      (r.stateAt m (.inl w)).level = l_s ∧
      (r.stateAt m (.inl w)).core = some f_s ∧
      r.events.get? m = some (.internal w (), u_m) ∧
      (r.stateAt m (.inl w)).inbox = (q_m, .initiate L_m f_m mode_m) :: tl_m :=
    ⟨m_v, le_refl m_v, v, u_v, q_v, L_v, f_v', mode_v', tl_v, hLev, hCore, hEv, hHd⟩
  let m_min := Nat.find hEx
  obtain ⟨hmMinLe, w_min, u_min, q_min, L_min, f_min, mode_min, tl_min,
    hLevMin, hCoreMin, evMin, hdMin⟩ := Nat.find_spec hEx
  have hMinProp : ∀ m' < m_min, ∀ w' u' q' L' f'' mode'' tl',
      (r.stateAt m' (.inl w')).level = l_s →
      (r.stateAt m' (.inl w')).core = some f_s →
      r.events.get? m' = some (.internal w' (), u') →
      (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' → False := by
    intro m' hm' w' u' q' L' f'' mode'' tl' hL' hC' e' h'
    exact Nat.find_min hEx hm' ⟨(hm'.trans_le hmMinLe).le, w', u', q', L', f'', mode'', tl', hL', hC', e', h'⟩
  obtain ⟨s_c, hscLtMin, t_c, hSendSc, hCoreSc⟩ :=
    wave_boundary_minimal_fragment_exit_at_connect run distinct onePort (j := a) (le_refl a)
      hEarlier forestA (fun k hk => (hMaster k hk).1) (fun k hk => (hMaster k hk).2.1)
      (fun k hk => (hMaster k hk).2.2) l_s hlPos f_s m_min w_min q_min u_min L_min f_min mode_min tl_min
      (hmMinLe.trans_lt hmLt) hLevMin hCoreMin evMin hdMin hMinProp
  have hSrcQmin : W.source q_min = w_min :=
    (inbox_packet_has_receive run m_min (hdMin ▸ List.mem_cons_self ..)).1
  obtain ⟨k_w, hkwLtSc, x_w, hWin, hLevW, hCoreW⟩ :=
    wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a)
      (hscLtMin.trans (hmMinLe.trans_lt hmLt)) hlPos hEarlier (fun k hk => (hMaster k hk).2.1)
      hSendSc (by rwa [hSrcQmin])
  exact ⟨k_w, (hkwLtSc.trans hscLtMin).trans_le hmMinLe, x_w, hWin, hLevW, hCoreW⟩

/-- Helper: if `v = W.target p` announces `(l_s, W.weight p)` on `W.reverse p` at
`stage_v < k`, `i = W.source p` stays at `< l_s` up to `k`, and `v` reaches `level(k, v) > l_s`,
then `False`. -/
private theorem announce_peer_above_impossible_qw
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k stage_v l_s k_c : Nat} {i : Node} {p : Port}
    {u_sv : Config Node Port} {tl_sv : List (Port × Packet)}
    (hka : k + 1 = a) (hStageLtK : stage_v < k) (hlPos : 0 < l_s)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hpSrc : W.source p = i)
    (evSv : r.events.get? stage_v = some (.internal (W.target p) (), u_sv))
    (hdSv : (r.stateAt stage_v (.inl (W.target p))).inbox = (W.reverse p, .connect k_c) :: tl_sv)
    (hNotBasicSv : (wake (W.incident (W.target p)) W.weight
      {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).status (W.reverse p) ≠ .basic)
    (hReadySv : (wake (W.incident (W.target p)) W.weight
      {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).level ≤ k_c)
    (hLSv : l_s = (wake (W.incident (W.target p)) W.weight
      {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).level + 1)
    (hLevIK : (r.stateAt k (.inl i)).level < l_s)
    (hLevVK : l_s < (r.stateAt k (.inl (W.target p))).level) : False := by
  set v := W.target p
  have hkLtA : k < a := by omega
  have hStageLtA : stage_v < a := hStageLtK.trans hkLtA
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  have hWakeLevSv : (wake (W.incident v) W.weight {r.stateAt stage_v (.inl v) with inbox := tl_sv}).level =
      (r.stateAt stage_v (.inl v)).level :=
    wake_keeps_level_of_sleep_zero (fun hAsl =>
      coreless_level_invariant.stateAt run stage_v v (sleeping_core_invariant.stateAt run stage_v v hAsl))
  have hLevVSv : (r.stateAt stage_v (.inl v)).level = l_s - 1 := by omega
  have hPostSvV : (r.stateAt (stage_v + 1) (.inl v)).level = l_s - 1 := by
    have hP : r.stateAt (stage_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
    rw [hP, service_head_effect run.2 evSv hdSv]
    dsimp [dispatch, receiveConnect]
    have hNotLt : ¬ k_c < (wake (W.incident v) W.weight {r.stateAt stage_v (.inl v) with inbox := tl_sv}).level := by omega
    simp only [hNotLt, ↓reduceIte]
    split
    · dsimp [defer]; exact hWakeLevSv.trans hLevVSv
    · dsimp [emit]; exact hWakeLevSv.trans hLevVSv
  have hExZv : ∃ z, stage_v + 1 ≤ z ∧ z < k ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
      r.events.get? z = some (.internal v (), u_z) ∧
      (r.stateAt z (.inl v)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
    by_contra hNo
    have hNoI : NoInstallation r v (stage_v + 1) k := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
      hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
    have hEq := (level_core_const_qw run (Nat.succ_le_of_lt hStageLtK) hNoI).1
    change _ = (r.stateAt (stage_v + 1) (.inl v)).level at hEq
    omega
  obtain ⟨z_v, hSv1LeZv, hzvLtK, hNoInstSvZv, u_zv, q_zv, L_zv, f_zv, mode_zv, tl_zv, evZv, hdZv⟩ :=
    first_installation_qw hExZv
  have hLevZv : (r.stateAt z_v (.inl v)).level = l_s - 1 :=
    (level_core_const_qw run hSv1LeZv hNoInstSvZv).1.trans hPostSvV
  have hQzvEq : q_zv = W.reverse p := by
    rcases Nat.eq_zero_or_pos (l_s - 1) with hZero | hPos
    · have hCoreNone : (r.stateAt z_v (.inl v)).core = none := by
        cases hC : (r.stateAt z_v (.inl v)).core with
        | none => rfl
        | some f0 => exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
      have hBrRev : HasBranch (r.stateAt z_v) v (W.reverse p) := by
        have hPostBr : HasBranch (r.stateAt (stage_v + 1)) v (W.reverse p) := by
          have hP : r.stateAt (stage_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
          rw [HasBranch, hP, service_head_effect run.2 evSv hdSv]
          dsimp [dispatch, receiveConnect]
          have hNotLt : ¬ k_c < (wake (W.incident v) W.weight {r.stateAt stage_v (.inl v) with inbox := tl_sv}).level := by omega
          simp only [hNotLt, ↓reduceIte, hNotBasicSv, emit]
          have hNotRej : (wake (W.incident v) W.weight {r.stateAt stage_v (.inl v) with inbox := tl_sv}).status (W.reverse p) ≠ .rejected := by
            by_cases hAsl : (r.stateAt stage_v (.inl v)).phase = .asleep
            · dsimp [wake]; simp only [hAsl, ↓reduceIte]
              split
              · exact coreless_port_not_rejected run stage_v v (sleeping_core_invariant.stateAt run stage_v v hAsl) (W.reverse p)
              · dsimp [emit, select, Function.update]
                split
                · simp
                · exact coreless_port_not_rejected run stage_v v (sleeping_core_invariant.stateAt run stage_v v hAsl) (W.reverse p)
            · dsimp [wake]; simp only [hAsl, ↓reduceIte]
              have hCoreSv : (r.stateAt stage_v (.inl v)).core = none := by
                cases hC : (r.stateAt stage_v (.inl v)).core with
                | none => rfl
                | some f0 => exfalso; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC; omega
              exact coreless_port_not_rejected run stage_v v hCoreSv (W.reverse p)
          cases hSt : (wake (W.incident v) W.weight {r.stateAt stage_v (.inl v) with inbox := tl_sv}).status (W.reverse p) with
          | branch => rfl
          | basic => exact (hNotBasicSv hSt).elim
          | rejected => exact (hNotRej hSt).elim
        exact branch_persists run.2 hSv1LeZv hPostBr
      obtain ⟨s_c, hscLtZv, t_c, hSendSc⟩ :=
        wave_boundary_zero_exit_at_connect run distinct onePort (hzvLtK.trans hkLtA) hEarlier forestA
          (hLevZv.trans hZero) evZv hdZv
      have hBrQzv : HasBranch (r.stateAt z_v) v q_zv := by
        have hSrcQ : W.source q_zv = v := (inbox_packet_has_receive run z_v (hdZv ▸ List.mem_cons_self ..)).1
        have hB := branch_persists run.2 hscLtZv.le (sent_connect_has_branch run hSendSc)
        rwa [hSrcQ] at hB
      exact Option.some.inj ((coreless_branch_is_wake_choice run hCoreNone hBrQzv).symm.trans
        (coreless_branch_is_wake_choice run hCoreNone hBrRev))
    · exact announce_forces_exit_port_qw run distinct onePort
        (Nat.lt_of_lt_of_le (Nat.lt_succ_self stage_v) hSv1LeZv) (hzvLtK.trans hkLtA)
        hEarlier forestA (W.source_reverse p) evSv hdSv hReadySv hNotBasicSv evZv hdZv
        (hLevVSv.trans hLevZv.symm) (by rw [hLevZv]; exact hPos)
  subst q_zv
  obtain ⟨s_zv, d_zv, hsZvLtD, hdZvLtZv, u_szv, u_dzv, hSendZv, hRecZv⟩ :=
    inbox_packet_has_send_and_receive_qw run (hdZv ▸ List.mem_cons_self ..)
  rw [W.reverse_reverse] at hSendZv hRecZv
  have hStrictZv : l_s - 1 < L_zv := by
    have hPend : Packet.initiate L_zv f_zv mode_zv ∈ pendingOn W.toLinks (r.stateAt z_v) p := by
      unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
      rw [hdZv]; simp [portPayloads]
    have h := (hEarlier z_v (hzvLtK.trans hkLtA)).wave.strictPending p L_zv f_zv mode_zv hPend
    rw [← hLevZv]; exact h
  have hLzvEq : L_zv = l_s ∧ f_zv = W.weight p := by
    have hLevSzuLe : (r.stateAt s_zv (.inl i)).level ≤ l_s - 1 := by
      have hM := level_mono_le_qw run i hEarlier (hsZvLtD.trans (hdZvLtZv.trans hzvLtK)).le hkLtA.le
      omega
    obtain ⟨_, _, _, _, _, hCases⟩ := sent_initiate_handler_cases run hSendZv
    rcases hCases with ⟨hLeq, _⟩ | ⟨_, _, _, _, hCompCases⟩
    · rw [hpSrc] at hLeq; omega
    · rcases hCompCases with ⟨_, hLeq⟩ | ⟨_, hLeq, hFeq, _⟩
      · rw [hpSrc] at hLeq; omega
      · rw [hpSrc] at hLeq; exact ⟨by omega, hFeq⟩
  have hPostZv : (r.stateAt (z_v + 1) (.inl v)).level = l_s ∧
      (r.stateAt (z_v + 1) (.inl v)).core = some (W.weight p) := by
    have hP : r.stateAt (z_v + 1) = u_zv := by simp only [Path.stateAt, evZv]
    rw [hP, service_head_effect run.2 evZv hdZv]
    exact ⟨(dispatch_initiate_sets_level_qw ..).trans hLzvEq.1,
      (dispatch_initiate_sets_core_qw ..).trans (congrArg some hLzvEq.2)⟩
  have hExMv : ∃ z, z_v + 1 ≤ z ∧ z < k ∧ ∃ u_z q_z L_z f_z mode_z tl_z,
      r.events.get? z = some (.internal v (), u_z) ∧
      (r.stateAt z (.inl v)).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z := by
    by_contra hNo
    have hNoI : NoInstallation r v (z_v + 1) k := fun z h1 h2 u_z q_z L_z f_z mode_z tl_z eZ hZ =>
      hNo ⟨z, h1, h2, u_z, q_z, L_z, f_z, mode_z, tl_z, eZ, hZ⟩
    have hEq := (level_core_const_qw run (Nat.succ_le_of_lt hzvLtK) hNoI).1
    change _ = (r.stateAt (z_v + 1) (.inl v)).level at hEq
    omega
  obtain ⟨m_v, hZv1LeMv, hmvLtK, hNoInstZvMv, u_mv, q_mv, L_mv, f_mv, mode_mv, tl_mv, evMv, hdMv⟩ :=
    first_installation_qw hExMv
  have hStateMv := level_core_const_qw run hZv1LeMv hNoInstZvMv
  obtain ⟨k_w, hkwLtMv, x_w, hWin, hLevW, hCoreW⟩ :=
    exit_gives_winning_report_qw run distinct onePort hlPos (hmvLtK.trans hkLtA) hEarlier forestA
      (hStateMv.1.trans hPostZv.1) (hStateMv.2.trans hPostZv.2) evMv hdMv
  obtain ⟨trace, _, _⟩ := wave_boundary_winning_report_both_searching run (hkwLtMv.trans (hmvLtK.trans hkLtA)) hEarlier hWin
  have hWtEq : W.weight trace.parent = W.weight p := by
    have h1 := wave_boundary_winning_report_is_core_edge run distinct onePort (hkwLtMv.trans (hmvLtK.trans hkLtA))
      hEarlier forestA (hMaster k_w (hkwLtMv.trans (hmvLtK.trans hkLtA))).2.2 trace
    have h2 : trace.localInstall.core = W.weight p := by
      have hC := trace.localInstall.coreAtObservation
      rw [trace.owner, hCoreW] at hC
      exact Option.some.inj hC.symm
    exact h1.trans h2
  have hGraphEdge : ∀ q : Port, s(W.source q, W.target q) ∈ W.graph.edgeSet := fun q =>
    (W.adjacent_iff _ _).mpr ⟨q, rfl, rfl⟩
  have hEdgeEq : s(W.source trace.parent, W.target trace.parent) = s(W.source p, W.target p) :=
    distinct (hGraphEdge trace.parent) (hGraphEdge p) (by simpa only [← W.correct_weight] using hWtEq)
  rw [hpSrc, Sym2.eq_iff] at hEdgeEq
  rcases hEdgeEq with ⟨hSrcI, _⟩ | ⟨_, hTgtI⟩
  · have hLevIKw : (r.stateAt k_w (.inl i)).level = l_s := by rw [← hSrcI, trace.owner]; exact hLevW
    have hM := level_mono_le_qw run i hEarlier (hkwLtMv.trans hmvLtK).le hkLtA.le
    omega
  · have hPeer := (wave_boundary_winning_report_peer_level_core run distinct onePort
      (hkwLtMv.trans (hmvLtK.trans hkLtA)) hEarlier forestA (hMaster k_w (hkwLtMv.trans (hmvLtK.trans hkLtA))).2.2 trace).1
    rw [hTgtI, trace.owner, hLevW] at hPeer
    have hM := level_mono_le_qw run i hEarlier
      ((trace.sendBeforeDelivery.trans trace.deliveryBeforeComparison).trans (hkwLtMv.trans hmvLtK)).le hkLtA.le
    omega

/-- Unconditional refutation of Component 6 (`quietWave`) of `WaveBoundaryCertificate`
at the minimal failure index `a`. -/
theorem wave_boundary_quiet_wave_impossible
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a : Nat} {i : Node} {p : Port} {l f : Nat} {u : Config Node Port} {tail : List (Port × Packet)}
    (haPos : 0 < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (evA : r.events.get? a = some (.internal i (), u))
    (headA : (r.stateAt a (.inl i)).inbox = (p, .initiate l f .settled) :: tail)
    (hNonQuiet : (r.stateAt a (.inl i)).testing ≠ none ∨ 0 < (r.stateAt a (.inl i)).reportsDue) :
    False := by
  have hExtEarlier : ∀ b < a, ExtendedBoundaryCertificate W r b := fun b hb => (hEarlier b hb).ext
  obtain ⟨⟨s_i, hsiLtA, t_s, p_s, l_s, f_s, tail_s, hlsPos, evSi, headSi, hNoInstSiA, hEpochSi,
    k_s, d_s, root_s, stage_s, _, _, _, _, _⟩, _⟩ :=
    positive_settled_wave_epoch_package run distinct onePort hExtEarlier forestA evA headA hNonQuiet
  have hMaster := wave_boundary_trigger_master run distinct onePort hEarlier forestA
  set k := a - 1
  have hka : k + 1 = a := Nat.sub_add_cancel haPos
  have hkLtA : k < a := by omega
  have hpSrc : W.source p = i := (inbox_packet_has_receive run a (headA ▸ List.mem_cons_self ..)).1
  obtain ⟨k_a, d_a, hkaLtDa, hdaLtA, u_ka, u_da, hSendKa, hRecDa⟩ :=
    inbox_packet_has_send_and_receive_qw run (headA ▸ List.mem_cons_self ..)
  have hkaLtA : k_a < a := hkaLtDa.trans hdaLtA
  have hLevKa : (r.stateAt k_a (.inl (W.target p))).level = l := by
    have h := sent_settled_initiate_has_sender_level run hSendKa
    rwa [W.source_reverse] at h
  rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hsiLtA) with hsi1LtA | hsi1EqA
  · -- Case 1: `s_i + 1 < a`, so `s_i < k` and `i` is in `(l_s, some f_s)` at BOTH `k` and `a`!
    have hStateK := hEpochSi k (by omega) hkLtA.le
    have hStateA := hEpochSi a hsiLtA (le_refl a)
    have hPendK : Packet.initiate l f .settled ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse p) :=
      inbox_mem_succ_implies_pending_qw run hpSrc (by rw [hka, headA]; exact List.mem_cons_self ..)
    have hStrictL : l_s < l := by
      have h := (hEarlier k hkLtA).wave.strictPending (W.reverse p) l f .settled hPendK
      rw [W.target_reverse, hpSrc, hStateK.2.1] at h; exact h
    have hAboveV : l_s < (r.stateAt a (.inl (W.target p))).level := by
      have hM := level_mono_le_qw run (W.target p) hEarlier hkaLtA.le (le_refl a)
      omega
    have hAdjK : (CompletedJoinGraph W r k).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) := by
      have hAdjKa := (hEarlier k_a hkaLtA).ext.boundary.completedInitiate (W.reverse p) l f .settled u_ka hSendKa
      exact completed_join_graph_mono W (by omega : k_a ≤ k) hAdjKa
    have hSide := wave_boundary_neighbor_above_forces_side_connect run distinct onePort hka hlsPos
      hEarlier forestA (by rw [W.target_reverse, hpSrc]; exact hStateK.2.1)
      (by rw [W.target_reverse, hpSrc]; exact hStateK.2.2.1)
      (by rw [W.target_reverse, hpSrc]; exact hStateA.2.1)
      hAdjK (by rw [W.source_reverse]; exact hAboveV)
    have hConnectEx : ∃ s_c < a, ∃ q_c t_c,
        r.events.get? s_c = some (.send q_c (.connect l_s), t_c) ∧
        (r.stateAt s_c (.inl (W.source q_c))).core = some f_s := by
      rcases hSide with ⟨w, q_w, s_c, t_c, _, hscLtA, hSendSc, hSrcQw, hCoreSc⟩ | ⟨s_c, hscLtA, t_c, hSendSc, hCoreSc⟩
      · exact ⟨s_c, hscLtA, q_w, t_c, hSendSc, by rwa [hSrcQw]⟩
      · exact ⟨s_c, hscLtA, W.reverse (W.reverse p), t_c, hSendSc, by rwa [W.source_reverse]⟩
    obtain ⟨s_c, hscLtA, q_c, t_c, hSendSc, hCoreSc⟩ := hConnectEx
    obtain ⟨k_w, hkwLtSc, x_w, hWin, hLevW, hCoreW⟩ :=
      wave_boundary_connect_has_earlier_winning_report run (j := a) (le_refl a) hscLtA hlsPos
        hEarlier (fun z hz => (hMaster z hz).2.1) hSendSc hCoreSc
    let t0 := max (s_i + 1) k_w
    have ht0LtA : t0 < a := max_lt hsi1LtA (hkwLtSc.trans hscLtA)
    have hStateT0 := hEpochSi t0 (by omega) ht0LtA.le
    exact wave_boundary_winning_report_excludes_searching run distinct onePort (j := a) (le_refl a)
      (hkwLtSc.trans hscLtA) hlsPos hEarlier forestA
      (fun z hz => (hMaster z hz).1) (fun z hz => (hMaster z hz).2.1) (fun z hz => (hMaster z hz).2.2)
      hWin hLevW hCoreW (le_max_right _ _) ht0LtA hStateT0.2.1 hStateT0.2.2.1 hStateT0.1
  · -- Case 2: `s_i + 1 = a`, so `s_i = k`!
    have hkEqSi : k = s_i := by omega
    have hsika : s_i + 1 = a := hsi1EqA
    have hTailEq : tail_s = (p, .initiate l f .settled) :: tail := by
      have hP : r.stateAt a = t_s := by rw [← hsika]; simp only [Path.stateAt, evSi]
      have hInb : (r.stateAt a (.inl i)).inbox = tail_s := by
        rw [hP, service_head_effect run.2 evSi headSi]
        dsimp [dispatch, receiveInitiate, probe]
        split
        · dsimp [relayReport]; split <;> rfl
        · rfl
      rw [headA] at hInb; exact hInb.symm
    have hp_sSrc : W.source p_s = i := (inbox_packet_has_receive run s_i (headSi ▸ List.mem_cons_self ..)).1
    have hPendPs : Packet.initiate l_s f_s .searching ∈ pendingOn W.toLinks (r.stateAt s_i) (W.reverse p_s) := by
      unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
      rw [W.target_reverse, hp_sSrc, W.reverse_reverse, headSi]; simp [portPayloads]
    have hPendP : Packet.initiate l f .settled ∈ pendingOn W.toLinks (r.stateAt s_i) (W.reverse p) := by
      unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
      rw [W.target_reverse, hpSrc, W.reverse_reverse, headSi, hTailEq]
      simp [portPayloads]
    have hRevEq := (hEarlier s_i hsiLtA).wave.uniqueIncoming (W.reverse p_s) (W.reverse p)
      l_s f_s .searching l f .settled
      ((W.target_reverse p_s).trans (hp_sSrc.trans ((W.target_reverse p).trans hpSrc).symm)) hPendPs hPendP
    have hpEq : p_s = p := by
      have h := congrArg W.reverse hRevEq; rwa [W.reverse_reverse, W.reverse_reverse] at h
    subst p_s
    have hLsLtL : l_s < l := by
      have hInc := (hEarlier s_i hsiLtA).wave.increasingWire (W.reverse p)
      unfold pendingOn at hInc
      rw [W.target_reverse, hpSrc, W.reverse_reverse, headSi, hTailEq] at hInc
      simp only [portPayloads, List.filterMap_cons, List.cons_append, ↓reduceIte,
        initiateLevel?] at hInc
      rw [List.pairwise_cons] at hInc
      exact hInc.1 l (List.mem_cons_self ..)
    have hLevISi : (r.stateAt s_i (.inl i)).level < l_s := by
      have h := (hEarlier s_i hsiLtA).wave.strictPending (W.reverse p) l_s f_s .searching hPendPs
      rwa [W.target_reverse, hpSrc] at h
    obtain ⟨k_s', d_s', hks'Lt, hds'Lt, u_ks', u_ds', hSendKs', hRecDs'⟩ :=
      inbox_packet_has_send_and_receive_qw run (headSi ▸ List.mem_cons_self ..)
    obtain ⟨k_a', d_a', hka'Lt, hda'Lt, u_ka', u_da', hSendKa', hRecDa'⟩ :=
      inbox_packet_has_send_and_receive_qw run (headSi ▸ List.mem_cons_of_mem _ (hTailEq ▸ List.mem_cons_self ..))
    have hks'LtSi : k_s' < s_i := hks'Lt.trans hds'Lt
    have hka'LtSi : k_a' < s_i := hka'Lt.trans hda'Lt
    obtain ⟨b_a, hbaLtKa', u_ba, _, _, _, hZeroRepBa, hBeforeBa⟩ :=
      settled_send_staging_sender_quiet run hExtEarlier (hka'LtSi.trans hsiLtA) hSendKa'
    rw [W.source_reverse] at hZeroRepBa
    have hLevKa' : (r.stateAt k_a' (.inl (W.target p))).level = l := by
      have h := sent_settled_initiate_has_sender_level run hSendKa'
      rwa [W.source_reverse] at h
    have hLevVSi : l_s < (r.stateAt s_i (.inl (W.target p))).level := by
      have hM := level_mono_le_qw run (W.target p) hEarlier hka'LtSi.le hsiLtA.le
      omega
    have hks'LtKa' : k_s' < k_a' := by
      by_contra hGe
      have hka'LeKs' : k_a' ≤ k_s' := Nat.le_of_not_lt hGe
      have hM := level_mono_le_qw run (W.target p) hEarlier hka'LeKs' (hks'LtSi.trans hsiLtA).le
      rcases sent_initiate_has_sender_level_or_successor run hSendKs' with hEq | hSucc
      · rw [W.source_reverse] at hEq; omega
      · rw [W.source_reverse] at hSucc; omega
    have hks'LtBa : k_s' < b_a := hBeforeBa k_s' l_s f_s .searching u_ks' hks'LtKa' hSendKs'
    have hCountedContra : l_s = (r.stateAt k_s' (.inl (W.target p))).level → False := by
      intro hLeq
      have hCounted : CountedSearchSend (G := W.toLinks) r (W.target p) k_s' :=
        ⟨W.reverse p, l_s, f_s, u_ks', hSendKs', W.source_reverse p, hLeq⟩
      obtain ⟨a_u, hauLtBa, orig, hOrigEq⟩ :=
        wave_boundary_zero_reportsDue_debits_all_counted_sends run (hbaLtKa'.trans (hka'LtSi.trans hsiLtA))
          hks'LtBa hEarlier hCounted hZeroRepBa
      have hInstLtSi : orig.epoch.installation < s_i :=
        orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans
          (orig.debit.deliveryBeforeService.trans (hauLtBa.trans (hbaLtKa'.trans hka'LtSi))))
      have hSendOrig := orig.epoch.sendEvent
      rw [hOrigEq, hSendKs'] at hSendOrig
      injection hSendOrig with hPair; injection hPair with hAct _
      injection hAct with hPortEq hPktEq; injection hPktEq with hLevOrig _ _
      have hTgtEq : W.target orig.debit.port = i := by rw [← hPortEq, W.target_reverse, hpSrc]
      have hPostInst : (r.stateAt (orig.epoch.installation + 1) (.inl i)).level = l_s := by
        have hEvI := orig.epoch.installationEvent
        have hHdI := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
        rw [orig.epoch.installationHead, List.map_cons] at hHdI
        rw [hTgtEq] at hEvI hHdI
        have hP : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvI]
        rw [hP, service_head_effect run.2 hEvI hHdI.symm, dispatch_initiate_sets_level_qw, ← hLevOrig]
      have hM := level_mono_le_qw run i hEarlier (Nat.succ_le_of_lt hInstLtSi) hsiLtA.le
      change (r.stateAt (orig.epoch.installation + 1) (.inl i)).level ≤ _ at hM
      omega
    obtain ⟨stage_v, hStageLtKs', u_sv, evSv, hOutWin, hCasesKs'⟩ := sent_initiate_handler_cases run hSendKs'
    rcases hCasesKs' with ⟨hLeq, _⟩ | ⟨k_c, tl_sv, hdSv, hCompSv, hCompCases⟩
    · rw [W.source_reverse] at hLeq; exact hCountedContra hLeq
    · rcases hCompCases with ⟨_, hLeq⟩ | ⟨hReadySv, hLSv, _, _⟩
      · rw [W.source_reverse] at hLeq; exact hCountedContra hLeq
      · rw [W.source_reverse] at evSv hdSv hOutWin hCompSv hReadySv hLSv
        have hNotBasicSv : (wake (W.incident (W.target p)) W.weight
            {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).status (W.reverse p) ≠ .basic := by
          rcases hCompSv with hL | hM
          · omega
          · exact hM
        have hWakeLevSv : (wake (W.incident (W.target p)) W.weight
            {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).level =
            (r.stateAt stage_v (.inl (W.target p))).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run stage_v (W.target p)
              (sleeping_core_invariant.stateAt run stage_v (W.target p) hAsl))
        have hLevStageEq : (r.stateAt k_s' (.inl (W.target p))).level = (r.stateAt stage_v (.inl (W.target p))).level := by
          have hStepPost : (r.stateAt (stage_v + 1) (.inl (W.target p))).level = (r.stateAt stage_v (.inl (W.target p))).level := by
            have hP : r.stateAt (stage_v + 1) = u_sv := by simp only [Path.stateAt, evSv]
            rw [hP, service_head_effect run.2 evSv hdSv]
            dsimp [dispatch, receiveConnect]
            have hNotLt : ¬ k_c < (wake (W.incident (W.target p)) W.weight
                {r.stateAt stage_v (.inl (W.target p)) with inbox := tl_sv}).level := by omega
            simp only [hNotLt, ↓reduceIte]
            split
            · dsimp [defer]; exact hWakeLevSv
            · dsimp [emit]; exact hWakeLevSv
          have hNoInst : NoInstallation r (W.target p) (stage_v + 1) k_s' := by
            intro z hz1 hz2 _ _ _ _ _ _ evZ _
            have hMem := hOutWin z (Nat.lt_of_succ_le hz1) hz2.le
            rw [internal_step_empty_outbox_qw run evZ] at hMem; simp at hMem
          exact (level_core_const_qw run (Nat.succ_le_of_lt hStageLtKs') hNoInst).1.trans hStepPost
        exact announce_peer_above_impossible_qw run distinct onePort hsika (hStageLtKs'.trans hks'LtSi) hlsPos
          hEarlier forestA hpSrc evSv hdSv hNotBasicSv hReadySv (by omega) hLevISi hLevVSi

/-- Master Wave-Boundary Failure Reduction V7: eliminates Component 6
(`quietWave`) losslessly from `first_wave_boundary_failure_v6`, leaving only
**2 residual arms**: Component 3 (`staging`) and Component 5 (`origins` Case 2). -/
theorem first_wave_boundary_failure_v7 [Fintype Node]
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
                epoch.requestSend < replacement.installation)) := by
  obtain ⟨a, haPos, haLe, hEarlier, hSubT, hArms⟩ :=
    first_wave_boundary_failure_v6 run minimum distinct onePort fails
  have forestA : (BranchGraph W (r.stateAt a)).IsAcyclic := minimum.1.2.isAcyclic.anti hSubT
  refine ⟨a, haPos, haLe, hEarlier, hSubT, ?_⟩
  rcases hArms with hC3 | hC5 | ⟨i, p, l, f, u, tail, evA, headA, _, hNonQuiet, _⟩
  · exact Or.inl hC3
  · exact Or.inr hC5
  · exact (wave_boundary_quiet_wave_impossible run distinct onePort haPos hEarlier forestA
      evA headA hNonQuiet).elim


end DistributedAlgorithms.GHS.Protocol

