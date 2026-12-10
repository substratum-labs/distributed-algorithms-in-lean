import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryUniqueConnect
import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveForwardV1
import DistributedAlgorithms.IOA.AsyncGHSCorelessCompletedLinks
import DistributedAlgorithms.IOA.AsyncGHSReportDebitIdentity

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If `(e, .initiate l_h f_h mode_h)` is in `(r.stateAt (m + 1) (.inl (W.source e))).outbox`
and `m < k`, then either `Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt k) e`
or `W.target e` serviced `(W.reverse e, .initiate l_h f_h mode_h)` at some step `z`
with `m + 1 ≤ z < k`. -/
theorem staged_initiate_pending_or_consumed
    (run : r.IsExecution (network W.toLinks)) {m k l_h f_h : Nat} {e : Port} {mode_h : Mode}
    (hmk : m < k)
    (hStaged : (e, Packet.initiate l_h f_h mode_h) ∈ (r.stateAt (m + 1) (.inl (W.source e))).outbox) :
    Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt k) e ∨
      ∃ z, m + 1 ≤ z ∧ z < k ∧ ∃ u tl,
        r.events.get? z = some (.internal (W.target e) (), u) ∧
        (r.stateAt z (.inl (W.target e))).inbox = (W.reverse e, .initiate l_h f_h mode_h) :: tl := by
  by_cases hPendK : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt k) e
  · exact Or.inl hPendK
  · right
    have hPendM1 : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt (m + 1)) e := by
      unfold pendingOn; apply List.mem_append_right; rw [mem_portPayloads]; exact hStaged
    have hExDrop : ∃ z, m + 1 ≤ z ∧ z < k ∧
        Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt z) e ∧
        Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (z + 1)) e := by
      have hInd : ∀ d, m + 1 + d ≤ k →
          Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (m + 1 + d)) e →
          ∃ z, m + 1 ≤ z ∧ z < m + 1 + d ∧
            Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt z) e ∧
            Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (z + 1)) e := by
        intro d
        induction d with
        | zero => intro _ hN; exact (hN hPendM1).elim
        | succ d ih =>
          intro hd hN
          by_cases hPrev : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt (m + 1 + d)) e
          · exact ⟨m + 1 + d, by omega, by omega, hPrev, hN⟩
          · obtain ⟨z, hz1, hz2, hIn, hOut⟩ := ih (by omega) hPrev
            exact ⟨z, hz1, by omega, hIn, hOut⟩
      have hSub : m + 1 + (k - (m + 1)) = k := by omega
      have hRes := hInd (k - (m + 1)) (by omega) (by rwa [hSub])
      rwa [hSub] at hRes
    obtain ⟨z, hzGe, hzk, hInZ, hOutZ1⟩ := hExDrop
    cases hEvZ : r.events.get? z with
    | none =>
      have hEq : r.stateAt (z + 1) = r.stateAt z := by simp [Path.stateAt, hEvZ]
      exact (hOutZ1 (hEq ▸ hInZ)).elim
    | some next =>
      obtain ⟨actZ, uZ⟩ := next
      have hStepZ : (network W.toLinks).step (r.stateAt z) actZ uZ := run.2 z actZ uZ hEvZ
      have hPostZ : r.stateAt (z + 1) = uZ := by simp only [Path.stateAt, hEvZ]
      rw [hPostZ] at hOutZ1
      cases actZ with
      | send q pkt =>
        rw [send_preserves_pending W.toLinks hStepZ] at hOutZ1
        exact (hOutZ1 hInZ).elim
      | receive q pkt =>
        rw [receive_preserves_pending W.toLinks hStepZ] at hOutZ1
        exact (hOutZ1 hInZ).elim
      | respond _ y => exact nomatch y
      | stop j =>
        have hWireZ : uZ (.inr e) = r.stateAt z (.inr e) := by
          have hP := hStepZ.2 (.inr e)
          simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
            PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
        have hNodeZ : ∀ x, (uZ (.inl x)).inbox = (r.stateAt z (.inl x)).inbox ∧
            (uZ (.inl x)).outbox = (r.stateAt z (.inl x)).outbox := by
          intro x; have hP := hStepZ.2 (.inl x); unfold Participates at hP; split at hP
          · rw [← hP]; exact ⟨rfl, rfl⟩
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; exact ⟨rfl, rfl⟩
        have hEqP : pendingOn W.toLinks uZ e = pendingOn W.toLinks (r.stateAt z) e := by
          simp [pendingOn, wirePackets, hWireZ, (hNodeZ _).1, (hNodeZ _).2]
        rw [hEqP] at hOutZ1; exact (hOutZ1 hInZ).elim
      | invoke j _ =>
        have hWireZ : uZ (.inr e) = r.stateAt z (.inr e) := by
          have hP := hStepZ.2 (.inr e)
          simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
            PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
        have hInbZ : (uZ (.inl (W.target e))).inbox = (r.stateAt z (.inl (W.target e))).inbox := by
          have hP := hStepZ.2 (.inl (W.target e)); unfold Participates at hP; split at hP
          · rw [← hP]
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt z (.inl (W.target e))).stopped = true
            · simp [hSt]
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
              by_cases hAsl : (r.stateAt z (.inl (W.target e))).phase = .asleep
              · simp only [hAsl, ↓reduceIte]; cases least _ _ <;> rfl
              · simp [hAsl]
        have hOutSub : ∀ x, x ∈ (r.stateAt z (.inl (W.source e))).outbox →
            x ∈ (uZ (.inl (W.source e))).outbox := by
          intro x hx; have hP := hStepZ.2 (.inl (W.source e)); unfold Participates at hP; split at hP
          · rw [hP]; exact hx
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt z (.inl (W.source e))).stopped = true
            · simp [hSt, hx]
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
              by_cases hAsl : (r.stateAt z (.inl (W.source e))).phase = .asleep
              · simp only [hAsl, ↓reduceIte]
                cases least _ _ with
                | none => exact hx
                | some _ => exact List.mem_append_left _ hx
              · simp [hAsl, hx]
        exfalso; apply hOutZ1
        unfold pendingOn at hInZ ⊢
        rw [List.mem_append, List.mem_append] at hInZ ⊢
        rcases hInZ with (h1 | h2) | h3
        · left; left; rw [hInbZ]; exact h1
        · left; right; unfold wirePackets at h2 ⊢; rw [hWireZ]; exact h2
        · right; rw [mem_portPayloads] at h3 ⊢; exact hOutSub _ h3
      | internal actor u =>
        cases u
        have hWireZ := internal_preserves_wire W.toLinks hStepZ e
        have hLocalZ : localStep W.toLinks actor (r.stateAt z (.inl actor)) (.internal actor ()) (uZ (.inl actor)) := by
          have hP := hStepZ.2 (.inl actor); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hOutEmptyZ : (r.stateAt z (.inl actor)).outbox = [] := hLocalZ.2.2.2.2.1
        by_cases hAct : actor = W.target e
        · subst actor
          cases hInbZ : (r.stateAt z (.inl (W.target e))).inbox with
          | nil => exact (hLocalZ.2.2.2.1 hInbZ).elim
          | cons hd tl =>
            obtain ⟨q_z, pkt_z⟩ := hd
            have hDispZ := service_head_effect run.2 hEvZ hInbZ
            by_cases hIsHead : q_z = W.reverse e ∧ pkt_z = Packet.initiate l_h f_h mode_h
            · rcases hIsHead with ⟨rfl, rfl⟩
              exact ⟨z, hzGe, hzk, uZ, tl, hEvZ, hInbZ⟩
            · exfalso; apply hOutZ1
              unfold pendingOn at hInZ ⊢
              rw [List.mem_append, List.mem_append] at hInZ ⊢
              rcases hInZ with (h1 | h2) | h3
              · left; left
                rw [mem_portPayloads] at h1 ⊢
                rw [hInbZ, List.mem_cons] at h1
                rcases h1 with hEqPair | hInTl
                · exfalso; injection hEqPair with hq hp; exact hIsHead ⟨hq.symm, hp.symm⟩
                · have hShape := dispatch_inbox_shape (W.incident (W.target e)) W.weight
                    {r.stateAt z (.inl (W.target e)) with inbox := tl} q_z pkt_z
                  rw [← hDispZ] at hShape
                  rcases hShape with hEqI | hEqI
                  · rw [hEqI]; exact hInTl
                  · rw [hEqI]; exact List.mem_append_left _ hInTl
              · left; right; rw [hWireZ]; exact h2
              · right
                have hSrcNe : W.source e ≠ W.target e :=
                  ((W.adjacent_iff ..).mpr ⟨e, rfl, rfl⟩).ne
                have hOtherZ := internal_other_node W.toLinks hStepZ hSrcNe.symm
                rwa [hOtherZ]
        · exfalso; apply hOutZ1
          unfold pendingOn at hInZ ⊢
          rw [List.mem_append, List.mem_append] at hInZ ⊢
          rcases hInZ with (h1 | h2) | h3
          · left; left
            have hOtherI := internal_other_node W.toLinks hStepZ hAct
            rwa [hOtherI]
          · left; right; rw [hWireZ]; exact h2
          · right
            by_cases hSrcAct : W.source e = actor
            · rw [hSrcAct, mem_portPayloads, hOutEmptyZ] at h3; cases h3
            · have hOtherS := internal_other_node W.toLinks hStepZ (Ne.symm hSrcAct)
              rwa [hOtherS]

/-- Helper: `dispatch` on `.connect tag` preserves `s.level` whenever `wake`
preserves `s.level`. -/
private theorem dispatch_connect_keeps_level
    (ports : List Port) (w : Port → Nat) (s : State Port) (p : Port) (tag : Nat)
    (hWake : (wake ports w s).level = s.level) :
    (dispatch ports w s p (.connect tag)).level = s.level := by
  simp only [dispatch, receiveConnect]
  split
  · cases (wake ports w s).core with
    | none => exact hWake
    | some _ => by_cases h : (wake ports w s).phase = .searching <;> simp [h, emit, select, hWake]
  · by_cases h : (wake ports w s).status p = .basic <;> simp [h, defer, emit, hWake]

/-- Helper: when `receiveInitiate` runs on `s` at port `q_inst` and `e ∈ ports`
with `e ≠ q_inst` and `s.status e = .branch`, `(e, .initiate l f mode)` is in
the post-state outbox. -/
private theorem receiveInitiate_queues_branch_child'
    (s : State Port) (ports : List Port) (w : Port → Nat)
    {q_inst e : Port} {l f : Nat} {mode : Mode}
    (hMem : e ∈ ports) (hNe : e ≠ q_inst) (hBr : s.status e = .branch) :
    (e, Packet.initiate l f mode) ∈ (receiveInitiate ports w s q_inst l f mode).outbox := by
  have hInChild : e ∈ ports.filter (fun r => r != q_inst && s.status r == .branch) := by
    simp [List.mem_filter, hMem, hNe, hBr]
  have hInNext : (e, Packet.initiate l f mode) ∈
      s.outbox ++ (ports.filter (fun r => r != q_inst && s.status r == .branch)).map
        (fun r => (r, Packet.initiate l f mode)) :=
    List.mem_append_right _ (List.mem_map.mpr ⟨e, hInChild, rfl⟩)
  unfold receiveInitiate
  cases mode with
  | searching =>
    simp only [↓reduceIte]
    unfold probe
    split
    · unfold relayReport
      split
      · split
        · exact hInNext
        · simp only [emit, List.mem_append]; exact Or.inl (List.mem_append.mp hInNext)
      · exact hInNext
    · simp only [emit, List.mem_append]; exact Or.inl (List.mem_append.mp hInNext)
  | settled =>
    simp only [reduceCtorEq, ↓reduceIte]
    exact hInNext

/-- Helper: given `m1 ≤ m2` and an `Initiate` installation at `(v, m2)`, there
exists a first `Initiate` installation `z ∈ [m1, m2]` at `v` with
`NoInstallation r v m1 z` and preserved `(level, core)` from `m1` to `z`. -/
private theorem first_initiate_in_window
    (run : r.IsExecution (network W.toLinks)) {m1 m2 : Nat} {v : Node}
    {u2 : Config Node Port} {q2 : Port} {l2 f2 : Nat} {m2' : Mode} {tl2 : List (Port × Packet)}
    (hle : m1 ≤ m2)
    (hEv2 : r.events.get? m2 = some (.internal v (), u2))
    (hHd2 : (r.stateAt m2 (.inl v)).inbox = (q2, .initiate l2 f2 m2') :: tl2) :
    ∃ z, m1 ≤ z ∧ z ≤ m2 ∧ NoInstallation r v m1 z ∧
      (r.stateAt z (.inl v)).level = (r.stateAt m1 (.inl v)).level ∧
      (r.stateAt z (.inl v)).core = (r.stateAt m1 (.inl v)).core ∧
      ∃ u q l f mode tl,
        r.events.get? z = some (.internal v (), u) ∧
        (r.stateAt z (.inl v)).inbox = (q, .initiate l f mode) :: tl := by
  classical
  have hEx : ∃ d, ∃ u q l f mode tl,
      r.events.get? (m1 + d) = some (.internal v (), u) ∧
      (r.stateAt (m1 + d) (.inl v)).inbox = (q, .initiate l f mode) :: tl :=
    ⟨m2 - m1, u2, q2, l2, f2, m2', tl2, by rwa [Nat.add_sub_cancel' hle], by rwa [Nat.add_sub_cancel' hle]⟩
  let d := Nat.find hEx
  have hdLe : d ≤ m2 - m1 := Nat.find_min' hEx ⟨u2, q2, l2, f2, m2', tl2,
    by rwa [Nat.add_sub_cancel' hle], by rwa [Nat.add_sub_cancel' hle]⟩
  obtain ⟨u, q, l, f, mode, tl, hEv, hHd⟩ := Nat.find_spec hEx
  have hNoInst : NoInstallation r v m1 (m1 + d) := by
    intro k hk1 hk2 uk qk lk fk mk tlk hEvK hHdK
    refine Nat.find_min hEx (show k - m1 < d by omega) ⟨uk, qk, lk, fk, mk, tlk, ?_, ?_⟩
    · rwa [Nat.add_sub_cancel' hk1]
    · rwa [Nat.add_sub_cancel' hk1]
  have hMeta := metadata_preserved_without_installation run (by omega : m1 ≤ m1 + d) hNoInst
  exact ⟨m1 + d, by omega, by omega, hNoInst, hMeta.2.1, hMeta.1, u, q, l, f, mode, tl, hEv, hHd⟩

/-- Base case (`l = 0`): under `distinct`, `onePort`,
`∀ b < a, WaveBoundaryCertificate W r b`, and acyclic `BranchGraph W (r.stateAt a)`,
if a node `w` at `level = 0` installs an `Initiate` on port `q` at step `m < a`,
then `w` already sent `(q, .connect 0)` at some strictly earlier step `s_c < m`. -/
theorem wave_boundary_zero_exit_at_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a m : Nat} {w : Node} {q : Port}
    {u_m : Config Node Port} {L f' : Nat} {mode' : Mode} {tl_m : List (Port × Packet)}
    (hmLt : m < a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hLev0 : (r.stateAt m (.inl w)).level = 0)
    (hEvM : r.events.get? m = some (.internal w (), u_m))
    (hHdM : (r.stateAt m (.inl w)).inbox = (q, .initiate L f' mode') :: tl_m) :
    ∃ s_c < m, ∃ t_c, r.events.get? s_c = some (.send q (.connect 0), t_c) := by
  have hCoreNone : (r.stateAt m (.inl w)).core = none := by
    cases hC : (r.stateAt m (.inl w)).core with
    | none => rfl
    | some f =>
      exfalso
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hL, _⟩ := stored_core_has_seed run hC
      omega
  have hSrcQ : W.source q = w := (inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)).1
  obtain ⟨_, d_m, hdLt, _, hRecvM⟩ := inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)
  obtain ⟨s_m, hsLt, u_sm, hSendM, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvM
  have hAdjM : (CompletedJoinGraph W r m).Adj (W.source q) (W.target q) := by
    have hC := (hEarlier s_m (by omega)).ext.boundary.completedInitiate (W.reverse q) L f' mode' u_sm hSendM
    rw [W.source_reverse, W.target_reverse] at hC
    exact (completed_join_graph_mono W (by omega : s_m ≤ m) hC).symm
  have hForestM : (BranchGraph W (r.stateAt m)).IsAcyclic :=
    forestA.anti (branch_graph_mono W run.2 hmLt.le)
  have hLinkedM : InitiatesUseCompletedLinks W r m :=
    fun k hk => (hEarlier k (by omega)).ext.boundary.completedInitiate
  have hBrM : HasBranch (r.stateAt m) w q := by
    have h := (completed_link_marks_both_ends run distinct onePort hAdjM hForestM hLinkedM).1
    rwa [hSrcQ] at h
  -- Find earliest `k0 < m` with `HasBranch (r.stateAt (k0 + 1)) w q`.
  have hNotBr0 : ¬ HasBranch (r.stateAt 0) w q := by
    have hInit := run.1 (.inl w)
    simp [PointToPoint.family, endpoints, process] at hInit
    unfold HasBranch; change (r.start (.inl w)).status q ≠ .branch
    rw [hInit]; simp [initial]
  have hExBr : ∃ k0 < m, ¬ HasBranch (r.stateAt k0) w q ∧ HasBranch (r.stateAt (k0 + 1)) w q := by
    have hInd : ∀ d, d ≤ m → HasBranch (r.stateAt d) w q →
        ∃ k0 < d, ¬ HasBranch (r.stateAt k0) w q ∧ HasBranch (r.stateAt (k0 + 1)) w q := by
      intro d
      induction d with
      | zero => intro _ hB; exact (hNotBr0 hB).elim
      | succ d ih =>
        intro _ hB
        by_cases hPrev : HasBranch (r.stateAt d) w q
        · obtain ⟨k0, hk0, hN, hY⟩ := ih (by omega) hPrev; exact ⟨k0, by omega, hN, hY⟩
        · exact ⟨d, Nat.lt_succ_self d, hPrev, hB⟩
    exact hInd m (le_refl m) hBrM
  obtain ⟨k0, hk0Lt, hNotBrK0, hBrK01⟩ := hExBr
  have hCoreNoneK0 : (r.stateAt k0 (.inl w)).core = none := by
    cases hC : (r.stateAt k0 (.inl w)).core with
    | none => rfl
    | some f =>
      exfalso
      have hP := core_present_persists run hk0Lt.le (show (r.stateAt k0 (.inl w)).core ≠ none by rw [hC]; simp)
      exact hP hCoreNone
  have hLevK0 : (r.stateAt k0 (.inl w)).level = 0 := coreless_level_invariant.stateAt run k0 w hCoreNoneK0
  cases hEvK0 : r.events.get? k0 with
  | none =>
    have hEq : r.stateAt (k0 + 1) = r.stateAt k0 := by simp [Path.stateAt, hEvK0]
    exact (hNotBrK0 (hEq ▸ hBrK01)).elim
  | some next =>
    obtain ⟨actK0, uK0⟩ := next
    have hPostK0 : r.stateAt (k0 + 1) = uK0 := by simp only [Path.stateAt, hEvK0]
    rcases new_branch_stages_connect_or_absorbs run hEvK0 hNotBrK0 (hPostK0 ▸ hBrK01) with
      ⟨tag, hInOut⟩ | ⟨tag, tlK0, _, _, _, _, _, hLow, _⟩
    · have hNotInOutM : (q, Packet.connect tag) ∉ (r.stateAt m (.inl w)).outbox := by
        have hStepM := run.2 m _ u_m hEvM
        have hLocalM : localStep W.toLinks w (r.stateAt m (.inl w)) (.internal w ()) (u_m (.inl w)) := by
          have hP := hStepM.2 (.inl w); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        rw [hLocalM.2.2.2.2.1]; simp
      obtain ⟨s_c, hk01Le, hsLtM, t_c, hSendC⟩ :=
        outgoing_disappearance_has_send run (by omega : k0 + 1 ≤ m) (hPostK0 ▸ hInOut) hNotInOutM
      have hCoreNoneSc : (r.stateAt s_c (.inl w)).core = none := by
        cases hC : (r.stateAt s_c (.inl w)).core with
        | none => rfl
        | some f =>
          exfalso
          have hP := core_present_persists run hsLtM.le (show (r.stateAt s_c (.inl w)).core ≠ none by rw [hC]; simp)
          exact hP hCoreNone
      have hLevSc : (r.stateAt s_c (.inl w)).level = 0 := coreless_level_invariant.stateAt run s_c w hCoreNoneSc
      have hTag0 : tag = 0 := by
        have hAdv := sent_connect_advertises_level run hSendC
        rw [hSrcQ, hLevSc] at hAdv; exact hAdv
      exact ⟨s_c, hsLtM, t_c, hTag0 ▸ hSendC⟩
    · exfalso
      have hWake0 : (wake (W.incident w) W.weight {r.stateAt k0 (.inl w) with inbox := tlK0}).level = 0 :=
        (wake_keeps_level_of_sleep_zero (s := {r.stateAt k0 (.inl w) with inbox := tlK0}) (fun hAsl =>
          coreless_level_invariant.stateAt run k0 w (sleeping_core_invariant.stateAt run k0 w hAsl))).trans hLevK0
      omega

/-- Helper: two physical `Connect 0` sends by the same node `v` must use the
same port (the unique `least` wake port). -/
private theorem zero_connect_port_unique
    (run : r.IsExecution (network W.toLinks)) {s1 s2 : Nat} {e1 e2 : Port} {t1 t2 : Config Node Port}
    (hSrc : W.source e1 = W.source e2)
    (hSend1 : r.events.get? s1 = some (.send e1 (.connect 0), t1))
    (hSend2 : r.events.get? s2 = some (.send e2 (.connect 0), t2)) :
    e1 = e2 := by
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
  exact Option.some.inj (hL1.symm.trans hL2)

/-- Main inductive theorem (for `0 < l`): under `distinct`, `onePort`,
`WaveBoundaryCertificate < a`, acyclic `BranchGraph`, and `NoDoubleTriggerAt`,
`ChangeRootFromParentAt`, `FreshWinningPeerReportAt` on `< j` (`j ≤ a`), at the
**earliest** step `m < j` where ANY node `w` with `(level, core) = (l, some f)`
installs an `Initiate` on some port `q`, `w` already sent `(q, .connect l)` at
some `s_c < m` with `(r.stateAt s_c (.inl w)).core = some f`. -/
theorem wave_boundary_minimal_fragment_exit_at_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j : Nat} (hjLe : j ≤ a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFresh : ∀ k < j, FreshWinningPeerReportAt W r k) :
    ∀ l, 0 < l → ∀ f m w q u_m L f' mode' tl_m,
      m < j →
      (r.stateAt m (.inl w)).level = l →
      (r.stateAt m (.inl w)).core = some f →
      r.events.get? m = some (.internal w (), u_m) →
      (r.stateAt m (.inl w)).inbox = (q, .initiate L f' mode') :: tl_m →
      (∀ m' < m, ∀ w' u' q' L' f'' mode'' tl',
        (r.stateAt m' (.inl w')).level = l →
        (r.stateAt m' (.inl w')).core = some f →
        r.events.get? m' = some (.internal w' (), u') →
        (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' → False) →
      ∃ s_c < m, ∃ t_c,
        r.events.get? s_c = some (.send q (.connect l), t_c) ∧
        (r.stateAt s_c (.inl w)).core = some f := by
  have hNoDrop : ∀ z < a, ∀ v, (r.stateAt z (.inl v)).level ≤ (r.stateAt (z + 1) (.inl v)).level :=
    fun z hz v => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave v
  have hMono : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl v)).level ≤ (r.stateAt m2 (.inl v)).level := by
    intro m1 m2 v h12 h2a
    have hInd : ∀ d, m1 + d ≤ m2 → (r.stateAt m1 (.inl v)).level ≤ (r.stateAt (m1 + d) (.inl v)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) v)
    have hRes := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at hRes
  have hNoInstOfEq : ∀ {m1 m2} (v : Node), m1 ≤ m2 → m2 < a →
      (r.stateAt m1 (.inl v)).level = (r.stateAt m2 (.inl v)).level →
      NoInstallation r v m1 m2 := by
    intro m1 m2 v h12 h2a hEq z hz1 hz2 u q l' f' mode' tl' hEvZ hHdZ
    have hStr := strict_initiate_wave_strict_install run (hEarlier z (by omega)).wave hHdZ
    have hPostZ : r.stateAt (z + 1) = u := by simp only [Path.stateAt, hEvZ]
    have hLevZ1 : (r.stateAt (z + 1) (.inl v)).level = l' := by
      rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
    have hM1 := hMono v hz1 (by omega)
    have hM2 := hMono v (by omega : z + 1 ≤ m2) h2a
    omega
  intro l
  induction l using Nat.strong_induction_on with
  | ind l ih =>
    intro hlPos f m w q u_m L f' mode' tl_m hmLt hLevM hCoreM hEvM hHdM hMin
    have hmLtA : m < a := by omega
    have hSrcQ : W.source q = w := (inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)).1
    set v := W.target q
    have hlLtL : l < L := by
      have h := strict_initiate_wave_strict_install run (hEarlier m hmLtA).wave hHdM
      omega
    -- Derived helper from `ih` (for all `k < l`): a `Connect k` sender exits its `(k, core)` epoch on `e_v`.
    have hExitOnConnect : ∀ {k s_v z : Nat} {e_v q_z : Port} {t_v u_z : Config Node Port}
        {L_z f_z : Nat} {mode_z : Mode} {tl_z : List (Port × Packet)},
        k < l → s_v < z → z < j →
        r.events.get? s_v = some (.send e_v (.connect k), t_v) →
        NoInstallation r (W.source e_v) s_v z →
        r.events.get? z = some (.internal (W.source e_v) (), u_z) →
        (r.stateAt z (.inl (W.source e_v))).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z →
        q_z = e_v := by
      intro k s_v z e_v q_z t_v u_z L_z f_z mode_z tl_z hkLt hsLt hzLt hSendV hNoInstV hEvZ hHdZ
      have hLevSv : (r.stateAt s_v (.inl (W.source e_v))).level = k :=
        (sent_connect_advertises_level run hSendV).symm
      have hMetaV := metadata_preserved_without_installation run hsLt.le hNoInstV
      have hLevZ : (r.stateAt z (.inl (W.source e_v))).level = k := hMetaV.2.1.trans hLevSv
      rcases Nat.eq_zero_or_pos k with rfl | hkPos
      · obtain ⟨s_q, hsqLt, t_q, hSendQ⟩ :=
          wave_boundary_zero_exit_at_connect run distinct onePort (by omega : z < a) hEarlier forestA hLevZ hEvZ hHdZ
        have hSrcQz : W.source q_z = W.source e_v :=
          (inbox_packet_has_receive run z (hHdZ ▸ List.mem_cons_self ..)).1
        exact zero_connect_port_unique run hSrcQz hSendQ hSendV
      · have hCorePos : ∃ f_v, (r.stateAt s_v (.inl (W.source e_v))).core = some f_v := by
          cases hC : (r.stateAt s_v (.inl (W.source e_v))).core with
          | none =>
            exfalso; have := coreless_level_invariant.stateAt run s_v (W.source e_v) hC; omega
          | some f_v => exact ⟨f_v, rfl⟩
        obtain ⟨f_v, hCoreSv⟩ := hCorePos
        have hCoreZ : (r.stateAt z (.inl (W.source e_v))).core = some f_v := hMetaV.1.trans hCoreSv
        -- Find earliest `m_min ≤ z` where any node `w_min` at `(k, some f_v)` installs an `Initiate`.
        classical
        have hExMin : ∃ m', ∃ w' u' q' L' f'' mode'' tl',
            (r.stateAt m' (.inl w')).level = k ∧ (r.stateAt m' (.inl w')).core = some f_v ∧
            r.events.get? m' = some (.internal w' (), u') ∧
            (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' :=
          ⟨z, W.source e_v, u_z, q_z, L_z, f_z, mode_z, tl_z, hLevZ, hCoreZ, hEvZ, hHdZ⟩
        set m_min := Nat.find hExMin
        have hmMinLe : m_min ≤ z := Nat.find_min' hExMin
          ⟨W.source e_v, u_z, q_z, L_z, f_z, mode_z, tl_z, hLevZ, hCoreZ, hEvZ, hHdZ⟩
        obtain ⟨w_min, u_min, q_min, L_min, f_min, mode_min, tl_min, hLmin, hCmin, hEvMin, hHdMin⟩ :=
          Nat.find_spec hExMin
        change (r.stateAt m_min (.inl w_min)).level = k at hLmin
        change (r.stateAt m_min (.inl w_min)).core = some f_v at hCmin
        change r.events.get? m_min = some (.internal w_min (), u_min) at hEvMin
        change (r.stateAt m_min (.inl w_min)).inbox = (q_min, .initiate L_min f_min mode_min) :: tl_min at hHdMin
        obtain ⟨s_min, hsMinLt, t_min, hSendMin, hCoreMin⟩ :=
          ih k hkLt hkPos f_v m_min w_min q_min u_min L_min f_min mode_min tl_min (by omega)
            hLmin hCmin hEvMin hHdMin (fun m' hm' w' u' q' L' f'' mode'' tl' hL' hC' hE' hH' =>
              Nat.find_min hExMin hm' ⟨w', u', q', L', f'', mode'', tl', hL', hC', hE', hH'⟩)
        have hSrcMin : W.source q_min = w_min :=
          (inbox_packet_has_receive run m_min (hHdMin ▸ List.mem_cons_self ..)).1
        have hUniq := wave_boundary_at_most_one_connect_per_core run distinct onePort hjLe
          (by omega : s_min < j) (by omega : s_v < j) hkPos hEarlier forestA hNoDouble hCRPar hFresh
          hSendMin hSendV (by rwa [hSrcMin]) hCoreSv
        have hWminEq : w_min = W.source e_v := by rw [← hSrcMin, hUniq.2]
        have hsVLtMmin : s_v < m_min := hUniq.1 ▸ hsMinLt
        have hmMinEqZ : m_min = z := by
          by_contra hNe
          exact hNoInstV m_min hsVLtMmin.le (by omega) u_min q_min L_min f_min mode_min tl_min
            (hWminEq ▸ hEvMin) (hWminEq ▸ hHdMin)
        rw [hmMinEqZ, hWminEq] at hHdMin
        rw [hHdZ] at hHdMin; injection hHdMin with hPair _; injection hPair with hQ _
        exact hQ.trans hUniq.2
    -- Shared contradiction helper 1: `v` cannot have `(level, core) = (l, some f)` at any `t_v < c_v < m`
    -- with `level(c_v, v) > l` (or an `Initiate` at head of `v` at `c_v < m`).
    have hContraVAtLF : ∀ {t_v c_v : Nat}, t_v ≤ c_v → c_v < m →
        (r.stateAt t_v (.inl v)).level = l →
        (r.stateAt t_v (.inl v)).core = some f →
        (l < (r.stateAt c_v (.inl v)).level ∨
          ∃ u_c q_c L_c f_c m_c tl_c,
            r.events.get? c_v = some (.internal v (), u_c) ∧
            (r.stateAt c_v (.inl v)).inbox = (q_c, .initiate L_c f_c m_c) :: tl_c) → False := by
      intro t_v c_v htLe hcLt hLv hCv hExit
      rcases hExit with hGt | ⟨u_c, q_c, L_c, f_c, m_c, tl_c, hEvC, hHdC⟩
      · obtain ⟨k_x, hkGe, hkLt, _, u_x, q_x, l_x, f_x, m_x, tl_x, hEvX, hHdX, _, _⟩ :=
          level_threshold_crossing_has_initiate run htLe (show (r.stateAt t_v (.inl v)).level < l + 1 by omega)
            (show l + 1 ≤ (r.stateAt c_v (.inl v)).level by omega)
        obtain ⟨z, _, hzLe, _, hLz, hCz, u_z, q_z, l_z, f_z, m_z, tl_z, hEvZ, hHdZ⟩ :=
          first_initiate_in_window run hkGe hEvX hHdX
        exact hMin z (by omega) v u_z q_z l_z f_z m_z tl_z (hLz.trans hLv) (hCz.trans hCv) hEvZ hHdZ
      · obtain ⟨z, _, hzLe, _, hLz, hCz, u_z, q_z, l_z, f_z, m_z, tl_z, hEvZ, hHdZ⟩ :=
          first_initiate_in_window run htLe hEvC hHdC
        exact hMin z (by omega) v u_z q_z l_z f_z m_z tl_z (hLz.trans hLv) (hCz.trans hCv) hEvZ hHdZ
    -- Shared contradiction helper 2: if `w` stages `(q, .initiate l f mode_h)` at `t_st + 1` with `t_st < c < m`,
    -- and at `c` either `level(c, v) > l` OR `v` has `(q', .initiate _ _ _)` at head with `q' ≠ W.reverse q`,
    -- then `False`!
    have hContraStagedToV : ∀ {t_st c : Nat} {mode_h : Mode},
        t_st < c → c < m →
        (q, Packet.initiate l f mode_h) ∈ (r.stateAt (t_st + 1) (.inl w)).outbox →
        (l < (r.stateAt c (.inl v)).level ∨
          ∃ u_c q' L_c f_c m_c tl_c, q' ≠ W.reverse q ∧
            r.events.get? c = some (.internal v (), u_c) ∧
            (r.stateAt c (.inl v)).inbox = (q', .initiate L_c f_c m_c) :: tl_c) → False := by
      intro t_st c mode_h htLt hcLt hStg hAtC
      have hStg' : (q, Packet.initiate l f mode_h) ∈ (r.stateAt (t_st + 1) (.inl (W.source q))).outbox := by
        rwa [hSrcQ]
      rcases staged_initiate_pending_or_consumed run htLt hStg' with hPendC | ⟨z, _, hzLt, u_z, tl_z, hEvZ, hHdZ⟩
      · rcases hAtC with hGt | ⟨u_c, q', L_c, f_c, m_c, tl_c, hDiffQ, hEvC, hHdC⟩
        · have hStr := (hEarlier c (by omega)).wave.strictPending q l f mode_h hPendC
          change (r.stateAt c (.inl v)).level < l at hStr
          omega
        · have hq'Src : W.source q' = v :=
            (inbox_packet_has_receive run c (hHdC ▸ List.mem_cons_self ..)).1
          have hq'Tgt : W.target (W.reverse q') = v := (W.target_reverse q').trans hq'Src
          have hq'Pend : Packet.initiate L_c f_c m_c ∈ pendingOn W.toLinks (r.stateAt c) (W.reverse q') := by
            unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
            rw [hq'Tgt, W.reverse_reverse, hHdC]; simp [portPayloads]
          have hEq := (hEarlier c (by omega)).wave.uniqueIncoming q (W.reverse q')
            l f mode_h L_c f_c m_c hq'Tgt.symm hPendC hq'Pend
          have hRevEq : W.reverse q = q' := by
            have := congrArg W.reverse hEq; rwa [W.reverse_reverse] at this
          exact hDiffQ hRevEq.symm
      · have hPostZ : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
        have hLevZ1 : (r.stateAt (z + 1) (.inl v)).level = l := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
        have hCoreZ1 : (r.stateAt (z + 1) (.inl v)).core = some f := by
          rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
        rcases hAtC with hGt | ⟨u_c, q', L_c, f_c, m_c, tl_c, _, hEvC, hHdC⟩
        · exact hContraVAtLF (by omega) hcLt hLevZ1 hCoreZ1 (Or.inl hGt)
        · exact hContraVAtLF (by omega) hcLt hLevZ1 hCoreZ1 (Or.inr ⟨u_c, q', L_c, f_c, m_c, tl_c, hEvC, hHdC⟩)
    -- Obtain physical send `s_m < m` of `(W.reverse q, .initiate L f' mode')` by `v`.
    obtain ⟨_, d_m, hdLt, _, hRecvM⟩ := inbox_packet_has_receive run m (hHdM ▸ List.mem_cons_self ..)
    obtain ⟨s_m, hsLt, u_sm, hSendM, _⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvM
    obtain ⟨c, hcLt, u_c, hEvC, hWinC, hCauseC⟩ := sent_initiate_handler_cases_with_branch run hSendM
    rw [W.source_reverse] at hEvC hWinC hCauseC
    have hcLtM : c < m := hcLt.trans (hsLt.trans hdLt)
    -- Helper: `(W.reverse q, .initiate L f' mode')` is in `pendingOn` at every `t ∈ [c + 1, m]`.
    have hPendOnM : ∀ t, c + 1 ≤ t → t ≤ m →
        Packet.initiate L f' mode' ∈ pendingOn W.toLinks (r.stateAt t) (W.reverse q) := by
      intro t ht1 ht2
      have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
      have hInC1 : (W.reverse q, Packet.initiate L f' mode') ∈
          (r.stateAt (c + 1) (.inl (W.source (W.reverse q)))).outbox := by
        rw [W.source_reverse]; exact hWinC (c + 1) (Nat.lt_succ_self c) hcLt
      by_cases htEq : t = c + 1
      · subst t; unfold pendingOn; apply List.mem_append_right; rw [mem_portPayloads]; exact hInC1
      · rcases staged_initiate_pending_or_consumed run (by omega : c < t) hInC1 with hP | ⟨z, _, hzLt, u_z, tl_z, hEvZ, hHdZ⟩
        · exact hP
        · exfalso
          rw [W.target_reverse, hSrcQ] at hEvZ hHdZ
          have hPostZ : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
          have hLevZ1 : (r.stateAt (z + 1) (.inl w)).level = L := by
            rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
          have hMon := hMono w (by omega : z + 1 ≤ m) hmLtA
          omega
    -- Shared helper 3: given `k_0 < m` with `level(k_0, w) < l` and `status(k_0, w) q = .branch`,
    -- extract the level-`l` installation `inst_w ∈ (k_0, m)` at `w`, rule out `q_w ≠ q` (against `hAtC`),
    -- and rule out `forward`/`absorb` for `s_{vw}` (leaving ONLY `announce` at `c_vw < s_{vw}`!).
    have hCrossToAnnounce : ∀ {k_0 : Nat}, k_0 < m →
        (r.stateAt k_0 (.inl w)).level < l →
        (r.stateAt k_0 (.inl w)).status q = .branch →
        (l < (r.stateAt c (.inl v)).level ∨
          ∃ q' L_c f_c m_c tl_c, q' ≠ W.reverse q ∧
            r.events.get? c = some (.internal v (), u_c) ∧
            (r.stateAt c (.inl v)).inbox = (q', .initiate L_c f_c m_c) :: tl_c) →
        ∃ inst_w s_vw c_vw u_cvw tag_vw tl_cvw mode_w,
          k_0 ≤ inst_w ∧ inst_w < m ∧ s_vw < inst_w ∧ c_vw < s_vw ∧
          r.events.get? c_vw = some (.internal v (), u_cvw) ∧
          (r.stateAt c_vw (.inl v)).inbox = (W.reverse q, .connect tag_vw) :: tl_cvw ∧
          CompletedConnect (W.incident v) W.weight {r.stateAt c_vw (.inl v) with inbox := tl_cvw} (W.reverse q) tag_vw ∧
          (r.stateAt c_vw (.inl v)).level = l - 1 ∧
          (r.stateAt c_vw (.inl v)).level ≤ tag_vw ∧
          f = W.weight q ∧
          ∃ u_svw, r.events.get? s_vw = some (.send (W.reverse q) (.initiate l f mode_w), u_svw) := by
      intro k_0 hk0Lt hLevK0 hBrK0 hAtC
      obtain ⟨inst_w, hk0Le, hInstLt, hLevIwLt, u_iw, q_w, l_w, f_w, mode_w, tl_iw, hEvIw, hHdIw, _, hLevIw1Ge⟩ :=
        level_threshold_crossing_has_initiate run hk0Lt.le hLevK0 (show l ≤ (r.stateAt m (.inl w)).level by omega)
      have hPostIw : r.stateAt (inst_w + 1) = u_iw := by simp only [Path.stateAt, hEvIw]
      have hLevIw1 : (r.stateAt (inst_w + 1) (.inl w)).level = l_w := by
        rw [hPostIw, service_head_effect run.2 hEvIw hHdIw]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
      have hCoreIw1 : (r.stateAt (inst_w + 1) (.inl w)).core = some f_w := by
        rw [hPostIw, service_head_effect run.2 hEvIw hHdIw]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
      have hMonIwM := hMono w (by omega : inst_w + 1 ≤ m) hmLtA
      have hLwEq : l_w = l := by omega
      rw [hLwEq] at hHdIw hLevIw1
      have hNoInstIwM := hNoInstOfEq w (by omega : inst_w + 1 ≤ m) hmLtA (by omega)
      have hFwEq : f_w = f := by
        have hMeta := (metadata_preserved_without_installation run (by omega : inst_w + 1 ≤ m) hNoInstIwM).1
        rw [hCoreM, hCoreIw1] at hMeta; exact Option.some.inj hMeta.symm
      rw [hFwEq] at hHdIw hCoreIw1
      by_cases hQwEq : q_w = q
      · rw [hQwEq] at hHdIw
        obtain ⟨_, d_vw, hdVwLt, _, hRecvVw⟩ := inbox_packet_has_receive run inst_w (hHdIw ▸ List.mem_cons_self ..)
        obtain ⟨s_vw, hsVwLt, u_svw, hSendVw, _⟩ :=
          PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvVw
        obtain ⟨c_vw, hcvwLt, u_cvw, hEvCvw, hWinCvw, hCauseCvw⟩ := sent_initiate_handler_cases run hSendVw
        rw [W.source_reverse] at hEvCvw hWinCvw hCauseCvw
        have hAtC' : l < (r.stateAt c (.inl v)).level ∨
            ∃ u_c' q' L_c f_c m_c tl_c, q' ≠ W.reverse q ∧
              r.events.get? c = some (.internal v (), u_c') ∧
              (r.stateAt c (.inl v)).inbox = (q', .initiate L_c f_c m_c) :: tl_c := by
          rcases hAtC with h1 | ⟨q', L_c, f_c, m_c, tl_c, hD, hE, hH⟩
          · exact Or.inl h1
          · exact Or.inr ⟨u_c, q', L_c, f_c, m_c, tl_c, hD, hE, hH⟩
        -- Helper to rule out `level(s_vw, v) = l ∧ core(s_vw, v) = some f`:
        have hNoForwardAbs : (r.stateAt s_vw (.inl v)).level = l → False := by
          intro hLevSvw
          have hCoreSvw : (r.stateAt s_vw (.inl v)).core = some f := by
            rcases sent_initiate_advertises_current_tag_or_successor run hSendVw with ⟨hC, _⟩ | ⟨hS, _⟩
            · rwa [W.source_reverse] at hC
            · rw [W.source_reverse] at hS
              change l = (r.stateAt s_vw (.inl v)).level + 1 at hS
              omega
          have hSvwLeC : s_vw ≤ c := by
            by_contra hGt
            -- `c < s_vw`: at `c + 1 ≤ s_vw`, `level(c + 1, v) = L > l = level(s_vw, v)`, contradicting `hMono`!
            have hLevC1 : L ≤ (r.stateAt (c + 1) (.inl v)).level ∨ l < (r.stateAt c (.inl v)).level := by
              rcases hAtC with hGtC | ⟨q', L_c, f_c, m_c, tl_c, _, hEvC', hHdC'⟩
              · exact Or.inr hGtC
              · left
                have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC']
                have hL : (r.stateAt (c + 1) (.inl v)).level = L_c := by
                  rw [hPostC, service_head_effect run.2 hEvC' hHdC']; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                have hEqL : L_c = L := by
                  rcases hCauseC with ⟨hE, _, _, _, _, hHdC0⟩ | ⟨_, _, hHdC0, _, _⟩
                  · rw [hHdC'] at hHdC0; injection hHdC0 with hP _; injection hP with _ hPkt
                    injection hPkt with hL' _ _
                  · rw [hHdC'] at hHdC0; cases hHdC0
                omega
            rcases hLevC1 with h1 | h2
            · have hM := hMono v (by omega : c + 1 ≤ s_vw) (by omega); omega
            · have hM := hMono v (by omega : c ≤ s_vw) (by omega); omega
          exact hContraVAtLF hSvwLeC hcLtM hLevSvw hCoreSvw (by
            rcases hAtC' with h1 | ⟨u_c', q', L_c, f_c, m_c, tl_c, _, hE, hH⟩
            · exact Or.inl h1
            · exact Or.inr ⟨u_c', q', L_c, f_c, m_c, tl_c, hE, hH⟩)
        rcases hCauseCvw with ⟨hEqL, _⟩ | ⟨tag_vw, tl_cvw, hHdCvw, hCompCvw, hAbsOrAnn⟩
        · change l = (r.stateAt s_vw (.inl v)).level at hEqL
          exact (hNoForwardAbs hEqL.symm).elim
        · rcases hAbsOrAnn with ⟨_, hEqL⟩ | ⟨hTagGe, hEqL, hCoreEq, _⟩
          · change l = (r.stateAt s_vw (.inl v)).level at hEqL
            exact (hNoForwardAbs hEqL.symm).elim
          · have hWakeLev : (wake (W.incident v) W.weight {r.stateAt c_vw (.inl v) with inbox := tl_cvw}).level =
                (r.stateAt c_vw (.inl v)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run c_vw v (sleeping_core_invariant.stateAt run c_vw v hAsl))
            change (wake (W.incident v) W.weight {r.stateAt c_vw (.inl v) with inbox := tl_cvw}).level ≤ tag_vw at hTagGe
            rw [hWakeLev] at hTagGe
            change l = (r.stateAt s_vw (.inl v)).level + 1 at hEqL
            -- `level(s_vw, v) = level(c_vw, v)` via outbox window!
            have hLevCvwEq : (r.stateAt s_vw (.inl v)).level = (r.stateAt c_vw (.inl v)).level := by
              have hNoInstCvw : NoInstallation r v (c_vw + 1) s_vw := by
                intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
                have hStepZ := run.2 z _ u_z hEvZ
                have hLocalZ : localStep W.toLinks v (r.stateAt z (.inl v)) (.internal v ()) (u_z (.inl v)) := by
                  have hP := hStepZ.2 (.inl v); unfold Participates at hP; split at hP
                  · rename_i hAbs
                    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                  · exact hP
                have hInZ := hWinCvw z (by omega) hz2.le
                rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
              have hPostCvw : r.stateAt (c_vw + 1) = u_cvw := by simp only [Path.stateAt, hEvCvw]
              have hLevCvw1 : (r.stateAt (c_vw + 1) (.inl v)).level = (r.stateAt c_vw (.inl v)).level := by
                rw [hPostCvw, service_head_effect run.2 hEvCvw hHdCvw]
                simp only [dispatch, receiveConnect]
                split
                · split; · exact hWakeLev
                  · split <;> exact hWakeLev
                · split <;> exact hWakeLev
              have hMeta := (metadata_preserved_without_installation run (by omega : c_vw + 1 ≤ s_vw) hNoInstCvw).2.1
              rw [hMeta, hLevCvw1]
            exact ⟨inst_w, s_vw, c_vw, u_cvw, tag_vw, tl_cvw, mode_w, hk0Le, hInstLt, hsVwLt.trans hdVwLt, hcvwLt,
              hEvCvw, hHdCvw, hCompCvw, by omega, hTagGe, by rw [hCoreEq, W.weight_reverse], u_svw, hSendVw⟩
      · -- `q_w ≠ q`: `uniqueIncoming` at `inst_w` forces `inst_w < c`, and `w` stages `(q, .initiate l f mode_w)` at `inst_w + 1`!
        exfalso
        have hInstLtC : inst_w < c := by
          by_contra hGe
          have hNe : inst_w ≠ c := by
            intro hEq
            have hVNeW : v ≠ w := ((W.adjacent_iff ..).mpr ⟨q, hSrcQ, rfl⟩).ne.symm
            rw [hEq] at hEvIw; rw [hEvC] at hEvIw
            injection hEvIw with hP; injection hP with hA _; injection hA with hN _
            exact hVNeW hN
          have hPendIw := hPendOnM inst_w (by omega) hInstLt.le
          have hqwSrc : W.source q_w = w :=
            (inbox_packet_has_receive run inst_w (hHdIw ▸ List.mem_cons_self ..)).1
          have hqwTgt : W.target (W.reverse q_w) = w := (W.target_reverse q_w).trans hqwSrc
          have hqwPend : Packet.initiate l f mode_w ∈ pendingOn W.toLinks (r.stateAt inst_w) (W.reverse q_w) := by
            unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
            rw [hqwTgt, W.reverse_reverse, hHdIw]; simp [portPayloads]
          have hEq := (hEarlier inst_w (by omega)).wave.uniqueIncoming (W.reverse q) (W.reverse q_w)
            L f' mode' l f mode_w ((W.target_reverse q).trans (hSrcQ.trans hqwTgt.symm)) hPendIw hqwPend
          have hQEq : q = q_w := by
            have := congrArg W.reverse hEq; rwa [W.reverse_reverse, W.reverse_reverse] at this
          exact hQwEq hQEq.symm
        have hBrIw : (r.stateAt inst_w (.inl w)).status q = .branch := branch_persists run.2 hk0Le hBrK0
        have hStgIw1 : (q, Packet.initiate l f mode_w) ∈ (r.stateAt (inst_w + 1) (.inl w)).outbox := by
          rw [hPostIw, service_head_effect run.2 hEvIw hHdIw]
          exact receiveInitiate_queues_branch_child' _ _ _ ((W.incident_exact w q).2 hSrcQ) (Ne.symm hQwEq) hBrIw
        exact hContraStagedToV hInstLtC hcLtM hStgIw1 (by
          rcases hAtC with h1 | ⟨q', L_c, f_c, m_c, tl_c, hD, hE, hH⟩
          · exact Or.inl h1
          · exact Or.inr ⟨u_c, q', L_c, f_c, m_c, tl_c, hD, hE, hH⟩)
    -- Now case-split on `hCauseC` (`forward` vs `absorb` vs `announce`)!
    rcases hCauseC with ⟨hLevCEq, hBrC, q', tl_c, hDiffQ, hHdC⟩ | ⟨k_c, tl_c, hHdC, hCompC, hAbsOrAnnC⟩
    · -- Case 1: `forward` at `c < s_m < m`.
      have hAtC : l < (r.stateAt c (.inl v)).level ∨
          ∃ q' L_c f_c m_c tl_c, q' ≠ W.reverse q ∧
            r.events.get? c = some (.internal v (), u_c) ∧
            (r.stateAt c (.inl v)).inbox = (q', .initiate L_c f_c m_c) :: tl_c :=
        Or.inr ⟨q', L, f', mode', tl_c, hDiffQ, hEvC, hHdC⟩
      have hUpperA := wave_boundary_upper_impossible run distinct onePort (by omega : 0 < a) hEarlier forestA
      have hAdjC : (CompletedJoinGraph W r c).Adj v w := by
        have h := wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
          (by omega : c < a) (W.source_reverse q) hEvC hHdC hBrC
        rwa [W.target_reverse, hSrcQ] at h
      obtain ⟨h, hhLt, hNotAdjH, hCompH⟩ := completed_edge_has_first_service onePort
        (show (CompletedJoinGraph W r c).Adj (W.source q) (W.target q) by rw [hSrcQ]; exact hAdjC.symm)
      rcases hCompH with ⟨tag_h, u_h, tl_h, hEvH, hHdH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, hEvH, hHdH, hDoneH⟩
      · -- Subcase 1a: `v` completed `(W.reverse q, .connect tag_h)` at `h < c`.
        obtain ⟨_, s_c, hscLt, t_c, hSendC, hLevSc, hBrSc⟩ :=
          inbox_connect_has_level_witness run (hHdH ▸ List.mem_cons_self ..)
        rw [W.reverse_reverse] at hSendC hBrSc
        rw [W.target_reverse, hSrcQ] at hLevSc hBrSc
        have hMonSc := hMono w (by omega : s_c ≤ m) hmLtA
        rcases eq_or_lt_of_le (show tag_h ≤ l by omega) with rfl | hTagLt
        · have hNoInstSc := hNoInstOfEq w (by omega : s_c ≤ m) hmLtA (by omega)
          have hCoreSc := (metadata_preserved_without_installation run (by omega : s_c ≤ m) hNoInstSc).1
          exact ⟨s_c, by omega, t_c, hSendC, hCoreSc.symm.trans hCoreM⟩
        · exfalso
          obtain ⟨inst_w, s_vw, c_vw, u_cvw, tag_vw, tl_cvw, mode_w, _, _, _, hcvwLt,
            hEvCvw, hHdCvw, hCompCvw, hLevCvw, hTagGe, hFEqWgt, u_svw, hSendVw⟩ :=
            hCrossToAnnounce (by omega : s_c < m) (by omega) hBrSc hAtC
          have hcvwEqH : c_vw = h := completed_connect_index_unique run hEvCvw hHdCvw hCompCvw hEvH hHdH hDoneH
          subst c_vw
          -- At `h + 1`, `(CompletedJoinGraph W r (h + 1)).Adj w v` holds, so `HasBranch (r.stateAt (h + 1)) v (W.reverse q)`!
          have hAdjH1 : (CompletedJoinGraph W r (h + 1)).Adj (W.source q) (W.target q) :=
            Or.inl ⟨q, rfl, rfl, h, Nat.lt_succ_self h, tag_vw, u_cvw, tl_cvw, hEvCvw, hHdCvw, hCompCvw⟩
          have hBrH1 : HasBranch (r.stateAt (h + 1)) v (W.reverse q) :=
            (completed_link_marks_both_ends run distinct onePort hAdjH1
              (forestA.anti (branch_graph_mono W run.2 (by omega : h + 1 ≤ a)))
              (fun k hk => (hEarlier k (by omega)).ext.boundary.completedInitiate)).2
          -- Let `z_1 ∈ [h + 1, c]` be the first `Initiate` installation at `v` after `h`.
          obtain ⟨z_1, hh1LeZ1, hz1LeC, hNoInstHZ1, hLevZ1, hCoreZ1, u_z1, q_1, l_1, f_1, mode_1, tl_z1, hEvZ1, hHdZ1⟩ :=
            first_initiate_in_window run (by omega : h + 1 ≤ c) hEvC hHdC
          have hLevH1 : (r.stateAt (h + 1) (.inl v)).level = l - 1 := by
            have hPostH : r.stateAt (h + 1) = u_cvw := by simp only [Path.stateAt, hEvCvw]
            have hWakeLev : (wake (W.incident v) W.weight {r.stateAt h (.inl v) with inbox := tl_cvw}).level =
                (r.stateAt h (.inl v)).level :=
              wake_keeps_level_of_sleep_zero (fun hAsl =>
                coreless_level_invariant.stateAt run h v (sleeping_core_invariant.stateAt run h v hAsl))
            rw [hPostH, service_head_effect run.2 hEvCvw hHdCvw, dispatch_connect_keeps_level _ _ _ _ _ hWakeLev]
            exact hLevCvw
          -- Obtain `s_v < z_1` where `v` sent `(W.reverse q, .connect (l - 1))` with `NoInstallation r v s_v z_1`.
          have hSvEx : ∃ s_v < z_1, ∃ t_v,
              r.events.get? s_v = some (.send (W.reverse q) (.connect (l - 1)), t_v) ∧
              NoInstallation r v s_v z_1 := by
            by_cases hBrH : HasBranch (r.stateAt h) v (W.reverse q)
            · rcases branch_has_pending_or_completed_join run (by rwa [W.source_reverse] : HasBranch (r.stateAt h) (W.source (W.reverse q)) (W.reverse q)) with
                ⟨k_v, hPendV⟩ | hDoneRev | hDoneFwd
              · have hOutEmptyH : (r.stateAt h (.inl v)).outbox = [] := by
                  have hStepH := run.2 h _ u_cvw hEvCvw
                  have hLocalH : localStep W.toLinks v (r.stateAt h (.inl v)) (.internal v ()) (u_cvw (.inl v)) := by
                    have hP := hStepH.2 (.inl v); unfold Participates at hP; split at hP
                    · rename_i hAbs
                      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                    · exact hP
                  exact hLocalH.2.2.2.2.1
                have hSendVEx : ∃ s_v < h, ∃ t_v,
                    r.events.get? s_v = some (.send (W.reverse q) (.connect k_v), t_v) := by
                  rcases hPendV with hOut | hWire | hInb
                  · rw [W.source_reverse, hOutEmptyH] at hOut; cases hOut
                  · exact wire_packet_has_send W.toLinks run h hWire
                  · obtain ⟨_, d_v, hdLt, _, hRecvV⟩ := inbox_packet_has_receive run h hInb
                    rw [W.reverse_reverse] at hRecvV
                    obtain ⟨s_v, hsLt, t_v, hSendV, _⟩ :=
                      PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvV
                    exact ⟨s_v, hsLt.trans hdLt, t_v, hSendV⟩
                obtain ⟨s_v, hsvLtH, t_v, hSendV⟩ := hSendVEx
                have hLevSv : (r.stateAt s_v (.inl v)).level = k_v := by
                  have h := sent_connect_advertises_level run hSendV
                  rw [W.source_reverse] at h; exact h.symm
                have hMonSv := hMono v hsvLtH.le (by omega)
                rcases eq_or_lt_of_le (show k_v ≤ l - 1 by omega) with rfl | hKvLt
                · have hLevZ1' : (r.stateAt z_1 (.inl v)).level = l - 1 := by
                    change (r.stateAt z_1 (.inl v)).level = (r.stateAt (h + 1) (.inl v)).level at hLevZ1
                    omega
                  exact ⟨s_v, by omega, t_v, hSendV, hNoInstOfEq v (by omega : s_v ≤ z_1) (by omega) (by omega)⟩
                · exfalso
                  obtain ⟨k_v', hkv1, hkv2, _, u_v', q_v', l_v', f_v', m_v', tl_v', hEvV', hHdV', _, _⟩ :=
                    level_threshold_crossing_has_initiate run hsvLtH.le (show (r.stateAt s_v (.inl v)).level < l - 1 by omega)
                      (by omega)
                  obtain ⟨z_v, _, hzvLe, hNoInstZv, _, _, u_zv, q_zv, l_zv, f_zv, m_zv, tl_zv, hEvZv, hHdZv⟩ :=
                    first_initiate_in_window run hkv1 hEvV' hHdV'
                  have hNeSvZv : s_v ≠ z_v := by
                    intro hEq; rw [hEq] at hSendV; rw [hEvZv] at hSendV; cases hSendV
                  have hQzvEq : q_zv = W.reverse q :=
                    hExitOnConnect (by omega : k_v < l) (show s_v < z_v by omega) (show z_v < j by omega) hSendV
                      (by rw [W.source_reverse]; exact hNoInstZv)
                      (by rw [W.source_reverse]; exact hEvZv)
                      (by rw [W.source_reverse]; exact hHdZv)
                  subst hQzvEq
                  obtain ⟨_, d_zv, hdzvLt, _, hRecvZv⟩ := inbox_packet_has_receive run z_v (hHdZv ▸ List.mem_cons_self ..)
                  rw [W.reverse_reverse] at hRecvZv
                  obtain ⟨s_zv, hszvLt, u_szv, hSendZv, _⟩ :=
                    PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvZv
                  have hAdjZv := (hEarlier s_zv (by omega)).ext.boundary.completedInitiate q l_zv f_zv m_zv u_szv hSendZv
                  exact hNotAdjH (completed_join_graph_mono W (by omega : s_zv ≤ h) hAdjZv)
              · exact (hNotAdjH (Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, hDoneRev⟩)).elim
              · rw [W.reverse_reverse] at hDoneFwd
                exact (hNotAdjH (Or.inl ⟨q, rfl, rfl, hDoneFwd⟩)).elim
            · have hPostH : r.stateAt (h + 1) = u_cvw := by simp only [Path.stateAt, hEvCvw]
              rcases new_branch_stages_connect_or_absorbs run hEvCvw hBrH (hPostH ▸ hBrH1) with
                ⟨tag_v, hInOutH1⟩ | ⟨tag_v, tl_v', _, _, _, _, hHdV', hLowH, _⟩
              · have hNotInOutZ1 : (W.reverse q, Packet.connect tag_v) ∉ (r.stateAt z_1 (.inl v)).outbox := by
                  have hEvZ1' : r.events.get? z_1 = some (.internal v (), u_z1) := hEvZ1
                  have hStepZ1 := run.2 z_1 _ u_z1 hEvZ1'
                  have hLocalZ1 : localStep W.toLinks v (r.stateAt z_1 (.inl v)) (.internal v ()) (u_z1 (.inl v)) := by
                    have hP := hStepZ1.2 (.inl v); unfold Participates at hP; split at hP
                    · rename_i hAbs
                      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                    · exact hP
                  rw [hLocalZ1.2.2.2.2.1]; simp
                obtain ⟨s_v, hh1LeSv, hsvLtZ1, t_v, hSendV⟩ :=
                  outgoing_disappearance_has_send run hh1LeZ1 (hPostH ▸ hInOutH1) hNotInOutZ1
                have hNoInstSvZ1 : NoInstallation r v s_v z_1 := fun z hz1 hz2 => hNoInstHZ1 z (by omega) hz2
                have hLevSv : (r.stateAt s_v (.inl v)).level = l - 1 := by
                  have hMeta := (metadata_preserved_without_installation run (by omega : h + 1 ≤ s_v)
                    (fun z hz1 hz2 => hNoInstHZ1 z hz1 (by omega))).2.1
                  rw [hMeta, hLevH1]
                have hTagEq : tag_v = l - 1 := by
                  have h := sent_connect_advertises_level run hSendV
                  rw [W.source_reverse, hLevSv] at h; exact h
                exact ⟨s_v, hsvLtZ1, t_v, hTagEq ▸ hSendV, hNoInstSvZ1⟩
              · exfalso
                rw [hHdCvw] at hHdV'; injection hHdV' with hPair hTl
                injection hPair with _ hPkt; injection hPkt with hTagEq
                subst tl_v'
                have hWakeLev : (wake (W.incident v) W.weight {r.stateAt h (.inl v) with inbox := tl_cvw}).level =
                    (r.stateAt h (.inl v)).level :=
                  wake_keeps_level_of_sleep_zero (fun hAsl =>
                    coreless_level_invariant.stateAt run h v (sleeping_core_invariant.stateAt run h v hAsl))
                rw [hWakeLev] at hLowH
                omega
          obtain ⟨s_v, hsvLtZ1, t_v, hSendV, hNoInstSvZ1⟩ := hSvEx
          have hQ1Eq : q_1 = W.reverse q :=
            hExitOnConnect (by omega : l - 1 < l) hsvLtZ1 (by omega : z_1 < j) hSendV
              (by rw [W.source_reverse]; exact hNoInstSvZ1)
              (by rw [W.source_reverse]; exact hEvZ1)
              (by rw [W.source_reverse]; exact hHdZ1)
          subst hQ1Eq
          have hz1LtC : z_1 < c := by
            rcases eq_or_lt_of_le hz1LeC with rfl | hLt
            · exfalso; rw [hHdC] at hHdZ1; injection hHdZ1 with hP _; injection hP with hQ _; exact hDiffQ hQ
            · exact hLt
          have hlLeL1 : l ≤ l_1 := by
            have hStr := strict_initiate_wave_strict_install run (hEarlier z_1 (by omega)).wave hHdZ1
            change (r.stateAt z_1 (.inl v)).level < l_1 at hStr
            change (r.stateAt z_1 (.inl v)).level = (r.stateAt (h + 1) (.inl v)).level at hLevZ1
            omega
          obtain ⟨_, d_wv, hdwvLt, _, hRecvWv⟩ := inbox_packet_has_receive run z_1 (hHdZ1 ▸ List.mem_cons_self ..)
          rw [W.reverse_reverse] at hRecvWv
          obtain ⟨s_wv, hswvLt, u_swv, hSendWv, _⟩ :=
            PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvWv
          rcases eq_or_lt_of_le hlLeL1 with rfl | hlLtL1
          · have hf1Eq : f_1 = f := by
              rcases sent_initiate_advertises_current_tag_or_successor run hSendWv with ⟨hC, hL⟩ | ⟨_, hWgt, _⟩
              · rw [hSrcQ] at hC hL
                have hNoInstSwv := hNoInstOfEq w (by omega : s_wv ≤ m) hmLtA (by omega)
                have hMeta := (metadata_preserved_without_installation run (by omega : s_wv ≤ m) hNoInstSwv).1
                rw [hCoreM, hC] at hMeta; exact Option.some.inj hMeta.symm
              · rw [hWgt, hFEqWgt]
            have hPostZ1 : r.stateAt (z_1 + 1) = u_z1 := by simp only [Path.stateAt, hEvZ1]
            have hLevZ11 : (r.stateAt (z_1 + 1) (.inl v)).level = l := by
              rw [hPostZ1, service_head_effect run.2 hEvZ1 hHdZ1]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
            have hCoreZ11 : (r.stateAt (z_1 + 1) (.inl v)).core = some f := by
              rw [hPostZ1, service_head_effect run.2 hEvZ1 hHdZ1, ← hf1Eq]; exact dispatch_initiate_stores_core _ _ _ _ _ _ _
            exact hContraVAtLF (by omega : z_1 + 1 ≤ c) hcLtM hLevZ11 hCoreZ11
              (Or.inr ⟨u_c, q', L, f', mode', tl_c, hEvC, hHdC⟩)
          · -- `l < l_1`: `s_wv` must be `announce` at `w` on `q` with `tag_wv ≥ l > l - 1`, contradicting `connect_send_index_unique` against `s_v`!
            obtain ⟨c_wv, hcwvLt, u_cwv, hEvCwv, hWinCwv, hCauseCwv⟩ := sent_initiate_handler_cases run hSendWv
            rw [hSrcQ] at hEvCwv hWinCwv hCauseCwv
            have hMonSwv := hMono w (by omega : s_wv ≤ m) hmLtA
            rcases hCauseCwv with ⟨hEqL1, _⟩ | ⟨tag_wv, tl_cwv, hHdCwv, _, hAbsOrAnnWv⟩
            · omega
            · rcases hAbsOrAnnWv with ⟨_, hEqL1⟩ | ⟨hTagGeWv, hEqL1, _, _⟩
              · omega
              · have hWakeLevWv : (wake (W.incident w) W.weight {r.stateAt c_wv (.inl w) with inbox := tl_cwv}).level =
                    (r.stateAt c_wv (.inl w)).level :=
                  wake_keeps_level_of_sleep_zero (fun hAsl =>
                    coreless_level_invariant.stateAt run c_wv w (sleeping_core_invariant.stateAt run c_wv w hAsl))
                rw [hWakeLevWv] at hTagGeWv
                have hLevSwvEq : (r.stateAt s_wv (.inl w)).level = (r.stateAt c_wv (.inl w)).level := by
                  have hNoInstCwv : NoInstallation r w (c_wv + 1) s_wv := by
                    intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
                    have hStepZ := run.2 z _ u_z hEvZ
                    have hLocalZ : localStep W.toLinks w (r.stateAt z (.inl w)) (.internal w ()) (u_z (.inl w)) := by
                      have hP := hStepZ.2 (.inl w); unfold Participates at hP; split at hP
                      · rename_i hAbs
                        simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                      · exact hP
                    have hInZ := hWinCwv z (by omega) hz2.le
                    rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
                  have hPostCwv : r.stateAt (c_wv + 1) = u_cwv := by simp only [Path.stateAt, hEvCwv]
                  have hLevCwv1 : (r.stateAt (c_wv + 1) (.inl w)).level = (r.stateAt c_wv (.inl w)).level := by
                    rw [hPostCwv, service_head_effect run.2 hEvCwv hHdCwv]
                    simp only [dispatch, receiveConnect]
                    split
                    · split; · exact hWakeLevWv
                      · split <;> exact hWakeLevWv
                    · split <;> exact hWakeLevWv
                  have hMeta := (metadata_preserved_without_installation run (by omega : c_wv + 1 ≤ s_wv) hNoInstCwv).2.1
                  rw [hMeta, hLevCwv1]
                obtain ⟨_, s_v', _, _, hSendV', _, _⟩ :=
                  inbox_connect_has_level_witness run (hHdCwv ▸ List.mem_cons_self ..)
                have hsEq := connect_send_index_unique run hSendV hSendV'
                rw [hsEq] at hSendV; rw [hSendV'] at hSendV
                injection hSendV with hP; injection hP with hA _; injection hA with _ hPkt
                injection hPkt with hTagEq; omega
      · -- Subcase 1b: `w` completed `(q, .connect tag_h)` at `h < c`.
        rw [W.target_reverse, hSrcQ] at hEvH hHdH hDoneH
        rw [W.reverse_reverse] at hHdH hDoneH
        obtain ⟨_, s_v, hsvLtH, t_v, hSendV, hLevSv, hBrSv⟩ :=
          inbox_connect_has_level_witness run (hHdH ▸ List.mem_cons_self ..)
        have hAdjH1 : (CompletedJoinGraph W r (h + 1)).Adj (W.source q) (W.target q) :=
          Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, h, Nat.lt_succ_self h,
            tag_h, u_h, tl_h, by rwa [W.target_reverse, hSrcQ],
            by rwa [W.target_reverse, hSrcQ, W.reverse_reverse],
            by rwa [W.target_reverse, hSrcQ, W.reverse_reverse]⟩
        have hBrH1 : HasBranch (r.stateAt (h + 1)) w q := by
          have h := (completed_link_marks_both_ends run distinct onePort hAdjH1
            (forestA.anti (branch_graph_mono W run.2 (by omega : h + 1 ≤ a)))
            (fun k hk => (hEarlier k (by omega)).ext.boundary.completedInitiate)).1
          rwa [hSrcQ] at h
        have hWakeLevH : (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).level =
            (r.stateAt h (.inl w)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run h w (sleeping_core_invariant.stateAt run h w hAsl))
        have hPostH : r.stateAt (h + 1) = u_h := by simp only [Path.stateAt, hEvH]
        have hLevH1 : (r.stateAt (h + 1) (.inl w)).level = (r.stateAt h (.inl w)).level := by
          rw [hPostH, service_head_effect run.2 hEvH hHdH]
          simp only [dispatch, receiveConnect]
          split
          · split; · exact hWakeLevH
            · split <;> exact hWakeLevH
          · split <;> exact hWakeLevH
        have hMonH := hMono w (by omega : h ≤ m) hmLtA
        rcases eq_or_lt_of_le hMonH with hLevHEq | hLevHLt
        · -- `level(h, w) = l`: `core(h, w) = some f`.
          have hNoInstHM := hNoInstOfEq w (by omega : h ≤ m) hmLtA hLevHEq
          have hCoreH : (r.stateAt h (.inl w)).core = some f :=
            (metadata_preserved_without_installation run (by omega : h ≤ m) hNoInstHM).1.symm.trans hCoreM
          by_cases hLowH : tag_h < (r.stateAt h (.inl w)).level
          · -- `absorb` at `h`: stages `(q, .initiate l f _)` at `h + 1`, contradicting `hContraStagedToV` at `c`!
            exfalso
            have hWakeCoreH : (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).core = some f := by
              unfold wake; split; · cases least _ _ <;> exact hCoreH
              · exact hCoreH
            have hStgH1 : ∃ mode_h, (q, Packet.initiate l f mode_h) ∈ (r.stateAt (h + 1) (.inl w)).outbox := by
              rw [hPostH, service_head_effect run.2 hEvH hHdH]
              simp only [dispatch, receiveConnect]
              set wH := wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}
              have hLowW : tag_h < wH.level := by rwa [hWakeLevH]
              have hCoreW : wH.core = some f := hWakeCoreH
              have hLevW : wH.level = l := hWakeLevH.trans (hLevHEq.trans hLevM)
              change ∃ mode_h, (q, Packet.initiate l f mode_h) ∈ (if tag_h < wH.level then
                match wH.core with
                | none => select wH q
                | some f' => if wH.phase = .searching then
                    emit {select wH q with reportsDue := wH.reportsDue + 1} q (.initiate wH.level f' .searching)
                  else emit (select wH q) q (.initiate wH.level f' .settled)
                else if wH.status q = .basic then defer wH q (.connect tag_h)
                else emit wH q (.initiate (wH.level + 1) (W.weight q) .searching)).outbox
              rw [ite_eq_left hLowW, hCoreW, hLevW]
              dsimp only
              by_cases hPh : wH.phase = .searching
              · refine ⟨.searching, ?_⟩; rw [ite_eq_left hPh]; simp [emit]
              · refine ⟨.settled, ?_⟩; rw [ite_eq_right hPh]; simp [emit]
            obtain ⟨mode_h, hStg⟩ := hStgH1
            exact hContraStagedToV hhLt hcLtM hStg (Or.inr ⟨u_c, q', L, f', mode', tl_c, hDiffQ, hEvC, hHdC⟩)
          · -- `announce` at `h`: `HasBranch (r.stateAt h) w q`, so `w` sent `(q, .connect k_w)` at `s_c < h`!
            have hBrH : HasBranch (r.stateAt h) w q := by
              have hNotAsl : (r.stateAt h (.inl w)).phase ≠ .asleep := by
                intro hAsl
                have := coreless_level_invariant.stateAt run h w (sleeping_core_invariant.stateAt run h w hAsl)
                omega
              have hStatEq : (r.stateAt (h + 1) (.inl w)).status q = (r.stateAt h (.inl w)).status q := by
                rw [hPostH, service_head_effect run.2 hEvH hHdH]
                simp only [dispatch, receiveConnect]
                have hNotLowW : ¬ tag_h < (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).level := by
                  rwa [hWakeLevH]
                rw [ite_eq_right hNotLowW]
                have hWakeId : wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h} =
                    {r.stateAt h (.inl w) with inbox := tl_h} := by
                  unfold wake; simp [hNotAsl]
                rw [hWakeId]
                have hNotBasic : (r.stateAt h (.inl w)).status q ≠ .basic := by
                  have h := hDoneH.resolve_left (by rw [hWakeLevH]; omega)
                  rwa [hWakeId] at h
                rw [ite_eq_right hNotBasic]; rfl
              change (r.stateAt h (.inl w)).status q = .branch
              rw [← hStatEq]; exact hBrH1
            rcases branch_has_pending_or_completed_join run (by rwa [hSrcQ] : HasBranch (r.stateAt h) (W.source q) q) with
              ⟨k_w, hPendW⟩ | hDoneFwd | hDoneRev
            · have hOutEmptyH : (r.stateAt h (.inl w)).outbox = [] := by
                have hStepH := run.2 h _ u_h hEvH
                have hLocalH : localStep W.toLinks w (r.stateAt h (.inl w)) (.internal w ()) (u_h (.inl w)) := by
                  have hP := hStepH.2 (.inl w); unfold Participates at hP; split at hP
                  · rename_i hAbs
                    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                  · exact hP
                exact hLocalH.2.2.2.2.1
              have hSendWEx : ∃ s_c < h, ∃ t_c, r.events.get? s_c = some (.send q (.connect k_w), t_c) := by
                rcases hPendW with hOut | hWire | hInb
                · rw [hSrcQ, hOutEmptyH] at hOut; cases hOut
                · exact wire_packet_has_send W.toLinks run h hWire
                · obtain ⟨_, d_c, hdLt, _, hRecvC⟩ := inbox_packet_has_receive run h hInb
                  rw [W.reverse_reverse] at hRecvC
                  obtain ⟨s_c, hsLt, t_c, hSendC, _⟩ :=
                    PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvC
                  exact ⟨s_c, hsLt.trans hdLt, t_c, hSendC⟩
              obtain ⟨s_c, hscLtH, t_c, hSendC⟩ := hSendWEx
              have hLevSc : (r.stateAt s_c (.inl w)).level = k_w := by
                have h := sent_connect_advertises_level run hSendC; rw [hSrcQ] at h; exact h.symm
              have hMonSc := hMono w hscLtH.le (by omega)
              rcases eq_or_lt_of_le (show k_w ≤ l by omega) with rfl | hKwLt
              · have hNoInstSc := hNoInstOfEq w (by omega : s_c ≤ m) hmLtA (by omega)
                have hCoreSc := (metadata_preserved_without_installation run (by omega : s_c ≤ m) hNoInstSc).1
                exact ⟨s_c, by omega, t_c, hSendC, hCoreSc.symm.trans hCoreM⟩
              · exfalso
                obtain ⟨k_w', hkw1, hkw2, _, u_w', q_w', l_w', f_w', m_w', tl_w', hEvW', hHdW', _, _⟩ :=
                  level_threshold_crossing_has_initiate run hscLtH.le (show (r.stateAt s_c (.inl w)).level < l by omega)
                    (by omega)
                obtain ⟨z_w, _, hzwLe, hNoInstZw, _, _, u_zw, q_zw, l_zw, f_zw, m_zw, tl_zw, hEvZw, hHdZv⟩ :=
                  first_initiate_in_window run hkw1 hEvW' hHdW'
                have hNeScZw : s_c ≠ z_w := by
                  intro hEq; rw [hEq] at hSendC; rw [hEvZw] at hSendC; cases hSendC
                have hQzwEq : q_zw = q :=
                  hExitOnConnect hKwLt (show s_c < z_w by omega) (show z_w < j by omega) hSendC
                    (by rw [hSrcQ]; exact hNoInstZw)
                    (by rw [hSrcQ]; exact hEvZw)
                    (by rw [hSrcQ]; exact hHdZv)
                subst q_zw
                obtain ⟨_, d_zw, hdzwLt, _, hRecvZw⟩ := inbox_packet_has_receive run z_w (hHdZv ▸ List.mem_cons_self ..)
                obtain ⟨s_zw, hszwLt, u_szw, hSendZw, _⟩ :=
                  PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse q) run hRecvZw
                have hAdjZw := (hEarlier s_zw (by omega)).ext.boundary.completedInitiate (W.reverse q) l_zw f_zw m_zw u_szw hSendZw
                rw [W.source_reverse, W.target_reverse] at hAdjZw
                exact hNotAdjH (completed_join_graph_mono W (by omega : s_zw ≤ h) hAdjZw.symm)
            · exact (hNotAdjH (Or.inl ⟨q, rfl, rfl, hDoneFwd⟩)).elim
            · exact (hNotAdjH (Or.inr ⟨W.reverse q, W.source_reverse q, W.target_reverse q, hDoneRev⟩)).elim
        · -- `level(h, w) < l`: apply `hCrossToAnnounce` at `h + 1`!
          exfalso
          obtain ⟨inst_w, s_vw, c_vw, u_cvw, tag_vw, tl_cvw, mode_w, _, _, _, hcvwLt,
            hEvCvw, hHdCvw, hCompCvw, hLevCvw, hTagGeVw, hFEqWgt, u_svw, hSendVw⟩ :=
            hCrossToAnnounce (by omega : h + 1 < m) (by omega) hBrH1 hAtC
          by_cases hAnnL : (r.stateAt h (.inl w)).level ≤ tag_h ∧ (r.stateAt h (.inl w)).level + 1 = l
          · -- `h` is `announce` with `level(h, w) + 1 = l` ⇒ `w` stages `(q, .initiate l f .searching)` at `h + 1`!
            have hStgH1 : (q, Packet.initiate l f .searching) ∈ (r.stateAt (h + 1) (.inl w)).outbox := by
              rw [hPostH, service_head_effect run.2 hEvH hHdH]
              simp only [dispatch, receiveConnect]
              have hNotLowW : ¬ tag_h < (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).level := by
                rw [hWakeLevH]; omega
              have hNotBasicW : (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).status q ≠ .basic :=
                hDoneH.resolve_left (by rw [hWakeLevH]; omega)
              rw [ite_eq_right hNotLowW, ite_eq_right hNotBasicW, hWakeLevH, hAnnL.2, ← hFEqWgt]
              simp [emit]
            exact hContraStagedToV hhLt hcLtM hStgH1 (Or.inr ⟨u_c, q', L, f', mode', tl_c, hDiffQ, hEvC, hHdC⟩)
          · -- Otherwise: `s_c < h`, `level(h, w) = l - 1`, `h` is `absorb`, and FIFO on wire `q` kills `c_vw`!
            obtain ⟨_, s_c, hscLtCvw, t_c, hSendC, hLevSc, _⟩ :=
              inbox_connect_has_level_witness run (hHdCvw ▸ List.mem_cons_self ..)
            rw [W.reverse_reverse] at hSendC
            rw [W.target_reverse, hSrcQ] at hLevSc
            obtain ⟨st_c, hstcLt, act_stc, v_stc, hEvStc, hAbsStc, hWinStc⟩ :=
              sent_connect_has_staging_snapshot run hSendC
            have hPostStc : r.stateAt (st_c + 1) = v_stc := by simp only [Path.stateAt, hEvStc]
            have hInStc : (q, Packet.connect tag_vw) ∈ (v_stc (.inl w)).outbox := by
              have h := (hWinStc (st_c + 1) (Nat.lt_succ_self st_c) hstcLt).1
              rw [hSrcQ] at h; exact hPostStc ▸ h
            have hNotBrStc : (r.stateAt st_c (.inl w)).status q ≠ .branch :=
              connect_generation_requires_unselected run hEvStc (by rwa [hSrcQ] at hAbsStc) hInStc
            have hStcLeH : st_c ≤ h := by
              by_contra hGt; exact hNotBrStc (branch_persists run.2 (by omega : h + 1 ≤ st_c) hBrH1)
            have hStcLtH : st_c < h := by
              rcases eq_or_lt_of_le hStcLeH with rfl | hLt
              · exfalso
                rcases actual_connect_generation run hEvStc (by rwa [hSrcQ] at hAbsStc) hInStc with
                  ⟨hActInv, _⟩ | ⟨_, _, _, _, hHdStc, hCauseStc⟩
                · rw [hEvH] at hEvStc; injection hEvStc with hP; injection hP with hA _
                  rw [hActInv] at hA; cases hA
                · rw [hEvH] at hEvStc; injection hEvStc with _
                  rw [hHdH] at hHdStc
                  cases hCauseStc with
                  | wakingConnect hW =>
                    have hZ := coreless_level_invariant.stateAt run st_c w (sleeping_core_invariant.stateAt run st_c w hW.1)
                    have hTag0 : tag_vw = 0 := hW.2.2
                    exact hAnnL ⟨by omega, by omega⟩
                  | wakingTest _ => cases hHdStc
                  | changeRoot _ => cases hHdStc
                  | parentReport _ _ _ _ => cases hHdStc
              · exact hLt
            have hScLtH : s_c < h := by
              by_contra hGe
              have hOutEmptyH : (r.stateAt h (.inl w)).outbox = [] := by
                have hStepH := run.2 h _ u_h hEvH
                have hLocalH : localStep W.toLinks w (r.stateAt h (.inl w)) (.internal w ()) (u_h (.inl w)) := by
                  have hP := hStepH.2 (.inl w); unfold Participates at hP; split at hP
                  · rename_i hAbs
                    simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
                  · exact hP
                exact hLocalH.2.2.2.2.1
              have hInH := (hWinStc h hStcLtH (by omega)).1
              rw [hSrcQ, hOutEmptyH] at hInH; cases hInH
            have hMonScH := hMono w hScLtH.le (by omega)
            have hLevHEqPred : (r.stateAt h (.inl w)).level = l - 1 := by omega
            have hTagVwEq : tag_vw = l - 1 := by omega
            have hLowH : tag_h < l - 1 := by
              by_contra hGe; exact hAnnL ⟨by omega, by omega⟩
            have hCoreHPos : ∃ f_h, (r.stateAt h (.inl w)).core = some f_h := by
              cases hC : (r.stateAt h (.inl w)).core with
              | none =>
                exfalso; have := coreless_level_invariant.stateAt run h w hC; omega
              | some f_h => exact ⟨f_h, rfl⟩
            obtain ⟨f_h, hCoreH⟩ := hCoreHPos
            have hStgH1 : ∃ mode_h, (q, Packet.initiate (l - 1) f_h mode_h) ∈ (r.stateAt (h + 1) (.inl w)).outbox := by
              have hWakeCoreH : (wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}).core = some f_h := by
                unfold wake; split; · cases least _ _ <;> exact hCoreH
                · exact hCoreH
              rw [hPostH, service_head_effect run.2 hEvH hHdH]
              simp only [dispatch, receiveConnect]
              set wH := wake (W.incident w) W.weight {r.stateAt h (.inl w) with inbox := tl_h}
              have hLowW : tag_h < wH.level := by rw [hWakeLevH]; omega
              have hCoreW : wH.core = some f_h := hWakeCoreH
              have hLevW : wH.level = l - 1 := hWakeLevH.trans hLevHEqPred
              change ∃ mode_h, (q, Packet.initiate (l - 1) f_h mode_h) ∈ (if tag_h < wH.level then
                match wH.core with
                | none => select wH q
                | some f' => if wH.phase = .searching then
                    emit {select wH q with reportsDue := wH.reportsDue + 1} q (.initiate wH.level f' .searching)
                  else emit (select wH q) q (.initiate wH.level f' .settled)
                else if wH.status q = .basic then defer wH q (.connect tag_h)
                else emit wH q (.initiate (wH.level + 1) (W.weight q) .searching)).outbox
              rw [ite_eq_left hLowW, hCoreW, hLevW]
              dsimp only
              by_cases hPh : wH.phase = .searching
              · refine ⟨.searching, ?_⟩; rw [ite_eq_left hPh]; simp [emit]
              · refine ⟨.settled, ?_⟩; rw [ite_eq_right hPh]; simp [emit]
            obtain ⟨mode_h, hStgH1'⟩ := hStgH1
            -- Since `level(s_v, v) = tag_h < l - 1 = level(c_vw, v)`, take the LAST `Initiate` installation `inst_last < c_vw` at `v`.
            change (r.stateAt s_v (.inl v)).level = tag_h at hLevSv
            have hSvLtCvw : s_v < c_vw := by
              by_contra hGe; have hM := hMono v (by omega : c_vw ≤ s_v) (by omega); omega
            obtain ⟨inst_last, hSvLeLast, hLastLtCvw, hLevLastLt, u_last, q_last, l_last, f_last, mode_last, tl_last,
              hEvLast, hHdLast, _, hLevLast1Ge⟩ :=
              level_threshold_crossing_has_initiate run hSvLtCvw.le (show (r.stateAt s_v (.inl v)).level < l - 1 by omega)
                (by omega : l - 1 ≤ (r.stateAt c_vw (.inl v)).level)
            have hHLtLast : h < inst_last := by
              by_contra hGe
              obtain ⟨z_v, _, hzvLe, hNoInstZv, _, _, u_zv, q_zv, l_zv, f_zv, m_zv, tl_zv, hEvZv, hHdZv⟩ :=
                first_initiate_in_window run hSvLeLast hEvLast hHdLast
              have hNeSvZv : s_v ≠ z_v := by
                intro hEq; rw [hEq] at hSendV; rw [hEvZv] at hSendV; cases hSendV
              have hQzvEq : q_zv = W.reverse q :=
                hExitOnConnect (by omega : tag_h < l) (show s_v < z_v by omega) (show z_v < j by omega) hSendV
                  (by rw [W.source_reverse]; exact hNoInstZv)
                  (by rw [W.source_reverse]; exact hEvZv)
                  (by rw [W.source_reverse]; exact hHdZv)
              subst hQzvEq
              obtain ⟨_, d_zv, hdzvLt, _, hRecvZv⟩ := inbox_packet_has_receive run z_v (hHdZv ▸ List.mem_cons_self ..)
              rw [W.reverse_reverse] at hRecvZv
              obtain ⟨s_zv, hszvLt, u_szv, hSendZv, _⟩ :=
                PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r q run hRecvZv
              have hAdjZv := (hEarlier s_zv (by omega)).ext.boundary.completedInitiate q l_zv f_zv m_zv u_szv hSendZv
              exact hNotAdjH (completed_join_graph_mono W (by omega : s_zv ≤ h) hAdjZv)
            -- `(q, .initiate (l - 1) f_h mode_h)` staged at `h + 1` is STILL in `pendingOn inst_last q`!
            have hPendLast : Packet.initiate (l - 1) f_h mode_h ∈ pendingOn W.toLinks (r.stateAt inst_last) q := by
              rcases staged_initiate_pending_or_consumed run hHLtLast (by rwa [hSrcQ] : (q, Packet.initiate (l - 1) f_h mode_h) ∈ (r.stateAt (h + 1) (.inl (W.source q))).outbox) with hP | ⟨z, _, hzLt, u_z, tl_z, hEvZ, hHdZ⟩
              · exact hP
              · exfalso
                have hPostZ : r.stateAt (z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
                have hLevZ1 : (r.stateAt (z + 1) (.inl v)).level = l - 1 := by
                  rw [hPostZ, service_head_effect run.2 hEvZ hHdZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
                have hM := hMono v (by omega : z + 1 ≤ inst_last) (by omega)
                omega
            -- By `uniqueIncoming` at `inst_last`, `q_last = W.reverse q`!
            have hQlastEq : q_last = W.reverse q := by
              have hSrcQl : W.source q_last = v :=
                (inbox_packet_has_receive run inst_last (hHdLast ▸ List.mem_cons_self ..)).1
              have hTgtQl : W.target (W.reverse q_last) = v := (W.target_reverse q_last).trans hSrcQl
              have hPendQl : Packet.initiate l_last f_last mode_last ∈
                  pendingOn W.toLinks (r.stateAt inst_last) (W.reverse q_last) := by
                unfold pendingOn; apply List.mem_append_left; apply List.mem_append_left
                rw [hTgtQl, W.reverse_reverse, hHdLast]; simp [portPayloads]
              have hEq := (hEarlier inst_last (by omega)).wave.uniqueIncoming q (W.reverse q_last)
                (l - 1) f_h mode_h l_last f_last mode_last hTgtQl.symm hPendLast hPendQl
              have hRev := congrArg W.reverse hEq
              rw [W.reverse_reverse] at hRev; exact hRev.symm
            subst hQlastEq
            -- FIFO on wire `q`: `s_c < h < s_last < inst_last < c_vw`!
            obtain ⟨d_last, hdlLtLast, labels_last, u_dlast, hOccLast, hRecvLast⟩ :=
              inbox_head_occurrence_has_delivery W.toLinks run hHdLast
            rw [W.reverse_reverse] at hRecvLast
            obtain ⟨s_last, hslLtDl, u_slast, hSendLast, hMatchLast⟩ := receive_has_wire_occurrence run hRecvLast
            have hHLtSlast : h < s_last := by
              by_contra hGe
              have hAdjLast := (hEarlier s_last (by omega)).ext.boundary.completedInitiate q l_last f_last mode_last u_slast hSendLast
              exact hNotAdjH (completed_join_graph_mono W (by omega : s_last ≤ h) hAdjLast)
            obtain ⟨d_c, hdcLtCvw, labels_c, u_dc, hOccC, hRecvC⟩ :=
              inbox_head_occurrence_has_delivery W.toLinks run hHdCvw
            rw [W.reverse_reverse] at hRecvC
            obtain ⟨s_c', hsc'LtDc, u_sc', hSendC', hMatchC⟩ := receive_has_wire_occurrence run hRecvC
            have hSc'Eq : s_c' = s_c := connect_send_index_unique run hSendC' hSendC
            rw [hSc'Eq] at hSendC' hMatchC
            have hDcLtDlast : d_c < d_last :=
              wire_occurrence_receive_lt_of_send_lt (by omega : s_c < s_last) hSendC' hMatchC hMatchLast
            have hDcMemDlast : d_c ∈ inboxDeliveryLabels W.toLinks r v d_last := by
              by_contra hNotMem
              have hNotAtCvw := inbox_delivery_label_absence_persists W.toLinks hDcLtDlast
                (by omega : d_last ≤ c_vw) hNotMem
              have hAtCvw : d_c ∈ inboxDeliveryLabels W.toLinks r v c_vw := by
                simp [inboxDeliveryLabels, hOccC]
              exact hNotAtCvw hAtCvw
            obtain ⟨j_c, hDlastLtJc, hJcLtLast, u_jc, rest_jc, hEvJc, hHdJc⟩ :=
              pending_label_serviced_after_delivery W.toLinks hDcMemDlast hRecvLast rfl hdlLtLast
                (show inboxDeliveryLabels W.toLinks r v inst_last = d_last :: labels_last.map Prod.fst by
                  simp [inboxDeliveryLabels, hOccLast])
            obtain ⟨tl_jc, hInJc⟩ := label_head_is_delivered_pair run hRecvC hHdJc
            have hCompJc : CompletedConnect (W.incident v) W.weight
                {r.stateAt j_c (.inl v) with inbox := tl_jc} (W.reverse q) tag_vw := by
              unfold CompletedConnect; right
              have hBrJc : (r.stateAt j_c (.inl v)).status (W.reverse q) = .branch :=
                branch_persists run.2 (by omega : s_v ≤ j_c) hBrSv
              unfold wake; split
              · cases least _ _ with
                | none => rw [hBrJc]; simp
                | some e' =>
                  by_cases hE : W.reverse q = e'
                  · subst hE; simp [emit, select, Function.update]
                  · simp [emit, select, Function.update, hE, hBrJc]
              · rw [hBrJc]; simp
            have hJcEqCvw := completed_connect_index_unique run hEvJc hInJc hCompJc hEvCvw hHdCvw hCompCvw
            omega
    · -- Case 2 & 3: `absorb` or `announce` at `c < s_m < m`.
      obtain ⟨_, s_c, hscLt, t_c, hSendC, hLevSc, hBrSc⟩ :=
        inbox_connect_has_level_witness run (hHdC ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse] at hSendC hBrSc
      rw [W.target_reverse, hSrcQ] at hLevSc hBrSc
      have hMonSc := hMono w (by omega : s_c ≤ m) hmLtA
      rcases hAbsOrAnnC with ⟨hLowC, hLevCEq⟩ | ⟨hTagGeC, hLevCEq, _, _⟩
      · -- Case 2: `absorb` at `c`: `L = level(s_m, v) = level(c, v) > l`.
        change L = (r.stateAt s_m (.inl v)).level at hLevCEq
        have hWakeLevC : (wake (W.incident v) W.weight {r.stateAt c (.inl v) with inbox := tl_c}).level =
            (r.stateAt c (.inl v)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c v (sleeping_core_invariant.stateAt run c v hAsl))
        have hLevCEqSend : (r.stateAt s_m (.inl v)).level = (r.stateAt c (.inl v)).level := by
          have hNoInstC : NoInstallation r v (c + 1) s_m := by
            intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
            have hStepZ := run.2 z _ u_z hEvZ
            have hLocalZ : localStep W.toLinks v (r.stateAt z (.inl v)) (.internal v ()) (u_z (.inl v)) := by
              have hP := hStepZ.2 (.inl v); unfold Participates at hP; split at hP
              · rename_i hAbs
                simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
              · exact hP
            have hInZ := hWinC z (by omega) hz2.le
            rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
          have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
          have hLevC1 : (r.stateAt (c + 1) (.inl v)).level = (r.stateAt c (.inl v)).level := by
            rw [hPostC, service_head_effect run.2 hEvC hHdC]
            exact dispatch_connect_keeps_level _ _ _ _ _ hWakeLevC
          have hMeta := (metadata_preserved_without_installation run (by omega : c + 1 ≤ s_m) hNoInstC).2.1
          rw [hMeta, hLevC1]
        rcases eq_or_lt_of_le (show k_c ≤ l by omega) with rfl | hKcLt
        · have hNoInstSc := hNoInstOfEq w (by omega : s_c ≤ m) hmLtA (by omega)
          have hCoreSc := (metadata_preserved_without_installation run (by omega : s_c ≤ m) hNoInstSc).1
          exact ⟨s_c, by omega, t_c, hSendC, hCoreSc.symm.trans hCoreM⟩
        · exfalso
          obtain ⟨_, _, c_vw, _, _, _, _, _, _, _, _, hEvCvw, hHdCvw, hCompCvw, hLevCvw, _, _, _, _⟩ :=
            hCrossToAnnounce (by omega : s_c < m) (by omega) hBrSc (Or.inl (by omega))
          have hEq := completed_connect_index_unique run hEvCvw hHdCvw hCompCvw hEvC hHdC hCompC
          subst c_vw; omega
      · -- Case 3: `announce` at `c`: `L = level(c, v) + 1` and `level(c, v) ≤ k_c`, so `k_c = l`!
        change L = (r.stateAt s_m (.inl v)).level + 1 at hLevCEq
        have hWakeLevC : (wake (W.incident v) W.weight {r.stateAt c (.inl v) with inbox := tl_c}).level =
            (r.stateAt c (.inl v)).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run c v (sleeping_core_invariant.stateAt run c v hAsl))
        change (wake (W.incident v) W.weight {r.stateAt c (.inl v) with inbox := tl_c}).level ≤ k_c at hTagGeC
        rw [hWakeLevC] at hTagGeC
        have hLevCEqSend : (r.stateAt s_m (.inl v)).level = (r.stateAt c (.inl v)).level := by
          have hNoInstC : NoInstallation r v (c + 1) s_m := by
            intro z hz1 hz2 u_z q_z l_z f_z m_z tl_z hEvZ _
            have hStepZ := run.2 z _ u_z hEvZ
            have hLocalZ : localStep W.toLinks v (r.stateAt z (.inl v)) (.internal v ()) (u_z (.inl v)) := by
              have hP := hStepZ.2 (.inl v); unfold Participates at hP; split at hP
              · rename_i hAbs
                simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
              · exact hP
            have hInZ := hWinC z (by omega) hz2.le
            rw [hLocalZ.2.2.2.2.1] at hInZ; cases hInZ
          have hPostC : r.stateAt (c + 1) = u_c := by simp only [Path.stateAt, hEvC]
          have hLevC1 : (r.stateAt (c + 1) (.inl v)).level = (r.stateAt c (.inl v)).level := by
            rw [hPostC, service_head_effect run.2 hEvC hHdC]
            exact dispatch_connect_keeps_level _ _ _ _ _ hWakeLevC
          have hMeta := (metadata_preserved_without_installation run (by omega : c + 1 ≤ s_m) hNoInstC).2.1
          rw [hMeta, hLevC1]
        have hKcEq : k_c = l := by omega
        subst hKcEq
        have hNoInstSc := hNoInstOfEq w (by omega : s_c ≤ m) hmLtA (by omega)
        have hCoreSc := (metadata_preserved_without_installation run (by omega : s_c ≤ m) hNoInstSc).1
        exact ⟨s_c, by omega, t_c, hSendC, hCoreSc.symm.trans hCoreM⟩

/-- Existential corollary of `wave_boundary_minimal_fragment_exit_at_connect`:
whenever ANY node `w` at `(l, some f)` (`0 < l`) installs an `Initiate` at
`m < j ≤ a`, there exists `m_min ≤ m`, node `w_min`, port `q_min`, and strictly
earlier send `s_c < m_min` of `(q_min, .connect l)` with sender core `some f`. -/
theorem wave_boundary_fragment_exit_at_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l f m : Nat} {w : Node} {q : Port} {u_m : Config Node Port}
    {L f' : Nat} {mode' : Mode} {tl_m : List (Port × Packet)}
    (hjLe : j ≤ a) (hmLt : m < j) (hlPos : 0 < l)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFresh : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hLevM : (r.stateAt m (.inl w)).level = l)
    (hCoreM : (r.stateAt m (.inl w)).core = some f)
    (hEvM : r.events.get? m = some (.internal w (), u_m))
    (hHdM : (r.stateAt m (.inl w)).inbox = (q, .initiate L f' mode') :: tl_m) :
    ∃ m_min ≤ m, ∃ w_min q_min s_c t_c, s_c < m_min ∧
      W.source q_min = w_min ∧
      r.events.get? s_c = some (.send q_min (.connect l), t_c) ∧
      (r.stateAt s_c (.inl w_min)).core = some f := by
  classical
  have hEx : ∃ m', ∃ w' u' q' L' f'' mode'' tl',
      (r.stateAt m' (.inl w')).level = l ∧ (r.stateAt m' (.inl w')).core = some f ∧
      r.events.get? m' = some (.internal w' (), u') ∧
      (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' :=
    ⟨m, w, u_m, q, L, f', mode', tl_m, hLevM, hCoreM, hEvM, hHdM⟩
  let m_min := Nat.find hEx
  have hmMinLe : m_min ≤ m := Nat.find_min' hEx ⟨w, u_m, q, L, f', mode', tl_m, hLevM, hCoreM, hEvM, hHdM⟩
  obtain ⟨w_min, u_min, q_min, L_min, f_min, mode_min, tl_min, hLmin, hCmin, hEvMin, hHdMin⟩ :=
    Nat.find_spec hEx
  obtain ⟨s_c, hscLt, t_c, hSendC, hCoreC⟩ :=
    wave_boundary_minimal_fragment_exit_at_connect run distinct onePort hjLe hEarlier forestA
      hNoDouble hCRPar hFresh l hlPos f m_min w_min q_min u_min L_min f_min mode_min tl_min
      (by omega) hLmin hCmin hEvMin hHdMin
      (fun m' hm' w' u' q' L' f'' mode'' tl' hL' hC' hE' hH' =>
        Nat.find_min hEx hm' ⟨w', u', q', L', f'', mode'', tl', hL', hC', hE', hH'⟩)
  have hSrcMin : W.source q_min = w_min :=
    (inbox_packet_has_receive run m_min (hHdMin ▸ List.mem_cons_self ..)).1
  exact ⟨m_min, hmMinLe, w_min, q_min, s_c, t_c, hscLt, hSrcMin, hSendC, hCoreC⟩

/-- Global corollary for all levels `l : Nat`: if `v = W.source e_v` sends
`(e_v, .connect l)` at `s_v < z < j ≤ a` with `NoInstallation r v s_v z` and
installs an `Initiate` on port `q_z` at `z`, then `q_z = e_v`. -/
theorem wave_boundary_connect_sender_exits_on_connect_port
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a j l s_v z : Nat} {e_v q_z : Port} {t_v u_z : Config Node Port}
    {L_z f_z : Nat} {mode_z : Mode} {tl_z : List (Port × Packet)}
    (hjLe : j ≤ a) (hsLt : s_v < z) (hzLt : z < j)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (forestA : (BranchGraph W (r.stateAt a)).IsAcyclic)
    (hNoDouble : ∀ k < j, NoDoubleTriggerAt r k)
    (hCRPar : ∀ k < j, ChangeRootFromParentAt W r k)
    (hFresh : ∀ k < j, FreshWinningPeerReportAt W r k)
    (hSendV : r.events.get? s_v = some (.send e_v (.connect l), t_v))
    (hNoInstV : NoInstallation r (W.source e_v) s_v z)
    (hEvZ : r.events.get? z = some (.internal (W.source e_v) (), u_z))
    (hHdZ : (r.stateAt z (.inl (W.source e_v))).inbox = (q_z, .initiate L_z f_z mode_z) :: tl_z) :
    q_z = e_v := by
  have hLevSv : (r.stateAt s_v (.inl (W.source e_v))).level = l :=
    (sent_connect_advertises_level run hSendV).symm
  have hMetaV := metadata_preserved_without_installation run hsLt.le hNoInstV
  have hLevZ : (r.stateAt z (.inl (W.source e_v))).level = l := hMetaV.2.1.trans hLevSv
  rcases Nat.eq_zero_or_pos l with rfl | hlPos
  · obtain ⟨s_q, _, t_q, hSendQ⟩ :=
      wave_boundary_zero_exit_at_connect run distinct onePort (by omega : z < a) hEarlier forestA hLevZ hEvZ hHdZ
    have hSrcQz : W.source q_z = W.source e_v :=
      (inbox_packet_has_receive run z (hHdZ ▸ List.mem_cons_self ..)).1
    exact zero_connect_port_unique run hSrcQz hSendQ hSendV
  · have hCorePos : ∃ f_v, (r.stateAt s_v (.inl (W.source e_v))).core = some f_v := by
      cases hC : (r.stateAt s_v (.inl (W.source e_v))).core with
      | none =>
        exfalso; have := coreless_level_invariant.stateAt run s_v (W.source e_v) hC; omega
      | some f_v => exact ⟨f_v, rfl⟩
    obtain ⟨f_v, hCoreSv⟩ := hCorePos
    have hCoreZ : (r.stateAt z (.inl (W.source e_v))).core = some f_v := hMetaV.1.trans hCoreSv
    classical
    have hExMin : ∃ m', ∃ w' u' q' L' f'' mode'' tl',
        (r.stateAt m' (.inl w')).level = l ∧ (r.stateAt m' (.inl w')).core = some f_v ∧
        r.events.get? m' = some (.internal w' (), u') ∧
        (r.stateAt m' (.inl w')).inbox = (q', .initiate L' f'' mode'') :: tl' :=
      ⟨z, W.source e_v, u_z, q_z, L_z, f_z, mode_z, tl_z, hLevZ, hCoreZ, hEvZ, hHdZ⟩
    set m_min := Nat.find hExMin
    have hmMinLe : m_min ≤ z := Nat.find_min' hExMin
      ⟨W.source e_v, u_z, q_z, L_z, f_z, mode_z, tl_z, hLevZ, hCoreZ, hEvZ, hHdZ⟩
    obtain ⟨w_min, u_min, q_min, L_min, f_min, mode_min, tl_min, hLmin, hCmin, hEvMin, hHdMin⟩ :=
      Nat.find_spec hExMin
    change (r.stateAt m_min (.inl w_min)).level = l at hLmin
    change (r.stateAt m_min (.inl w_min)).core = some f_v at hCmin
    change r.events.get? m_min = some (.internal w_min (), u_min) at hEvMin
    change (r.stateAt m_min (.inl w_min)).inbox = (q_min, .initiate L_min f_min mode_min) :: tl_min at hHdMin
    obtain ⟨s_min, hsMinLt, t_min, hSendMin, hCoreMin⟩ :=
      wave_boundary_minimal_fragment_exit_at_connect run distinct onePort hjLe hEarlier forestA
        hNoDouble hCRPar hFresh l hlPos f_v m_min w_min q_min u_min L_min f_min mode_min tl_min
        (by omega) hLmin hCmin hEvMin hHdMin
        (fun m' hm' w' u' q' L' f'' mode'' tl' hL' hC' hE' hH' =>
          Nat.find_min hExMin hm' ⟨w', u', q', L', f'', mode'', tl', hL', hC', hE', hH'⟩)
    have hSrcMin : W.source q_min = w_min :=
      (inbox_packet_has_receive run m_min (hHdMin ▸ List.mem_cons_self ..)).1
    have hUniq := wave_boundary_at_most_one_connect_per_core run distinct onePort hjLe
      (by omega : s_min < j) (by omega : s_v < j) hlPos hEarlier forestA hNoDouble hCRPar hFresh
      hSendMin hSendV (by rwa [hSrcMin]) hCoreSv
    have hWminEq : w_min = W.source e_v := by rw [← hSrcMin, hUniq.2]
    have hsVLtMmin : s_v < m_min := hUniq.1 ▸ hsMinLt
    have hmMinEqZ : m_min = z := by
      by_contra hNe
      exact hNoInstV m_min hsVLtMmin.le (by omega) u_min q_min L_min f_min mode_min tl_min
        (hWminEq ▸ hEvMin) (hWminEq ▸ hHdMin)
    rw [hmMinEqZ, hWminEq] at hHdMin
    rw [hHdZ] at hHdMin; injection hHdMin with hPair _; injection hPair with hQ _
    exact hQ.trans hUniq.2


end DistributedAlgorithms.GHS.Protocol

