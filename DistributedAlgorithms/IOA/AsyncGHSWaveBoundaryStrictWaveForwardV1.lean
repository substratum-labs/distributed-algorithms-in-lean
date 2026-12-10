import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryStrictWaveAbsorb
import DistributedAlgorithms.IOA.AsyncGHSDynamicSearchPaths
import DistributedAlgorithms.IOA.AsyncGHSEarlyTestAccept

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Helper: if `W.target e` stages `(W.reverse e, .initiate l_h f_h mode_h)` in
its outbox at `m + 1` with `m < k` (where `W.source e = i` and `l ≤ l_h`), and
`i` has `(p, .initiate l f mode)` at the head of its inbox at `k < a` with
`e ≠ p`, then `WaveBoundaryCertificate` on `< a` yields `False` (either `i`
consumed the packet before `k`, contradicting `(r.stateAt k (.inl i)).level < l`,
or it remains in `pendingOn W.toLinks (r.stateAt k) (W.reverse e)`,
contradicting `uniqueIncoming` at `k`). -/
private theorem staged_initiate_to_other_port_contradicts_head
    (run : r.IsExecution (network W.toLinks)) {a k m i e p l l_h f f_h mode mode_h tail}
    (hkLt : k < a) (hmk : m < k)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (hSrc : W.source e = i)
    (hDiff : e ≠ p)
    (headK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hLe : l ≤ l_h)
    (hStaged : (W.reverse e, Packet.initiate l_h f_h mode_h) ∈
      (r.stateAt (m + 1) (.inl (W.target e))).outbox) : False := by
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2}, m1 ≤ m2 → m2 ≤ k →
      (r.stateAt m1 (.inl i)).level ≤ (r.stateAt m2 (.inl i)).level := by
    intro m1 m2 h12 h2k
    have hInd : ∀ d, m1 + d ≤ k → (r.stateAt m1 (.inl i)).level ≤ (r.stateAt (m1 + d) (.inl i)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) i)
    have h1 := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at h1
  have hStrictK : (r.stateAt k (.inl i)).level < l :=
    strict_initiate_wave_strict_install run (hEarlier k hkLt).wave headK
  have hTgtRev : W.target (W.reverse e) = i := (W.target_reverse e).trans hSrc
  have hSrcRev : W.source (W.reverse e) = W.target e := W.source_reverse e
  -- Check whether `Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse e)`.
  by_cases hPendK : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse e)
  · -- Contradicts `uniqueIncoming` at `k` against `(p, .initiate l f mode)` on `W.reverse p`!
    have hpSrc : W.source p = i :=
      (inbox_packet_has_receive run k (headK ▸ List.mem_cons_self ..)).1
    have hpRevTgt : W.target (W.reverse p) = i := (W.target_reverse p).trans hpSrc
    have hpPend : Packet.initiate l f mode ∈ pendingOn W.toLinks (r.stateAt k) (W.reverse p) := by
      unfold pendingOn
      apply List.mem_append_left; apply List.mem_append_left
      rw [hpRevTgt, W.reverse_reverse, headK]; simp [portPayloads]
    have hEqRev := (hEarlier k hkLt).wave.uniqueIncoming (W.reverse e) (W.reverse p)
      l_h f_h mode_h l f mode (hTgtRev.trans hpRevTgt.symm) hPendK hpPend
    have hEq : e = p := by
      have := congrArg W.reverse hEqRev
      rwa [W.reverse_reverse, W.reverse_reverse] at this
    exact hDiff hEq
  · -- Not in `pendingOn` at `k`, yet it was in `pendingOn` at `m + 1 ≤ k`!
    -- Therefore some step `z ∈ [m + 1, k)` removed it from `pendingOn (W.reverse e)`.
    -- Only `.internal i ()` servicing `(e, .initiate l_h f_h mode_h)` can remove an `Initiate` from `pendingOn (W.reverse e)`!
    have hPendM1 : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt (m + 1)) (W.reverse e) := by
      unfold pendingOn
      apply List.mem_append_right
      rw [hSrcRev, mem_portPayloads]
      exact hStaged
    -- Find earliest `z` with `m + 1 ≤ z < k` where it is in `pendingOn z` and not in `pendingOn (z + 1)`.
    have hExDrop : ∃ z, m + 1 ≤ z ∧ z < k ∧
        Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt z) (W.reverse e) ∧
        Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (z + 1)) (W.reverse e) := by
      have hInd : ∀ d, m + 1 + d ≤ k →
          Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (m + 1 + d)) (W.reverse e) →
          ∃ z, m + 1 ≤ z ∧ z < m + 1 + d ∧
            Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt z) (W.reverse e) ∧
            Packet.initiate l_h f_h mode_h ∉ pendingOn W.toLinks (r.stateAt (z + 1)) (W.reverse e) := by
        intro d
        induction d with
        | zero => intro _ hN; exact (hN hPendM1).elim
        | succ d ih =>
          intro hd hN
          by_cases hPrev : Packet.initiate l_h f_h mode_h ∈ pendingOn W.toLinks (r.stateAt (m + 1 + d)) (W.reverse e)
          · exact ⟨m + 1 + d, by omega, by omega, hPrev, hN⟩
          · obtain ⟨z, hz1, hz2, hIn, hOut⟩ := ih (by omega) hPrev
            exact ⟨z, hz1, by omega, hIn, hOut⟩
      have hSub : m + 1 + (k - (m + 1)) = k := by omega
      have hRes := hInd (k - (m + 1)) (by omega) (by rwa [hSub])
      rwa [hSub] at hRes
    obtain ⟨z, _hzGe, hzk, hInZ, hOutZ1⟩ := hExDrop
    cases hEvZ : r.events.get? z with
    | none =>
      have hEq : r.stateAt (z + 1) = r.stateAt z := by simp [Path.stateAt, hEvZ]
      exact hOutZ1 (hEq ▸ hInZ)
    | some next =>
      obtain ⟨actZ, uZ⟩ := next
      have hStepZ : (network W.toLinks).step (r.stateAt z) actZ uZ := run.2 z actZ uZ hEvZ
      have hPostZ : r.stateAt (z + 1) = uZ := by simp only [Path.stateAt, hEvZ]
      rw [hPostZ] at hOutZ1
      cases actZ with
      | send q pkt =>
        rw [send_preserves_pending W.toLinks hStepZ] at hOutZ1
        exact hOutZ1 hInZ
      | receive q pkt =>
        rw [receive_preserves_pending W.toLinks hStepZ] at hOutZ1
        exact hOutZ1 hInZ
      | respond _ y => exact nomatch y
      | stop j =>
        have hWireZ : uZ (.inr (W.reverse e)) = r.stateAt z (.inr (W.reverse e)) := by
          have hP := hStepZ.2 (.inr (W.reverse e))
          simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
            PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
        have hNodeZ : ∀ x, (uZ (.inl x)).inbox = (r.stateAt z (.inl x)).inbox ∧
            (uZ (.inl x)).outbox = (r.stateAt z (.inl x)).outbox := by
          intro x; have hP := hStepZ.2 (.inl x); unfold Participates at hP; split at hP
          · rw [← hP]; exact ⟨rfl, rfl⟩
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; exact ⟨rfl, rfl⟩
        have hEqP : pendingOn W.toLinks uZ (W.reverse e) = pendingOn W.toLinks (r.stateAt z) (W.reverse e) := by
          simp [pendingOn, wirePackets, hWireZ, (hNodeZ _).1, (hNodeZ _).2]
        rw [hEqP] at hOutZ1; exact hOutZ1 hInZ
      | invoke j _ =>
        have hWireZ : uZ (.inr (W.reverse e)) = r.stateAt z (.inr (W.reverse e)) := by
          have hP := hStepZ.2 (.inr (W.reverse e))
          simpa [Participates, network, PointToPoint.network, PointToPoint.family, PointToPoint.fifo,
            PointToPoint.role, LabeledFIFO.channel, PointToPoint.port] using hP
        have hInbZ : (uZ (.inl (W.target (W.reverse e)))).inbox = (r.stateAt z (.inl (W.target (W.reverse e)))).inbox := by
          have hP := hStepZ.2 (.inl (W.target (W.reverse e))); unfold Participates at hP; split at hP
          · rw [← hP]
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt z (.inl (W.target (W.reverse e)))).stopped = true
            · simp [hSt]
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
              by_cases hAsl : (r.stateAt z (.inl (W.target (W.reverse e)))).phase = .asleep
              · simp only [hAsl, ↓reduceIte]; cases least _ _ <;> rfl
              · simp [hAsl]
        have hOutSub : ∀ x, x ∈ (r.stateAt z (.inl (W.source (W.reverse e)))).outbox →
            x ∈ (uZ (.inl (W.source (W.reverse e)))).outbox := by
          intro x hx; have hP := hStepZ.2 (.inl (W.source (W.reverse e))); unfold Participates at hP; split at hP
          · rw [hP]; exact hx
          · rcases hP with ⟨_, hEq⟩; rw [hEq]; unfold wakeInput
            by_cases hSt : (r.stateAt z (.inl (W.source (W.reverse e)))).stopped = true
            · simp [hSt, hx]
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte, wake]
              by_cases hAsl : (r.stateAt z (.inl (W.source (W.reverse e)))).phase = .asleep
              · simp only [hAsl, ↓reduceIte]
                cases least _ _ with
                | none => exact hx
                | some _ => exact List.mem_append_left _ hx
              · simp [hAsl, hx]
        apply hOutZ1
        unfold pendingOn at hInZ ⊢
        rw [List.mem_append, List.mem_append] at hInZ ⊢
        rcases hInZ with (h1 | h2) | h3
        · left; left; rw [hInbZ]; exact h1
        · left; right; unfold wirePackets at h2 ⊢; rw [hWireZ]; exact h2
        · right; rw [mem_portPayloads] at h3 ⊢; exact hOutSub _ h3
      | internal actor u =>
        cases u
        have hWireZ := internal_preserves_wire W.toLinks hStepZ (W.reverse e)
        have hLocalZ : localStep W.toLinks actor (r.stateAt z (.inl actor)) (.internal actor ()) (uZ (.inl actor)) := by
          have hP := hStepZ.2 (.inl actor); unfold Participates at hP; split at hP
          · rename_i hAbs
            simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
          · exact hP
        have hOutEmptyZ : (r.stateAt z (.inl actor)).outbox = [] := hLocalZ.2.2.2.2.1
        by_cases hAct : actor = i
        · subst actor
          cases hInbZ : (r.stateAt z (.inl i)).inbox with
          | nil => exact (hLocalZ.2.2.2.1 hInbZ).elim
          | cons hd tl =>
            obtain ⟨q_z, pkt_z⟩ := hd
            have hDispZ := service_head_effect run.2 hEvZ hInbZ
            by_cases hIsHead : q_z = e ∧ pkt_z = Packet.initiate l_h f_h mode_h
            · rcases hIsHead with ⟨rfl, rfl⟩
              have hLevZ1 : (r.stateAt (z + 1) (.inl i)).level = l_h := by
                rw [hPostZ, hDispZ]; exact dispatch_initiate_sets_level _ _ _ _ _ _ _
              have hMonoZK := hMono (by omega : z + 1 ≤ k) (le_refl k)
              omega
            · apply hOutZ1
              unfold pendingOn at hInZ ⊢
              rw [List.mem_append, List.mem_append] at hInZ ⊢
              rcases hInZ with (h1 | h2) | h3
              · left; left
                rw [hTgtRev, W.reverse_reverse, mem_portPayloads] at h1 ⊢
                rw [hInbZ, List.mem_cons] at h1
                rcases h1 with hEqPair | hInTl
                · exfalso; injection hEqPair with hq hp; exact hIsHead ⟨hq.symm, hp.symm⟩
                · have hShape := dispatch_inbox_shape (W.incident i) W.weight
                    {r.stateAt z (.inl i) with inbox := tl} q_z pkt_z
                  rw [← hDispZ] at hShape
                  rcases hShape with hEqI | hEqI
                  · rw [hEqI]; exact hInTl
                  · rw [hEqI]; exact List.mem_append_left _ hInTl
              · left; right; rw [hWireZ]; exact h2
              · right
                have hSrcNe : W.source (W.reverse e) ≠ i := by
                  rw [hSrcRev, ← hSrc]; exact ((W.adjacent_iff ..).mpr ⟨e, rfl, rfl⟩).ne.symm
                have hOtherZ := internal_other_node W.toLinks hStepZ hSrcNe.symm
                rwa [hOtherZ]
        · -- `actor ≠ i`: `W.target (W.reverse e) = i ≠ actor`, and if `actor = W.source (W.reverse e)`, its outbox at `z` is `[]`!
          apply hOutZ1
          unfold pendingOn at hInZ ⊢
          rw [List.mem_append, List.mem_append] at hInZ ⊢
          rcases hInZ with (h1 | h2) | h3
          · left; left
            have hOtherI := internal_other_node W.toLinks hStepZ hAct
            rw [hTgtRev] at h1 ⊢; rwa [hOtherI]
          · left; right; rw [hWireZ]; exact h2
          · right
            by_cases hSrcAct : W.source (W.reverse e) = actor
            · rw [hSrcAct, mem_portPayloads, hOutEmptyZ] at h3; cases h3
            · have hOtherS := internal_other_node W.toLinks hStepZ (Ne.symm hSrcAct)
              rwa [hOtherS]

/-- For an execution `run` with distinct edge weights (`distinct`) and unique
oriented ports (`onePort`), under `∀ b < a, WaveBoundaryCertificate W r b` and
acyclic `BranchGraph W (r.stateAt a)`, for an internal step at `k` (`k + 1 = a`)
at process `i` with inbox head `(p, .initiate l f mode)`, `W.source e = i`,
`(r.stateAt k (.inl i)).status e = .branch`, and `e ≠ p`, if Clause (V1) holds
(`l ≤ (r.stateAt a (.inl (W.target e))).level`), then
`0 < (r.stateAt k (.inl i)).level`, `l = (r.stateAt k (.inl i)).level + 1`, and
there exist `j0 < s_m < m < k` with `CoreAnnouncementAt W.toLinks r e j0 l` and
`(r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level`. -/
theorem wave_boundary_strict_wave_forward_v1_forces_positive_announcement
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
    (hV1 : l ≤ (r.stateAt a (.inl (W.target e))).level) :
    0 < (r.stateAt k (.inl i)).level ∧
      l = (r.stateAt k (.inl i)).level + 1 ∧
      ∃ j0 s_m m, j0 < s_m ∧ s_m < m ∧ m < k ∧
        CoreAnnouncementAt W.toLinks r e j0 l ∧
        (r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level := by
  have hkLt : k < a := by omega
  have haPos : 0 < a := by omega
  have hStepK : (network W.toLinks).step (r.stateAt k) (.internal i ()) t := run.2 k _ t evK
  have hPostK : r.stateAt a = t := by rw [← hka]; simp only [Path.stateAt, evK]
  have hTgtNe : i ≠ W.target e := by
    rw [← hSrc]; exact ((W.adjacent_iff ..).mpr ⟨e, rfl, rfl⟩).ne
  have hTgtEqK : (r.stateAt a (.inl (W.target e))).level = (r.stateAt k (.inl (W.target e))).level := by
    rw [hPostK, internal_other_node W.toLinks hStepK hTgtNe]
  rw [hTgtEqK] at hV1
  have hStrictK : (r.stateAt k (.inl i)).level < l :=
    strict_initiate_wave_strict_install run (hEarlier k hkLt).wave headK
  have hNoDrop : ∀ z < a, ∀ x, (r.stateAt z (.inl x)).level ≤ (r.stateAt (z + 1) (.inl x)).level :=
    fun z hz x => strict_initiate_wave_no_level_drop run (hEarlier z hz).wave x
  have hMono : ∀ {m1 m2} (x : Node), m1 ≤ m2 → m2 ≤ k →
      (r.stateAt m1 (.inl x)).level ≤ (r.stateAt m2 (.inl x)).level := by
    intro m1 m2 x h12 h2k
    have hInd : ∀ d, m1 + d ≤ k → (r.stateAt m1 (.inl x)).level ≤ (r.stateAt (m1 + d) (.inl x)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih => intro hd; exact (ih (by omega)).trans (hNoDrop (m1 + d) (by omega) x)
    have h1 := hInd (m2 - m1) (by omega)
    have hSub : m1 + (m2 - m1) = m2 := by omega
    rwa [hSub] at h1
  -- Extract earliest `m < k` where `W.target e` crosses threshold `l`.
  have hInitZero : (r.stateAt 0 (.inl (W.target e))).level < l := by
    have h0 : r.stateAt 0 (.inl (W.target e)) = initial := run.1 (.inl (W.target e))
    rw [h0]; simp [initial]; omega
  obtain ⟨m, _, hmk, _hmBelow, t_m, q_m, l_m, f_m, mode_m, tail_m, evM, headM, hPostLevM, hLeLm⟩ :=
    level_threshold_crossing_has_initiate run (Nat.zero_le k) hInitZero hV1
  -- `(CompletedJoinGraph W r k).Adj i (W.target e)` by the preceding GHS lemma + earlier GHS!
  have hUpperA : ∀ x, (r.stateAt a (.inl x)).level ≤ completedLevels W r a x :=
    wave_boundary_upper_impossible run distinct onePort haPos hEarlier forestA
  have hAdjK : (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) := by
    rw [hSrc]
    exact wave_boundary_forward_uses_completed_link run distinct onePort hEarlier hUpperA forestA
      hkLt hSrc evK headK hBranch
  obtain ⟨h, hhk, hFreshH, hCompH⟩ := completed_edge_has_first_service onePort hAdjK
  -- Check whether `(r.stateAt m (.inl (W.target e))).status (W.reverse e) = .branch`.
  by_cases hBrM : (r.stateAt m (.inl (W.target e))).status (W.reverse e) = .branch
  · -- `W.reverse e` is ALREADY `.branch` at `(m, W.target e)`!
    by_cases hqm : q_m = W.reverse e
    · -- `q_m = W.reverse e`: `i` sent `(e, .initiate l_m f_m mode_m)` at `s_m < m < k`!
      subst hqm
      obtain ⟨_, d_m, hdm, _, hRecvM⟩ := inbox_packet_has_receive run m (headM ▸ List.mem_cons_self ..)
      rw [W.reverse_reverse] at hRecvM
      obtain ⟨s_m, hsm, u_sm, hSendSm⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r e run hRecvM
      have hsmLtM : s_m < m := hsm.trans hdm
      rcases sent_initiate_has_sender_level_or_successor run hSendSm.1 with hExact | hSucc
      · rw [hSrc] at hExact
        have hSmLeK := hMono i (hsmLtM.trans hmk).le (le_refl k)
        omega
      · obtain ⟨j0, hj0Lt, hAnnJ0⟩ := successor_initiate_send_has_actual_announcement run hSendSm.1 hSucc
        have ⟨_k0, tl0, _after0, _ev0, _hd0, _hM0, _hL0, hAnnLev⟩ := hAnnJ0
        have hWakeLev0 : (wake (W.incident (W.source e)) W.weight
            {r.stateAt j0 (.inl (W.source e)) with inbox := tl0}).level =
            (r.stateAt j0 (.inl (W.source e))).level :=
          wake_keeps_level_of_sleep_zero (fun hAsl =>
            coreless_level_invariant.stateAt run j0 (W.source e)
              (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl))
        rw [hWakeLev0, hSrc] at hAnnLev
        have hj0LeK := hMono i ((hj0Lt.trans hsmLtM).trans hmk).le (le_refl k)
        have hlEq : l = (r.stateAt k (.inl i)).level + 1 := by omega
        have hLevJ0Eq : (r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level := by omega
        have hlmEq : l_m = l := by omega
        -- Show `0 < level(k, i)` via `coreless_completed_neighbor_is_wake_target` (same as earlier GHS).
        have hLevPos : 0 < (r.stateAt k (.inl i)).level := by
          by_contra hZero
          have hLev0 : (r.stateAt k (.inl i)).level = 0 := by omega
          have hCoreNone : (r.stateAt k (.inl i)).core = none := by
            cases hC : (r.stateAt k (.inl i)).core with
            | none => rfl
            | some c =>
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLevSucc, _⟩ := stored_core_has_seed run hC
              omega
          obtain ⟨hpSrc, d_in, hdLt, _, hRecvIn⟩ :=
            inbox_packet_has_receive run k (headK ▸ List.mem_cons_self ..)
          obtain ⟨s_in, hsinLt, _, hSendIn⟩ :=
            PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse p) run hRecvIn
          have hAdjSin := (hEarlier s_in (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendIn.1
          have hAdjKP : (CompletedJoinGraph W r k).Adj (W.source e) (W.target p) := by
            have hM := completed_join_graph_mono W (hsinLt.trans hdLt).le hAdjSin
            rw [W.source_reverse, W.target_reverse] at hM
            rw [hSrc, ← hpSrc]; exact hM.symm
          have hEmptySrc : (r.stateAt k (.inl (W.source e))).core = none := by rw [hSrc]; exact hCoreNone
          have hWakeMark : HasBranch (r.stateAt k) (W.source e) e := by rw [hSrc]; exact hBranch
          have hTgtEq := coreless_completed_neighbor_is_wake_target W run hEmptySrc hWakeMark hAdjKP
          exact hDiff (onePort (hSrc.trans hpSrc.symm) hTgtEq.symm)
        exact ⟨hLevPos, hlEq, j0, s_m, m, hj0Lt, hsmLtM, hmk, hlmEq ▸ hAnnJ0, hLevJ0Eq⟩
    · -- `q_m ≠ W.reverse e`: `W.target e` forwards `(W.reverse e, .initiate l_m f_m mode_m)` at `m < k`!
      exfalso
      have hStaged : (W.reverse e, Packet.initiate l_m f_m mode_m) ∈
          (r.stateAt (m + 1) (.inl (W.target e))).outbox := by
        have hPostM : r.stateAt (m + 1) = t_m := by simp only [Path.stateAt, evM]
        rw [hPostM, service_head_effect run.2 evM headM]
        have hInc : W.reverse e ∈ W.incident (W.target e) :=
          (W.incident_exact (W.target e) (W.reverse e)).2 (W.source_reverse e)
        have hInChildren : (W.reverse e, Packet.initiate l_m f_m mode_m) ∈
            ((W.incident (W.target e)).filter fun d =>
              d != q_m && (r.stateAt m (.inl (W.target e))).status d == .branch).map
              (fun d => (d, Packet.initiate l_m f_m mode_m)) := by
          rw [List.mem_map]
          refine ⟨W.reverse e, ?_, rfl⟩
          rw [List.mem_filter]
          exact ⟨hInc, by simp [Ne.symm hqm, hBrM]⟩
        have hProbeSub : ∀ (s : State Port) (x : Port × Packet), x ∈ s.outbox →
            x ∈ (probe (W.incident (W.target e)) W.weight s).outbox := by
          intro s x hx
          unfold probe
          cases least _ _ with
          | none =>
            unfold relayReport
            by_cases hC : s.reportsDue = 0
            · simp only [hC, and_self, ↓reduceIte]
              cases s.parent with
              | none => exact hx
              | some _ => exact List.mem_append_left _ hx
            · simp only [hC, false_and, ↓reduceIte]; exact hx
          | some _ => exact List.mem_append_left _ hx
        simp only [dispatch, receiveInitiate]
        cases mode_m with
        | searching =>
          simp only [↓reduceIte]
          exact hProbeSub _ _ (List.mem_append_right _ hInChildren)
        | settled =>
          simp only [reduceCtorEq, ↓reduceIte]
          exact List.mem_append_right _ hInChildren
      exact staged_initiate_to_other_port_contradicts_head run hkLt hmk hEarlier hSrc hDiff headK hLeLm hStaged
  · -- `W.reverse e` is NOT `.branch` at `(m, W.target e)`!
    exfalso
    rcases hCompH with ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ | ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩
    · -- `JoinCompletedAt W.toLinks r e h`: `W.target e` completed `(W.reverse e, .connect tag_h)` at `h < k`.
      -- By `completed_link_marks_both_ends`, `W.reverse e` is `.branch` at `h + 1`!
      have hBrH1 : (r.stateAt (h + 1) (.inl (W.target e))).status (W.reverse e) = .branch := by
        have hPostH : r.stateAt (h + 1) = u_h := by simp only [Path.stateAt, evH]
        rw [hPostH, service_head_effect run.2 evH headH]
        set wH := wake (W.incident (W.target e)) W.weight
          {r.stateAt h (.inl (W.target e)) with inbox := tl_h}
        change (receiveConnect (W.incident (W.target e)) W.weight
          {r.stateAt h (.inl (W.target e)) with inbox := tl_h} (W.reverse e) tag_h).status (W.reverse e) = .branch
        unfold receiveConnect
        change (if tag_h < wH.level then
          match wH.core with
          | none => select wH (W.reverse e)
          | some f => if wH.phase = .searching then
              emit {select wH (W.reverse e) with reportsDue := wH.reportsDue + 1} (W.reverse e) (.initiate wH.level f .searching)
            else emit (select wH (W.reverse e)) (W.reverse e) (.initiate wH.level f .settled)
          else if wH.status (W.reverse e) = .basic then defer wH (W.reverse e) (.connect tag_h)
          else emit wH (W.reverse e) (.initiate (wH.level + 1) (W.weight (W.reverse e)) .searching)).status (W.reverse e) = .branch
        by_cases hLow : tag_h < wH.level
        · simp only [hLow, ↓reduceIte]
          cases wH.core with
          | none => simp [select]
          | some _ => by_cases hPh : wH.phase = .searching <;> simp [hPh, emit, select]
        · simp only [hLow, ↓reduceIte]
          have hMk : wH.status (W.reverse e) ≠ .basic := by
            rcases hDoneH with hL | hM
            · exact (hLow hL).elim
            · exact hM
          have hNotRejH := (first_completed_edge_cannot_have_prior_rejection W run distinct (le_refl h)
            ⟨tag_h, u_h, tl_h, evH, headH, hDoneH⟩ hFreshH
            (forestA.anti (branch_graph_mono W run.2 (hhk.trans hkLt).le))
            (fun z hz => (hEarlier z (hz.trans (hhk.trans hkLt))).ext.boundary.completedInitiate)).2
          have hWakeNotRej : wH.status (W.reverse e) ≠ .rejected := by
            dsimp only [wH]; unfold wake
            by_cases hAsl : (r.stateAt h (.inl (W.target e))).phase = .asleep
            · simp only [hAsl, ↓reduceIte]
              cases least _ _ with
              | none => exact hNotRejH
              | some q =>
                by_cases hq : q = W.reverse e
                · subst hq; simp [emit, select]
                · simp [emit, select, Function.update_of_ne (Ne.symm hq)]; exact hNotRejH
            · simp only [hAsl, ↓reduceIte]; exact hNotRejH
          have hWakeIsBr : wH.status (W.reverse e) = .branch := by
            cases hSt : wH.status (W.reverse e) with
            | basic => exact (hMk hSt).elim
            | branch => rfl
            | rejected => exact (hWakeNotRej hSt).elim
          simp [emit, hWakeIsBr]
      have hmh : m < h := by
        have hNeMH : m ≠ h := by
          intro hEq; subst hEq; rw [evM] at evH; injection evH with hPair; rw [headM] at headH; cases headH
        by_contra hNotLt
        have hh1LeM : h + 1 ≤ m := by omega
        exact hBrM (branch_persists run.2 hh1LeM hBrH1)
      -- At `h > m`, `W.target e` has `level(h, W.target e) ≥ l_m ≥ l`, and stages `(W.reverse e, .initiate l_h _ _)` with `l_h ≥ l`!
      have hLevHGe : l ≤ (r.stateAt h (.inl (W.target e))).level := by
        have hPostM : r.stateAt (m + 1) = t_m := by simp only [Path.stateAt, evM]
        have hM1 : (r.stateAt (m + 1) (.inl (W.target e))).level = l_m := by rw [hPostM]; exact hPostLevM
        have hMon := hMono (W.target e) (by omega : m + 1 ≤ h) hhk.le
        omega
      set wH := wake (W.incident (W.target e)) W.weight
        {r.stateAt h (.inl (W.target e)) with inbox := tl_h}
      have hWakeLevH : wH.level = (r.stateAt h (.inl (W.target e))).level :=
        wake_keeps_level_of_sleep_zero (fun hAsl =>
          coreless_level_invariant.stateAt run h (W.target e)
            (sleeping_core_invariant.stateAt run h (W.target e) hAsl))
      have hPostH : r.stateAt (h + 1) = u_h := by simp only [Path.stateAt, evH]
      have hDispH := service_head_effect run.2 evH headH
      by_cases hLowH : tag_h < wH.level
      · -- `absorb` at `h`: since `0 < l ≤ level(h, W.target e)`, `core = some f_h`!
        have hCoreSome : ∃ f_h, wH.core = some f_h := by
          have hWakeCore : ∀ (ports : List Port) (w : Port → Nat) (s : State Port),
              (wake ports w s).core = s.core := by
            intro ports w s; unfold wake; split; · cases least w ports <;> rfl
            · rfl
          dsimp only [wH]; rw [hWakeCore]
          cases hC : (r.stateAt h (.inl (W.target e))).core with
          | none =>
            have hZ := coreless_level_invariant.stateAt run h (W.target e) hC
            omega
          | some f_h => exact ⟨f_h, rfl⟩
        obtain ⟨f_h, hCoreH⟩ := hCoreSome
        have hStagedH : (W.reverse e, Packet.initiate
            (r.stateAt h (.inl (W.target e))).level f_h
            (if wH.phase = .searching then .searching else .settled)) ∈
            (r.stateAt (h + 1) (.inl (W.target e))).outbox := by
          rw [hPostH, hDispH]
          simp only [dispatch, receiveConnect]
          change (W.reverse e, _) ∈ (if tag_h < wH.level then
            match wH.core with
            | none => select wH (W.reverse e)
            | some f => if wH.phase = .searching then
                emit {select wH (W.reverse e) with reportsDue := wH.reportsDue + 1} (W.reverse e) (.initiate wH.level f .searching)
              else emit (select wH (W.reverse e)) (W.reverse e) (.initiate wH.level f .settled)
            else if wH.status (W.reverse e) = .basic then defer wH (W.reverse e) (.connect tag_h)
            else emit wH (W.reverse e) (.initiate (wH.level + 1) (W.weight (W.reverse e)) .searching)).outbox
          simp only [hLowH, ↓reduceIte, hCoreH]
          rw [hWakeLevH]
          by_cases hPh : wH.phase = .searching <;> simp [hPh, emit]
        exact staged_initiate_to_other_port_contradicts_head run hkLt hhk hEarlier hSrc hDiff headK hLevHGe hStagedH
      · -- `announce` at `h`: stages `Initiate (level(h, W.target e) + 1) (W.weight (W.reverse e)) .searching`!
        have hMkH : wH.status (W.reverse e) ≠ .basic := by
          rcases hDoneH with hL | hM
          · exact (hLowH hL).elim
          · exact hM
        have hStagedH : (W.reverse e, Packet.initiate
            ((r.stateAt h (.inl (W.target e))).level + 1) (W.weight (W.reverse e)) .searching) ∈
            (r.stateAt (h + 1) (.inl (W.target e))).outbox := by
          rw [hPostH, hDispH]
          simp only [dispatch, receiveConnect]
          change (W.reverse e, _) ∈ (if tag_h < wH.level then
            match wH.core with
            | none => select wH (W.reverse e)
            | some f => if wH.phase = .searching then
                emit {select wH (W.reverse e) with reportsDue := wH.reportsDue + 1} (W.reverse e) (.initiate wH.level f .searching)
              else emit (select wH (W.reverse e)) (W.reverse e) (.initiate wH.level f .settled)
            else if wH.status (W.reverse e) = .basic then defer wH (W.reverse e) (.connect tag_h)
            else emit wH (W.reverse e) (.initiate (wH.level + 1) (W.weight (W.reverse e)) .searching)).outbox
          simp only [hLowH, ↓reduceIte, hMkH]
          rw [hWakeLevH]
          simp [emit]
        exact staged_initiate_to_other_port_contradicts_head run hkLt hhk hEarlier hSrc hDiff headK
          (by omega) hStagedH
    · -- `JoinCompletedAt W.toLinks r (W.reverse e) h`: `i` completed `(e, .connect tag_h)` at `h < k`.
      rw [W.target_reverse] at evH headH hDoneH
      rw [W.reverse_reverse] at headH hDoneH
      obtain ⟨_, c, hch, _, hSendC, hLevC, hBrC⟩ :=
        inbox_connect_has_level_witness run (headH ▸ List.mem_cons_self ..)
      -- Since `W.reverse e` is `.branch` at `c`, and NOT `.branch` at `m`, we must have `m < c`!
      have hmc : m < c := by
        by_contra hNotLt
        have hcLeM : c ≤ m := by omega
        exact hBrM (branch_persists run.2 hcLeM hBrC)
      -- Therefore `tag_h = level(c, W.target e) ≥ l_m ≥ l > level(k, i) ≥ level(h, i)`!
      have hTagGtH : (r.stateAt h (.inl (W.source e))).level < tag_h := by
        have hPostM : r.stateAt (m + 1) = t_m := by simp only [Path.stateAt, evM]
        have hM1 : (r.stateAt (m + 1) (.inl (W.target e))).level = l_m := by rw [hPostM]; exact hPostLevM
        have hMonTgt := hMono (W.target e) (by omega : m + 1 ≤ c) (hch.trans hhk).le
        have hMonSrc := hMono i hhk.le (le_refl k)
        rw [hSrc]
        omega
      -- Contradicts `wave_boundary_fresh_announce_tag_eq`!
      have hTagEq := wave_boundary_fresh_announce_tag_eq run distinct (hhk.trans hkLt)
        hEarlier forestA evH headH hDoneH hFreshH hTagGtH.le
      omega


end DistributedAlgorithms.GHS.Protocol

