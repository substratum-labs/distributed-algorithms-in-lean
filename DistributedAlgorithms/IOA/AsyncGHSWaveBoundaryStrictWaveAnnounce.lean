import DistributedAlgorithms.IOA.AsyncGHSWaveBoundaryOriginsEarly
import DistributedAlgorithms.IOA.AsyncGHSCorelessCompletedLinks
import DistributedAlgorithms.IOA.AsyncGHSBasicAcceptQuietTag
import DistributedAlgorithms.IOA.AsyncGHSConnectLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If `pkt ∈ pendingOn G (r.stateAt k) e` and `G.source e`'s outbox is empty
at `k`, then `pkt` was physically sent on `e` at some strictly earlier step
`s_p < k`. -/
theorem pending_packet_has_send_of_empty_outbox {G : Links Node Port}
    (run : r.IsExecution (network G)) {k e pkt}
    (hEmpty : (r.stateAt k (.inl (G.source e))).outbox = [])
    (hMem : pkt ∈ pendingOn G (r.stateAt k) e) :
    ∃ s_p < k, ∃ u_p, r.events.get? s_p = some (.send e pkt, u_p) := by
  unfold pendingOn at hMem
  rw [List.mem_append, List.mem_append] at hMem
  rcases hMem with (hInb | hWire) | hOut
  · rw [mem_portPayloads] at hInb
    obtain ⟨_, d, hdk, u_d, hRecv⟩ := inbox_packet_has_receive run k hInb
    rw [G.reverse_reverse] at hRecv
    obtain ⟨s_p, hsd, u_p, hSend⟩ :=
      PointToPoint.network_receive_has_earlier_send (endpoints G) r e run hRecv
    exact ⟨s_p, hsd.trans hdk, u_p, hSend.1⟩
  · exact wire_packet_has_send G run k hWire
  · rw [mem_portPayloads, hEmpty] at hOut
    cases hOut

/-- Under `∀ b < a, WaveBoundaryCertificate W r b`, Clause (V2)
(`∃ l' f' m', .initiate l' f' m' ∈ pendingOn k e ∧ l ≤ l'`) is IMPOSSIBLE for
`InitiateOrigin.announce` at `k` (`k + 1 = a`). -/
theorem wave_boundary_strict_wave_announce_v2_impossible
    (run : r.IsExecution (network W.toLinks)) {a k i t p k_c tail e l f mode}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .connect k_c) :: tail)
    (hSrc : W.source e = i)
    (hOrig : InitiateOrigin (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}
      p (.connect k_c) e l f mode)
    (hReady : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level ≤ k_c)
    (hMarked : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).status p ≠ .basic)
    (hV2 : ∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') :
    False := by
  -- From `hOrig` on `.connect k_c` with `hReady` (which excludes `absorb`), we must be in `announce`.
  cases hOrig with
  | absorb hLower _ => omega
  | announce _ _ =>
    have hWakeLev : (wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level =
        (r.stateAt k (.inl i)).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run k i (sleeping_core_invariant.stateAt run k i hAsl))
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
    -- Level monotonicity on `[s_p, k]`.
    have hMono : ∀ d, s_p + d ≤ k →
        (r.stateAt s_p (.inl i)).level ≤ (r.stateAt (s_p + d) (.inl i)).level := by
      intro d
      induction d with
      | zero => intro _; exact le_refl _
      | succ d ih =>
        intro hd
        exact (ih (by omega)).trans (strict_initiate_wave_no_level_drop run (hEarlier (s_p + d) (by omega)).wave i)
    have hSpLeK : (r.stateAt s_p (.inl i)).level ≤ (r.stateAt k (.inl i)).level := by
      have h1 := hMono (k - s_p) (by omega)
      have hSub : s_p + (k - s_p) = k := by omega
      rwa [hSub] at h1
    rcases sent_initiate_has_sender_level_or_successor run hSendSp with hExact | hSucc
    · rw [hSrc] at hExact
      omega
    · obtain ⟨j0, hj0Lt, hAnnJ0⟩ := successor_initiate_send_has_actual_announcement run hSendSp hSucc
      have hAnnK : CoreAnnouncementAt W.toLinks r p k
          ((wake (W.incident i) W.weight {r.stateAt k (.inl i) with inbox := tail}).level + 1) := by
        subst hSrc
        exact ⟨k_c, tail, t, evK, headK, hMarked, hReady, rfl⟩
      have hUniq := (CoreAnnouncementAt.unique run hAnnJ0 hAnnK).1
      omega

/-- Under `∀ b < a, WaveBoundaryCertificate W r b` and unique oriented ports
(`onePort`), for an internal step at `k` (`k + 1 = a`) at process `i` with
inbox head `(p, .initiate l f mode)`, `W.source e = i`,
`(r.stateAt k (.inl i)).status e = .branch`, and `e ≠ p`, if Clause (V2) holds
(`∃ l' f' m', .initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l'`),
then `0 < (r.stateAt k (.inl i)).level`,
`l = (r.stateAt k (.inl i)).level + 1`, and there exist `j0 < s_p < k` with
`CoreAnnouncementAt W.toLinks r e j0 l` and
`(r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level`. -/
theorem wave_boundary_strict_wave_forward_v2_forces_positive_announcement
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a k i t p e l f mode tail}
    (hka : k + 1 = a)
    (hEarlier : ∀ b < a, WaveBoundaryCertificate W r b)
    (evK : r.events.get? k = some (.internal i (), t))
    (headK : (r.stateAt k (.inl i)).inbox = (p, .initiate l f mode) :: tail)
    (hSrc : W.source e = i)
    (hBranch : (r.stateAt k (.inl i)).status e = .branch)
    (hDiff : e ≠ p)
    (hV2 : ∃ l' f' m', Packet.initiate l' f' m' ∈ pendingOn W.toLinks (r.stateAt k) e ∧ l ≤ l') :
    0 < (r.stateAt k (.inl i)).level ∧
      l = (r.stateAt k (.inl i)).level + 1 ∧
      ∃ j0 s_p, j0 < s_p ∧ s_p < k ∧
        CoreAnnouncementAt W.toLinks r e j0 l ∧
        (r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level := by
  have hkLt : k < a := by omega
  have hLocal : localStep W.toLinks i (r.stateAt k (.inl i)) (.internal i ()) (t (.inl i)) := by
    have hP := (run.2 k (.internal i ()) t evK).2 (.inl i)
    unfold Participates at hP
    split at hP
    · rename_i hAbs
      simp [PointToPoint.family, PointToPoint.role, PointToPoint.control, endpoints, process] at hAbs
    · exact hP
  have hOutEmpty : (r.stateAt k (.inl (W.source e))).outbox = [] := by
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
  have hStrictK : (r.stateAt k (.inl i)).level < l :=
    strict_initiate_wave_strict_install run (hEarlier k hkLt).wave headK
  rcases sent_initiate_has_sender_level_or_successor run hSendSp with hExact | hSucc
  · rw [hSrc] at hExact
    have hSpLeK := hMono hspLt.le (le_refl k)
    omega
  · obtain ⟨j0, hj0Lt, hAnnJ0⟩ := successor_initiate_send_has_actual_announcement run hSendSp hSucc
    have ⟨_k0, tl0, _after0, _ev0, _hd0, _hM0, _hL0, hAnnLev⟩ := hAnnJ0
    have hWakeLev0 : (wake (W.incident (W.source e)) W.weight
        {r.stateAt j0 (.inl (W.source e)) with inbox := tl0}).level =
        (r.stateAt j0 (.inl (W.source e))).level :=
      wake_keeps_level_of_sleep_zero (fun hAsl =>
        coreless_level_invariant.stateAt run j0 (W.source e)
          (sleeping_core_invariant.stateAt run j0 (W.source e) hAsl))
    rw [hWakeLev0, hSrc] at hAnnLev
    have hj0LeK := hMono (hj0Lt.trans hspLt).le (le_refl k)
    have hlEq : l = (r.stateAt k (.inl i)).level + 1 := by omega
    have hLevJ0Eq : (r.stateAt j0 (.inl i)).level = (r.stateAt k (.inl i)).level := by omega
    have hl'Eq : l' = l := by omega
    -- Show `0 < (r.stateAt k (.inl i)).level` (if 0, `coreless_completed_neighbor_is_wake_target` contradicts `e ≠ p`).
    have hLevPos : 0 < (r.stateAt k (.inl i)).level := by
      by_contra hZero
      have hLev0 : (r.stateAt k (.inl i)).level = 0 := by omega
      have hCoreNone : (r.stateAt k (.inl i)).core = none := by
        cases hC : (r.stateAt k (.inl i)).core with
        | none => rfl
        | some c =>
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hLevSucc, _⟩ := stored_core_has_seed run hC
          omega
      obtain ⟨hpSrc, d_in, hdLt, u_d, hRecvIn⟩ :=
        inbox_packet_has_receive run k (headK ▸ List.mem_cons_self ..)
      obtain ⟨s_in, hsinLt, u_in, hSendIn⟩ :=
        PointToPoint.network_receive_has_earlier_send (endpoints W.toLinks) r (W.reverse p) run hRecvIn
      have hAdjSin : (CompletedJoinGraph W r s_in).Adj (W.source (W.reverse p)) (W.target (W.reverse p)) :=
        (hEarlier s_in (by omega)).ext.boundary.completedInitiate _ _ _ _ _ hSendIn.1
      have hAdjK : (CompletedJoinGraph W r k).Adj (W.source e) (W.target p) := by
        have hM := completed_join_graph_mono W (hsinLt.trans hdLt).le hAdjSin
        rw [W.source_reverse, W.target_reverse] at hM
        rw [hSrc, ← hpSrc]
        exact hM.symm
      have hEmptySrc : (r.stateAt k (.inl (W.source e))).core = none := by rw [hSrc]; exact hCoreNone
      have hWakeMark : HasBranch (r.stateAt k) (W.source e) e := by
        rw [hSrc]; exact hBranch
      have hTgtEq := coreless_completed_neighbor_is_wake_target W run hEmptySrc hWakeMark hAdjK
      exact hDiff (onePort (hSrc.trans hpSrc.symm) hTgtEq.symm)
    exact ⟨hLevPos, hlEq, j0, s_p, hj0Lt, hspLt, hl'Eq ▸ hAnnJ0, hLevJ0Eq⟩


end DistributedAlgorithms.GHS.Protocol

