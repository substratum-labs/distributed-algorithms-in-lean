import DistributedAlgorithms.IOA.AsyncGHSQueueBoundsGlobal
import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentGlobal
import DistributedAlgorithms.IOA.AsyncGHSLogicalParticipationCore
import DistributedAlgorithms.IOA.AsyncGHSQuietPositiveLevel
import DistributedAlgorithms.IOA.AsyncGHSWakeSafety
import DistributedAlgorithms.IOA.AsyncGHSBranchTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-!
# Global Timed Level Alignment and Level-0 Progress

This module proves the first two timed progress primitives needed to discharge
the `levelStep` premise of `ghs_mst_and_core_leader_elapsed_bound_global`
operationally from concrete IOA task caps `(ell, ellH, d)` and an `Admissible`
clock:

1. **`ghs_outbox_member_hop_turn_deadline_from_awake_cut`**: lifts
   `ghs_outbox_member_hop_turn_deadline` so a packet staged at any step `s ≤ t`
   is delivered and reaches its inbox-head handler turn by
   `time t + StaticHopCap N P ell ellH d` (or halts) whenever the target is
   awake from some cut `m ≤ t`.
2. **`ghs_timed_pending_ready_join_completes`**: any `PendingJoin` whose target
   is ready (either `status (W.reverse e) ≠ .basic` or `tag < level`) completes
   within `StaticHopCap N P ell ellH d` (or halts).
3. **`ghs_timed_single_edge_level_propagation`**,
   **`ghs_timed_node_level_alignment_global`**, and
   **`ghs_timed_level_alignment_global`**: along any `CompletedJoinGraph W r m`
   component with `l ≤ completedLevels W r m y`, installed levels reach `≥ l`
   within `(2 * Fintype.card Node) • StaticHopCap N P ell ellH d` (or
   `CompletedJoinGraph` becomes `Preconnected`).
4. **`ghs_timed_level_zero_step_global`**: from any awake cut `m` on a finite
   connected graph, within `(4 * Fintype.card Node) • StaticHopCap N P ell ellH d`,
   either `CompletedJoinGraph` becomes `Preconnected` or every node reaches
   `1 ≤ completedLevels`.
-/

section HelperPrimitives

private theorem time_max_le {time : Nat → ℝ≥0} {a b : Nat} {B : ℝ≥0}
    (ha : time a ≤ B) (hb : time b ≤ B) : time (max a b) ≤ B := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left (le_of_not_ge h)]; exact ha

private theorem awake_persists_local_exec
    (run : r.IsExecution (network W.toLinks)) {i : Node} {a b : Nat}
    (ab : a ≤ b) (hAw : (r.stateAt a (.inl i)).phase ≠ .asleep) :
    (r.stateAt b (.inl i)).phase ≠ .asleep := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero ab; subst ha; exact hAw
  | succ k ih =>
    rcases eq_or_lt_of_le ab with rfl | hLt
    · exact hAw
    · have hAwK := ih (Nat.le_of_lt_succ hLt)
      cases hEv : r.events.get? k with
      | none => simpa only [Path.stateAt, hEv] using hAwK
      | some ev =>
        rcases ev with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart := (run.2 k act u hEv).2 (.inl i)
        unfold Participates at hPart; split at hPart
        · rw [hPart]; exact hAwK
        · cases act with
          | respond _ x => exact x.elim
          | stop _ | receive _ _ => obtain ⟨_, hEq⟩ := hPart; rw [hEq]; exact hAwK
          | send _ _ => obtain ⟨_, _, _, _, hEq⟩ := hPart; rw [hEq]; exact hAwK
          | invoke _ x =>
            cases x; obtain ⟨_, hEq⟩ := hPart; rw [hEq]
            unfold wakeInput; cases hStp : (r.stateAt k (.inl i)).stopped
            · simp [wake, hAwK]
            · simp [hAwK]
          | internal j x =>
            cases x; obtain ⟨hEqJ, _, _, hNe, _, hEq⟩ := hPart; subst j
            obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
            rw [hEq]; unfold handle; rw [hInb]
            let s0 : State Port := {r.stateAt k (.inl i) with inbox := tl}
            have hs0 : s0.phase ≠ .asleep := hAwK
            have hWk : wake (W.incident i) W.weight s0 = s0 := by unfold wake; simp [hs0]
            have hRel : ∀ st : State Port, st.phase ≠ .asleep → (relayReport st).phase ≠ .asleep := by
              intro st hS; unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hS]
              · exact hS
            have hPr : ∀ st : State Port, st.phase ≠ .asleep → (probe (W.incident i) W.weight st).phase ≠ .asleep := by
              intro st hS; unfold probe
              cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident i)) with
              | none => exact hRel {st with testing := none} hS
              | some _ => simp [emit, hS]
            have hFol : ∀ st : State Port, st.phase ≠ .asleep → (followBest st).phase ≠ .asleep := by
              intro st hS; unfold followBest
              cases st.bestHop with
              | none => exact hS
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hS]
            change (dispatch (W.incident i) W.weight s0 q pkt).phase ≠ .asleep
            cases pkt with
            | connect kc =>
              unfold dispatch receiveConnect; dsimp only; rw [hWk]
              by_cases h1 : kc < s0.level
              · rw [ite_eq_left h1]
                cases s0.core with
                | none => simp [select, hs0]
                | some _ => dsimp only; split_ifs <;> simp [emit, select, hs0]
              · rw [ite_eq_right h1]
                by_cases h2 : s0.status q = .basic
                · rw [ite_eq_left h2]; simp [defer, hs0]
                · rw [ite_eq_right h2]; simp [emit, hs0]
            | initiate _ _ md =>
              unfold dispatch receiveInitiate; dsimp only
              cases md with
              | searching => simp only [↓reduceIte]; exact hPr _ (by simp)
              | settled => simp [reduceCtorEq]
            | test lt ft =>
              unfold dispatch receiveTest; dsimp only; rw [hWk]
              split_ifs
              · simp [defer, hs0]
              · simp [emit, hs0]
              · exact hPr _ (by unfold rejectBasic; split_ifs <;> simp [hs0])
              · simp [emit, rejectBasic]; split_ifs <;> simp [hs0]
            | accept =>
              unfold dispatch; dsimp only
              exact hRel _ (by unfold updateBest; split_ifs <;> simp [hs0])
            | reject =>
              unfold dispatch; dsimp only
              exact hPr _ (by unfold rejectBasic; split_ifs <;> simp [hs0])
            | report w =>
              unfold dispatch receiveReport; dsimp only
              split_ifs
              · exact hRel _ (by unfold updateBest; split_ifs <;> simp [hs0])
              · simp [defer, hs0]
              · exact hFol _ hs0
              · simp
              · exact hs0
            | changeRoot =>
              unfold dispatch; exact hFol _ hs0

private theorem non_basic_persists
    (run : r.IsExecution (network W.toLinks))
    {a b : Nat} {i : Node} {p : Port}
    (ab : a ≤ b)
    (hNb : (r.stateAt a (.inl i)).status p ≠ .basic) :
    (r.stateAt b (.inl i)).status p ≠ .basic := by
  induction b, ab using Nat.le_induction with
  | base => exact hNb
  | succ k _ ih =>
    cases hEv : r.events.get? k with
    | none => simpa only [Path.stateAt, hEv] using ih
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost]
      have hPart := (run.2 k act u hEv).2 (.inl i)
      unfold Participates at hPart; split at hPart
      · rw [hPart]; exact ih
      · exact (local_step_keeps_marks hPart).nonbasic p ih

omit [DecidableEq Port] in
private theorem inbox_occurrences_mem_of_no_head_handler
    {i : Node} {a b : Nat} {dIdx : Nat} {p : Port} {pkt : Packet}
    (ab : a ≤ b)
    (hMem : (dIdx, p, pkt) ∈ inboxOccurrences W.toLinks r i a)
    (hNoHead : ∀ j, a ≤ j → j < b →
      ∀ v labels, r.events.get? j = some (.internal i (), v) →
        inboxOccurrences W.toLinks r i j ≠ (dIdx, p, pkt) :: labels) :
    (dIdx, p, pkt) ∈ inboxOccurrences W.toLinks r i b := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero ab
    subst ha; exact hMem
  | succ k ih =>
    rcases eq_or_lt_of_le ab with rfl | hLt
    · exact hMem
    · have hMemK := ih (Nat.le_of_lt_succ hLt) (fun j hj1 hj2 => hNoHead j hj1 (hj2.trans (Nat.lt_succ_self k)))
      cases hEv : r.events.get? k with
      | none =>
        simpa only [inboxOccurrences, hEv] using hMemK
      | some ev =>
        rcases ev with ⟨act, u⟩
        cases act with
        | receive q msg =>
          simp only [inboxOccurrences, hEv]
          split_ifs
          · exact List.mem_append_left _ hMemK
          · exact hMemK
        | internal j' x =>
          cases x
          by_cases hj : j' = i
          · subst j'
            simp only [inboxOccurrences, hEv, ite_true]
            cases hOcc : inboxOccurrences W.toLinks r i k with
            | nil => rw [hOcc] at hMemK; cases hMemK
            | cons hd tl =>
              rw [hOcc] at hMemK
              rcases List.mem_cons.mp hMemK with rfl | hInTl
              · exact (hNoHead k (Nat.le_of_lt_succ hLt) (Nat.lt_succ_self k) u tl hEv hOcc).elim
              · split_ifs
                · exact List.mem_append_left _ hInTl
                · exact hInTl
          · simp only [inboxOccurrences, hEv, ite_eq_right hj]
            exact hMemK
        | invoke _ _ | respond _ _ | stop _ | send _ _ =>
          simpa only [inboxOccurrences, hEv] using hMemK

omit [DecidableEq Node] [DecidableEq Port] in
private theorem static_caps_nonneg
    [Fintype Port] [Fintype Node]
    {ell ellH d : Duration} :
    0 ≤ StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d ∧
    0 ≤ StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH ∧
    0 ≤ StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d :=
  ⟨zero_le, zero_le, zero_le⟩

/-- Lift `ghs_outbox_member_hop_turn_deadline` to a packet staged at `s ≤ t`
when the target is guaranteed awake from some cut `m ≤ t`. -/
theorem ghs_outbox_member_hop_turn_deadline_from_awake_cut
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {i : Node} {s m t : Nat} {p : Port} {pkt : Packet}
    (hst : s ≤ t) (hmt : m ≤ t)
    (awakeTgt : ∀ k ≥ m, (r.stateAt k (.inl (W.target p))).phase ≠ .asleep)
    (hMem : (p, pkt) ∈ (r.stateAt s (.inl i)).outbox) :
    (∃ h ≥ s, time h ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      (r.stateAt h (.inl (W.target p))).phase = .halted) ∨
    (∃ a ≥ s, ∃ dIdx > a, ∃ j > dIdx, ∃ t0 u v tail labels,
      r.events.get? a = some (.send p pkt, t0) ∧
      r.events.get? dIdx = some (.receive p pkt, u) ∧
      WireOccurrenceMatch r p a dIdx ∧
      r.events.get? j = some (.internal (W.target p) (), v) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, pkt) :: tail ∧
      inboxOccurrences W.toLinks r (W.target p) j = (dIdx, W.reverse p, pkt) :: labels ∧
      time (j + 1) ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d) := by
  have ⟨hSD0, hIT0, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  obtain ⟨a, sa, dIdx, haD, t0, u, hSend, hRecv, hMatch, hDueD⟩ :=
    ghs_outbox_member_send_and_deliver_deadline run clock minimum distinct onePort sendCaps wireCaps live hMem
  have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks run (W.target p) dIdx)
  simp only [List.length_map] at hLenD
  have hAtPos : (inboxOccurrences W.toLinks r (W.target p) (dIdx + 1))[(r.stateAt dIdx (.inl (W.target p))).inbox.length]? =
      some (dIdx, W.reverse p, pkt) := by
    simp only [inboxOccurrences, hRecv, ite_true, ← hLenD]
    rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
  have hDueDT : time (dIdx + 1) ≤ time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d :=
    hDueD.trans (add_le_add (clock.mono hst) le_rfl)
  by_cases hDm : m ≤ dIdx + 1
  · rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
        (fun k hk => awakeTgt k (hDm.trans hk)) hAtPos with
      ⟨h, hdh, hTh, hH⟩ | ⟨j, hdj, v, tl, lab, hEv, hHd, hOcc, hTj⟩
    · refine Or.inl ⟨h, by omega, ?_, hH⟩
      unfold StaticHopCap
      calc
        time h ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTh
        _ ≤ (time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueDT le_rfl
        _ = time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
    · refine Or.inr ⟨a, sa, dIdx, haD, j, Nat.lt_of_succ_le hdj, t0, u, v, tl, lab,
        hSend, hRecv, hMatch, hEv, hHd, hOcc, ?_⟩
      unfold StaticHopCap
      calc
        time (j + 1) ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTj
        _ ≤ (time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueDT le_rfl
        _ = time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
  · have hDltM : dIdx + 1 ≤ m := Nat.le_of_not_ge hDm
    by_cases hEarly : ∃ j, dIdx + 1 ≤ j ∧ j < m ∧ ∃ v labels,
        r.events.get? j = some (.internal (W.target p) (), v) ∧
        inboxOccurrences W.toLinks r (W.target p) j = (dIdx, W.reverse p, pkt) :: labels
    · obtain ⟨j, hdj, hjm, v, labels, hEv, hOcc⟩ := hEarly
      have hErase := inbox_occurrences_erase W.toLinks run (W.target p) j
      rw [hOcc] at hErase
      refine Or.inr ⟨a, sa, dIdx, haD, j, Nat.lt_of_succ_le hdj, t0, u, v, labels.map Prod.snd, labels,
        hSend, hRecv, hMatch, hEv, hErase.symm, hOcc, ?_⟩
      exact (clock.mono ((Nat.succ_le_of_lt hjm).trans hmt)).trans (le_add_of_nonneg_right hHop0)
    · have hMemD : (dIdx, W.reverse p, pkt) ∈ inboxOccurrences W.toLinks r (W.target p) (dIdx + 1) :=
        List.mem_of_getElem? hAtPos
      have hMemM : (dIdx, W.reverse p, pkt) ∈ inboxOccurrences W.toLinks r (W.target p) m :=
        inbox_occurrences_mem_of_no_head_handler hDltM hMemD
          (fun j hj1 hj2 v labels hEv hOcc => hEarly ⟨j, hj1, hj2, v, labels, hEv, hOcc⟩)
      obtain ⟨idx, hIdxLt, hAtM⟩ := List.mem_iff_getElem.mp hMemM
      have hAtM' : (inboxOccurrences W.toLinks r (W.target p) m)[idx]? = some (dIdx, W.reverse p, pkt) := by
        rw [List.getElem?_eq_getElem hIdxLt, hAtM]
      rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
          awakeTgt hAtM' with
        ⟨h, hmh, hTh, hH⟩ | ⟨j, hmj, v, tl, lab, hEv, hHd, hOcc, hTj⟩
      · refine Or.inl ⟨h, by omega, ?_, hH⟩
        unfold StaticHopCap
        calc
          time h ≤ time m + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTh
          _ ≤ time t + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH :=
            add_le_add (clock.mono hmt) le_rfl
          _ ≤ time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
              StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) :=
            add_le_add le_rfl (le_add_of_nonneg_left hSD0)
      · refine Or.inr ⟨a, sa, dIdx, haD, j, by omega, t0, u, v, tl, lab,
          hSend, hRecv, hMatch, hEv, hHd, hOcc, ?_⟩
        unfold StaticHopCap
        calc
          time (j + 1) ≤ time m + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTj
          _ ≤ time t + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH :=
            add_le_add (clock.mono hmt) le_rfl
          _ ≤ time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
              StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) :=
            add_le_add le_rfl (le_add_of_nonneg_left hSD0)

/-- Any `PendingJoin` at step `t` whose target is awake and ready (`status ≠ .basic`
or `level > tag`) either hits a halt at the target or completes `JoinCompletedAt`
within `StaticHopCap N P ell ellH d`. -/
theorem ghs_timed_pending_ready_join_completes
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {t : Nat} {e : Port} {tag : Nat}
    (hPend : (e, Packet.connect tag) ∈ (r.stateAt t (.inl (W.source e))).outbox ∨
      Packet.connect tag ∈ wirePackets (r.stateAt t) e ∨
      (W.reverse e, Packet.connect tag) ∈ (r.stateAt t (.inl (W.target e))).inbox)
    (hReady : (r.stateAt t (.inl (W.target e))).status (W.reverse e) ≠ .basic ∨
      tag < (r.stateAt t (.inl (W.target e))).level)
    (awakeTgt : ∀ k ≥ t, (r.stateAt k (.inl (W.target e))).phase ≠ .asleep) :
    (∃ h ≥ t, time h ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      (r.stateAt h (.inl (W.target e))).phase = .halted) ∨
    (∃ j ≥ t, time (j + 1) ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      JoinCompletedAt W.toLinks r e j) := by
  have ⟨hSD0, hIT0, _⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (y : Node), a ≤ b →
      (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hNoDrop k y)
  have hCompleteAt : ∀ {j : Nat} {v : Config Node Port} {tail : List (Port × Packet)},
      t ≤ j →
      r.events.get? j = some (.internal (W.target e) (), v) →
      (r.stateAt j (.inl (W.target e))).inbox = (W.reverse e, .connect tag) :: tail →
      JoinCompletedAt W.toLinks r e j := by
    intro j v tail tj hEv hHd
    have hAwJ : (r.stateAt j (.inl (W.target e))).phase ≠ .asleep := awakeTgt j tj
    have hWakeEq : wake (W.incident (W.target e)) W.weight
        {r.stateAt j (.inl (W.target e)) with inbox := tail} =
        {r.stateAt j (.inl (W.target e)) with inbox := tail} := by
      unfold wake; simp [hAwJ]
    refine ⟨tag, v, tail, hEv, hHd, ?_⟩
    unfold CompletedConnect; rw [hWakeEq]
    rcases hReady with hNb | hLt
    · exact Or.inr (non_basic_persists run tj hNb)
    · exact Or.inl (lt_of_lt_of_le hLt (hNoDropMono (W.target e) tj))
  rcases hPend with hOut | hWire | hInb
  · rcases ghs_outbox_member_hop_turn_deadline run clock minimum distinct onePort
        sendCaps handleCaps wireCaps live awakeTgt hOut with
      ⟨h, hth, hTh, hH⟩ | ⟨a, ta, dIdx, haD, j, hdj, _, _, v, tl, _, _, _, _, hEv, hHd, _, hTj⟩
    · exact Or.inl ⟨h, hth, hTh, hH⟩
    · exact Or.inr ⟨j, by omega, hTj, hCompleteAt (by omega) hEv hHd⟩
  · -- Wire arm: use `ghs_wire_prefix_delivery_deadline` + `ghs_inbox_occurrence_head_turn_deadline`.
    obtain ⟨pref, tail, hSplit⟩ := List.append_of_mem hWire
    have hWireLe : (wirePackets (r.stateAt t) e).length ≤ GlobalPacketBound (Fintype.card Node) (Fintype.card Port) :=
      wire_length_le_global_packet_bound run minimum distinct onePort e t
    have hPrefLe : pref.length ≤ GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
      have hLen := congrArg List.length hSplit
      simp only [List.length_append, List.length_cons] at hLen; omega
    obtain ⟨dIdx, td, u, hRecv, hDueW⟩ :=
      ghs_wire_prefix_delivery_deadline run clock (wireCaps e) pref t (Packet.connect tag) tail hSplit
    have hDueSD : time (dIdx + 1) ≤ time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d := by
      unfold StaticSendDeliverCap
      calc
        time (dIdx + 1) ≤ time t + (pref.length + 1) • d.val := hDueW
        _ ≤ time t + (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val :=
          add_le_add le_rfl (nsmul_le_nsmul_left d.property.le (by omega))
        _ ≤ time t + ((Fintype.card Port + 1) • ell.val +
            (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val) :=
          add_le_add le_rfl (le_add_of_nonneg_left (nsmul_nonneg ell.property.le _))
    have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks run (W.target e) dIdx)
    simp only [List.length_map] at hLenD
    have hAtPos : (inboxOccurrences W.toLinks r (W.target e) (dIdx + 1))[(r.stateAt dIdx (.inl (W.target e))).inbox.length]? =
        some (dIdx, W.reverse e, Packet.connect tag) := by
      simp only [inboxOccurrences, hRecv, ite_true, ← hLenD]
      rw [List.getElem?_append_right le_rfl, Nat.sub_self]; rfl
    rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
        (fun k hk => awakeTgt k (by omega)) hAtPos with
      ⟨h, hdh, hTh, hH⟩ | ⟨j, hdj, v, tl, _, hEv, hHd, _, hTj⟩
    · refine Or.inl ⟨h, by omega, ?_, hH⟩
      unfold StaticHopCap
      calc
        time h ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTh
        _ ≤ (time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueSD le_rfl
        _ = time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
    · refine Or.inr ⟨j, by omega, ?_, hCompleteAt (by omega) hEv hHd⟩
      unfold StaticHopCap
      calc
        time (j + 1) ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTj
        _ ≤ (time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueSD le_rfl
        _ = time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
  · -- Inbox arm: use `ghs_inbox_occurrence_head_turn_deadline`.
    have hErase := inbox_occurrences_erase W.toLinks run (W.target e) t
    rw [← hErase, List.mem_map] at hInb
    obtain ⟨⟨dIdx, q, pkt⟩, hMemOcc, hEqPair⟩ := hInb
    have hEqQ : q = W.reverse e := (Prod.mk.inj hEqPair).1
    have hEqP : pkt = Packet.connect tag := (Prod.mk.inj hEqPair).2
    subst hEqQ; subst hEqP
    obtain ⟨idx, hIdxLt, hAtI⟩ := List.mem_iff_getElem.mp hMemOcc
    have hAtI' : (inboxOccurrences W.toLinks r (W.target e) t)[idx]? = some (dIdx, W.reverse e, .connect tag) := by
      rw [List.getElem?_eq_getElem hIdxLt, hAtI]
    rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
        awakeTgt hAtI' with
      ⟨h, hth, hTh, hH⟩ | ⟨j, tj, v, tl, _, hEv, hHd, _, hTj⟩
    · refine Or.inl ⟨h, hth, ?_, hH⟩
      unfold StaticHopCap
      exact hTh.trans (add_le_add le_rfl (le_add_of_nonneg_left hSD0))
    · refine Or.inr ⟨j, tj, ?_, hCompleteAt tj hEv hHd⟩
      unfold StaticHopCap
      exact hTj.trans (add_le_add le_rfl (le_add_of_nonneg_left hSD0))

/-- Helper: when a node handles `(q, .initiate L f mode)` at `j`, its level at
`j + 1` becomes `L`. -/
private theorem level_after_initiate_handle
    (run : r.IsExecution (network W.toLinks))
    {j : Nat} {i : Node} {q : Port} {L f : Nat} {mode : Mode}
    {tail : List (Port × Packet)} {v : Config Node Port}
    (hEv : r.events.get? j = some (.internal i (), v))
    (hHd : (r.stateAt j (.inl i)).inbox = (q, .initiate L f mode) :: tail) :
    (r.stateAt (j + 1) (.inl i)).level = L := by
  have hPost : r.stateAt (j + 1) = v := by simp only [Path.stateAt, hEv]
  have hEff := service_head_effect run.2 hEv hHd
  rw [hPost, hEff]
  unfold dispatch receiveInitiate
  dsimp only
  cases mode with
  | searching =>
    simp only [↓reduceIte]
    unfold probe
    cases least W.weight (List.filter (fun e => (r.stateAt j (.inl i)).status e == Status.basic) (W.incident i)) with
    | none =>
      unfold relayReport; split_ifs
      · cases some q <;> simp [emit]
      · rfl
    | some _ => simp [emit]
  | settled =>
    simp [reduceCtorEq]

/-- Helper: if `(p, .initiate L f mode) ∈ outbox(s, W.source p)` with `s ≤ t`,
`m ≤ t`, and `W.target p` awake from `m`, then within `StaticHopCap` of `t`
either `CompletedJoinGraph` is `Preconnected` or `L ≤ level` at `W.target p`. -/
private theorem timed_outbox_initiate_reaches_level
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
    {s m t L f : Nat} {mode : Mode} {p : Port}
    (hst : s ≤ t) (hmt : m ≤ t)
    (awakeTgt : ∀ k ≥ m, (r.stateAt k (.inl (W.target p))).phase ≠ .asleep)
    (hMem : (p, .initiate L f mode) ∈ (r.stateAt s (.inl (W.source p))).outbox) :
    ∃ t' ≥ t, time t' ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r t').Preconnected ∨ L ≤ (r.stateAt t' (.inl (W.target p))).level) := by
  have ⟨_, _, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (y : Node), a ≤ b →
      (r.stateAt a (.inl y)).level ≤ (r.stateAt b (.inl y)).level := by
    intro a b y hab
    induction b with
    | zero => have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hNoDrop k y)
  rcases ghs_outbox_member_hop_turn_deadline_from_awake_cut run clock minimum distinct onePort
      sendCaps handleCaps wireCaps live hst hmt awakeTgt hMem with
    ⟨h, _, hTh, hH⟩ | ⟨_, _, _, _, j, _, _, _, v, tl, _, _, _, _, hEv, hHd, _, hTj⟩
  · refine ⟨max t h, le_max_left t h, ?_, Or.inl ?_⟩
    · exact time_max_le (le_add_of_nonneg_right hHop0) hTh
    · exact (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target p) hH).mono
        (completed_join_graph_mono W (le_max_right t h))
  · have hLev : (r.stateAt (j + 1) (.inl (W.target p))).level = L :=
      level_after_initiate_handle run hEv hHd
    refine ⟨max t (j + 1), le_max_left t (j + 1), ?_, Or.inr ?_⟩
    · exact time_max_le (le_add_of_nonneg_right hHop0) hTj
    · exact hLev ▸ hNoDropMono (W.target p) (le_max_right t (j + 1))

/-- Helper: when `JoinCompletedAt W.toLinks r e c` holds and either `k < level`
(absorption) or `k + 1 ≥ L` (merge), `W.target e` queues `(W.reverse e, .initiate L' ...)`
in `outbox(c + 1, W.target e)` with `L' ≥ max 1 (if absorption then level else k + 1)`. -/
private theorem join_completed_queues_initiate_ge_one
    (run : r.IsExecution (network W.toLinks))
    {e : Port} {c : Nat}
    (hJoin : JoinCompletedAt W.toLinks r e c) :
    ∃ L' f' mode', 1 ≤ L' ∧
      (W.reverse e, .initiate L' f' mode') ∈ (r.stateAt (c + 1) (.inl (W.target e))).outbox := by
  obtain ⟨tag, v, tail, hEv, hHd, hDone⟩ := hJoin
  have hPost : r.stateAt (c + 1) = v := by simp only [Path.stateAt, hEv]
  have hEff := service_head_effect run.2 hEv hHd
  let u := wake (W.incident (W.target e)) W.weight {r.stateAt c (.inl (W.target e)) with inbox := tail}
  have hWakeLev : u.level = (r.stateAt c (.inl (W.target e))).level :=
    wake_keeps_level_of_sleep_zero
      (s := {r.stateAt c (.inl (W.target e)) with inbox := tail})
      (fun asleep => coreless_level_invariant.stateAt run c (W.target e)
        (sleeping_core_invariant.stateAt run c (W.target e) asleep))
  rw [hPost, hEff]
  change ∃ L' f' mode', 1 ≤ L' ∧
    (W.reverse e, .initiate L' f' mode') ∈
      (dispatch (W.incident (W.target e)) W.weight {r.stateAt c (.inl (W.target e)) with inbox := tail}
        (W.reverse e) (.connect tag)).outbox
  unfold dispatch receiveConnect; dsimp only
  by_cases hAbs : tag < u.level
  · rw [ite_eq_left hAbs]
    have hPos : 0 < (r.stateAt c (.inl (W.target e))).level := by omega
    have hCoreNe : u.core ≠ none := by
      have hCoreC : (r.stateAt c (.inl (W.target e))).core ≠ none := by
        intro hN
        have hZ := coreless_level_invariant.stateAt run c (W.target e) hN
        omega
      have hAw : (r.stateAt c (.inl (W.target e))).phase ≠ .asleep := by
        intro hAs
        exact hCoreC (sleeping_core_invariant.stateAt run c (W.target e) hAs)
      have hUeq : u = {r.stateAt c (.inl (W.target e)) with inbox := tail} := by
        unfold u wake; simp [hAw]
      rw [hUeq]; exact hCoreC
    cases hC : u.core with
    | none => exact (hCoreNe hC).elim
    | some f =>
      split_ifs
      · exact ⟨u.level, f, .searching, by omega, List.mem_append_right _ (List.mem_cons_self ..)⟩
      · exact ⟨u.level, f, .settled, by omega, List.mem_append_right _ (List.mem_cons_self ..)⟩
  · rw [ite_eq_right hAbs]
    have hNb : u.status (W.reverse e) ≠ .basic := hDone.resolve_left hAbs
    rw [ite_eq_right hNb]
    exact ⟨u.level + 1, W.weight (W.reverse e), .searching, Nat.succ_pos _,
      List.mem_append_right _ (List.mem_cons_self ..)⟩

/-- Helper (mirroring `AsyncGHSFairAlignmentGlobal.lean`): if `W.source e` sends
`(e, .connect l)` at `cSend > c` after `JoinCompletedAt W.toLinks r (W.reverse e) c`,
then `l = 0` and `W.source e` queued `(e, .initiate 1 (W.weight e) .searching)` at `c + 1`. -/
private theorem connect_send_after_reverse_join_queues_level_one' [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {e l cSend c t}
    (sent : r.events.get? cSend = some (.send e (.connect l), t))
    (hcLt : c < cSend)
    (hJoinRev : JoinCompletedAt W.toLinks r (W.reverse e) c) :
    l = 0 ∧ (e, Packet.initiate 1 (W.weight e) .searching) ∈
      (r.stateAt (c + 1) (.inl (W.source e))).outbox := by
  obtain ⟨q, hqc, a, u, evQ, absent, window⟩ := sent_connect_has_staging_snapshot run sent
  have hpostQ : r.stateAt (q + 1) = u := by simp only [Path.stateAt, evQ]
  have hStaged : (e, Packet.connect l) ∈ (u (.inl (W.source e))).outbox :=
    hpostQ ▸ (window (q + 1) (Nat.lt_succ_self q) hqc).1
  obtain ⟨tag, afterC, tailC, evC, headC, doneC⟩ := hJoinRev
  rw [W.target_reverse] at evC
  rw [W.target_reverse, W.reverse_reverse] at headC doneC
  have hNotGt : ¬ q < c := by
    intro hqLtC
    have hMemC : (e, Packet.connect l) ∈ (r.stateAt c (.inl (W.source e))).outbox :=
      (window c hqLtC hcLt.le).1
    have hPart := (run.2 c _ _ evC).2 (.inl (W.source e))
    have hLocal : localStep W.toLinks (W.source e) (r.stateAt c (.inl (W.source e)))
        (.internal (W.source e) ()) (afterC (.inl (W.source e))) := by
      unfold Participates at hPart; split at hPart
      · next hAbsR =>
        exfalso; revert hAbsR
        simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
      · exact hPart
    have hEmptyC : (r.stateAt c (.inl (W.source e))).outbox = [] := hLocal.2.2.2.2.1
    rw [hEmptyC] at hMemC; cases hMemC
  have hNotLt : ¬ c < q := by
    intro hcLtQ
    have hNbC1 : (r.stateAt (c + 1) (.inl (W.source e))).status e ≠ .basic := by
      have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
      have hEffC := service_head_effect run.2 evC headC
      let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
      rw [hPostC, hEffC]
      change (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).status e ≠ .basic
      unfold dispatch receiveConnect; dsimp only
      by_cases hAbs : tag < (wake (W.incident (W.source e)) W.weight sC).level
      · rw [ite_eq_left hAbs]
        cases (wake (W.incident (W.source e)) W.weight sC).core with
        | none => simp [select]
        | some _ => split_ifs <;> simp [emit, select]
      · rw [ite_eq_right hAbs]
        have hNb : (wake (W.incident (W.source e)) W.weight sC).status e ≠ .basic :=
          doneC.resolve_left hAbs
        rw [ite_eq_right hNb]; exact hNb
    have hNbQ : (r.stateAt q (.inl (W.source e))).status e ≠ .basic :=
      non_basic_persists run (Nat.succ_le_of_lt hcLtQ) hNbC1
    cases hStQ : (r.stateAt q (.inl (W.source e))).status e with
    | basic => exact hNbQ hStQ
    | branch =>
      rcases actual_connect_generation run evQ absent hStaged with ⟨_, hWake⟩ | ⟨_, _, _, _, _, hCause⟩
      · have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
        rw [hBasic] at hStQ; cases hStQ
      · cases hCause with
        | wakingConnect hWake | wakingTest hWake =>
          have hBasic := (sleeping_quiet_at run q (W.source e) hWake.1).2.2 e
          rw [hBasic] at hStQ; cases hStQ
        | parentReport hRoute | changeRoot hRoute =>
          exact hRoute.2.1 hStQ
    | rejected =>
      exact wave_boundary_not_rejected_at_connect_staging run minimum distinct onePort
        evQ absent hStaged hStQ
  have hEqCQ : c = q := by omega
  subst hEqCQ
  have hLev0 : (r.stateAt c (.inl (W.source e))).level = 0 ∧
      (r.stateAt c (.inl (W.source e))).phase = .asleep := by
    rcases actual_connect_generation run evQ absent hStaged with ⟨hEvW, _⟩ | ⟨p_in, m_in, tl_in, hEvI, hHeadI, hCause⟩
    · rw [evC] at evQ
      have hA := (Prod.mk.inj (Option.some.inj evQ)).1
      rw [hEvW] at hA; cases hA
    · cases hCause with
      | wakingConnect hWake | wakingTest hWake =>
        exact ⟨coreless_level_invariant.stateAt run c (W.source e)
          (sleeping_core_invariant.stateAt run c (W.source e) hWake.1), hWake.1⟩
      | parentReport _ | changeRoot _ =>
        rw [headC] at hHeadI; cases (Prod.mk.inj (List.cons.inj hHeadI).1).2
  have hWakeLev : (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).level = 0 :=
    (wake_keeps_level_of_sleep_zero (ports := W.incident (W.source e)) (w := W.weight)
      (s := {r.stateAt c (.inl (W.source e)) with inbox := tailC}) (fun _ => hLev0.1)).trans hLev0.1
  have hLZero : l = 0 := by
    have h1 := (window (c + 1) (Nat.lt_succ_self c) hqc).2.2.1
    have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
    have hEffC := service_head_effect run.2 evC headC
    have hLevPost : (r.stateAt (c + 1) (.inl (W.source e))).level = 0 := by
      let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
      rw [hPostC, hEffC]
      change (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).level = 0
      unfold dispatch receiveConnect; dsimp only
      have hNotLt0 : ¬ tag < (wake (W.incident (W.source e)) W.weight sC).level := by rw [hWakeLev]; omega
      rw [ite_eq_right hNotLt0]
      by_cases hB : (wake (W.incident (W.source e)) W.weight sC).status e = .basic
      · rw [ite_eq_left hB]; exact hWakeLev
      · rw [ite_eq_right hB]; exact hWakeLev
    omega
  have hNotLtTag : ¬ tag < (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).level := by omega
  have hNonBasic : (wake (W.incident (W.source e)) W.weight
      {r.stateAt c (.inl (W.source e)) with inbox := tailC}).status e ≠ .basic :=
    doneC.resolve_left hNotLtTag
  refine ⟨hLZero, ?_⟩
  have hPostC : r.stateAt (c + 1) = afterC := by simp only [Path.stateAt, evC]
  have hEffC := service_head_effect run.2 evC headC
  rw [hPostC, hEffC]
  let sC : State Port := {r.stateAt c (.inl (W.source e)) with inbox := tailC}
  change (e, Packet.initiate 1 (W.weight e) .searching) ∈
    (dispatch (W.incident (W.source e)) W.weight sC e (.connect tag)).outbox
  unfold dispatch receiveConnect; dsimp only
  rw [ite_eq_right hNotLtTag, ite_eq_right hNonBasic, hWakeLev]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

end HelperPrimitives

section TimedAlignment

/-- **Single-edge timed level propagation**: if `(CompletedJoinGraph W r t).Adj a b`
(with `m ≤ t`, all nodes awake at `m`), `L ≤ level(t, a)`, and `level(t, b) < L`,
then within `2 • StaticHopCap N P ell ellH d` of `t`, either `CompletedJoinGraph`
becomes `Preconnected` or `L ≤ level(t', b)`. -/
theorem ghs_timed_single_edge_level_propagation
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
    {m t L : Nat} {a b : Node}
    (hmt : m ≤ t)
    (awake : ∀ y, (r.stateAt m (.inl y)).phase ≠ .asleep)
    (hAdj : (CompletedJoinGraph W r t).Adj a b)
    (hLeA : L ≤ (r.stateAt t (.inl a)).level)
    (hLtB : (r.stateAt t (.inl b)).level < L) :
    ∃ t' ≥ t, time t' ≤ time t + 2 • StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r t').Preconnected ∨ L ≤ (r.stateAt t' (.inl b)).level) := by
  classical
  have ⟨hSD0, hIT0, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hHopLe2 : StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ≤
      2 • StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d := by
    rw [two_nsmul]; exact le_add_of_nonneg_right hHop0
  have hAwakeFrom : ∀ y k, m ≤ k → (r.stateAt k (.inl y)).phase ≠ .asleep :=
    fun y k hk => awake_persists_local_exec run hk (awake y)
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
    fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
  have hLinked : ∀ k, InitiatesUseCompletedLinks W r k := fun k b0 _ p lp fp mp tp hEv =>
    (hCert b0).ext.boundary.completedInitiate p lp fp mp tp hEv
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {x0 y0 : Nat} (z : Node), x0 ≤ y0 →
      (r.stateAt x0 (.inl z)).level ≤ (r.stateAt y0 (.inl z)).level := by
    intro x0 y0 z hxy
    induction y0 with
    | zero => have hx : x0 = 0 := Nat.eq_zero_of_le_zero hxy; subst hx; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hxy with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hNoDrop k z)
  -- Extract port `e` with `W.source e = a`, `W.target e = b`.
  have hPort : ∃ e : Port, W.source e = a ∧ W.target e = b := by
    rcases hAdj with ⟨e, hs, ht, _⟩ | ⟨e, hs, ht, _⟩
    · exact ⟨e, hs, ht⟩
    · exact ⟨W.reverse e, by rw [W.source_reverse]; exact ht, by rw [W.target_reverse]; exact hs⟩
  obtain ⟨e, hSrcE, hTgtE⟩ := hPort
  subst hSrcE; subst hTgtE
  -- Both ends have `HasBranch` at `t`.
  have hBrBoth := completed_link_marks_both_ends run distinct onePort hAdj (hForest t) (hLinked t)
  -- First step `s < t` where `a`'s level reaches `≥ L`.
  have hPosL : 0 < L := by omega
  have hExS : ∃ k, L ≤ (r.stateAt k (.inl (W.source e))).level := ⟨t, hLeA⟩
  let s1 := Nat.find hExS
  have hs1Ge : L ≤ (r.stateAt s1 (.inl (W.source e))).level := Nat.find_spec hExS
  have hs1LeT : s1 ≤ t := Nat.find_min' hExS hLeA
  have hs1Pos : 0 < s1 := by
    cases hs : s1 with
    | zero =>
      rw [hs] at hs1Ge
      have hInit : (r.stateAt 0 (.inl (W.source e))).level = 0 := by
        change (r.start (.inl (W.source e))).level = 0
        have h0 := run.1 (.inl (W.source e))
        simpa [PointToPoint.family, endpoints, process, initial] using congrArg State.level h0
      omega
    | succ _ => exact Nat.succ_pos _
  let s := s1 - 1
  have hsSucc : s + 1 = s1 := Nat.sub_add_cancel hs1Pos
  have hsLtT : s < t := by omega
  have hsLtL : (r.stateAt s (.inl (W.source e))).level < L :=
    Nat.lt_of_not_ge (Nat.find_min hExS (by omega : s < s1))
  have hsLevGe : L ≤ (r.stateAt (s + 1) (.inl (W.source e))).level := hsSucc ▸ hs1Ge
  -- At step `s`, `W.source e` must handle an `Initiate` packet `(q, .initiate L_a f_a mode_a)`.
  have hInitStep : ∃ (q : Port) (La fa : Nat) (ma : Mode) (tl : List (Port × Packet)) (u : Config Node Port),
      r.events.get? s = some (.internal (W.source e) (), u) ∧
      (r.stateAt s (.inl (W.source e))).inbox = (q, .initiate La fa ma) :: tl ∧
      La = (r.stateAt (s + 1) (.inl (W.source e))).level := by
    cases hEvS : r.events.get? s with
    | none =>
      have hEq : r.stateAt (s + 1) = r.stateAt s := by simp [Path.stateAt, hEvS]
      rw [hEq] at hsLevGe; omega
    | some ev =>
      rcases ev with ⟨act, u⟩
      have hPost : r.stateAt (s + 1) = u := by simp only [Path.stateAt, hEvS]
      have hPart := (run.2 s act u hEvS).2 (.inl (W.source e))
      unfold Participates at hPart; split at hPart
      · have hEq := congrArg State.level hPart
        rw [hPost, hEq] at hsLevGe; omega
      · cases act with
        | respond _ x => exact x.elim
        | invoke j x =>
          cases x; obtain ⟨_, hEq⟩ := hPart
          have hLevEq : (u (.inl (W.source e))).level = (r.stateAt s (.inl (W.source e))).level := by
            rw [hEq]; unfold wakeInput
            cases hStp : (r.stateAt s (.inl (W.source e))).stopped
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact wake_keeps_level_of_sleep_zero (fun hAs =>
                coreless_level_invariant.stateAt run s (W.source e)
                  (sleeping_core_invariant.stateAt run s (W.source e) hAs))
            · simp only [↓reduceIte]
          rw [hPost, hLevEq] at hsLevGe; omega
        | stop _ | receive _ _ =>
          obtain ⟨_, hEq⟩ := hPart
          have hLevEq : (u (.inl (W.source e))).level = (r.stateAt s (.inl (W.source e))).level := by
            rw [hEq]
          rw [hPost, hLevEq] at hsLevGe; omega
        | send _ _ =>
          obtain ⟨_, _, _, _, hEq⟩ := hPart
          have hLevEq : (u (.inl (W.source e))).level = (r.stateAt s (.inl (W.source e))).level := by
            rw [hEq]
          rw [hPost, hLevEq] at hsLevGe; omega
        | internal j x =>
          cases x
          obtain ⟨hEqJ, _, _, hNe, _, hEq⟩ := hPart
          subst j
          cases hInb : (r.stateAt s (.inl (W.source e))).inbox with
          | nil => exact (hNe hInb).elim
          | cons hd tl =>
            rcases hd with ⟨q, pkt⟩
            have hEff := service_head_effect run.2 hEvS hInb
            cases pkt with
            | initiate La fa ma =>
              exact ⟨q, La, fa, ma, tl, u, rfl, rfl, (level_after_initiate_handle run hEvS hInb).symm⟩
            | connect kc =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                have hWk : (wake (W.incident (W.source e)) W.weight s0).level = s0.level :=
                  wake_keeps_level_of_sleep_zero (fun hAs =>
                    coreless_level_invariant.stateAt run s (W.source e)
                      (sleeping_core_invariant.stateAt run s (W.source e) hAs))
                change (dispatch (W.incident (W.source e)) W.weight s0 q (.connect kc)).level = s0.level
                unfold dispatch receiveConnect; dsimp only
                by_cases h1 : kc < (wake (W.incident (W.source e)) W.weight s0).level
                · rw [ite_eq_left h1]
                  cases (wake (W.incident (W.source e)) W.weight s0).core with
                  | none => simpa [select] using hWk
                  | some _ => dsimp only; split_ifs <;> simpa [emit, select] using hWk
                · rw [ite_eq_right h1]
                  by_cases h2 : (wake (W.incident (W.source e)) W.weight s0).status q = .basic
                  · rw [ite_eq_left h2]; simpa [defer] using hWk
                  · rw [ite_eq_right h2]; simpa [emit] using hWk
              omega
            | test lt ft =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                have hWk : (wake (W.incident (W.source e)) W.weight s0).level = s0.level :=
                  wake_keeps_level_of_sleep_zero (fun hAs =>
                    coreless_level_invariant.stateAt run s (W.source e)
                      (sleeping_core_invariant.stateAt run s (W.source e) hAs))
                have hRelL : ∀ st : State Port, (relayReport st).level = st.level := by
                  intro st; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit]
                  · rfl
                have hPrL : ∀ st : State Port, (probe (W.incident (W.source e)) W.weight st).level = st.level := by
                  intro st; unfold probe
                  cases least W.weight (List.filter (fun p => st.status p == Status.basic) (W.incident (W.source e))) with
                  | none => exact hRelL {st with testing := none}
                  | some _ => simp [emit]
                change (dispatch (W.incident (W.source e)) W.weight s0 q (.test lt ft)).level = s0.level
                unfold dispatch receiveTest; dsimp only; split_ifs
                · simpa [defer] using hWk
                · simpa [emit] using hWk
                · rw [hPrL]; unfold rejectBasic; split_ifs <;> exact hWk
                · simp only [emit]; unfold rejectBasic; split_ifs <;> exact hWk
              omega
            | accept =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                have hRelL : ∀ st : State Port, (relayReport st).level = st.level := by
                  intro st; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit]
                  · rfl
                change (dispatch (W.incident (W.source e)) W.weight s0 q .accept).level = s0.level
                unfold dispatch; dsimp only; rw [hRelL]; unfold updateBest; split_ifs <;> rfl
              omega
            | reject =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                have hRelL : ∀ st : State Port, (relayReport st).level = st.level := by
                  intro st; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit]
                  · rfl
                have hPrL : ∀ st : State Port, (probe (W.incident (W.source e)) W.weight st).level = st.level := by
                  intro st; unfold probe
                  cases least W.weight (List.filter (fun p => st.status p == Status.basic) (W.incident (W.source e))) with
                  | none => exact hRelL {st with testing := none}
                  | some _ => simp [emit]
                change (dispatch (W.incident (W.source e)) W.weight s0 q .reject).level = s0.level
                unfold dispatch; dsimp only; rw [hPrL]; unfold rejectBasic; split_ifs <;> rfl
              omega
            | report w =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                have hRelL : ∀ st : State Port, (relayReport st).level = st.level := by
                  intro st; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit]
                  · rfl
                have hFolL : ∀ st : State Port, (followBest st).level = st.level := by
                  intro st; unfold followBest
                  cases st.bestHop with
                  | none => rfl
                  | some _ => dsimp only; split_ifs <;> simp [emit, select]
                change (dispatch (W.incident (W.source e)) W.weight s0 q (.report w)).level = s0.level
                unfold dispatch receiveReport; dsimp only; split_ifs
                · rw [hRelL]; unfold updateBest; split_ifs <;> rfl
                · rfl
                · exact hFolL _
                · rfl
                · rfl
              omega
            | changeRoot =>
              exfalso
              have hKeep : (r.stateAt (s + 1) (.inl (W.source e))).level =
                  (r.stateAt s (.inl (W.source e))).level := by
                rw [hPost, hEff]
                let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
                change (dispatch (W.incident (W.source e)) W.weight s0 q .changeRoot).level = s0.level
                unfold dispatch followBest
                cases s0.bestHop with
                | none => rfl
                | some _ => dsimp only; split_ifs <;> simp [emit, select]
              omega
  obtain ⟨q, La, fa, ma, tl, uS, hEvS, hHdS, hLaEq⟩ := hInitStep
  have hLaGe : L ≤ La := hLaEq ▸ hsLevGe
  -- Now split on `(r.stateAt s (.inl (W.source e))).status e`.
  by_cases hBrS : (r.stateAt s (.inl (W.source e))).status e = .branch
  · by_cases hQe : q = e
    · -- Case B: `W.source e` received `(e, .initiate La fa ma)` from `W.target e` while `level(t, W.target e) < L ≤ La`.
      -- Therefore `W.target e` sent it via a merge at `jB < s`, which forces a reverse join on `W.reverse e`.
      subst q
      obtain ⟨dIdx, hdLtS, _, _, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdS
      obtain ⟨cSend, hcLtD, tSend, hSend, _⟩ := receive_has_wire_occurrence run hDeliv
      obtain ⟨jB, hjBLtC, uB, hEvB, hWinB, hCasesB⟩ :=
        sent_initiate_handler_cases_with_branch run hSend
      rw [W.source_reverse] at hEvB hWinB
      have hjBLtS : jB < s := hjBLtC.trans (hcLtD.trans hdLtS)
      have hjBLtT : jB < t := hjBLtS.trans hsLtT
      have hInOutB : (W.reverse e, Packet.initiate La fa ma) ∈ (r.stateAt (jB + 1) (.inl (W.target e))).outbox :=
        hWinB (jB + 1) (Nat.lt_succ_self jB) hjBLtC
      -- Rule out `receiveInitiate` and absorption; extract merge at `jB`.
      rcases hCasesB with ⟨_, _, ⟨qB, tlB, _, hHdB⟩⟩ | ⟨kB, tlB, hHdB, hCompB, _⟩
      · exfalso
        rw [W.source_reverse] at hHdB
        have hLevB : (r.stateAt (jB + 1) (.inl (W.target e))).level = La :=
          level_after_initiate_handle run hEvB hHdB
        have hMonoB := hNoDropMono (W.target e) (show jB + 1 ≤ t by omega)
        omega
      · rw [W.source_reverse] at hHdB
        have hPostB : r.stateAt (jB + 1) = uB := by simp only [Path.stateAt, hEvB]
        have hEffB := service_head_effect run.2 hEvB hHdB
        have hOutBE : (r.stateAt jB (.inl (W.target e))).outbox = [] := by
          have hP := (run.2 jB (.internal (W.target e) ()) uB hEvB).2 (.inl (W.target e))
          unfold Participates at hP; split at hP
          · simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control] at *
          · exact hP.2.2.2.2.1
        let sB : State Port := {r.stateAt jB (.inl (W.target e)) with inbox := tlB}
        let wB : State Port := wake (W.incident (W.target e)) W.weight sB
        have hWkLev : wB.level = (r.stateAt jB (.inl (W.target e))).level :=
          wake_keeps_level_of_sleep_zero (s := sB) (fun hAs =>
            coreless_level_invariant.stateAt run jB (W.target e)
              (sleeping_core_invariant.stateAt run jB (W.target e) hAs))
        have hWkNoInit : ∀ p' l' f' m', (p', Packet.initiate l' f' m') ∉ wB.outbox := by
          intro p' l' f' m' hM
          unfold wB wake at hM; by_cases hAs : sB.phase = .asleep
          · rw [ite_eq_left hAs] at hM
            cases hLst : least W.weight (W.incident (W.target e)) with
            | none => rw [hLst] at hM; simp [sB, hOutBE] at hM
            | some _ => rw [hLst] at hM; simp [emit, select, sB, hOutBE] at hM
          · rw [ite_eq_right hAs] at hM; simp [sB, hOutBE] at hM
        have hInDisp : (W.reverse e, Packet.initiate La fa ma) ∈
            (dispatch (W.incident (W.target e)) W.weight sB (W.reverse e) (.connect kB)).outbox := by
          simpa only [hPostB, hEffB] using hInOutB
        have hNotAbs : ¬ kB < wB.level := by
          intro hAbs
          unfold dispatch receiveConnect at hInDisp; dsimp only at hInDisp
          rw [ite_eq_left hAbs] at hInDisp
          cases hC : wB.core with
          | none => rw [hC] at hInDisp; exact hWkNoInit _ _ _ _ hInDisp
          | some f =>
            rw [hC] at hInDisp; dsimp only at hInDisp
            split_ifs at hInDisp <;>
            · simp only [emit, select, List.mem_append, List.mem_singleton] at hInDisp
              rcases hInDisp with hOld | hEq
              · exact hWkNoInit _ _ _ _ hOld
              · have hLaW : La = wB.level := by injection (Prod.mk.inj hEq).2
                have hMono := hNoDropMono (W.target e) hjBLtT.le
                omega
        have hNbB : wB.status (W.reverse e) ≠ .basic := by
          intro hBas
          unfold dispatch receiveConnect at hInDisp; dsimp only at hInDisp
          rw [ite_eq_right hNotAbs, ite_eq_left hBas] at hInDisp
          exact hWkNoInit _ _ _ _ hInDisp
        have hLaEqB : La = wB.level + 1 := by
          unfold dispatch receiveConnect at hInDisp; dsimp only at hInDisp
          rw [ite_eq_right hNotAbs, ite_eq_right hNbB] at hInDisp
          simp only [emit, List.mem_append, List.mem_singleton] at hInDisp
          rcases hInDisp with hOld | hEq
          · exact (hWkNoInit _ _ _ _ hOld).elim
          · injection (Prod.mk.inj hEq).2
        have hJoinB : JoinCompletedAt W.toLinks r e jB := by
          refine ⟨kB, uB, tlB, hEvB, hHdB, Or.inr hNbB⟩
        -- Since `wB.level = level(jB, W.target e) ≤ level(t, W.target e) < L ≤ La = wB.level + 1`:
        have hLevJB : (r.stateAt jB (.inl (W.target e))).level = L - 1 := by
          have hMono := hNoDropMono (W.target e) hjBLtT.le; omega
        have hLaL : La = L := by omega
        -- Extract `a_u < jB` where `W.source e` sent `(e, .connect k_u)` (with `k_u = kB ≥ L - 1`).
        obtain ⟨ku, au, du, _, _, _, _, hauLtDu, hduLtJB, hSendAu, _, _, _, hKuEq, hHeadAu⟩ :=
          JoinCompletedAt.wire_origin run hJoinB
        have hKbEqKu : kB = ku := by
          rw [hHdB] at hHeadAu
          exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAu).1).2
        have hBrSrcAu : HasBranch (r.stateAt au) (W.source e) e := sent_connect_has_branch run hSendAu
        have hauLtJB : au < jB := hauLtDu.trans hduLtJB
        have hAwSrcJB : ∀ k ≥ jB, (r.stateAt k (.inl (W.source e))).phase ≠ .asleep := by
          intro k hk
          have hBrK : HasBranch (r.stateAt k) (W.source e) e := branch_persists run.2 (hauLtJB.le.trans hk) hBrSrcAu
          intro hAs
          have hBasic := (sleeping_quiet_at run k (W.source e) hAs).2.2 e
          unfold HasBranch at hBrK; rw [hBasic] at hBrK; cases hBrK
        -- Obtain `jC` with `JoinCompletedAt W.toLinks r (W.reverse e) jC` and `time (jC + 1) ≤ time t + Δ_hop` (or halt → `Preconnected`).
        have hJoinRevTimed :
            (∃ t' ≥ t, time t' ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
              (CompletedJoinGraph W r t').Preconnected) ∨
            (∃ jC, time (jC + 1) ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
              JoinCompletedAt W.toLinks r (W.reverse e) jC) := by
          have hReadyAt : ∀ k ≥ jB, (r.stateAt k (.inl (W.target (W.reverse e)))).status
              (W.reverse (W.reverse e)) ≠ .basic := by
            intro k hk
            rw [W.target_reverse, W.reverse_reverse]
            rw [branch_persists run.2 (hauLtJB.le.trans hk) hBrSrcAu]; decide
          cases hStTgt : (r.stateAt jB (.inl (W.target e))).status (W.reverse e) with
          | basic =>
            have hSleepB : sB.phase = .asleep := by
              by_contra hAw
              have hEqW : wB = sB := by unfold wB wake; simp [hAw]
              rw [hEqW] at hNbB; exact hNbB hStTgt
            have hWakeOut : (W.reverse e, Packet.connect 0) ∈ wB.outbox := by
              unfold wB wake at hNbB ⊢
              rw [ite_eq_left hSleepB] at hNbB ⊢
              cases hLst : least W.weight (W.incident (W.target e)) with
              | none => rw [hLst] at hNbB; exact (hNbB hStTgt).elim
              | some q0 =>
                rw [hLst] at hNbB
                simp only [emit, select, Function.update_apply] at hNbB
                simp only [emit, select]
                split_ifs at hNbB with hq
                · subst hq; exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                · exact (hNbB hStTgt).elim
            have hPendOut : (W.reverse e, Packet.connect 0) ∈
                (r.stateAt (jB + 1) (.inl (W.source (W.reverse e)))).outbox := by
              rw [W.source_reverse, hPostB, hEffB]
              change (W.reverse e, Packet.connect 0) ∈
                (dispatch (W.incident (W.target e)) W.weight sB (W.reverse e) (.connect kB)).outbox
              unfold dispatch receiveConnect; dsimp only
              change (W.reverse e, Packet.connect 0) ∈
                (if kB < wB.level then _ else if wB.status (W.reverse e) = .basic then _
                 else emit wB (W.reverse e) (.initiate (wB.level + 1) (W.weight (W.reverse e)) .searching)).outbox
              rw [ite_eq_right hNotAbs, ite_eq_right hNbB]
              exact List.mem_append_left _ hWakeOut
            rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                sendCaps handleCaps wireCaps live (Or.inl hPendOut)
                (Or.inl (hReadyAt (jB + 1) (Nat.le_succ jB)))
                (fun k hk => by rw [W.target_reverse]; exact hAwSrcJB k (by omega)) with
              ⟨h, _, hTh, hH⟩ | ⟨jC, _, hTjC, hJc⟩
            · rw [W.target_reverse] at hH
              refine Or.inl ⟨max t h, le_max_left t h, ?_, ?_⟩
              · exact time_max_le (le_add_of_nonneg_right hHop0) (hTh.trans (add_le_add (clock.mono (Nat.succ_le_of_lt hjBLtT)) le_rfl))
              · exact (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.source e) hH).mono
                  (completed_join_graph_mono W (le_max_right t h))
            · exact Or.inr ⟨jC, hTjC.trans (add_le_add (clock.mono (Nat.succ_le_of_lt hjBLtT)) le_rfl), hJc⟩
          | branch =>
            have hBrB : HasBranch (r.stateAt jB) (W.source (W.reverse e)) (W.reverse e) := by
              rwa [W.source_reverse]
            rcases branch_has_pending_or_completed_join run hBrB with ⟨tagP, hPendP⟩ | ⟨cU, hcULt, hJc⟩ | ⟨cP, hcPLt, hJp⟩
            · rcases ghs_timed_pending_ready_join_completes run clock minimum distinct onePort
                  sendCaps handleCaps wireCaps live hPendP
                  (Or.inl (hReadyAt jB le_rfl))
                  (fun k hk => by rw [W.target_reverse]; exact hAwSrcJB k hk) with
                ⟨h, _, hTh, hH⟩ | ⟨jC, _, hTjC, hJc⟩
              · rw [W.target_reverse] at hH
                refine Or.inl ⟨max t h, le_max_left t h, ?_, ?_⟩
                · exact time_max_le (le_add_of_nonneg_right hHop0) (hTh.trans (add_le_add (clock.mono hjBLtT.le) le_rfl))
                · exact (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.source e) hH).mono
                    (completed_join_graph_mono W (le_max_right t h))
              · exact Or.inr ⟨jC, hTjC.trans (add_le_add (clock.mono hjBLtT.le) le_rfl), hJc⟩
            · exact Or.inr ⟨cU, (clock.mono ((Nat.succ_le_of_lt hcULt).trans hjBLtT.le)).trans (le_add_of_nonneg_right hHop0), hJc⟩
            · exfalso
              rw [W.reverse_reverse] at hJp
              obtain ⟨l1, t1, tl1, ev1, hd1, dn1⟩ := hJp
              have hEqC := completed_connect_index_unique run ev1 hd1 dn1 hEvB hHdB (Or.inr hNbB)
              omega
          | rejected =>
            exfalso
            have hStTgt' : (r.stateAt jB (.inl (W.source (W.reverse e)))).status (W.reverse e) = .rejected := by
              rwa [W.source_reverse]
            have hReachB := rejected_port_endpoints_completed_connected run distinct (hLinked jB) hStTgt'
            rw [W.source_reverse, W.target_reverse] at hReachB
            have hBrSrcB : HasBranch (r.stateAt jB) (W.source e) e := branch_persists run.2 hauLtJB.le hBrSrcAu
            have hAdjBr : (BranchGraph W (r.stateAt jB)).Adj (W.source e) (W.target e) := Or.inl ⟨e, rfl, rfl, hBrSrcB⟩
            have hAdjB : (CompletedJoinGraph W r jB).Adj (W.source e) (W.target e) := by
              by_contra hNotAdj
              have hLeBr := completed_join_graph_le_branch W run jB
              obtain ⟨walk⟩ := hReachB
              let hWalkBr := walk.map (SimpleGraph.Hom.ofLE hLeBr)
              have hNotIn : s(W.source e, W.target e) ∉ hWalkBr.edges := by
                intro hIn; dsimp only [hWalkBr] at hIn
                rw [SimpleGraph.Walk.edges_map, List.mem_map] at hIn
                rcases hIn with ⟨ed, hEdMem, hEdEq⟩
                have hEdEq' : ed = s(W.source e, W.target e) := by simpa using hEdEq
                subst hEdEq'; exact hNotAdj (walk.adj_of_mem_edges hEdMem)
              let hPath := hWalkBr.toPath
              have hNotInP : s(W.source e, W.target e) ∉ hPath.1.edges :=
                fun hIn => hNotIn (SimpleGraph.Walk.edges_toPath_subset_edges hWalkBr hIn)
              have hCyc : (SimpleGraph.Walk.cons hAdjBr hPath.1).IsCycle :=
                ⟨⟨by rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                     exact ⟨hNotInP, hPath.2.isTrail.edges_nodup⟩, by simp⟩, by simp [hPath.2.support_nodup]⟩
              exact hForest jB _ hCyc
            rcases hAdjB with ⟨p1, hs1, ht1, c1, hc1Lt, hJoin1⟩ | ⟨p1, hs1, ht1, c1, hc1Lt, hJoin1⟩
            · have hp1 : p1 = e := onePort hs1 ht1; subst hp1
              obtain ⟨l1, t1, tl1, ev1, hd1, dn1⟩ := hJoin1
              have hEqC := completed_connect_index_unique run ev1 hd1 dn1 hEvB hHdB (Or.inr hNbB)
              omega
            · have hp1 : p1 = W.reverse e :=
                onePort (hs1.trans (W.source_reverse e).symm) (ht1.trans (W.target_reverse e).symm)
              subst hp1
              have hBrRev : HasBranch (r.stateAt c1) (W.target e) (W.reverse e) := by
                simpa only [W.source_reverse] using hJoin1.sender_branch run
              have hBrNow := branch_persists run.2 hc1Lt.le hBrRev
              rw [hBrNow] at hStTgt; cases hStTgt
        rcases hJoinRevTimed with ⟨t', htt', hTime', hConn'⟩ | ⟨jC, hTjC, hJc⟩
        · exact ⟨t', htt', hTime'.trans (add_le_add le_rfl hHopLe2), Or.inl hConn'⟩
        · -- `JoinCompletedAt W.toLinks r (W.reverse e) jC` with `time (jC + 1) ≤ time t + Δ_hop`.
          -- Show `W.source e` queued `(e, .initiate L' ...)` with `L' ≥ L` at `jC + 1`!
          have hQueuedC : ∃ L' f' m', L ≤ L' ∧
              (e, .initiate L' f' m') ∈ (r.stateAt (jC + 1) (.inl (W.source e))).outbox := by
            by_cases hJcLtAu : jC < au
            · obtain ⟨hKu0, hQ1⟩ := connect_send_after_reverse_join_queues_level_one'
                run minimum distinct onePort hSendAu hJcLtAu hJc
              have hL1 : L = 1 := by omega
              exact ⟨1, W.weight e, .searching, by omega, hQ1⟩
            · have hAuLeJc : au ≤ jC := Nat.le_of_not_lt hJcLtAu
              have hLevJcGe : L - 1 ≤ (r.stateAt jC (.inl (W.source e))).level := by
                have h1 := hNoDropMono (W.source e) hAuLeJc
                rw [hKuEq] at hKbEqKu; omega
              have hBrJc : (r.stateAt jC (.inl (W.source e))).status e = .branch :=
                branch_persists run.2 hAuLeJc hBrSrcAu
              obtain ⟨kv, vC, tlC, hEvC, hHdC, hDoneC⟩ := hJc
              rw [W.target_reverse] at hEvC
              rw [W.target_reverse, W.reverse_reverse] at hHdC hDoneC
              have hPostC : r.stateAt (jC + 1) = vC := by simp only [Path.stateAt, hEvC]
              have hEffC := service_head_effect run.2 hEvC hHdC
              have hAwC : (r.stateAt jC (.inl (W.source e))).phase ≠ .asleep := by
                intro hAs
                have hBasic := (sleeping_quiet_at run jC (W.source e) hAs).2.2 e
                rw [hBasic] at hBrJc; cases hBrJc
              let sC : State Port := {r.stateAt jC (.inl (W.source e)) with inbox := tlC}
              have hSCLev : sC.level = (r.stateAt jC (.inl (W.source e))).level := rfl
              have hWkC : wake (W.incident (W.source e)) W.weight sC = sC := by
                unfold wake; simp [sC, hAwC]
              rw [hPostC, hEffC]
              change ∃ L' f' m', L ≤ L' ∧
                (e, .initiate L' f' m') ∈ (dispatch (W.incident (W.source e)) W.weight sC e (.connect kv)).outbox
              unfold dispatch receiveConnect; dsimp only; rw [hWkC]
              by_cases hAbsC : kv < sC.level
              · rw [ite_eq_left hAbsC]
                have hLeL : L ≤ sC.level := by
                  by_contra hLtL
                  have hEqL1 : sC.level = L - 1 := by omega
                  obtain ⟨lv, av, dv, _, _, _, _, havDv, hdvJc, hSendAv, _, _, _, _, hHeadAv⟩ :=
                    JoinCompletedAt.wire_origin run ⟨kv, vC, tlC, by rwa [W.target_reverse],
                      by rwa [W.target_reverse, W.reverse_reverse], by rwa [W.target_reverse, W.reverse_reverse]⟩
                  rw [W.target_reverse, W.reverse_reverse] at hHeadAv
                  have hKvEq : kv = lv := by
                    rw [hHdC] at hHeadAv; exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAv).1).2
                  have hTgtGe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
                    hSendAu (show au ≤ jC + 1 by omega)
                  have hTgtEq : (r.stateAt (jC + 1) (.inl (W.target e))).level = kv :=
                    (wave_boundary_connect_sender_no_installation_before_completion run distinct onePort
                      (Nat.lt_succ_self jC) (havDv.trans hdvJc)
                      (fun b0 _ => hCert b0) (hForest (jC + 1))
                      hEvC hHdC hDoneC (hKvEq ▸ hSendAv)).2
                  have hKuGe : L - 1 ≤ ku := by omega
                  omega
                have hCoreNe : sC.core ≠ none := by
                  intro hN
                  have hZ := coreless_level_invariant.stateAt run jC (W.source e) hN
                  have hKuGe : L - 1 ≤ ku := by omega
                  omega
                cases hCC : sC.core with
                | none => exact (hCoreNe hCC).elim
                | some f =>
                  split_ifs
                  · exact ⟨sC.level, f, .searching, hLeL, List.mem_append_right _ (List.mem_cons_self ..)⟩
                  · exact ⟨sC.level, f, .settled, hLeL, List.mem_append_right _ (List.mem_cons_self ..)⟩
              · rw [ite_eq_right hAbsC]
                have hNbC : sC.status e ≠ .basic := by simp [sC, hBrJc]
                rw [ite_eq_right hNbC]
                exact ⟨sC.level + 1, W.weight e, .searching, by omega,
                  List.mem_append_right _ (List.mem_cons_self ..)⟩
          obtain ⟨L', f', m', hL'Ge, hQC⟩ := hQueuedC
          let t1 := max t (jC + 1)
          have hTimeT1 : time t1 ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d :=
            time_max_le (le_add_of_nonneg_right hHop0) hTjC
          obtain ⟨t', ht1t', hTime', hRes'⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
            minimum distinct onePort sendCaps handleCaps wireCaps live
            (le_max_right t (jC + 1)) (hmt.trans (le_max_left t (jC + 1))) (hAwakeFrom (W.target e)) hQC
          refine ⟨t', (le_max_left t (jC + 1)).trans ht1t', ?_, ?_⟩
          · calc
              time t' ≤ time t1 + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d := hTime'
              _ ≤ (time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d) +
                  StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d := add_le_add hTimeT1 le_rfl
              _ = time t + 2 • StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d := by
                rw [add_assoc, two_nsmul]
          · rcases hRes' with hConn | hLev
            · exact Or.inl hConn
            · exact Or.inr (hL'Ge.trans hLev)
    · -- Case A: `q ≠ e` and `status e = .branch` at `s`: `receiveInitiate` queues `(e, .initiate La fa ma)` at `s + 1 ≤ t`!
      have hPostS : r.stateAt (s + 1) = uS := by simp only [Path.stateAt, hEvS]
      have hEffS := service_head_effect run.2 hEvS hHdS
      have hQueued : (e, Packet.initiate La fa ma) ∈ (r.stateAt (s + 1) (.inl (W.source e))).outbox := by
        rw [hPostS, hEffS]
        let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
        change (e, Packet.initiate La fa ma) ∈ (dispatch (W.incident (W.source e)) W.weight s0 q (.initiate La fa ma)).outbox
        have hInInc : e ∈ W.incident (W.source e) := (W.incident_exact (W.source e) e).mpr rfl
        have hInCh : e ∈ List.filter (fun p => p != q && s0.status p == Status.branch) (W.incident (W.source e)) := by
          simp [hInInc, Ne.symm hQe, hBrS, s0]
        have hInMap : (e, Packet.initiate La fa ma) ∈
            (List.filter (fun p => p != q && s0.status p == Status.branch) (W.incident (W.source e))).map
              (fun p => (p, Packet.initiate La fa ma)) := List.mem_map.mpr ⟨e, hInCh, rfl⟩
        unfold dispatch receiveInitiate; dsimp only
        cases hMa : ma with
        | searching =>
          subst hMa; simp only [↓reduceIte]
          have hPrMem : ∀ st : State Port, (e, Packet.initiate La fa .searching) ∈ st.outbox →
              (e, Packet.initiate La fa .searching) ∈ (probe (W.incident (W.source e)) W.weight st).outbox := by
            intro st hM; unfold probe
            cases least W.weight (List.filter (fun p => st.status p == Status.basic) (W.incident (W.source e))) with
            | none =>
              unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hM]
              · exact hM
            | some _ => simp [emit, hM]
          exact hPrMem _ (List.mem_append_right _ hInMap)
        | settled =>
          subst hMa; simp only [reduceCtorEq, ↓reduceIte]
          exact List.mem_append_right _ hInMap
      obtain ⟨t', htt', hTime', hRes'⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
        minimum distinct onePort sendCaps handleCaps wireCaps live
        (Nat.succ_le_of_lt hsLtT) hmt (hAwakeFrom (W.target e)) hQueued
      refine ⟨t', htt', hTime'.trans (add_le_add le_rfl hHopLe2), ?_⟩
      rcases hRes' with hConn | hLev
      · exact Or.inl hConn
      · exact Or.inr (hLaGe.trans hLev)
  · -- Case C: `(r.stateAt s (.inl (W.source e))).status e ≠ .branch`, while `HasBranch t (W.source e) e`.
    -- Find the exact step `kb` (`s + 1 ≤ kb < t`) where `status e` becomes `.branch`.
    have hExBr : ∃ k, s ≤ k ∧ (r.stateAt k (.inl (W.source e))).status e = .branch :=
      ⟨t, hsLtT.le, hBrBoth.1⟩
    let kb1 := Nat.find hExBr
    have hkb1Spec := Nat.find_spec hExBr
    have hkb1LeT : kb1 ≤ t := Nat.find_min' hExBr ⟨hsLtT.le, hBrBoth.1⟩
    have hkb1GtS : s < kb1 := lt_of_le_of_ne hkb1Spec.1 (fun hEq => hBrS (hEq ▸ hkb1Spec.2))
    let kb := kb1 - 1
    have hkbSucc : kb + 1 = kb1 := Nat.sub_add_cancel (by omega)
    have hkbGeS : s ≤ kb := by omega
    have hkbLtT : kb < t := by omega
    have hNotBrKb : (r.stateAt kb (.inl (W.source e))).status e ≠ .branch :=
      fun hB => Nat.find_min hExBr (by omega : kb < kb1) ⟨hkbGeS, hB⟩
    have hBrKb1 : (r.stateAt (kb + 1) (.inl (W.source e))).status e = .branch := hkbSucc ▸ hkb1Spec.2
    -- Note `kb ≠ s` since at `s`, `W.source e` handled `.initiate`, which never changes `status`.
    have hkbNeS : kb ≠ s := by
      intro hEq
      have hPostS : r.stateAt (s + 1) = uS := by simp only [Path.stateAt, hEvS]
      have hEffS := service_head_effect run.2 hEvS hHdS
      have hKeepSt : (r.stateAt (s + 1) (.inl (W.source e))).status e =
          (r.stateAt s (.inl (W.source e))).status e := by
        rw [hPostS, hEffS]
        let s0 : State Port := {r.stateAt s (.inl (W.source e)) with inbox := tl}
        change (dispatch (W.incident (W.source e)) W.weight s0 q (.initiate La fa ma)).status e = s0.status e
        unfold dispatch receiveInitiate; dsimp only
        cases ma with
        | searching =>
          simp only [↓reduceIte]
          unfold probe
          cases least W.weight (List.filter (fun p => s0.status p == Status.basic) (W.incident (W.source e))) with
          | none => unfold relayReport; split_ifs <;> (try cases some q) <;> simp [emit]
          | some _ => simp [emit]
        | settled => simp [reduceCtorEq]
      rw [hEq] at hNotBrKb hBrKb1
      exact hNotBrKb (hKeepSt.symm.trans hBrKb1)
    have hkbGeS1 : s + 1 ≤ kb := by omega
    have hLevKbGe : L ≤ (r.stateAt kb (.inl (W.source e))).level :=
      hsLevGe.trans (hNoDropMono (W.source e) hkbGeS1)
    cases hEvKb : r.events.get? kb with
    | none =>
      have hEq : r.stateAt (kb + 1) = r.stateAt kb := by simp [Path.stateAt, hEvKb]
      exact (hNotBrKb (hEq ▸ hBrKb1)).elim
    | some evKb =>
      rcases evKb with ⟨actKb, uKb⟩
      have hPostKb : r.stateAt (kb + 1) = uKb := by simp only [Path.stateAt, hEvKb]
      rcases new_branch_stages_connect_or_absorbs run hEvKb hNotBrKb (hPostKb ▸ hBrKb1) with
        ⟨tagC, hConnOut⟩ | ⟨kc, tlC, li, fi, mi, hActEq, hHdC, hKcLt, hInitOut⟩
      · -- `W.source e` staged `(e, .connect tagC)` at `kb` while `level(kb, W.source e) ≥ L > 0`.
        -- Because `CompletedJoinGraph W r t` already has edge `e`:
        rcases hAdj with ⟨p1, hs1, ht1, c1, hc1Lt, hJoin1⟩ | ⟨p1, hs1, ht1, c1, hc1Lt, hJoin1⟩
        · -- `JoinCompletedAt W.toLinks r e c1` (`c1 < t`): `W.source e` sent `(e, .connect l_s)` at `a_s < c1 < t`.
          have hp1 : p1 = e := onePort hs1 ht1; subst p1
          obtain ⟨ls, aS, dS, _, _, _, _, haSD, hdSC, hSendS, _, _, _, hLsEq, _⟩ :=
            JoinCompletedAt.wire_origin run hJoin1
          have hBrAs : HasBranch (r.stateAt aS) (W.source e) e := sent_connect_has_branch run hSendS
          have hKbLtAs : kb < aS := by
            by_contra hLe; push Not at hLe
            exact hNotBrKb (branch_persists run.2 hLe hBrAs)
          have hLsGe : L ≤ ls := by
            rw [hLsEq]; exact hLevKbGe.trans (hNoDropMono (W.source e) hKbLtAs.le)
          have hTgtGe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
            hSendS (Nat.le_of_lt (haSD.trans (hdSC.trans hc1Lt)))
          omega
        · -- `JoinCompletedAt W.toLinks r (W.reverse e) c1` (`c1 < t`): `W.source e` completed `Connect` from `W.target e` at `c1`.
          have hp1 : p1 = W.reverse e :=
            onePort (hs1.trans (W.source_reverse e).symm) (ht1.trans (W.target_reverse e).symm)
          subst hp1
          -- `c1` cannot be `< kb` (since `c1` sets `status e = .branch` at `c1 + 1 ≤ kb`, or had `status e = .branch` at `c1`).
          -- And `c1` cannot be `kb`? Actually if `kb ≤ c1 < t`, then at `c1`, `level(c1, W.source e) ≥ L`, so `W.source e`
          -- queues `(e, .initiate L' ...)` with `L' ≥ level(c1, W.source e) ≥ L` at `c1 + 1 ≤ t`!
          have hKbLeC1 : kb ≤ c1 := by
            by_contra hLt; push Not at hLt
            have hBrC1 : (r.stateAt (c1 + 1) (.inl (W.source e))).status e = .branch := by
              have hAdjC1 : (CompletedJoinGraph W r (c1 + 1)).Adj (W.source e) (W.target e) :=
                Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, c1, Nat.lt_succ_self c1, hJoin1⟩
              exact (completed_link_marks_both_ends run distinct onePort hAdjC1 (hForest (c1 + 1)) (hLinked (c1 + 1))).1
            exact hNotBrKb (branch_persists run.2 (Nat.succ_le_of_lt hLt) hBrC1)
          have hLevC1Ge : L ≤ (r.stateAt c1 (.inl (W.source e))).level :=
            hLevKbGe.trans (hNoDropMono (W.source e) hKbLeC1)
          obtain ⟨kc1, v1, tl1, hEv1, hHd1, hDone1⟩ := hJoin1
          rw [W.target_reverse] at hEv1
          rw [W.target_reverse, W.reverse_reverse] at hHd1 hDone1
          have hPost1 : r.stateAt (c1 + 1) = v1 := by simp only [Path.stateAt, hEv1]
          have hEff1 := service_head_effect run.2 hEv1 hHd1
          let u1 := wake (W.incident (W.source e)) W.weight {r.stateAt c1 (.inl (W.source e)) with inbox := tl1}
          have hAw1 : (r.stateAt c1 (.inl (W.source e))).phase ≠ .asleep := by
            intro hAs
            have hZ := coreless_level_invariant.stateAt run c1 (W.source e)
              (sleeping_core_invariant.stateAt run c1 (W.source e) hAs)
            omega
          have hU1Eq : u1 = {r.stateAt c1 (.inl (W.source e)) with inbox := tl1} := by
            unfold u1 wake; simp [hAw1]
          have hCore1Ne : u1.core ≠ none := by
            rw [hU1Eq]; intro hN
            have hZ := coreless_level_invariant.stateAt run c1 (W.source e) hN
            omega
          have hQueued1 : ∃ L' f' m', L ≤ L' ∧
              (e, .initiate L' f' m') ∈ (r.stateAt (c1 + 1) (.inl (W.source e))).outbox := by
            rw [hPost1, hEff1]
            change ∃ L' f' m', L ≤ L' ∧
              (e, .initiate L' f' m') ∈ (dispatch (W.incident (W.source e)) W.weight
                {r.stateAt c1 (.inl (W.source e)) with inbox := tl1} e (.connect kc1)).outbox
            unfold dispatch receiveConnect; dsimp only
            by_cases hAbs1 : kc1 < u1.level
            · rw [ite_eq_left hAbs1]
              cases hC1 : u1.core with
              | none => exact (hCore1Ne hC1).elim
              | some f =>
                have hU1Lev : L ≤ u1.level := by rw [hU1Eq]; exact hLevC1Ge
                split_ifs
                · exact ⟨u1.level, f, .searching, hU1Lev, List.mem_append_right _ (List.mem_cons_self ..)⟩
                · exact ⟨u1.level, f, .settled, hU1Lev, List.mem_append_right _ (List.mem_cons_self ..)⟩
            · rw [ite_eq_right hAbs1]
              have hNb1 : u1.status e ≠ .basic := hDone1.resolve_left hAbs1
              rw [ite_eq_right hNb1]
              have hU1Lev : L ≤ u1.level + 1 := by rw [hU1Eq]; exact Nat.le_succ_of_le hLevC1Ge
              exact ⟨u1.level + 1, W.weight e, .searching, hU1Lev,
                List.mem_append_right _ (List.mem_cons_self ..)⟩
          obtain ⟨L', f', m', hL'Ge, hQ1⟩ := hQueued1
          obtain ⟨t', htt', hTime', hRes'⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
            minimum distinct onePort sendCaps handleCaps wireCaps live
            (Nat.succ_le_of_lt hc1Lt) hmt (hAwakeFrom (W.target e)) hQ1
          refine ⟨t', htt', hTime'.trans (add_le_add le_rfl hHopLe2), ?_⟩
          rcases hRes' with hConn | hLev
          · exact Or.inl hConn
          · exact Or.inr (hL'Ge.trans hLev)
      · -- Absorption at `kb`: `W.source e` queued `(e, .initiate li fi mi)` at `kb + 1 ≤ t`, and `li = level(kb, W.source e) ≥ L`!
        subst hActEq
        have hEffKb := service_head_effect run.2 hEvKb hHdC
        let sKb : State Port := {r.stateAt kb (.inl (W.source e)) with inbox := tlC}
        have hAwKb : (r.stateAt kb (.inl (W.source e))).phase ≠ .asleep := by
          intro hAs
          have hZ := coreless_level_invariant.stateAt run kb (W.source e)
            (sleeping_core_invariant.stateAt run kb (W.source e) hAs)
          omega
        have hWkKb : wake (W.incident (W.source e)) W.weight sKb = sKb := by
          unfold wake; simp [sKb, hAwKb]
        have hCoreKbNe : sKb.core ≠ none := by
          intro hN
          have hN' : (r.stateAt kb (.inl (W.source e))).core = none := hN
          have hZ := coreless_level_invariant.stateAt run kb (W.source e) hN'
          omega
        have hQueuedKb : ∃ f' m', (e, .initiate sKb.level f' m') ∈ (r.stateAt (kb + 1) (.inl (W.source e))).outbox := by
          rw [hPostKb, hEffKb]
          change ∃ f' m', (e, .initiate sKb.level f' m') ∈
            (dispatch (W.incident (W.source e)) W.weight sKb e (.connect kc)).outbox
          unfold dispatch receiveConnect; dsimp only
          rw [hWkKb] at hKcLt ⊢
          rw [ite_eq_left hKcLt]
          cases hCKb : sKb.core with
          | none => exact (hCoreKbNe hCKb).elim
          | some f =>
            split_ifs
            · exact ⟨f, .searching, List.mem_append_right _ (List.mem_cons_self ..)⟩
            · exact ⟨f, .settled, List.mem_append_right _ (List.mem_cons_self ..)⟩
        obtain ⟨f', m', hQKb⟩ := hQueuedKb
        obtain ⟨t', htt', hTime', hRes'⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
          minimum distinct onePort sendCaps handleCaps wireCaps live
          (Nat.succ_le_of_lt hkbLtT) hmt (hAwakeFrom (W.target e)) hQKb
        refine ⟨t', htt', hTime'.trans (add_le_add le_rfl hHopLe2), ?_⟩
        rcases hRes' with hConn | hLev
        · exact Or.inl hConn
        · exact Or.inr (hLevKbGe.trans hLev)

end TimedAlignment

section GlobalAlignmentAndLevelZero

/-- **Per-node timed level alignment**: if all nodes are awake at `m` and
`l ≤ completedLevels W r m y`, then within `(2 * Fintype.card Node) • StaticHopCap`
of `m`, either `CompletedJoinGraph` becomes `Preconnected` or `l ≤ level(m', y)`. -/
theorem ghs_timed_node_level_alignment_global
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
    {m l : Nat} (y : Node)
    (awake : ∀ z, (r.stateAt m (.inl z)).phase ≠ .asleep)
    (hComp : l ≤ completedLevels W r m y) :
    ∃ m' ≥ m, time m' ≤ time m + (2 * Fintype.card Node) •
        StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m').Preconnected ∨ l ≤ (r.stateAt m' (.inl y)).level) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have ⟨_, _, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hAwakeFrom : ∀ z k, m ≤ k → (r.stateAt k (.inl z)).phase ≠ .asleep :=
    fun z k hk => awake_persists_local_exec run hk (awake z)
  by_cases hl0 : l = 0
  · subst hl0
    exact ⟨m, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (Nat.zero_le _)⟩
  · have hPosL : 0 < completedLevels W r m y := by omega
    obtain ⟨core, stage, hStLt, origin, hReach⟩ := positive_completed_rank_has_origin m y hPosL
    have hCert := wave_boundary_certificate_global run minimum distinct onePort
    have hForest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic :=
      fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
    have hUpper : ∀ k x, (r.stateAt k (.inl x)).level ≤ completedLevels W r k x :=
      fun k x => (hCert k).ext.boundary.upper x
    -- Step 1: `W.source core` reaches `level ≥ completedLevels W r m y ≥ l` within `1 • Δ` of `m`.
    have hCoreQueued : (W.reverse core, Packet.initiate (completedLevels W r m y)
        (W.weight (W.reverse core)) .searching) ∈
        (r.stateAt (stage + 1) (.inl (W.source (W.reverse core)))).outbox := by
      let L := completedLevels W r m y
      obtain ⟨tag, after, tail, ev, head, complete⟩ := origin.completed
      obtain ⟨l_c, a_c, d_c, t_c, _, _, _, hacLtDc, hdcLtSt, hSendAc, _, _, _, _, hHeadAc⟩ :=
        JoinCompletedAt.wire_origin run origin.completed
      have hTagEq : tag = l_c := by
        rw [head] at hHeadAc
        exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAc).1).2
      obtain ⟨q_c, hqLtAc, act_c, u_c, evQc, absQc, winQc⟩ := sent_connect_has_staging_snapshot run hSendAc
      have hPostQc : r.stateAt (q_c + 1) = u_c := by simp only [Path.stateAt, evQc]
      have hQueQc : (core, Packet.connect l_c) ∈ (u_c (.inl (W.source core))).outbox :=
        hPostQc ▸ (winQc (q_c + 1) (Nat.lt_succ_self q_c) hqLtAc).1
      have hCompRank : completedLevels W r stage (W.source core) = l_c :=
        wave_boundary_connect_pending_no_rank_increase run distinct onePort
          (fun b0 _ => hCert b0) (hForest stage)
          stage le_rfl q_c core l_c act_c u_c (hqLtAc.trans (hacLtDc.trans hdcLtSt))
          evQc absQc hQueQc origin.fresh
      have hTagL1 : tag = L - 1 := by have hSucc := origin.successor; omega
      let u := wake (W.incident (W.target core)) W.weight
        {r.stateAt stage (.inl (W.target core)) with inbox := tail}
      have hWakeLev : u.level = (r.stateAt stage (.inl (W.target core))).level :=
        wake_keeps_level_of_sleep_zero
          (s := {r.stateAt stage (.inl (W.target core)) with inbox := tail})
          (fun asleep => coreless_level_invariant.stateAt run stage (W.target core)
            (sleeping_core_invariant.stateAt run stage (W.target core) asleep))
      have hULe : u.level ≤ L - 1 := by
        have hUp := hUpper stage (W.target core)
        have hEq := origin.equalBelow; have hSucc := origin.successor; omega
      have hUGe : L - 1 ≤ u.level := by
        have hLeSt := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
          hSendAc (Nat.le_of_lt (hacLtDc.trans hdcLtSt))
        omega
      have hNotLt : ¬ tag < u.level := by omega
      have hNonBasic : u.status (W.reverse core) ≠ .basic := complete.resolve_left hNotLt
      have hPostS : r.stateAt (stage + 1) = after := by simp only [Path.stateAt, ev]
      have hEff := service_head_effect run.2 ev head
      have hUL1 : u.level + 1 = L := by omega
      change (W.reverse core, Packet.initiate L (W.weight (W.reverse core)) .searching) ∈
        (r.stateAt (stage + 1) (.inl (W.source (W.reverse core)))).outbox
      rw [W.source_reverse, hPostS, hEff, ← hUL1]
      unfold dispatch receiveConnect; dsimp only
      rw [ite_eq_right hNotLt, ite_eq_right hNonBasic]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    obtain ⟨m0, hm0Ge, hTimeM0, hResM0⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
      minimum distinct onePort sendCaps handleCaps wireCaps live
      (Nat.succ_le_of_lt hStLt) le_rfl (hAwakeFrom (W.target (W.reverse core))) hCoreQueued
    rw [W.target_reverse] at hResM0
    -- Step 2: Walk along a simple path in `CompletedJoinGraph W r m` from `W.source core` to `y`.
    obtain ⟨walk⟩ := hReach.symm
    let p := walk.toPath
    -- Clean induction on `w : (CompletedJoinGraph W r m).Walk x z` generalizing `x`:
    have hPathStep : ∀ {x z : Node} (w : (CompletedJoinGraph W r m).Walk x z)
        {tx : Nat}, m ≤ tx →
        ((CompletedJoinGraph W r tx).Preconnected ∨ l ≤ (r.stateAt tx (.inl x)).level) →
        ∃ tz ≥ tx, time tz ≤ time tx + (2 * w.length) • Δ ∧
          ((CompletedJoinGraph W r tz).Preconnected ∨ l ≤ (r.stateAt tz (.inl z)).level) := by
      intro x z w
      induction w with
      | nil =>
        intro tx _ hX
        exact ⟨tx, le_rfl, by simp, hX⟩
      | @cons a b c hAdjAB rest ih =>
        intro tx hmtx hA
        rcases hA with hConn | hLevA
        · exact ⟨tx, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl hConn⟩
        · by_cases hLevB : l ≤ (r.stateAt tx (.inl b)).level
          · obtain ⟨tc, htcGe, hTimeC, hResC⟩ := ih hmtx (Or.inr hLevB)
            refine ⟨tc, htcGe, ?_, hResC⟩
            calc
              time tc ≤ time tx + (2 * rest.length) • Δ := hTimeC
              _ ≤ time tx + (2 * (rest.length + 1)) • Δ :=
                add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
          · have hAdjTx : (CompletedJoinGraph W r tx).Adj a b :=
              completed_join_graph_mono W hmtx hAdjAB
            obtain ⟨tb, htbGe, hTimeB, hResB⟩ := ghs_timed_single_edge_level_propagation
              run clock networkConnected minimum distinct onePort
              sendCaps handleCaps wireCaps live hmtx awake hAdjTx hLevA (Nat.lt_of_not_ge hLevB)
            obtain ⟨tc, htcGe, hTimeC, hResC⟩ := ih (hmtx.trans htbGe) hResB
            refine ⟨tc, htbGe.trans htcGe, ?_, hResC⟩
            calc
              time tc ≤ time tb + (2 * rest.length) • Δ := hTimeC
              _ ≤ (time tx + 2 • Δ) + (2 * rest.length) • Δ := add_le_add hTimeB le_rfl
              _ = time tx + (2 * (rest.length + 1)) • Δ := by
                rw [add_assoc, ← add_nsmul]; congr 2; omega
    have hM0Res : (CompletedJoinGraph W r m0).Preconnected ∨ l ≤ (r.stateAt m0 (.inl (W.source core))).level := by
      rcases hResM0 with hC | hLev
      · exact Or.inl hC
      · exact Or.inr (hComp.trans hLev)
    obtain ⟨my, hmyGe, hTimeY, hResY⟩ := hPathStep p.1 hm0Ge hM0Res
    have hLenLt : p.1.length < Fintype.card Node := p.2.length_lt
    refine ⟨my, hm0Ge.trans hmyGe, ?_, hResY⟩
    calc
      time my ≤ time m0 + (2 * p.1.length) • Δ := hTimeY
      _ ≤ (time m + Δ) + (2 * p.1.length) • Δ := add_le_add hTimeM0 le_rfl
      _ = time m + (1 + 2 * p.1.length) • Δ := by rw [add_assoc, ← succ_nsmul', Nat.add_comm 1]
      _ ≤ time m + (2 * Fintype.card Node) • Δ :=
        add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))

/-- **Global timed level alignment**: if all nodes are awake at `m` and
`∀ y, l ≤ completedLevels W r m y`, then within `(2 * Fintype.card Node) • StaticHopCap`
of `m`, either `CompletedJoinGraph` becomes `Preconnected` or every node has
`l ≤ level(m1, y)`. -/
theorem ghs_timed_level_alignment_global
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
    {m l : Nat}
    (awake : ∀ z, (r.stateAt m (.inl z)).phase ≠ .asleep)
    (hComp : ∀ y, l ≤ completedLevels W r m y) :
    ∃ m1 ≥ m, time m1 ≤ time m + (2 * Fintype.card Node) •
        StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m1).Preconnected ∨ ∀ y, l ≤ (r.stateAt m1 (.inl y)).level) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have ⟨_, _, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (z : Node), a ≤ b →
      (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction b with
    | zero => have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hNoDrop k z)
  have hEach : ∀ y : Node, ∃ my ≥ m, time my ≤ time m + (2 * Fintype.card Node) • Δ ∧
      ((CompletedJoinGraph W r my).Preconnected ∨ l ≤ (r.stateAt my (.inl y)).level) :=
    fun y => ghs_timed_node_level_alignment_global run clock networkConnected minimum distinct onePort
      sendCaps handleCaps wireCaps live y awake (hComp y)
  choose f hfGe hfTime hfRes using hEach
  let m1 := max m (Finset.univ.sup f)
  have hm1Ge : m ≤ m1 := le_max_left m _
  have hfLeM1 : ∀ y : Node, f y ≤ m1 := fun y =>
    (Finset.le_sup (f := f) (Finset.mem_univ y)).trans (le_max_right m _)
  have hTimeM1 : time m1 ≤ time m + (2 * Fintype.card Node) • Δ := by
    have hSupLe : ∀ S : Finset Node, time (S.sup f) ≤ time m + (2 * Fintype.card Node) • Δ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        exact (clock.mono (Nat.zero_le m)).trans (le_add_of_nonneg_right (nsmul_nonneg hHop0 _))
      | @insert a S _ ih =>
        rw [Finset.sup_insert]
        exact time_max_le (hfTime a) ih
    exact time_max_le (le_add_of_nonneg_right (nsmul_nonneg hHop0 _)) (hSupLe Finset.univ)
  refine ⟨m1, hm1Ge, hTimeM1, ?_⟩
  by_cases hConn : (CompletedJoinGraph W r m1).Preconnected
  · exact Or.inl hConn
  · refine Or.inr (fun y => ?_)
    rcases hfRes y with hCy | hLy
    · exact (hConn (hCy.mono (completed_join_graph_mono W (hfLeM1 y)))).elim
    · exact hLy.trans (hNoDropMono y (hfLeM1 y))

/-- **Timed level-0 progress**: from any awake cut `m` on a finite connected
graph, within `(4 * Fintype.card Node) • StaticHopCap N P ell ellH d`, either
`CompletedJoinGraph` becomes `Preconnected` or every node reaches
`1 ≤ completedLevels`. -/
theorem ghs_timed_level_zero_step_global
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
    {m : Nat}
    (awake : ∀ z, (r.stateAt m (.inl z)).phase ≠ .asleep) :
    ∃ m' ≥ m, time m' ≤ time m + (4 * Fintype.card Node) •
        StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m').Preconnected ∨ ∀ y, 1 ≤ completedLevels W r m' y) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have ⟨_, _, hHop0⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
  have hAwakeFrom : ∀ z k, m ≤ k → (r.stateAt k (.inl z)).phase ≠ .asleep :=
    fun z k hk => awake_persists_local_exec run hk (awake z)
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (z : Node), a ≤ b →
      (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction b with
    | zero => have ha : a = 0 := Nat.eq_zero_of_le_zero hab; subst ha; exact le_rfl
    | succ k ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · exact (ih (Nat.le_of_lt_succ hlt)).trans (hNoDrop k z)
  -- Trivial if `Fintype.card Node ≤ 1`: graph is already `Preconnected`.
  by_cases hTriv : Fintype.card Node ≤ 1
  · refine ⟨m, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl ?_⟩
    intro x y
    have hEq : x = y := Fintype.card_le_one_iff.mp hTriv x y
    subst hEq; exact Reachable.refl _
  -- Otherwise `2 ≤ Fintype.card Node`, so every node has a nonempty incident port list and a least port `p y`.
  have hIncNe : ∀ y : Node, W.incident y ≠ [] := by
    intro y hNil
    have hTwo : 1 < Fintype.card Node := by omega
    obtain ⟨z, hzy⟩ := Fintype.exists_ne_of_one_lt_card hTwo y
    obtain ⟨w⟩ := networkConnected y z
    cases w with
    | nil => exact hzy rfl
    | @cons _ b _ hAdj _ =>
      obtain ⟨e, hse, _⟩ := (W.adjacent_iff y b).mp hAdj
      have hMem : e ∈ W.incident y := (W.incident_exact y e).mpr hse
      rw [hNil] at hMem; cases hMem
  have hLeastEx : ∀ y : Node, ∃ py : Port, least W.weight (W.incident y) = some py := by
    intro y
    cases hL : least W.weight (W.incident y) with
    | none =>
      exfalso
      cases hI : W.incident y with
      | nil => exact hIncNe y hI
      | cons hd tl =>
        rw [hI] at hL
        cases hLt : least W.weight tl <;> simp [least, hLt] at hL
    | some py => exact ⟨py, rfl⟩
  choose p hp using hLeastEx
  have hpSrc : ∀ y, W.source (p y) = y := fun y =>
    (W.incident_exact y (p y)).mp (least_spec W.weight (hp y)).1
  -- Step 1: Align every node `u` that ALREADY has `1 ≤ completedLevels W r m u` in one shot `m0` (`≤ 2N • Δ`).
  have hAlignPos : ∀ u : Node, ∃ mu ≥ m, time mu ≤ time m + (2 * Fintype.card Node) • Δ ∧
      ((CompletedJoinGraph W r mu).Preconnected ∨
        (1 ≤ completedLevels W r m u → 1 ≤ (r.stateAt mu (.inl u)).level)) := by
    intro u
    by_cases h1 : 1 ≤ completedLevels W r m u
    · obtain ⟨mu, hmuGe, hTimeU, hResU⟩ := ghs_timed_node_level_alignment_global run clock networkConnected
        minimum distinct onePort sendCaps handleCaps wireCaps live u awake h1
      exact ⟨mu, hmuGe, hTimeU, hResU.imp_right (fun h _ => h)⟩
    · exact ⟨m, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (fun h => (h1 h).elim)⟩
  choose f0 hf0Ge hf0Time hf0Res using hAlignPos
  let m0 := max m (Finset.univ.sup f0)
  have hm0Ge : m ≤ m0 := le_max_left m _
  have hf0LeM0 : ∀ u : Node, f0 u ≤ m0 := fun u =>
    (Finset.le_sup (f := f0) (Finset.mem_univ u)).trans (le_max_right m _)
  have hTimeM0 : time m0 ≤ time m + (2 * Fintype.card Node) • Δ := by
    have hSupLe : ∀ S : Finset Node, time (S.sup f0) ≤ time m + (2 * Fintype.card Node) • Δ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        exact (clock.mono (Nat.zero_le m)).trans (le_add_of_nonneg_right (nsmul_nonneg hHop0 _))
      | @insert a S _ ih =>
        rw [Finset.sup_insert]
        exact time_max_le (hf0Time a) ih
    exact time_max_le (le_add_of_nonneg_right (nsmul_nonneg hHop0 _)) (hSupLe Finset.univ)
  by_cases hConn0 : (CompletedJoinGraph W r m0).Preconnected
  · refine ⟨m0, hm0Ge, hTimeM0.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hConn0⟩
  have hPosAligned : ∀ u : Node, 1 ≤ completedLevels W r m u → 1 ≤ (r.stateAt m0 (.inl u)).level := by
    intro u h1
    rcases hf0Res u with hC | hL
    · exact (hConn0 (hC.mono (completed_join_graph_mono W (hf0LeM0 u)))).elim
    · exact (hL h1).trans (hNoDropMono u (hf0LeM0 u))
  -- Helper: any node `y` with `completedLevels W r m y = 0` has `HasBranch (r.stateAt m) y (p y)`
  -- AND staged `(p y, .connect 0)` at some wake step `wy + 1 ≤ m`.
  have hZeroWake : ∀ y : Node, completedLevels W r m y = 0 →
      HasBranch (r.stateAt m) y (p y) ∧
        ∃ w < m, (p y, Packet.connect 0) ∈ (r.stateAt (w + 1) (.inl y)).outbox := by
    intro y hZ
    -- Find the wake step `w < m` where `y` transitions from `.asleep` to `≠ .asleep`.
    have hExAw : ∃ k, (r.stateAt k (.inl y)).phase ≠ .asleep := ⟨m, awake y⟩
    let w1 := Nat.find hExAw
    have hw1Aw : (r.stateAt w1 (.inl y)).phase ≠ .asleep := Nat.find_spec hExAw
    have hw1LeM : w1 ≤ m := Nat.find_min' hExAw (awake y)
    have hw1Pos : 0 < w1 := by
      cases hw : w1 with
      | zero =>
        rw [hw] at hw1Aw
        have h0 := run.1 (.inl y)
        have hPh : (r.stateAt 0 (.inl y)).phase = .asleep := by
          change (r.start (.inl y)).phase = .asleep
          simpa [PointToPoint.family, endpoints, process, initial] using congrArg State.phase h0
        exact (hw1Aw hPh).elim
      | succ _ => exact Nat.succ_pos _
    let w := w1 - 1
    have hwSucc : w + 1 = w1 := Nat.sub_add_cancel hw1Pos
    have hwSlp : (r.stateAt w (.inl y)).phase = .asleep :=
      Classical.byContradiction (fun h => Nat.find_min hExAw (by omega : w < w1) h)
    have hwAw1 : (r.stateAt (w + 1) (.inl y)).phase ≠ .asleep := hwSucc ▸ hw1Aw
    have hWakeOutBr : HasBranch (r.stateAt (w + 1)) y (p y) ∧
        (p y, Packet.connect 0) ∈ (r.stateAt (w + 1) (.inl y)).outbox := by
      cases hEvW : r.events.get? w with
      | none =>
        have hEq : r.stateAt (w + 1) = r.stateAt w := by simp [Path.stateAt, hEvW]
        exact (hwAw1 (hEq ▸ hwSlp)).elim
      | some evW =>
        rcases evW with ⟨actW, uW⟩
        have hPostW : r.stateAt (w + 1) = uW := by simp only [Path.stateAt, hEvW]
        have hPart := (run.2 w actW uW hEvW).2 (.inl y)
        unfold Participates at hPart; split at hPart
        · exact (hwAw1 (by rw [hPostW, congrArg State.phase hPart]; exact hwSlp)).elim
        · cases actW with
          | respond _ x => exact x.elim
          | stop _ | receive _ _ =>
            obtain ⟨_, hEq⟩ := hPart
            exact (hwAw1 (by rw [hPostW, hEq]; exact hwSlp)).elim
          | send _ _ =>
            obtain ⟨_, _, _, _, hEq⟩ := hPart
            exact (hwAw1 (by rw [hPostW, hEq]; exact hwSlp)).elim
          | invoke j x =>
            cases x; obtain ⟨hEqJ, hEq⟩ := hPart; subst j
            have hStF : (r.stateAt w (.inl y)).stopped = false := live w y
            unfold HasBranch; rw [hPostW, hEq]; unfold wakeInput
            refine ⟨by simp [hStF, wake, hwSlp, hp y, emit, select],
              by simp [hStF, wake, hwSlp, hp y, emit, select]⟩
          | internal j x =>
            cases x; obtain ⟨hEqJ, _, _, hNe, _, hEq⟩ := hPart; subst j
            cases hInb : (r.stateAt w (.inl y)).inbox with
            | nil => exact (hNe hInb).elim
            | cons hd tl =>
              rcases hd with ⟨q, pkt⟩
              have hEff := service_head_effect run.2 hEvW hInb
              have hNoInit : ∀ l f md, pkt ≠ .initiate l f md := by
                rintro l f md rfl
                have hOcc0 := inbox_occurrences_erase W.toLinks run y w
                rw [hInb] at hOcc0
                cases hList : inboxOccurrences W.toLinks r y w with
                | nil => rw [hList] at hOcc0; simp at hOcc0
                | cons hdO tlO =>
                  rw [hList] at hOcc0
                  have hHdEq : hdO.2 = (q, Packet.initiate l f md) := (List.cons.inj hOcc0).1
                  rcases hdO with ⟨dI, q', pkt'⟩
                  have hQeq : q' = q := (Prod.mk.inj hHdEq).1
                  have hPeq : pkt' = Packet.initiate l f md := (Prod.mk.inj hHdEq).2
                  subst hQeq; subst hPeq
                  obtain ⟨hdLt, _, hDel, hTgtQ⟩ := inbox_occurrence_label_is_delivery W.toLinks
                    (by rw [hList]; exact List.mem_cons_self ..)
                  obtain ⟨cS, hcLt, _, hSnd, _⟩ := receive_has_wire_occurrence run hDel
                  have hAdjC := (hCert cS).ext.boundary.completedInitiate _ l f md _ hSnd
                  rw [hTgtQ] at hAdjC
                  have hAdjM := completed_join_graph_mono W (by omega : cS ≤ m) hAdjC
                  have hPosY := completedLevels_pos_of_adj hAdjM.symm
                  omega
              let s0 : State Port := {r.stateAt w (.inl y) with inbox := tl}
              have hWkBr : (wake (W.incident y) W.weight s0).status (p y) = .branch := by
                unfold wake; simp [s0, hwSlp, hp y, emit, select]
              have hWkOut : (p y, Packet.connect 0) ∈ (wake (W.incident y) W.weight s0).outbox := by
                unfold wake; simp [s0, hwSlp, hp y, emit, select]
              unfold HasBranch; rw [hPostW, hEff]
              change (dispatch (W.incident y) W.weight s0 q pkt).status (p y) = .branch ∧
                (p y, Packet.connect 0) ∈ (dispatch (W.incident y) W.weight s0 q pkt).outbox
              have hParNoneOfSlp : (r.stateAt w (.inl y)).parent = none := by
                have hIndP : ∀ k ≤ w, (r.stateAt k (.inl y)).parent = none := by
                  intro k hk
                  induction k with
                  | zero => change (r.start (.inl y)).parent = none; rw [run.1 (.inl y)]; rfl
                  | succ j ih =>
                    have hSlpJ : (r.stateAt j (.inl y)).phase = .asleep := by
                      by_contra hAwJ; exact awake_persists_local_exec run (by omega : j ≤ w) hAwJ hwSlp
                    have hSlpJ1 : (r.stateAt (j + 1) (.inl y)).phase = .asleep := by
                      by_contra hAwJ1; exact awake_persists_local_exec run (by omega : j + 1 ≤ w) hAwJ1 hwSlp
                    have hPj := ih (by omega)
                    cases hEvJ : r.events.get? j with
                    | none => simpa only [Path.stateAt, hEvJ] using hPj
                    | some evJ =>
                      rcases evJ with ⟨actJ, uJ⟩
                      have hPostJ : r.stateAt (j + 1) = uJ := by simp only [Path.stateAt, hEvJ]
                      rw [hPostJ] at hSlpJ1 ⊢
                      have hPartJ := (run.2 j actJ uJ hEvJ).2 (.inl y)
                      unfold Participates at hPartJ; split at hPartJ
                      · rw [hPartJ]; exact hPj
                      · cases actJ with
                        | respond _ x => exact x.elim
                        | stop _ | receive _ _ => obtain ⟨_, hE⟩ := hPartJ; rw [hE]; exact hPj
                        | send _ _ => obtain ⟨_, _, _, _, hE⟩ := hPartJ; rw [hE]; exact hPj
                        | invoke _ x =>
                          cases x; obtain ⟨_, hE⟩ := hPartJ; rw [hE]; unfold wakeInput
                          cases (r.stateAt j (.inl y)).stopped
                          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold wake
                            simp only [hSlpJ, ↓reduceIte]
                            cases least W.weight (W.incident y) <;> simp [emit, select, hPj]
                          · simp only [↓reduceIte]; exact hPj
                        | internal j' x =>
                          cases x; obtain ⟨hEqJ', _, _, hNeJ, _, hE⟩ := hPartJ; subst j'
                          obtain ⟨⟨qJ, pktJ⟩, tlJ, hInbJ⟩ := List.exists_cons_of_ne_nil hNeJ
                          rw [hE] at hSlpJ1 ⊢; unfold handle at hSlpJ1 ⊢; rw [hInbJ] at hSlpJ1 ⊢; dsimp only at hSlpJ1 ⊢
                          let sj : State Port := {r.stateAt j (.inl y) with inbox := tlJ}
                          have hWkp : (wake (W.incident y) W.weight sj).parent = none := by
                            unfold wake; simp only [sj, hSlpJ, ↓reduceIte]
                            cases least W.weight (W.incident y) <;> simp [emit, select, hPj]
                          have hRelp : ∀ st : State Port, st.parent = none → (relayReport st).parent = none := by
                            intro st hP; unfold relayReport; split_ifs
                            · rw [hP]; exact hP
                            · exact hP
                          have hPrp : ∀ st : State Port, st.parent = none → (probe (W.incident y) W.weight st).parent = none := by
                            intro st hP; unfold probe
                            cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
                            | none => exact hRelp {st with testing := none} hP
                            | some _ => simp [emit, hP]
                          have hFolp : ∀ st : State Port, st.parent = none → (followBest st).parent = none := by
                            intro st hP; unfold followBest
                            cases st.bestHop with
                            | none => exact hP
                            | some _ => dsimp only; split_ifs <;> simp [emit, select, hP]
                          cases pktJ with
                          | initiate _ _ md =>
                            exfalso; unfold dispatch receiveInitiate at hSlpJ1; dsimp only at hSlpJ1
                            cases md with
                            | searching =>
                              simp only [↓reduceIte] at hSlpJ1
                              have hPrAw : ∀ st : State Port, st.phase ≠ .asleep → (probe (W.incident y) W.weight st).phase ≠ .asleep := by
                                intro st hS; unfold probe
                                cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
                                | none => unfold relayReport; split_ifs <;> (try cases st.parent) <;> simp [emit, hS]
                                | some _ => simp [emit, hS]
                              exact hPrAw _ (by simp) hSlpJ1
                            | settled => simp [reduceCtorEq] at hSlpJ1
                          | connect kc =>
                            unfold dispatch receiveConnect; dsimp only
                            by_cases h1 : kc < (wake (W.incident y) W.weight sj).level
                            · rw [ite_eq_left h1]
                              cases (wake (W.incident y) W.weight sj).core with
                              | none => simpa [select] using hWkp
                              | some _ => dsimp only; split_ifs <;> simpa [emit, select] using hWkp
                            · rw [ite_eq_right h1]
                              by_cases h2 : (wake (W.incident y) W.weight sj).status qJ = .basic
                              · rw [ite_eq_left h2]; simpa [defer] using hWkp
                              · rw [ite_eq_right h2]; simpa [emit] using hWkp
                          | test _ _ =>
                            unfold dispatch receiveTest; dsimp only; split_ifs
                            · simpa [defer] using hWkp
                            · simpa [emit] using hWkp
                            · exact hPrp _ (by unfold rejectBasic; split_ifs <;> exact hWkp)
                            · simp only [emit]; unfold rejectBasic; split_ifs <;> exact hWkp
                          | accept => unfold dispatch; dsimp only; exact hRelp _ (by unfold updateBest; split_ifs <;> exact hPj)
                          | reject => unfold dispatch; dsimp only; exact hPrp _ (by unfold rejectBasic; split_ifs <;> exact hPj)
                          | report _ =>
                            unfold dispatch receiveReport; dsimp only; split_ifs
                            · exact hRelp _ (by unfold updateBest; split_ifs <;> exact hPj)
                            · exact hPj
                            · exact hFolp _ hPj
                            · exact hPj
                            · exact hPj
                          | changeRoot => unfold dispatch; exact hFolp _ hPj
                exact hIndP w le_rfl
              cases pkt with
              | initiate l f md => exact (hNoInit l f md rfl).elim
              | connect kc =>
                unfold dispatch receiveConnect; dsimp only
                by_cases h1 : kc < (wake (W.incident y) W.weight s0).level
                · rw [ite_eq_left h1]
                  cases (wake (W.incident y) W.weight s0).core with
                  | none =>
                    refine ⟨by simp only [select, Function.update_apply]; split_ifs <;> [rfl; exact hWkBr],
                      by simpa [select] using hWkOut⟩
                  | some _ =>
                    dsimp only; split_ifs <;>
                    · refine ⟨by simp only [emit, select, Function.update_apply]; split_ifs <;> [rfl; exact hWkBr],
                        List.mem_append_left _ hWkOut⟩
                · rw [ite_eq_right h1]
                  by_cases h2 : (wake (W.incident y) W.weight s0).status q = .basic
                  · rw [ite_eq_left h2]; exact ⟨hWkBr, hWkOut⟩
                  · rw [ite_eq_right h2]; exact ⟨hWkBr, List.mem_append_left _ hWkOut⟩
              | test _ _ =>
                unfold dispatch receiveTest; dsimp only
                have hRelBr : ∀ st : State Port, st.status (p y) = .branch → (relayReport st).status (p y) = .branch := by
                  intro st hS; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit, hS]
                  · exact hS
                have hPrBr : ∀ st : State Port, st.status (p y) = .branch → (probe (W.incident y) W.weight st).status (p y) = .branch := by
                  intro st hS; unfold probe
                  cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
                  | none => exact hRelBr {st with testing := none} hS
                  | some _ => simp [emit, hS]
                have hRelOut : ∀ st : State Port, (p y, Packet.connect 0) ∈ st.outbox → (p y, Packet.connect 0) ∈ (relayReport st).outbox := by
                  intro st hM; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit, hM]
                  · exact hM
                have hPrOut : ∀ st : State Port, (p y, Packet.connect 0) ∈ st.outbox → (p y, Packet.connect 0) ∈ (probe (W.incident y) W.weight st).outbox := by
                  intro st hM; unfold probe
                  cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
                  | none => exact hRelOut {st with testing := none} hM
                  | some _ => exact List.mem_append_left _ hM
                have hRejBr : (rejectBasic (wake (W.incident y) W.weight s0) q).status (p y) = .branch := by
                  unfold rejectBasic; split_ifs with hB
                  · simp only [Function.update_apply]; split_ifs with hEq
                    · subst hEq; rw [hWkBr] at hB; cases hB
                    · exact hWkBr
                  · exact hWkBr
                have hRejOut : (p y, Packet.connect 0) ∈ (rejectBasic (wake (W.incident y) W.weight s0) q).outbox := by
                  unfold rejectBasic; split_ifs <;> exact hWkOut
                split_ifs
                · exact ⟨hWkBr, hWkOut⟩
                · exact ⟨hWkBr, List.mem_append_left _ hWkOut⟩
                · exact ⟨hPrBr _ hRejBr, hPrOut _ hRejOut⟩
                · exact ⟨hRejBr, List.mem_append_left _ hRejOut⟩
              | accept =>
                exfalso
                have hPhAw : (dispatch (W.incident y) W.weight s0 q .accept).phase ≠ .asleep := by
                  simpa only [hPostW, hEff] using hwAw1
                have hRelPh : ∀ st : State Port, st.phase = .asleep → st.parent = none → (relayReport st).phase = .asleep := by
                  intro st hSt hPn; unfold relayReport; split_ifs
                  · rw [hPn]; exact hSt
                  · exact hSt
                exact hPhAw (by
                  unfold dispatch; dsimp only
                  exact hRelPh _ (by unfold updateBest; split_ifs <;> simp [s0, hwSlp])
                    (by unfold updateBest; split_ifs <;> simp [s0, hParNoneOfSlp]))
              | reject =>
                exfalso
                have hPhAw : (dispatch (W.incident y) W.weight s0 q .reject).phase ≠ .asleep := by
                  simpa only [hPostW, hEff] using hwAw1
                have hRelPh : ∀ st : State Port, st.phase = .asleep → st.parent = none → (relayReport st).phase = .asleep := by
                  intro st hSt hPn; unfold relayReport; split_ifs
                  · rw [hPn]; exact hSt
                  · exact hSt
                have hPrPh : ∀ st : State Port, st.phase = .asleep → st.parent = none → (probe (W.incident y) W.weight st).phase = .asleep := by
                  intro st hSt hPn; unfold probe
                  cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
                  | none => exact hRelPh {st with testing := none} hSt hPn
                  | some _ => simp [emit, hSt]
                exact hPhAw (by
                  unfold dispatch; dsimp only
                  exact hPrPh _ (by unfold rejectBasic; split_ifs <;> simp [s0, hwSlp])
                    (by unfold rejectBasic; split_ifs <;> simp [s0, hParNoneOfSlp]))
              | report v =>
                exfalso
                have hPhAw : (dispatch (W.incident y) W.weight s0 q (.report v)).phase ≠ .asleep := by
                  simpa only [hPostW, hEff] using hwAw1
                have hRelPh : ∀ st : State Port, st.phase = .asleep → st.parent = none → (relayReport st).phase = .asleep := by
                  intro st hSt hPn; unfold relayReport; split_ifs
                  · rw [hPn]; exact hSt
                  · exact hSt
                exact hPhAw (by
                  unfold dispatch receiveReport; dsimp only
                  have hNePar : s0.parent ≠ some q := by simp [s0, hParNoneOfSlp]
                  rw [ite_eq_left hNePar]
                  exact hRelPh _ (by unfold updateBest; split_ifs <;> simp [s0, hwSlp])
                    (by unfold updateBest; split_ifs <;> simp [s0, hParNoneOfSlp]))
              | changeRoot =>
                exfalso
                have hPhAw : (dispatch (W.incident y) W.weight s0 q .changeRoot).phase ≠ .asleep := by
                  simpa only [hPostW, hEff] using hwAw1
                exact hPhAw (by
                  unfold dispatch followBest
                  cases s0.bestHop with
                  | none => exact hwSlp
                  | some b => dsimp only; split_ifs <;> simp [emit, select, s0, hwSlp])
    exact ⟨branch_persists run.2 (hwSucc.symm ▸ hw1LeM) hWakeOutBr.1, w, by omega, hWakeOutBr.2⟩
  have hZeroHasBranch : ∀ y : Node, completedLevels W r m y = 0 → HasBranch (r.stateAt m) y (p y) :=
    fun y hZ => (hZeroWake y hZ).1
  -- Step 2: Strong induction on `rank y := |{ u | W.weight (p u) < W.weight (p y) }| < Fintype.card Node`.
  let rank (y : Node) : Nat := (Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y))).card
  have hRankLt : ∀ y : Node, rank y < Fintype.card Node := by
    intro y
    have hSub : Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y)) ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, fun hEq => ?_⟩
      have hMem : y ∈ Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y)) := by
        rw [hEq]; exact Finset.mem_univ y
      exact Nat.lt_irrefl _ (Finset.mem_filter.mp hMem).2
    exact (Finset.card_lt_card hSub).trans_le (by simp)
  -- Helper: if `(W.reverse e, .connect 0)` is in `inbox(a, W.target e)` and no `JoinCompletedAt W.toLinks r e`
  -- occurs in `[a, b)`, then `(W.reverse e, .connect 0)` remains in `inbox(b, W.target e)` (even if deferred!).
  have hConnectInboxPersists : ∀ {e : Port} {a b : Nat}, a ≤ b →
      (W.reverse e, Packet.connect 0) ∈ (r.stateAt a (.inl (W.target e))).inbox →
      (∀ k, a ≤ k → k < b → ¬ JoinCompletedAt W.toLinks r e k) →
      (W.reverse e, Packet.connect 0) ∈ (r.stateAt b (.inl (W.target e))).inbox := by
    intro e a b ab hInA hNoJ
    induction b with
    | zero =>
      have ha : a = 0 := Nat.eq_zero_of_le_zero ab; subst ha; exact hInA
    | succ k ih =>
      rcases eq_or_lt_of_le ab with rfl | hLt
      · exact hInA
      · have hInK := ih (Nat.le_of_lt_succ hLt) (fun j hj1 hj2 => hNoJ j hj1 (hj2.trans (Nat.lt_succ_self k)))
        cases hEv : r.events.get? k with
        | none =>
          have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
          rw [hEq]; exact hInK
        | some ev =>
          rcases ev with ⟨act, u⟩
          have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
          have hPart := (run.2 k act u hEv).2 (.inl (W.target e))
          unfold Participates at hPart; split at hPart
          · rw [hPost, hPart]; exact hInK
          · cases act with
            | respond _ x => exact x.elim
            | invoke _ x =>
              cases x; obtain ⟨_, hEq⟩ := hPart
              rw [hPost, hEq]; unfold wakeInput
              cases (r.stateAt k (.inl (W.target e))).stopped
              · simp only [Bool.false_eq_true, ↓reduceIte]; unfold wake
                by_cases hAs : (r.stateAt k (.inl (W.target e))).phase = .asleep
                · simp only [hAs, ↓reduceIte]
                  cases least W.weight (W.incident (W.target e)) <;> simp [emit, select, hInK]
                · simp only [hAs, ↓reduceIte]; exact hInK
              · simp only [↓reduceIte]; exact hInK
            | stop _ => obtain ⟨_, hEq⟩ := hPart; rw [hPost, hEq]; exact hInK
            | send _ _ => obtain ⟨_, _, _, _, hEq⟩ := hPart; rw [hPost, hEq]; exact hInK
            | receive q pkt =>
              obtain ⟨_, hEq⟩ := hPart; rw [hPost, hEq]
              exact List.mem_append_left _ hInK
            | internal j x =>
              cases x; obtain ⟨rfl, _, _, hNe, _, hEq⟩ := hPart
              cases hInb : (r.stateAt k (.inl (W.target e))).inbox with
              | nil => exact (hNe hInb).elim
              | cons hd tl =>
                rcases hd with ⟨q, pkt⟩
                have hEff := service_head_effect run.2 hEv hInb
                rw [hInb] at hInK
                rcases List.mem_cons.mp hInK with hEqHd | hInTl
                · have hEqQ : q = W.reverse e := (Prod.mk.inj hEqHd).1.symm
                  have hEqP : pkt = Packet.connect 0 := (Prod.mk.inj hEqHd).2.symm
                  subst hEqQ; subst hEqP
                  have hNotJoin := hNoJ k (Nat.le_of_lt_succ hLt) (Nat.lt_succ_self k)
                  let s0 : State Port := {r.stateAt k (.inl (W.target e)) with inbox := tl}
                  let w0 := wake (W.incident (W.target e)) W.weight s0
                  have hNotAbs : ¬ 0 < w0.level := fun hA => hNotJoin ⟨0, u, tl, hEv, hInb, Or.inl hA⟩
                  have hBas : w0.status (W.reverse e) = .basic :=
                    Classical.byContradiction (fun hNb => hNotJoin ⟨0, u, tl, hEv, hInb, Or.inr hNb⟩)
                  rw [hPost, hEff]
                  change (W.reverse e, Packet.connect 0) ∈
                    (dispatch (W.incident (W.target e)) W.weight s0 (W.reverse e) (.connect 0)).inbox
                  unfold dispatch receiveConnect; dsimp only
                  change (W.reverse e, Packet.connect 0) ∈
                    (if 0 < w0.level then _ else if w0.status (W.reverse e) = .basic then defer w0 (W.reverse e) (.connect 0) else _).inbox
                  rw [ite_eq_right hNotAbs, ite_eq_left hBas]
                  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                · -- `(W.reverse e, .connect 0) ∈ tl`: `dispatch` preserves all elements of `tl` in `.inbox`!
                  rw [hPost, hEff]
                  let s0 : State Port := {r.stateAt k (.inl (W.target e)) with inbox := tl}
                  change (W.reverse e, Packet.connect 0) ∈
                    (dispatch (W.incident (W.target e)) W.weight s0 q pkt).inbox
                  have hWkIn : ∀ st : State Port, (W.reverse e, Packet.connect 0) ∈ st.inbox →
                      (W.reverse e, Packet.connect 0) ∈ (wake (W.incident (W.target e)) W.weight st).inbox := by
                    intro st hM; unfold wake; split_ifs
                    · cases least W.weight (W.incident (W.target e)) <;> simp [emit, select, hM]
                    · exact hM
                  have hRelIn : ∀ st : State Port, (W.reverse e, Packet.connect 0) ∈ st.inbox →
                      (W.reverse e, Packet.connect 0) ∈ (relayReport st).inbox := by
                    intro st hM; unfold relayReport; split_ifs
                    · cases st.parent <;> simp [emit, hM]
                    · exact hM
                  have hPrIn : ∀ st : State Port, (W.reverse e, Packet.connect 0) ∈ st.inbox →
                      (W.reverse e, Packet.connect 0) ∈ (probe (W.incident (W.target e)) W.weight st).inbox := by
                    intro st hM; unfold probe
                    cases least W.weight (List.filter (fun p0 => st.status p0 == Status.basic) (W.incident (W.target e))) with
                    | none => exact hRelIn {st with testing := none} hM
                    | some _ => simp [emit, hM]
                  have hFolIn : ∀ st : State Port, (W.reverse e, Packet.connect 0) ∈ st.inbox →
                      (W.reverse e, Packet.connect 0) ∈ (followBest st).inbox := by
                    intro st hM; unfold followBest
                    cases st.bestHop with
                    | none => exact hM
                    | some _ => dsimp only; split_ifs <;> exact hM
                  cases pkt with
                  | connect kc =>
                    unfold dispatch receiveConnect; dsimp only
                    by_cases h1 : kc < (wake (W.incident (W.target e)) W.weight s0).level
                    · rw [ite_eq_left h1]
                      cases (wake (W.incident (W.target e)) W.weight s0).core with
                      | none => exact hWkIn s0 hInTl
                      | some _ => dsimp only; split_ifs <;> exact hWkIn s0 hInTl
                    · rw [ite_eq_right h1]
                      by_cases h2 : (wake (W.incident (W.target e)) W.weight s0).status q = .basic
                      · rw [ite_eq_left h2]; exact List.mem_append_left _ (hWkIn s0 hInTl)
                      · rw [ite_eq_right h2]; exact hWkIn s0 hInTl
                  | initiate _ _ md =>
                    unfold dispatch receiveInitiate; dsimp only
                    cases md with
                    | searching => simp only [↓reduceIte]; exact hPrIn _ hInTl
                    | settled => simp only [reduceCtorEq, ↓reduceIte]; exact hInTl
                  | test _ _ =>
                    unfold dispatch receiveTest; dsimp only
                    split_ifs
                    · exact List.mem_append_left _ (hWkIn s0 hInTl)
                    · exact hWkIn s0 hInTl
                    · exact hPrIn _ (by unfold rejectBasic; split_ifs <;> exact hWkIn s0 hInTl)
                    · simp only [emit]; unfold rejectBasic; split_ifs <;> exact hWkIn s0 hInTl
                  | accept =>
                    unfold dispatch; dsimp only
                    exact hRelIn _ (by unfold updateBest; split_ifs <;> exact hInTl)
                  | reject =>
                    unfold dispatch; dsimp only
                    exact hPrIn _ (by unfold rejectBasic; split_ifs <;> exact hInTl)
                  | report _ =>
                    unfold dispatch receiveReport; dsimp only
                    split_ifs
                    · exact hRelIn _ (by unfold updateBest; split_ifs <;> exact hInTl)
                    · exact List.mem_append_left _ hInTl
                    · exact hFolIn _ hInTl
                    · exact hInTl
                    · exact hInTl
                  | changeRoot =>
                    unfold dispatch; exact hFolIn _ hInTl
  -- Helper: given `y`, `t1 ≥ m0` with `completedLevels W r m y = 0` and target `z = W.target (p y)` ready at `t1`
  -- (either `status (W.reverse (p y)) ≠ .basic` or `1 ≤ level(t1, z)`), within `2 • Δ` of `t1` either `Preconnected`
  -- or `1 ≤ completedLevels ∧ 1 ≤ level` at `y`.
  have hStepFromReady : ∀ (y : Node) (t1 : Nat), m0 ≤ t1 → completedLevels W r m y = 0 →
      ((r.stateAt t1 (.inl (W.target (p y)))).status (W.reverse (p y)) ≠ .basic ∨
       1 ≤ (r.stateAt t1 (.inl (W.target (p y)))).level) →
      ∃ t2 ≥ t1, time t2 ≤ time t1 + 2 • Δ ∧
        ((CompletedJoinGraph W r t2).Preconnected ∨
          (1 ≤ completedLevels W r t2 y ∧ 1 ≤ (r.stateAt t2 (.inl y)).level)) := by
    intro y t1 hm0t1 hZy hReadyZ
    have ⟨hSD0, hIT0, _⟩ := static_caps_nonneg (Node := Node) (Port := Port) (ell := ell) (ellH := ellH) (d := d)
    have hHopLe2 : Δ ≤ 2 • Δ := by rw [two_nsmul]; exact le_add_of_nonneg_right hHop0
    obtain ⟨_, w, hwLtM, hOutW⟩ := hZeroWake y hZy
    obtain ⟨_, _, dIdx, _, _, _, _, hRecv, _, hDueD⟩ :=
      ghs_outbox_member_send_and_deliver_deadline run clock minimum distinct onePort sendCaps wireCaps live hOutW
    have hInbD : (W.reverse (p y), Packet.connect 0) ∈ (r.stateAt (dIdx + 1) (.inl (W.target (p y)))).inbox := by
      have hPostD : r.stateAt (dIdx + 1) = _ := rfl
      have hLen := inbox_occurrences_erase W.toLinks run (W.target (p y)) (dIdx + 1)
      rw [← hLen, List.mem_map]
      refine ⟨(dIdx, W.reverse (p y), Packet.connect 0), ?_, rfl⟩
      simp only [inboxOccurrences, hRecv, ite_true]
      exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
    let t1' := max t1 (dIdx + 1)
    have hTimeT1' : time t1' ≤ time t1 + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d := by
      have hWLeT1 : w + 1 ≤ t1 := (Nat.succ_le_of_lt hwLtM).trans (hm0Ge.trans hm0t1)
      exact time_max_le (le_add_of_nonneg_right hSD0) (hDueD.trans (add_le_add (clock.mono hWLeT1) le_rfl))
    by_cases hDoneBefore : ∃ cF < t1', JoinCompletedAt W.toLinks r (p y) cF
    · obtain ⟨cF, hcFLt, hJoinF⟩ := hDoneBefore
      obtain ⟨L', f', m', hL'1, hQ⟩ := join_completed_queues_initiate_ge_one run hJoinF
      have hQ' : (W.reverse (p y), .initiate L' f' m') ∈
          (r.stateAt (cF + 1) (.inl (W.source (W.reverse (p y))))).outbox := by rwa [W.source_reverse]
      obtain ⟨t2, ht1't2, hTime2, hRes2⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
        minimum distinct onePort sendCaps handleCaps wireCaps live
        (Nat.succ_le_of_lt hcFLt) ((hm0Ge.trans hm0t1).trans (le_max_left t1 (dIdx + 1)))
        (hAwakeFrom (W.target (W.reverse (p y)))) hQ'
      rw [W.target_reverse, hpSrc y] at hRes2
      refine ⟨t2, (le_max_left t1 (dIdx + 1)).trans ht1't2, ?_, ?_⟩
      · calc
          time t2 ≤ time t1' + Δ := hTime2
          _ ≤ (time t1 + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) + Δ := add_le_add hTimeT1' le_rfl
          _ ≤ (time t1 + Δ) + Δ := add_le_add (add_le_add le_rfl (le_add_of_nonneg_right hIT0)) le_rfl
          _ = time t1 + 2 • Δ := by rw [add_assoc, two_nsmul]
      · rcases hRes2 with hC | hL
        · exact Or.inl hC
        · have hL1 : 1 ≤ (r.stateAt t2 (.inl y)).level := hL'1.trans hL
          exact Or.inr ⟨hL1.trans ((hCert t2).ext.boundary.upper y), hL1⟩
    · have hInbT1' : (W.reverse (p y), Packet.connect 0) ∈ (r.stateAt t1' (.inl (W.target (p y)))).inbox :=
        hConnectInboxPersists (le_max_right t1 (dIdx + 1)) hInbD (fun k _ hk hJ => hDoneBefore ⟨k, hk, hJ⟩)
      have hErase := inbox_occurrences_erase W.toLinks run (W.target (p y)) t1'
      rw [← hErase, List.mem_map] at hInbT1'
      obtain ⟨⟨dI', q', pkt'⟩, hMemOcc, hEqPair⟩ := hInbT1'
      have hEqQ : q' = W.reverse (p y) := (Prod.mk.inj hEqPair).1
      have hEqP : pkt' = Packet.connect 0 := (Prod.mk.inj hEqPair).2
      subst hEqQ; subst hEqP
      obtain ⟨idx, hIdxLt, hAtI⟩ := List.mem_iff_getElem.mp hMemOcc
      have hAtI' : (inboxOccurrences W.toLinks r (W.target (p y)) t1')[idx]? =
          some (dI', W.reverse (p y), .connect 0) := by
        rw [List.getElem?_eq_getElem hIdxLt, hAtI]
      rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
          (fun k hk => hAwakeFrom (W.target (p y)) k (((hm0Ge.trans hm0t1).trans (le_max_left t1 (dIdx + 1))).trans hk))
          hAtI' with
        ⟨h, ht1'h, hTh, hH⟩ | ⟨jC, ht1'jC, vC, tlC, _, hEvC, hHdC, _, hTjC⟩
      · refine ⟨h, (le_max_left t1 (dIdx + 1)).trans ht1'h, ?_, Or.inl ?_⟩
        · calc
            time h ≤ time t1' + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTh
            _ ≤ (time t1 + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
                StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hTimeT1' le_rfl
            _ = time t1 + Δ := add_assoc ..
            _ ≤ time t1 + 2 • Δ := add_le_add le_rfl hHopLe2
        · exact haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target (p y)) hH
      · have hAwJC : (r.stateAt jC (.inl (W.target (p y)))).phase ≠ .asleep :=
          hAwakeFrom (W.target (p y)) jC (((hm0Ge.trans hm0t1).trans (le_max_left t1 (dIdx + 1))).trans ht1'jC)
        have hWkJC : wake (W.incident (W.target (p y))) W.weight
            {r.stateAt jC (.inl (W.target (p y))) with inbox := tlC} =
            {r.stateAt jC (.inl (W.target (p y))) with inbox := tlC} := by
          unfold wake; simp [hAwJC]
        have hJoinC : JoinCompletedAt W.toLinks r (p y) jC := by
          refine ⟨0, vC, tlC, hEvC, hHdC, ?_⟩
          unfold CompletedConnect; rw [hWkJC]
          rcases hReadyZ with hNb | hL1
          · exact Or.inr (non_basic_persists run ((le_max_left t1 (dIdx + 1)).trans ht1'jC) hNb)
          · exact Or.inl (lt_of_lt_of_le (Nat.zero_lt_one)
              (hL1.trans (hNoDropMono (W.target (p y)) ((le_max_left t1 (dIdx + 1)).trans ht1'jC))))
        have hTimeJC : time (jC + 1) ≤ time t1 + Δ := by
          calc
            time (jC + 1) ≤ time t1' + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTjC
            _ ≤ (time t1 + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
                StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hTimeT1' le_rfl
            _ = time t1 + Δ := add_assoc ..
        obtain ⟨L', f', m', hL'1, hQ⟩ := join_completed_queues_initiate_ge_one run hJoinC
        have hQ' : (W.reverse (p y), .initiate L' f' m') ∈
            (r.stateAt (jC + 1) (.inl (W.source (W.reverse (p y))))).outbox := by rwa [W.source_reverse]
        obtain ⟨t2, hjCt2, hTime2, hRes2⟩ := timed_outbox_initiate_reaches_level run clock networkConnected
          minimum distinct onePort sendCaps handleCaps wireCaps live
          le_rfl (((hm0Ge.trans hm0t1).trans (le_max_left t1 (dIdx + 1))).trans (ht1'jC.trans (Nat.le_succ jC)))
          (hAwakeFrom (W.target (W.reverse (p y)))) hQ'
        rw [W.target_reverse, hpSrc y] at hRes2
        refine ⟨t2, ((le_max_left t1 (dIdx + 1)).trans (ht1'jC.trans (Nat.le_succ jC))).trans hjCt2, ?_, ?_⟩
        · calc
            time t2 ≤ time (jC + 1) + Δ := hTime2
            _ ≤ (time t1 + Δ) + Δ := add_le_add hTimeJC le_rfl
            _ = time t1 + 2 • Δ := by rw [add_assoc, two_nsmul]
        · rcases hRes2 with hC | hL
          · exact Or.inl hC
          · have hL1 : 1 ≤ (r.stateAt t2 (.inl y)).level := hL'1.trans hL
            exact Or.inr ⟨hL1.trans ((hCert t2).ext.boundary.upper y), hL1⟩
  -- Induction on `k`:
  have hInd : ∀ k : Nat, ∀ y : Node, rank y ≤ k →
      ∃ ty ≥ m0, time ty ≤ time m0 + (2 * k + 2) • Δ ∧
        ((CompletedJoinGraph W r ty).Preconnected ∨
          (1 ≤ completedLevels W r ty y ∧ 1 ≤ (r.stateAt ty (.inl y)).level)) := by
    intro k
    induction k with
    | zero =>
      intro y hRk0
      by_cases hPos : 1 ≤ completedLevels W r m y
      · exact ⟨m0, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _),
          Or.inr ⟨hPos.trans (completedLevels_mono W hm0Ge y), hPosAligned y hPos⟩⟩
      · have hZy : completedLevels W r m y = 0 := by omega
        let z := W.target (p y)
        have hRevMem : W.reverse (p y) ∈ W.incident z :=
          (W.incident_exact z (W.reverse (p y))).mpr (W.source_reverse (p y))
        have hLeW : W.weight (p z) ≤ W.weight (p y) := by
          have h1 := (least_spec W.weight (hp z)).2 (W.reverse (p y)) hRevMem
          rwa [W.weight_reverse] at h1
        have hNotLt : ¬ W.weight (p z) < W.weight (p y) := by
          intro hLt
          have hMem : z ∈ Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y)) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ z, hLt⟩
          have hPosC : 0 < rank y := Finset.card_pos.mpr ⟨z, hMem⟩
          omega
        have hEqW : W.weight (p z) = W.weight (p y) := le_antisymm hLeW (Nat.le_of_not_lt hNotLt)
        have hEqP : p z = W.reverse (p y) := by
          have hAdj1 : W.graph.Adj z (W.target (p z)) :=
            (W.adjacent_iff z (W.target (p z))).mpr ⟨p z, hpSrc z, rfl⟩
          have hAdj2 : W.graph.Adj z y :=
            (W.adjacent_iff z y).mpr ⟨W.reverse (p y), W.source_reverse (p y), by rw [W.target_reverse, hpSrc y]⟩
          have hE1 : s(z, W.target (p z)) ∈ W.graph.edgeSet := hAdj1
          have hE2 : s(z, y) ∈ W.graph.edgeSet := hAdj2
          have hEw1 : W.edgeWeight s(z, W.target (p z)) = W.weight (p z) := by
            have := W.correct_weight (p z); rw [hpSrc z] at this; exact this.symm
          have hEw2 : W.edgeWeight s(z, y) = W.weight (W.reverse (p y)) := by
            have := W.correct_weight (W.reverse (p y))
            rw [W.source_reverse, W.target_reverse, hpSrc y] at this; exact this.symm
          have hEqE : s(z, W.target (p z)) = s(z, y) :=
            distinct hE1 hE2 (by rw [hEw1, hEw2, W.weight_reverse, hEqW])
          have hTgtEq : W.target (p z) = y := by
            rcases Sym2.eq_iff.mp hEqE with ⟨_, h2⟩ | ⟨h1, _⟩
            · exact h2
            · exact (W.graph.ne_of_adj hAdj2 h1).elim
          exact onePort ((hpSrc z).trans (W.source_reverse (p y)).symm)
            (hTgtEq.trans (by rw [W.target_reverse, hpSrc y]))
        have hReadyZ : (r.stateAt m0 (.inl z)).status (W.reverse (p y)) ≠ .basic ∨
            1 ≤ (r.stateAt m0 (.inl z)).level := by
          by_cases hZz : 1 ≤ completedLevels W r m z
          · exact Or.inr (hPosAligned z hZz)
          · left
            have hBrZ := branch_persists run.2 hm0Ge (hZeroHasBranch z (by omega))
            rw [hEqP] at hBrZ; rw [hBrZ]; decide
        simpa using hStepFromReady y m0 le_rfl hZy hReadyZ
    | succ k ih =>
      intro y hRk
      by_cases hPos : 1 ≤ completedLevels W r m y
      · exact ⟨m0, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _),
          Or.inr ⟨hPos.trans (completedLevels_mono W hm0Ge y), hPosAligned y hPos⟩⟩
      · have hZy : completedLevels W r m y = 0 := by omega
        let z := W.target (p y)
        have hRevMem : W.reverse (p y) ∈ W.incident z :=
          (W.incident_exact z (W.reverse (p y))).mpr (W.source_reverse (p y))
        have hLeW : W.weight (p z) ≤ W.weight (p y) := by
          have h1 := (least_spec W.weight (hp z)).2 (W.reverse (p y)) hRevMem
          rwa [W.weight_reverse] at h1
        by_cases hLtW : W.weight (p z) < W.weight (p y)
        · -- `rank z < rank y ≤ k + 1`, so `rank z ≤ k`!
          have hSub : Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p z)) ⊂
              Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y)) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun u hu => Finset.mem_filter.mpr ⟨Finset.mem_univ u,
                (Finset.mem_filter.mp hu).2.trans hLtW⟩, fun hEq => ?_⟩
            have hMemZ : z ∈ Finset.univ.filter (fun u : Node => W.weight (p u) < W.weight (p y)) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ z, hLtW⟩
            rw [← hEq] at hMemZ
            exact Nat.lt_irrefl _ (Finset.mem_filter.mp hMemZ).2
          have hRkZ : rank z ≤ k := by
            have hCardLt : rank z < rank y := Finset.card_lt_card hSub
            omega
          obtain ⟨tz, htzGe, hTimeZ, hResZ⟩ := ih z hRkZ
          rcases hResZ with hCz | ⟨_, hLevZ⟩
          · refine ⟨tz, htzGe, hTimeZ.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hCz⟩
          · obtain ⟨t2, ht2Ge, hTime2, hRes2⟩ := hStepFromReady y tz htzGe hZy (Or.inr hLevZ)
            refine ⟨t2, htzGe.trans ht2Ge, ?_, hRes2⟩
            calc
              time t2 ≤ time tz + 2 • Δ := hTime2
              _ ≤ (time m0 + (2 * k + 2) • Δ) + 2 • Δ := add_le_add hTimeZ le_rfl
              _ = time m0 + (2 * (k + 1) + 2) • Δ := by rw [add_assoc, ← add_nsmul]; congr 1
        · -- Reciprocal edge `p z = W.reverse (p y)`: completes in `2 • Δ` from `m0`!
          have hEqW : W.weight (p z) = W.weight (p y) := le_antisymm hLeW (Nat.le_of_not_lt hLtW)
          have hEqP : p z = W.reverse (p y) := by
            have hAdj1 : W.graph.Adj z (W.target (p z)) :=
              (W.adjacent_iff z (W.target (p z))).mpr ⟨p z, hpSrc z, rfl⟩
            have hAdj2 : W.graph.Adj z y :=
              (W.adjacent_iff z y).mpr ⟨W.reverse (p y), W.source_reverse (p y), by rw [W.target_reverse, hpSrc y]⟩
            have hEw1 : W.edgeWeight s(z, W.target (p z)) = W.weight (p z) := by
              have := W.correct_weight (p z); rw [hpSrc z] at this; exact this.symm
            have hEw2 : W.edgeWeight s(z, y) = W.weight (W.reverse (p y)) := by
              have := W.correct_weight (W.reverse (p y))
              rw [W.source_reverse, W.target_reverse, hpSrc y] at this; exact this.symm
            have hEqE : s(z, W.target (p z)) = s(z, y) :=
              distinct hAdj1 hAdj2 (by rw [hEw1, hEw2, W.weight_reverse, hEqW])
            have hTgtEq : W.target (p z) = y := by
              rcases Sym2.eq_iff.mp hEqE with ⟨_, h2⟩ | ⟨h1, _⟩
              · exact h2
              · exact (W.graph.ne_of_adj hAdj2 h1).elim
            exact onePort ((hpSrc z).trans (W.source_reverse (p y)).symm)
              (hTgtEq.trans (by rw [W.target_reverse, hpSrc y]))
          have hReadyZ : (r.stateAt m0 (.inl z)).status (W.reverse (p y)) ≠ .basic ∨
              1 ≤ (r.stateAt m0 (.inl z)).level := by
            by_cases hZz : 1 ≤ completedLevels W r m z
            · exact Or.inr (hPosAligned z hZz)
            · left
              have hBrZ := branch_persists run.2 hm0Ge (hZeroHasBranch z (by omega))
              rw [hEqP] at hBrZ; rw [hBrZ]; decide
          obtain ⟨t2, ht2Ge, hTime2, hRes2⟩ := hStepFromReady y m0 le_rfl hZy hReadyZ
          exact ⟨t2, ht2Ge, hTime2.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), hRes2⟩
  -- Combine over all `y : Node` using `rank y ≤ Fintype.card Node - 1`.
  have hEachY : ∀ y : Node, ∃ ty ≥ m0, time ty ≤ time m0 + (2 * Fintype.card Node) • Δ ∧
      ((CompletedJoinGraph W r ty).Preconnected ∨ 1 ≤ completedLevels W r ty y) := by
    intro y
    obtain ⟨ty, htyGe, hTimeY, hResY⟩ := hInd (Fintype.card Node - 1) y (Nat.le_sub_one_of_lt (hRankLt y))
    have hBound : 2 * (Fintype.card Node - 1) + 2 ≤ 2 * Fintype.card Node := by
      have : 0 < Fintype.card Node := Fintype.card_pos; omega
    exact ⟨ty, htyGe, hTimeY.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 hBound)),
      hResY.imp_right And.left⟩
  choose fY hfYGe hfYTime hfYRes using hEachY
  let m' := max m0 (Finset.univ.sup fY)
  have hm'Ge : m ≤ m' := hm0Ge.trans (le_max_left m0 _)
  have hfYLe : ∀ y : Node, fY y ≤ m' := fun y =>
    (Finset.le_sup (f := fY) (Finset.mem_univ y)).trans (le_max_right m0 _)
  have hTimeM' : time m' ≤ time m + (4 * Fintype.card Node) • Δ := by
    have hSupLe : ∀ S : Finset Node, time (S.sup fY) ≤ time m0 + (2 * Fintype.card Node) • Δ := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        rw [Finset.sup_empty]
        exact (clock.mono (Nat.zero_le m0)).trans (le_add_of_nonneg_right (nsmul_nonneg hHop0 _))
      | @insert a S _ ih =>
        rw [Finset.sup_insert]
        exact time_max_le (hfYTime a) ih
    have hM'M0 : time m' ≤ time m0 + (2 * Fintype.card Node) • Δ :=
      time_max_le (le_add_of_nonneg_right (nsmul_nonneg hHop0 _)) (hSupLe Finset.univ)
    calc
      time m' ≤ time m0 + (2 * Fintype.card Node) • Δ := hM'M0
      _ ≤ (time m + (2 * Fintype.card Node) • Δ) + (2 * Fintype.card Node) • Δ := add_le_add hTimeM0 le_rfl
      _ = time m + (4 * Fintype.card Node) • Δ := by rw [add_assoc, ← add_nsmul]; congr 2; omega
  refine ⟨m', hm'Ge, hTimeM', ?_⟩
  by_cases hConn : (CompletedJoinGraph W r m').Preconnected
  · exact Or.inl hConn
  · refine Or.inr (fun y => ?_)
    rcases hfYRes y with hCy | hLy
    · exact (hConn (hCy.mono (completed_join_graph_mono W (hfYLe y)))).elim
    · exact hLy.trans (completedLevels_mono W (hfYLe y) y)

end GlobalAlignmentAndLevelZero


end DistributedAlgorithms.GHS.Protocol

