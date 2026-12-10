import DistributedAlgorithms.IOA.AsyncGHSTimedAlignment
import DistributedAlgorithms.IOA.AsyncGHSNoQuietFrontierGlobal
import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumProbe
import DistributedAlgorithms.IOA.AsyncGHSCoreReportOutcome
import DistributedAlgorithms.IOA.AsyncGHSChangeRootComponent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-!
# Timed Component Probe Clearing, Convergecast, and Cut-Connect

Given an awake cut `m1` where `∀ y, l ≤ (r.stateAt m1 (.inl y)).level` (`0 < l`)
and a node `i` with `completedLevels W r m1 i = l`, this module proves
operationally from concrete IOA task caps `(ell, ellH, d)` and an `Admissible`
clock (without `noHalt`, `settled`, or `levelStep`) that:

1. **`ghs_timed_outbox_empty_deadline`**: any node `x`'s outbox drains to `[]`
   within `StaticSendDeliverCap ≤ StaticHopCap` (since `handle` only runs when
   `outbox = []`).
2. **`ghs_timed_pending_packet_hop_turn_deadline`**: any packet pending on a
   port `p` (in `outbox`, `wire`, or `inbox`) at step `t` with awake target
   either hits a halt at `W.target p` or reaches its inbox-head handler turn
   within `StaticHopCap`.
3. **`ghs_timed_probe_clears_global`** (Sub-phase 2): within
   `(4 * |Port| + 4) • StaticHopCap` of `m1`, either `CompletedJoinGraph` is
   `Preconnected`, `l + 1 ≤ completedLevels`, or `testing = none` at `x`.
4. **`ghs_timed_component_settled_global`** (Sub-phase 3): within
   `(4 * |Port| + 2 * |Node| + 4) • StaticHopCap` of `m1`, either
   `Preconnected`, `l + 1 ≤ completedLevels`, or every node in `i`'s
   `CompletedJoinGraph W r m1` component has `phase ≠ .searching`.
5. **`ghs_timed_component_connect_global`** (Sub-phase 4): within
   `(4 * |Port| + 3 * |Node| + 6) • StaticHopCap` of `m1`, either
   `Preconnected`, `l + 1 ≤ completedLevels`, or some node `z` in `i`'s
   component has staged `(q_f, .connect l)` on a cut edge `q_f` exiting that
   component (with `¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f)`).
-/

section TimedPrimitives

private theorem time_max_le' {time : Nat → ℝ≥0} {a b : Nat} {B : ℝ≥0}
    (ha : time a ≤ B) (hb : time b ≤ B) : time (max a b) ≤ B := by
  by_cases h : a ≤ b
  · rw [max_eq_right h]; exact hb
  · rw [max_eq_left (le_of_not_ge h)]; exact ha

private theorem time_sup_le' {α : Type*} {time : Nat → ℝ≥0} {S : Finset α}
    {f : α → Nat} {B : ℝ≥0}
    (h0 : time 0 ≤ B) (hf : ∀ a ∈ S, time (f a) ≤ B) :
    time (S.sup f) ≤ B := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa [Finset.sup_empty] using h0
  | @insert a s _ ih =>
    rw [Finset.sup_insert]
    exact time_max_le' (hf a (Finset.mem_insert_self a s))
      (ih (fun b hb => hf b (Finset.mem_insert_of_mem hb)))

private theorem mem_portPayloads_iff {xs : List (Port × Packet)} {p : Port} {pkt : Packet} :
    pkt ∈ portPayloads p xs ↔ (p, pkt) ∈ xs := by
  induction xs with
  | nil => simp [portPayloads]
  | cons hd tl ih =>
    rcases hd with ⟨q, m⟩
    unfold portPayloads
    by_cases hq : q = p
    · subst hq; simp
    · simp only [List.filterMap_cons, hq, ↓reduceIte, List.mem_cons, Prod.mk.injEq]
      exact ⟨fun h => Or.inr (ih.mp h), fun h => by
        rcases h with ⟨h1, _⟩ | h2
        · exact (hq h1.symm).elim
        · exact ih.mpr h2⟩

private theorem portPayloads_append (p : Port) (xs ys : List (Port × Packet)) :
    portPayloads p (xs ++ ys) = portPayloads p xs ++ portPayloads p ys := by
  unfold portPayloads; exact List.filterMap_append

private theorem portPayloads_cons_self (p : Port) (pkt : Packet) (xs : List (Port × Packet)) :
    portPayloads p ((p, pkt) :: xs) = pkt :: portPayloads p xs := by
  simp [portPayloads]

private theorem non_basic_persists_cc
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

/-- Because `handle` only executes when `outbox = []`, a live node's outbox
drains monotonically to `[]` within `(Fintype.card Port + 1) • ell.val ≤ StaticHopCap`. -/
theorem ghs_timed_outbox_empty_deadline
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {ell ellH d : Duration}
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {t : Nat} (x : Node) :
    ∃ t' ≥ t, time t' ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      (r.stateAt t' (.inl x)).outbox = [] := by
  have hStep : ∀ k : Nat, ∀ m ≥ t, (r.stateAt m (.inl x)).outbox.length ≤ k →
      ∃ m' ≥ m, time m' ≤ time m + k • ell.val ∧ (r.stateAt m' (.inl x)).outbox = [] := by
    intro k
    induction k with
    | zero =>
      intro m _ hLen
      exact ⟨m, le_rfl, by simp, List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hLen)⟩
    | succ k' ih =>
      intro m htm hLen
      cases hOut : (r.stateAt m (.inl x)).outbox with
      | nil => exact ⟨m, le_rfl, le_add_of_nonneg_right zero_le, hOut⟩
      | cons hd tl =>
        rcases hd with ⟨p, pkt⟩
        have hSrcP : W.source p = x :=
          outbox_packet_at_source run (hOut ▸ List.mem_cons_self ..)
        obtain ⟨j, hmj, u, _, hDue, hPostOut⟩ :=
          ghs_outbox_head_send_deadline run clock (sendCaps p)
            (fun k0 _ => live k0 (W.source p)) (hSrcP.symm ▸ hOut)
        rw [hSrcP] at hPostOut
        have hLenTl : (r.stateAt (j + 1) (.inl x)).outbox.length ≤ k' := by
          rw [hPostOut]; rw [hOut] at hLen; simp only [List.length_cons] at hLen; omega
        obtain ⟨m', hjm', hTime', hEm'⟩ := ih (j + 1) (htm.trans (hmj.trans (Nat.le_succ j))) hLenTl
        refine ⟨m', (hmj.trans (Nat.le_succ j)).trans hjm', ?_, hEm'⟩
        calc
          time m' ≤ time (j + 1) + k' • ell.val := hTime'
          _ ≤ (time m + ell.val) + k' • ell.val := add_le_add hDue le_rfl
          _ = time m + (k' + 1) • ell.val := by rw [add_assoc, add_comm ell.val, ← succ_nsmul]
  obtain ⟨t', htt', hTime', hEm'⟩ := hStep (Fintype.card Port + 1) t le_rfl
    (outbox_length_le_card_ports_succ run x t)
  refine ⟨t', htt', ?_, hEm'⟩
  calc
    time t' ≤ time t + (Fintype.card Port + 1) • ell.val := hTime'
    _ ≤ time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d := by
      unfold StaticSendDeliverCap; exact add_le_add le_rfl (le_add_of_nonneg_right zero_le)
    _ ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d := by
      unfold StaticHopCap; exact add_le_add le_rfl (le_add_of_nonneg_right zero_le)

/-- **General timed pending-packet hop deadline** (halt-aware): any packet
`pkt` pending on directed port `p` at step `t` (in `outbox(t, W.source p)`,
`wire(t, p)`, or `inbox(t, W.target p)`) with awake target either hits a halt
at `W.target p` or reaches its inbox-head handler turn at `W.target p` within
`StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d`. -/
theorem ghs_timed_pending_packet_hop_turn_deadline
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
    {t : Nat} {p : Port} {pkt : Packet}
    (hPend : pkt ∈ pendingOn W.toLinks (r.stateAt t) p)
    (awakeTgt : ∀ k ≥ t, (r.stateAt k (.inl (W.target p))).phase ≠ .asleep) :
    (∃ h ≥ t, time h ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      (r.stateAt h (.inl (W.target p))).phase = .halted) ∨
    (∃ j ≥ t, ∃ v tail,
      r.events.get? j = some (.internal (W.target p) (), v) ∧
      (r.stateAt j (.inl (W.target p))).inbox = (W.reverse p, pkt) :: tail ∧
      time (j + 1) ≤ time t + StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d) := by
  unfold pendingOn at hPend
  simp only [List.mem_append] at hPend
  rcases hPend with (hInb | hWire) | hOut
  · -- Inbox arm: `pkt ∈ portPayloads (W.reverse p) (r.stateAt t (.inl (W.target p))).inbox`
    have hMemInb : (W.reverse p, pkt) ∈ (r.stateAt t (.inl (W.target p))).inbox := mem_portPayloads_iff.mp hInb
    have hErase := inbox_occurrences_erase W.toLinks run (W.target p) t
    rw [← hErase, List.mem_map] at hMemInb
    obtain ⟨⟨dIdx, q, m⟩, hMemOcc, hEqPair⟩ := hMemInb
    have hEqQ : q = W.reverse p := (Prod.mk.inj hEqPair).1
    have hEqM : m = pkt := (Prod.mk.inj hEqPair).2
    subst q; subst m
    obtain ⟨idx, hIdxLt, hAtI⟩ := List.mem_iff_getElem.mp hMemOcc
    have hAtI' : (inboxOccurrences W.toLinks r (W.target p) t)[idx]? = some (dIdx, W.reverse p, pkt) := by
      rw [List.getElem?_eq_getElem hIdxLt, hAtI]
    rcases ghs_inbox_occurrence_head_turn_deadline run clock minimum distinct onePort sendCaps handleCaps live
        awakeTgt hAtI' with
      ⟨h, hth, hTh, hH⟩ | ⟨j, tj, v, tl, _, hEv, hHd, _, hTj⟩
    · refine Or.inl ⟨h, hth, ?_, hH⟩
      unfold StaticHopCap
      exact hTh.trans (add_le_add le_rfl (le_add_of_nonneg_left zero_le))
    · refine Or.inr ⟨j, tj, v, tl, hEv, hHd, ?_⟩
      unfold StaticHopCap
      exact hTj.trans (add_le_add le_rfl (le_add_of_nonneg_left zero_le))
  · -- Wire arm: `pkt ∈ wirePackets (r.stateAt t) p`
    obtain ⟨pref, tail, hSplit⟩ := List.append_of_mem hWire
    have hWireLe := wire_length_le_global_packet_bound run minimum distinct onePort p t
    have hPrefLe : pref.length ≤ GlobalPacketBound (Fintype.card Node) (Fintype.card Port) := by
      have hLen := congrArg List.length hSplit
      simp only [List.length_append, List.length_cons] at hLen; omega
    obtain ⟨dIdx, td, u, hRecv, hDueW⟩ :=
      ghs_wire_prefix_delivery_deadline run clock (wireCaps p) pref t pkt tail hSplit
    have hDueSD : time (dIdx + 1) ≤ time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d := by
      unfold StaticSendDeliverCap
      calc
        time (dIdx + 1) ≤ time t + (pref.length + 1) • d.val := hDueW
        _ ≤ time t + (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val :=
          add_le_add le_rfl (nsmul_le_nsmul_left zero_le (by omega))
        _ ≤ time t + ((Fintype.card Port + 1) • ell.val +
            (GlobalPacketBound (Fintype.card Node) (Fintype.card Port) + 1) • d.val) :=
          add_le_add le_rfl (le_add_of_nonneg_left zero_le)
    have hLenD := congrArg List.length (inbox_occurrences_erase W.toLinks run (W.target p) dIdx)
    simp only [List.length_map] at hLenD
    have hAtPos : (inboxOccurrences W.toLinks r (W.target p) (dIdx + 1))[(r.stateAt dIdx (.inl (W.target p))).inbox.length]? =
        some (dIdx, W.reverse p, pkt) := by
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
    · refine Or.inr ⟨j, by omega, v, tl, hEv, hHd, ?_⟩
      unfold StaticHopCap
      calc
        time (j + 1) ≤ time (dIdx + 1) + StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := hTj
        _ ≤ (time t + StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d) +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH := add_le_add hDueSD le_rfl
        _ = time t + (StaticSendDeliverCap (Fintype.card Node) (Fintype.card Port) ell d +
            StaticInboxTurnCap (Fintype.card Node) (Fintype.card Port) ell ellH) := add_assoc ..
  · -- Outbox arm: `pkt ∈ portPayloads p (r.stateAt t (.inl (W.source p))).outbox`
    have hMemOut : (p, pkt) ∈ (r.stateAt t (.inl (W.source p))).outbox := mem_portPayloads_iff.mp hOut
    rcases ghs_outbox_member_hop_turn_deadline run clock minimum distinct onePort
        sendCaps handleCaps wireCaps live awakeTgt hMemOut with
      ⟨h, hth, hTh, hH⟩ | ⟨a, ta, dIdx, haD, j, hdj, _, _, v, tl, _, _, _, _, hEv, hHd, _, hTj⟩
    · exact Or.inl ⟨h, hth, hTh, hH⟩
    · exact Or.inr ⟨j, by omega, v, tl, hEv, hHd, hTj⟩

end TimedPrimitives

section TimedProbeClearing

/-- Helper: any `.test lt ft` currently in `outbox(n, i)` satisfies `lt ≤ level(n, i)`
and `ft = core(n, i)` (provided `level` never drops). Actually `test` is only staged
by `probe`, and `testing` is overwritten on `receiveInitiate`, so while `(p, .test lt ft)`
is in `outbox(n, i)` or pending on `p` with `testing(n, i) = some p`, we have
`lt ≤ level(n, i)` and (when `testing = some p`) `ft = core(n, i)`. -/
private theorem pending_test_level_le [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n : Nat} {p : Port} {lt : Nat} {ft : Option Nat}
    (hPend : Packet.test lt ft ∈ pendingOn W.toLinks (r.stateAt n) p) :
    lt ≤ (r.stateAt n (.inl (W.source p))).level := by
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (z : Node), a ≤ b →
      (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hNoDrop k z)
  unfold pendingOn at hPend; simp only [List.mem_append] at hPend
  rcases hPend with (hInb | hWire) | hOut
  · have hMemInb : (W.reverse p, Packet.test lt ft) ∈ (r.stateAt n (.inl (W.target p))).inbox := mem_portPayloads_iff.mp hInb
    have hErase := inbox_occurrences_erase W.toLinks run (W.target p) n
    rw [← hErase, List.mem_map] at hMemInb
    obtain ⟨⟨dI, q', m'⟩, hMemOcc, hEqPair⟩ := hMemInb
    have hQeq : q' = W.reverse p := (Prod.mk.inj hEqPair).1
    have hMeq : m' = Packet.test lt ft := (Prod.mk.inj hEqPair).2
    subst q'; subst m'
    obtain ⟨hdLt, _, hDel, _⟩ := inbox_occurrence_label_is_delivery W.toLinks hMemOcc
    rw [W.reverse_reverse] at hDel
    obtain ⟨a, haLt, u, hSend, _⟩ := receive_has_wire_occurrence run hDel
    have hMeta := sent_test_has_current_metadata run hSend
    exact hMeta.1 ▸ hNoDropMono (W.source p) (haLt.trans hdLt).le
  · obtain ⟨a, haLt, u, hSend⟩ := wire_packet_has_send W.toLinks run n hWire
    have hMeta := sent_test_has_current_metadata run hSend
    exact hMeta.1 ▸ hNoDropMono (W.source p) haLt.le
  · have hMemOut : (p, Packet.test lt ft) ∈ (r.stateAt n (.inl (W.source p))).outbox := mem_portPayloads_iff.mp hOut
    have hOutLe : ∀ k, (p, Packet.test lt ft) ∈ (r.stateAt k (.inl (W.source p))).outbox →
        lt ≤ (r.stateAt k (.inl (W.source p))).level := by
      intro k
      induction k with
      | zero =>
        intro hM; exfalso
        change (p, Packet.test lt ft) ∈ (r.start (.inl (W.source p))).outbox at hM
        rw [run.1 (.inl (W.source p))] at hM; cases hM
      | succ k' ih =>
        intro hM
        cases hEv : r.events.get? k' with
        | none => simpa only [Path.stateAt, hEv] using ih (by simpa only [Path.stateAt, hEv] using hM)
        | some ev =>
          rcases ev with ⟨act, u⟩
          have hPost : r.stateAt (k' + 1) = u := by simp only [Path.stateAt, hEv]
          rw [hPost] at hM ⊢
          have hPart := (run.2 k' act u hEv).2 (.inl (W.source p))
          unfold Participates at hPart; split at hPart
          · rw [hPart] at hM ⊢; exact ih hM
          · cases act with
            | respond _ x => exact x.elim
            | stop _ | receive _ _ => obtain ⟨_, hE⟩ := hPart; rw [hE] at hM ⊢; exact ih hM
            | send _ _ =>
              obtain ⟨_, _, rest, hEqO, hE⟩ := hPart; rw [hE] at hM ⊢
              exact ih (by rw [hEqO]; exact List.mem_cons_of_mem _ hM)
            | invoke _ x =>
              cases x; obtain ⟨_, hE⟩ := hPart; rw [hE] at hM ⊢
              unfold wakeInput at hM ⊢
              cases hStp : (r.stateAt k' (.inl (W.source p))).stopped
              · simp only [hStp, Bool.false_eq_true, ↓reduceIte] at hM ⊢
                unfold wake at hM ⊢
                by_cases hAs : (r.stateAt k' (.inl (W.source p))).phase = .asleep
                · simp only [hAs, ↓reduceIte] at hM ⊢
                  cases hLst : least W.weight (W.incident (W.source p)) with
                  | none =>
                    rw [hLst] at hM; dsimp only at hM ⊢; exact ih hM
                  | some q0 =>
                    rw [hLst] at hM; dsimp only at hM ⊢
                    simp only [emit, select, List.mem_append, List.mem_singleton] at hM
                    rcases hM with hOld | hEq
                    · have hZ := coreless_level_invariant.stateAt run k' (W.source p)
                        (sleeping_core_invariant.stateAt run k' (W.source p) hAs)
                      have hLe0 := ih hOld
                      simp only [emit, select]; omega
                    · cases (Prod.mk.inj hEq).2
                · simp only [hAs, ↓reduceIte] at hM ⊢; exact ih hM
              · simp only [hStp, ↓reduceIte] at hM ⊢; exact ih hM
            | internal j x =>
              cases x; obtain ⟨hEqJ, _, _, hNe, hOutE, hE⟩ := hPart; subst j
              obtain ⟨⟨q, pkt⟩, tl, hInbK⟩ := List.exists_cons_of_ne_nil hNe
              rw [hE] at hM ⊢; unfold handle at hM ⊢; rw [hInbK] at hM ⊢; dsimp only at hM ⊢
              let s0 : State Port := {r.stateAt k' (.inl (W.source p)) with inbox := tl}
              have hs0Out : s0.outbox = [] := hOutE
              have hWkNoTest : ∀ p' l' f', (p', Packet.test l' f') ∉ (wake (W.incident (W.source p)) W.weight s0).outbox := by
                intro p' l' f' hMt; unfold wake at hMt
                by_cases hAs : s0.phase = .asleep
                · simp only [hAs, ↓reduceIte] at hMt
                  cases hL : least W.weight (W.incident (W.source p)) with
                  | none => rw [hL] at hMt; simp [hs0Out] at hMt
                  | some _ => rw [hL] at hMt; simp [emit, select, hs0Out] at hMt
                · simp only [hAs, ↓reduceIte] at hMt; simp [hs0Out] at hMt
              have hRelNoTest : ∀ st : State Port, (∀ p' l' f', (p', Packet.test l' f') ∉ st.outbox) →
                  ∀ p' l' f', (p', Packet.test l' f') ∉ (relayReport st).outbox := by
                intro st hNo p' l' f' hMt; unfold relayReport at hMt; split_ifs at hMt
                · cases hP : st.parent with
                  | none => rw [hP] at hMt; exact hNo _ _ _ hMt
                  | some _ =>
                    rw [hP] at hMt; simp only [emit, List.mem_append, List.mem_singleton] at hMt
                    rcases hMt with hO | hEq
                    · exact hNo _ _ _ hO
                    · cases (Prod.mk.inj hEq).2
                · exact hNo _ _ _ hMt
              have hPrTest : ∀ st : State Port, (∀ p' l' f', (p', Packet.test l' f') ∉ st.outbox) →
                  (p, Packet.test lt ft) ∈ (probe (W.incident (W.source p)) W.weight st).outbox →
                  lt = st.level ∧ (probe (W.incident (W.source p)) W.weight st).level = st.level := by
                intro st hNo hMt; unfold probe at hMt ⊢
                cases hL : least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident (W.source p))) with
                | none =>
                  rw [hL] at hMt; exact (hRelNoTest {st with testing := none} hNo _ _ _ hMt).elim
                | some q0 =>
                  rw [hL] at hMt; simp only [emit, List.mem_append, List.mem_singleton] at hMt
                  rcases hMt with hO | hEq
                  · exact (hNo _ _ _ hO).elim
                  · exact ⟨(Packet.test.inj (Prod.mk.inj hEq).2).1, by simp [emit]⟩
              have hFolNoTest : ∀ st : State Port, (∀ p' l' f', (p', Packet.test l' f') ∉ st.outbox) →
                  ∀ p' l' f', (p', Packet.test l' f') ∉ (followBest st).outbox := by
                intro st hNo p' l' f' hMt; unfold followBest at hMt
                cases hB : st.bestHop with
                | none => rw [hB] at hMt; exact hNo _ _ _ hMt
                | some b =>
                  rw [hB] at hMt; dsimp only at hMt; split_ifs at hMt <;>
                  · simp only [emit, select, List.mem_append, List.mem_singleton] at hMt
                    rcases hMt with hO | hEq
                    · exact hNo _ _ _ hO
                    · cases (Prod.mk.inj hEq).2
              cases pkt with
              | connect kc =>
                exfalso; unfold dispatch receiveConnect at hM; dsimp only at hM
                by_cases h1 : kc < (wake (W.incident (W.source p)) W.weight s0).level
                · rw [ite_eq_left h1] at hM
                  cases hC : (wake (W.incident (W.source p)) W.weight s0).core with
                  | none => rw [hC] at hM; exact hWkNoTest _ _ _ hM
                  | some _ =>
                    rw [hC] at hM; dsimp only at hM; split_ifs at hM <;>
                    · simp only [emit, select, List.mem_append, List.mem_singleton] at hM
                      rcases hM with hO | hEq
                      · exact hWkNoTest _ _ _ hO
                      · cases (Prod.mk.inj hEq).2
                · rw [ite_eq_right h1] at hM
                  by_cases h2 : (wake (W.incident (W.source p)) W.weight s0).status q = .basic
                  · rw [ite_eq_left h2] at hM; exact hWkNoTest _ _ _ hM
                  · rw [ite_eq_right h2] at hM
                    simp only [emit, List.mem_append, List.mem_singleton] at hM
                    rcases hM with hO | hEq
                    · exact hWkNoTest _ _ _ hO
                    · cases (Prod.mk.inj hEq).2
              | initiate li fi md =>
                unfold dispatch receiveInitiate at hM ⊢; dsimp only at hM ⊢
                cases md with
                | searching =>
                  simp only [↓reduceIte] at hM ⊢
                  have hNoMap : ∀ p' l' f', (p', Packet.test l' f') ∉
                      s0.outbox ++ (List.filter (fun e => e != q && s0.status e == Status.branch) (W.incident (W.source p))).map
                        (fun e => (e, Packet.initiate li fi .searching)) := by
                    intro p' l' f' hMt
                    simp only [hs0Out, List.nil_append, List.mem_map] at hMt
                    rcases hMt with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).2
                  obtain ⟨h1, h2⟩ := hPrTest _ hNoMap hM
                  rw [h2]; exact h1.le
                | settled =>
                  exfalso; simp only [reduceCtorEq, ↓reduceIte] at hM
                  rw [hs0Out, List.nil_append, List.mem_map] at hM
                  rcases hM with ⟨_, _, hEq⟩; cases (Prod.mk.inj hEq).2
              | test lt' ft' =>
                unfold dispatch receiveTest at hM ⊢; dsimp only at hM ⊢
                split_ifs at hM ⊢
                · exact (hWkNoTest _ _ _ hM).elim
                · exfalso; simp only [emit, List.mem_append, List.mem_singleton] at hM
                  rcases hM with hO | hEq
                  · exact hWkNoTest _ _ _ hO
                  · cases (Prod.mk.inj hEq).2
                · have hNoRej : ∀ p' l' f', (p', Packet.test l' f') ∉
                      (rejectBasic (wake (W.incident (W.source p)) W.weight s0) q).outbox := by
                    intro p' l' f' hMt; unfold rejectBasic at hMt; split_ifs at hMt <;> exact hWkNoTest _ _ _ hMt
                  obtain ⟨h1, h2⟩ := hPrTest _ hNoRej hM
                  rw [h2]; exact h1.le
                · exfalso; simp only [emit, List.mem_append, List.mem_singleton] at hM
                  rcases hM with hO | hEq
                  · unfold rejectBasic at hO; split_ifs at hO <;> exact hWkNoTest _ _ _ hO
                  · cases (Prod.mk.inj hEq).2
              | accept =>
                exfalso; unfold dispatch at hM; dsimp only at hM
                exact hRelNoTest _ (by intro p' l' f' hMt; unfold updateBest at hMt; split_ifs at hMt <;> (rw [hs0Out] at hMt; cases hMt)) _ _ _ hM
              | reject =>
                unfold dispatch at hM ⊢; dsimp only at hM ⊢
                have hNoRej : ∀ p' l' f', (p', Packet.test l' f') ∉ (rejectBasic s0 q).outbox := by
                  intro p' l' f' hMt; unfold rejectBasic at hMt; split_ifs at hMt <;> (rw [hs0Out] at hMt; cases hMt)
                obtain ⟨h1, h2⟩ := hPrTest _ hNoRej hM
                rw [h2]; exact h1.le
              | report w =>
                exfalso; unfold dispatch receiveReport at hM; dsimp only at hM
                split_ifs at hM
                · exact hRelNoTest _ (by intro p' l' f' hMt; unfold updateBest at hMt; split_ifs at hMt <;> (rw [hs0Out] at hMt; cases hMt)) _ _ _ hM
                · rw [show (defer s0 q (Packet.report w)).outbox = [] from hs0Out] at hM; cases hM
                · exact hFolNoTest _ (by intro p' l' f' hMt; rw [hs0Out] at hMt; cases hMt) _ _ _ hM
                · change (p, Packet.test lt ft) ∈ s0.outbox at hM; rw [hs0Out] at hM; cases hM
                · change (p, Packet.test lt ft) ∈ s0.outbox at hM; rw [hs0Out] at hM; cases hM
              | changeRoot =>
                exfalso; unfold dispatch at hM
                exact hFolNoTest _ (by intro p' l' f' hMt; rw [hs0Out] at hMt; cases hMt) _ _ _ hM
    exact hOutLe n hMemOut

/-- **Sub-phase 2 (Timed Probe Clearing)**: from an awake cut `m1` where
`∀ y, l ≤ level(m1, y)` (`0 < l`) and `completedLevels W r m1 x = l`, within
`(4 * Fintype.card Port + 4) • StaticHopCap` of `m1`, either
`(CompletedJoinGraph W r m2).Preconnected`, or `l + 1 ≤ completedLevels W r m2 x`,
or `(r.stateAt m2 (.inl x)).testing = none`. -/
theorem ghs_timed_probe_clears_global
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
    {m1 l : Nat} (hlPos : 0 < l) (x : Node)
    (hAllLe : ∀ y, l ≤ (r.stateAt m1 (.inl y)).level)
    (hCompX : completedLevels W r m1 x = l) :
    ∃ m2 ≥ m1, time m2 ≤ time m1 + (4 * Fintype.card Port + 4) •
        StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m2).Preconnected ∨
        l + 1 ≤ completedLevels W r m2 x ∨
        (r.stateAt m2 (.inl x)).testing = none) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have hHop0 : 0 ≤ Δ := zero_le
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b : Nat} (z : Node), a ≤ b →
      (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ k _ ih => exact ih.trans (hNoDrop k z)
  have hAwakeFrom : ∀ z k, m1 ≤ k → (r.stateAt k (.inl z)).phase ≠ .asleep := by
    intro z k hk hAs
    have hZ := coreless_level_invariant.stateAt run k z
      (sleeping_core_invariant.stateAt run k z hAs)
    have hLe := (hAllLe z).trans (hNoDropMono z hk)
    omega
  -- Measure: `2 * basicCount k + nonBasicTestBit k`, bounded by `2 * Fintype.card Port + 1`.
  let basicCount (k : Nat) : Nat :=
    ((W.incident x).filter (fun e => (r.stateAt k (.inl x)).status e == .basic)).length
  let nonBasicBit (k : Nat) : Nat :=
    match (r.stateAt k (.inl x)).testing with
    | none => 0
    | some p => if (r.stateAt k (.inl x)).status p = .basic then 0 else 1
  let meas (k : Nat) : Nat := 2 * basicCount k + nonBasicBit k
  have hBasicMono : ∀ {a b : Nat}, a ≤ b → basicCount b ≤ basicCount a := by
    intro a b hab
    have hSub : ∀ l0 : List Port,
        (l0.filter (fun e => (r.stateAt b (.inl x)).status e == .basic)).length ≤
        (l0.filter (fun e => (r.stateAt a (.inl x)).status e == .basic)).length := by
      intro l0
      induction l0 with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.filter_cons]
        cases hB : ((r.stateAt b (.inl x)).status hd == .basic)
        · simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · exact ih.trans (Nat.le_succ _)
          · exact ih
        · have hEqB : (r.stateAt b (.inl x)).status hd = .basic := beq_iff_eq.mp hB
          have hEqA : (r.stateAt a (.inl x)).status hd = .basic := by
            by_contra hNb; exact non_basic_persists_cc run hab hNb hEqB
          simp [hEqA, ih]
    exact hSub (W.incident x)
  have hBasicStrict : ∀ {a b : Nat} {p : Port}, a ≤ b →
      p ∈ W.incident x →
      (r.stateAt a (.inl x)).status p = .basic →
      (r.stateAt b (.inl x)).status p ≠ .basic →
      basicCount b < basicCount a := by
    intro a b p hab hMem hBasA hNbB
    have hDrop : ∀ l0 : List Port, p ∈ l0 →
        (l0.filter (fun e => (r.stateAt b (.inl x)).status e == .basic)).length <
        (l0.filter (fun e => (r.stateAt a (.inl x)).status e == .basic)).length := by
      intro l0 hpIn
      induction l0 with
      | nil => cases hpIn
      | cons hd tl ih =>
        simp only [List.filter_cons]
        rcases List.mem_cons.mp hpIn with rfl | hInTl
        · have hF : ((r.stateAt b (.inl x)).status p == .basic) = false := beq_eq_false_iff_ne.mpr hNbB
          have hT : ((r.stateAt a (.inl x)).status p == .basic) = true := beq_iff_eq.mpr hBasA
          simp only [hF, hT, Bool.false_eq_true, ↓reduceIte, List.length_cons]
          have hTlLe : (tl.filter (fun e => (r.stateAt b (.inl x)).status e == .basic)).length ≤
              (tl.filter (fun e => (r.stateAt a (.inl x)).status e == .basic)).length := by
            clear hpIn ih; induction tl with
            | nil => simp
            | cons q qs ihs =>
              simp only [List.filter_cons]
              cases hBq : ((r.stateAt b (.inl x)).status q == .basic)
              · simp only [Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · exact ihs.trans (Nat.le_succ _)
                · exact ihs
              · have hEqBq : (r.stateAt b (.inl x)).status q = .basic := beq_iff_eq.mp hBq
                have hEqAq : (r.stateAt a (.inl x)).status q = .basic := by
                  by_contra hNb; exact non_basic_persists_cc run hab hNb hEqBq
                simp [hEqAq, ihs]
          omega
        · have hLtTl := ih hInTl
          cases hBh : ((r.stateAt b (.inl x)).status hd == .basic)
          · simp only [Bool.false_eq_true, ↓reduceIte]
            split_ifs
            · simp only [List.length_cons]; omega
            · exact hLtTl
          · have hEqBh : (r.stateAt b (.inl x)).status hd = .basic := beq_iff_eq.mp hBh
            have hEqAh : (r.stateAt a (.inl x)).status hd = .basic := by
              by_contra hNb; exact non_basic_persists_cc run hab hNb hEqBh
            simp only [hEqAh, beq_self_eq_true, ↓reduceIte, List.length_cons]; omega
    exact hDrop (W.incident x) hMem
  have hBitLeOne : ∀ k, nonBasicBit k ≤ 1 := by
    intro k; dsimp only [nonBasicBit]
    cases (r.stateAt k (.inl x)).testing with
    | none => exact Nat.zero_le 1
    | some _ => dsimp only; split_ifs <;> omega
  have hMeasLe : ∀ k, meas k ≤ 2 * Fintype.card Port + 1 := by
    intro k
    have hB : basicCount k ≤ Fintype.card Port := by
      have h1 : basicCount k ≤ (W.incident x).length := List.length_filter_le _ _
      have h2 : (W.incident x).length ≤ Fintype.card Port :=
        (W.incident_nodup x).length_le_card
      omega
    have hBit := hBitLeOne k
    dsimp only [meas]; omega
  -- Helper: when `x` handles `.reject` (or crossed `.test` with matching `core`) on `p` while `testing = some p`,
  -- either `testing` becomes `none` at `j + 1`, OR `meas (j + 1) < meas t`!
  have hRejectOrProbeDrops : ∀ {t j : Nat} {p : Port}, t ≤ j →
      (r.stateAt t (.inl x)).testing = some p →
      (r.stateAt j (.inl x)).testing = some p →
      (r.stateAt (j + 1) (.inl x)) =
        probe (W.incident x) W.weight (rejectBasic {r.stateAt j (.inl x) with inbox := (r.stateAt j (.inl x)).inbox.tail} p) →
      (r.stateAt (j + 1) (.inl x)).testing = none ∨ meas (j + 1) < meas t := by
    intro t j p htj hTt hTj hPostEq
    have hSrcP : W.source p = x := test_slot_owner_invariant.stateAt run j x p hTj
    have hMemP : p ∈ W.incident x := (W.incident_exact x p).mpr hSrcP
    have hBasM : basicCount (j + 1) ≤ basicCount t := hBasicMono (htj.trans (Nat.le_succ j))
    by_cases hBasT : (r.stateAt t (.inl x)).status p = .basic
    · -- At `j + 1`, `p` is non-basic (either already non-basic at `j` or `rejectBasic` set it to `.rejected`)!
      have hNbJ1 : (r.stateAt (j + 1) (.inl x)).status p ≠ .basic := by
        rw [hPostEq]
        have hRelS : ∀ st : State Port, st.status p ≠ .basic → (relayReport st).status p ≠ .basic := by
          intro st hS; unfold relayReport; split_ifs
          · cases st.parent <;> simp [emit, hS]
          · exact hS
        have hPrS : ∀ st : State Port, st.status p ≠ .basic → (probe (W.incident x) W.weight st).status p ≠ .basic := by
          intro st hS; unfold probe
          cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident x)) with
          | none => exact hRelS {st with testing := none} hS
          | some _ => simp [emit, hS]
        apply hPrS
        unfold rejectBasic; split_ifs with hB
        · simp
        · exact hB
      have hLtB : basicCount (j + 1) < basicCount t := hBasicStrict (htj.trans (Nat.le_succ j)) hMemP hBasT hNbJ1
      have hBitLe := hBitLeOne (j + 1)
      right; dsimp only [meas]; omega
    · -- At `t`, `status(t, x, p) ≠ .basic`, so `nonBasicBit t = 1`!
      have hBitT : nonBasicBit t = 1 := by simp [nonBasicBit, hTt, hBasT]
      let st0 := rejectBasic {r.stateAt j (.inl x) with inbox := (r.stateAt j (.inl x)).inbox.tail} p
      cases hLst : least W.weight (List.filter (fun e => st0.status e == Status.basic) (W.incident x)) with
      | none =>
        left; rw [hPostEq]; unfold probe; rw [hLst]
        unfold relayReport; split_ifs
        · cases st0.parent <;> simp [emit]
        · rfl
      | some p' =>
        right
        have hMemF := (least_spec W.weight hLst).1
        have hBasP' : st0.status p' = .basic := beq_iff_eq.mp (List.mem_filter.mp hMemF).2
        have hTj1 : (r.stateAt (j + 1) (.inl x)).testing = some p' := by
          rw [hPostEq]; unfold probe; rw [hLst]; simp [emit]
        have hStP' : (r.stateAt (j + 1) (.inl x)).status p' = .basic := by
          rw [hPostEq]; unfold probe; rw [hLst]; exact hBasP'
        have hBitJ1 : nonBasicBit (j + 1) = 0 := by simp [nonBasicBit, hTj1, hStP']
        dsimp only [meas]; omega
  -- Helper: if `testing` changes from `some p` between `t` and `k`, then either `l + 1 ≤ completedLevels W r k x`,
  -- or there is `t' ∈ [t, k]` with `testing(t', x) = none ∨ meas t' < meas t`!
  have hTestingChangeProgress : ∀ {t k : Nat} {p : Port}, m1 ≤ t → t ≤ k →
      completedLevels W r t x = l →
      (r.stateAt t (.inl x)).testing = some p →
      (r.stateAt k (.inl x)).testing ≠ some p →
      l + 1 ≤ completedLevels W r k x ∨
        ∃ t', t ≤ t' ∧ t' ≤ k ∧ ((r.stateAt t' (.inl x)).testing = none ∨ meas t' < meas t) := by
    intro t k p hm1t htk hCompT hTt hTkNe
    have hEx : ∃ j, t ≤ j ∧ (r.stateAt j (.inl x)).testing ≠ some p := ⟨k, htk, hTkNe⟩
    let j1 := Nat.find hEx
    have hj1Spec := Nat.find_spec hEx
    have hj1LeK : j1 ≤ k := Nat.find_min' hEx ⟨htk, hTkNe⟩
    have hj1GtT : t < j1 := by
      have hNe : j1 ≠ t := fun hEq => (show (r.stateAt j1 (.inl x)).testing ≠ some p from hj1Spec.2) (by rw [hEq]; exact hTt)
      have hGe : t ≤ j1 := hj1Spec.1; omega
    let j := j1 - 1
    have hjSucc : j + 1 = j1 := Nat.sub_add_cancel (by omega)
    have htj : t ≤ j := by omega
    have hTj : (r.stateAt j (.inl x)).testing = some p :=
      Classical.byContradiction (fun hNe => Nat.find_min hEx (by omega : j < j1) ⟨htj, hNe⟩)
    have hTj1Ne : (r.stateAt (j + 1) (.inl x)).testing ≠ some p := hjSucc ▸ hj1Spec.2
    cases hEv : r.events.get? j with
    | none =>
      have hEq : r.stateAt (j + 1) = r.stateAt j := by simp [Path.stateAt, hEv]
      exact (hTj1Ne (hEq ▸ hTj)).elim
    | some ev =>
      rcases ev with ⟨act, u⟩
      have hPost : r.stateAt (j + 1) = u := by simp only [Path.stateAt, hEv]
      have hPart := (run.2 j act u hEv).2 (.inl x)
      unfold Participates at hPart; split at hPart
      · exact (hTj1Ne (by rw [hPost, hPart]; exact hTj)).elim
      · cases act with
        | respond _ v => exact v.elim
        | stop _ | receive _ _ => obtain ⟨_, hE⟩ := hPart; exact (hTj1Ne (by rw [hPost, hE]; exact hTj)).elim
        | send _ _ => obtain ⟨_, _, _, _, hE⟩ := hPart; exact (hTj1Ne (by rw [hPost, hE]; exact hTj)).elim
        | invoke _ v =>
          cases v; obtain ⟨_, hE⟩ := hPart
          have hAwJ := hAwakeFrom x j (hm1t.trans htj)
          exfalso; apply hTj1Ne; rw [hPost, hE]; unfold wakeInput
          cases (r.stateAt j (.inl x)).stopped
          · simp only [Bool.false_eq_true, ↓reduceIte]; unfold wake; simp only [hAwJ, ↓reduceIte]; exact hTj
          · simp only [↓reduceIte]; exact hTj
        | internal i' v =>
          cases v; obtain ⟨hEqI, _, _, hNe, _, hE⟩ := hPart; subst i'
          cases hInb : (r.stateAt j (.inl x)).inbox with
          | nil => exact (hNe hInb).elim
          | cons hd tl =>
            rcases hd with ⟨q, pkt⟩
            have hEff := service_head_effect run.2 hEv hInb
            let s0 : State Port := {r.stateAt j (.inl x) with inbox := tl}
            have hAwJ := hAwakeFrom x j (hm1t.trans htj)
            have hWk0 : wake (W.incident x) W.weight s0 = s0 := by unfold wake; simp [s0, hAwJ]
            have hRelKeep : ∀ st : State Port, st.testing = some p → (relayReport st).testing = some p := by
              intro st hT; unfold relayReport; split_ifs with h0
              · cases h0.2.symm.trans hT
              · exact hT
            have hFolKeep : ∀ st : State Port, st.testing = some p → (followBest st).testing = some p := by
              intro st hT; unfold followBest; cases st.bestHop with
              | none => exact hT
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hT]
            cases pkt with
            | initiate li fi md =>
              left
              have hStrict := wave_boundary_strict_install_global run minimum distinct onePort j x q li fi md tl u hEv hInb
              have hLevJ : l ≤ (r.stateAt j (.inl x)).level := (hAllLe x).trans (hNoDropMono x (hm1t.trans htj))
              have hUp := (hCert (j + 1)).ext.boundary.upper x
              have hMonoC := completedLevels_mono (r := r) W (hjSucc ▸ hj1LeK) x
              omega
            | connect kc =>
              exfalso; apply hTj1Ne; rw [hPost, hEff]
              change (dispatch (W.incident x) W.weight s0 q (.connect kc)).testing = some p
              unfold dispatch receiveConnect; dsimp only; rw [hWk0]
              by_cases h1 : kc < s0.level
              · rw [ite_eq_left h1]; cases s0.core with
                | none => exact hTj
                | some _ => dsimp only; split_ifs <;> exact hTj
              · rw [ite_eq_right h1]; by_cases h2 : s0.status q = .basic
                · rw [ite_eq_left h2]; exact hTj
                · rw [ite_eq_right h2]; exact hTj
            | report w =>
              exfalso; apply hTj1Ne; rw [hPost, hEff]
              change (dispatch (W.incident x) W.weight s0 q (.report w)).testing = some p
              unfold dispatch receiveReport; dsimp only; split_ifs
              · exact hRelKeep _ (by unfold updateBest; split_ifs <;> exact hTj)
              · exact hTj
              · exact hFolKeep _ hTj
              · exact hTj
              · exact hTj
            | changeRoot =>
              exfalso; apply hTj1Ne; rw [hPost, hEff]
              change (dispatch (W.incident x) W.weight s0 q .changeRoot).testing = some p
              unfold dispatch; exact hFolKeep _ hTj
            | accept =>
              right; refine ⟨j + 1, htj.trans (Nat.le_succ j), hjSucc ▸ hj1LeK, Or.inl ?_⟩
              rw [hPost, hEff]; change (dispatch (W.incident x) W.weight s0 q .accept).testing = none
              unfold dispatch; dsimp only
              have hRelT : ∀ st : State Port, st.testing = none → (relayReport st).testing = none := by
                intro st hT; unfold relayReport; split_ifs
                · cases st.parent <;> simp [emit, hT]
                · exact hT
              exact hRelT _ (by unfold updateBest; split_ifs <;> rfl)
            | reject =>
              -- `q = p` (by `ProbeMessageInvariant`: `probeMessages j q ≥ 1` since `.reject` is in `x`'s inbox on `q`!)
              have hSrcP : W.source p = x := test_slot_owner_invariant.stateAt run j x p hTj
              have hQeqP : q = p := by
                have hInvQ := (hCert j).ext.boundary.counts q
                have hInbQ : Packet.reject ∈ pendingOn W.toLinks (r.stateAt j) (W.reverse q) := by
                  unfold pendingOn; simp only [List.mem_append]; left; left
                  rw [W.target_reverse, W.reverse_reverse]
                  have hOcc0 := inbox_occurrences_erase W.toLinks run x j
                  rw [hInb] at hOcc0
                  cases hL0 : inboxOccurrences W.toLinks r x j with
                  | nil => rw [hL0] at hOcc0; simp at hOcc0
                  | cons hd0 tl0 =>
                    rw [hL0] at hOcc0
                    rcases hd0 with ⟨d0, q0, m0⟩
                    have hQ0 : q0 = q := (Prod.mk.inj (List.cons.inj hOcc0).1).1
                    subst hQ0
                    obtain ⟨_, _, _, hTgt0⟩ := inbox_occurrence_label_is_delivery W.toLinks (by rw [hL0]; exact List.mem_cons_self ..)
                    rw [W.target_reverse] at hTgt0
                    rw [hTgt0, hInb]; exact mem_portPayloads_iff.mpr (List.mem_cons_self ..)
                have hPosRep : 0 < countOn W.toLinks (r.stateAt j) (W.reverse q) testReply :=
                  List.countP_pos_iff.mpr ⟨Packet.reject, hInbQ, rfl⟩
                have hPosPM : 0 < probeMessages W.toLinks (r.stateAt j) q := by
                  unfold probeMessages; omega
                rw [hInvQ] at hPosPM
                by_cases hEq : (r.stateAt j (.inl (W.source q))).testing = some q
                · have hSrcQ : W.source q = x := by
                    have hOcc0 := inbox_occurrences_erase W.toLinks run x j
                    rw [hInb] at hOcc0
                    cases hL0 : inboxOccurrences W.toLinks r x j with
                    | nil => rw [hL0] at hOcc0; simp at hOcc0
                    | cons hd0 tl0 =>
                      rw [hL0] at hOcc0
                      rcases hd0 with ⟨d0, q0, m0⟩
                      have hQ0 : q0 = q := (Prod.mk.inj (List.cons.inj hOcc0).1).1
                      subst hQ0
                      obtain ⟨_, _, _, hTgt0⟩ := inbox_occurrence_label_is_delivery W.toLinks (by rw [hL0]; exact List.mem_cons_self ..)
                      rwa [W.target_reverse] at hTgt0
                  rw [hSrcQ, hTj] at hEq; exact Option.some.inj hEq.symm
                · rw [ite_eq_right hEq] at hPosPM; omega
              subst q
              have hEqPr : r.stateAt (j + 1) (.inl x) =
                  probe (W.incident x) W.weight (rejectBasic {r.stateAt j (.inl x) with inbox := (r.stateAt j (.inl x)).inbox.tail} p) := by
                rw [hPost, hEff, hInb]; rfl
              right; exact ⟨j + 1, htj.trans (Nat.le_succ j), hjSucc ▸ hj1LeK,
                hRejectOrProbeDrops htj hTt hTj hEqPr⟩
            | test lt' ft' =>
              -- Only `s0.testing = some q` (so `q = p`!) can change `testing` in `receiveTest`!
              have hQeqP : q = p ∧ ¬ lt' > s0.level ∧ ft' = s0.core := by
                by_contra hNot
                apply hTj1Ne; rw [hPost, hEff]
                change (dispatch (W.incident x) W.weight s0 q (.test lt' ft')).testing = some p
                unfold dispatch receiveTest; dsimp only; rw [hWk0]
                by_cases h1 : lt' > s0.level
                · rw [ite_eq_left h1]; exact hTj
                · rw [ite_eq_right h1]
                  by_cases h2 : ft' ≠ s0.core
                  · rw [ite_eq_left h2]; exact hTj
                  · rw [ite_eq_right h2]
                    have hNeT : s0.testing ≠ some q := by
                      intro hEq; rw [show s0.testing = some p from hTj] at hEq
                      exact hNot ⟨(Option.some.inj hEq).symm, h1, not_not.mp h2⟩
                    rw [ite_eq_right hNeT]; simp [emit, rejectBasic]; split_ifs <;> exact hTj
              obtain ⟨rfl, hNotGt', hCoreEq'⟩ := hQeqP
              have hEqPr : r.stateAt (j + 1) (.inl x) =
                  probe (W.incident x) W.weight (rejectBasic {r.stateAt j (.inl x) with inbox := (r.stateAt j (.inl x)).inbox.tail} q) := by
                rw [hPost, hEff, hInb]
                change dispatch (W.incident x) W.weight s0 q (.test lt' ft') = _
                unfold dispatch receiveTest; dsimp only
                rw [hWk0, ite_eq_right hNotGt', ite_eq_right (not_not.mpr hCoreEq'), ite_eq_left hTj]
                rfl
              right; exact ⟨j + 1, htj.trans (Nat.le_succ j), hjSucc ▸ hj1LeK,
                hRejectOrProbeDrops htj hTt hTj hEqPr⟩
  -- Helper: when `x` handles `(p, .test lt' ft')` at `j2` with `testing(j2, x) = some p`, `status(j2, W.target p, W.reverse p) = .rejected`,
  -- and `¬ lt' > level(j2, x)`, `ProbeMessageInvariant` at `j2 + 1` forces `ft' = core(j2, x)`.
  have hCrossTestCoreEq : ∀ {j2 : Nat} {p : Port} {lt' : Nat} {ft' : Option Nat} {v2 : Config Node Port} {tl2 : List (Port × Packet)},
      m1 ≤ j2 →
      W.source p = x →
      (r.stateAt j2 (.inl x)).testing = some p →
      (r.stateAt j2 (.inl (W.target p))).status (W.reverse p) = .rejected →
      r.events.get? j2 = some (.internal x (), v2) →
      (r.stateAt j2 (.inl x)).inbox = (p, .test lt' ft') :: tl2 →
      ¬ lt' > (r.stateAt j2 (.inl x)).level →
      ft' = (r.stateAt j2 (.inl x)).core := by
    intro j2 p lt' ft' v2 tl2 hm1j2 hSrcP hTj2 hRejY hEv2 hHd2 hNotGt2
    by_contra hNeC
    have hAw2 := hAwakeFrom x j2 hm1j2
    have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
    have hEff2 := service_head_effect run.2 hEv2 hHd2
    let s2 : State Port := {r.stateAt j2 (.inl x) with inbox := tl2}
    have hWk2 : wake (W.incident x) W.weight s2 = s2 := by unfold wake; simp [s2, hAw2]
    have hPostX : r.stateAt (j2 + 1) (.inl x) = emit s2 p .accept := by
      rw [hPost2, hEff2]
      change dispatch (W.incident x) W.weight s2 p (.test lt' ft') = emit s2 p .accept
      unfold dispatch receiveTest; dsimp only
      rw [hWk2, ite_eq_right hNotGt2, ite_eq_left hNeC]
    have hNeXY : W.target p ≠ x := by
      have hAdj : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff _ _).mpr ⟨p, rfl, rfl⟩
      rw [hSrcP] at hAdj; exact (W.graph.ne_of_adj hAdj).symm
    have hPostY : r.stateAt (j2 + 1) (.inl (W.target p)) = r.stateAt j2 (.inl (W.target p)) := by
      rw [hPost2]
      have hP := (run.2 j2 (.internal x ()) v2 hEv2).2 (.inl (W.target p))
      unfold Participates at hP; split at hP
      · exact hP
      · exact (hNeXY hP.1.symm).elim
    have hPostW : ∀ q : Port, wirePackets (r.stateAt (j2 + 1)) q = wirePackets (r.stateAt j2) q := by
      intro q; rw [hPost2]
      have hP := (run.2 j2 (.internal x ()) v2 hEv2).2 (.inr q)
      unfold Participates at hP; split at hP
      · exact hP
      · exfalso; simp [PointToPoint.family, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] at hP
    have hInvJ2 : probeMessages W.toLinks (r.stateAt j2) p = 1 := by
      have h := (hCert j2).ext.boundary.counts p; rw [hSrcP, hTj2] at h; simpa using h
    have hInvJ21 : probeMessages W.toLinks (r.stateAt (j2 + 1)) p = 1 := by
      have h := (hCert (j2 + 1)).ext.boundary.counts p
      have hTj21 : (r.stateAt (j2 + 1) (.inl x)).testing = some p := by rw [hPostX]; exact hTj2
      rw [hSrcP, hTj21] at h; simpa using h
    have hCount1 : countOn W.toLinks (r.stateAt (j2 + 1)) p testPacket =
        countOn W.toLinks (r.stateAt j2) p testPacket := by
      unfold countOn pendingOn
      rw [hSrcP, hPostX, hPostY, hPostW p]
      have hOutP : portPayloads p (emit s2 p .accept).outbox = portPayloads p (r.stateAt j2 (.inl x)).outbox ++ [.accept] := by
        unfold emit; rw [portPayloads_append, portPayloads_cons_self]; simp [s2, portPayloads]
      rw [hOutP]; simp [List.countP_append, testPacket]
    have hCount2 : countOn W.toLinks (r.stateAt (j2 + 1)) (W.reverse p) testReply =
        countOn W.toLinks (r.stateAt j2) (W.reverse p) testReply := by
      unfold countOn pendingOn
      rw [W.source_reverse, W.target_reverse, W.reverse_reverse, hSrcP, hPostX, hPostY, hPostW (W.reverse p)]
      have hInbP : portPayloads p (r.stateAt j2 (.inl x)).inbox = Packet.test lt' ft' :: portPayloads p (emit s2 p .accept).inbox := by
        rw [hHd2, portPayloads_cons_self]; rfl
      rw [hInbP]; simp [List.countP_append, testReply]
    have hCount3 : countOn W.toLinks (r.stateAt (j2 + 1)) (W.reverse p) testPacket + 1 =
        countOn W.toLinks (r.stateAt j2) (W.reverse p) testPacket := by
      unfold countOn pendingOn
      rw [W.source_reverse, W.target_reverse, W.reverse_reverse, hSrcP, hPostX, hPostY, hPostW (W.reverse p)]
      have hInbP : portPayloads p (r.stateAt j2 (.inl x)).inbox = Packet.test lt' ft' :: portPayloads p (emit s2 p .accept).inbox := by
        rw [hHd2, portPayloads_cons_self]; rfl
      rw [hInbP]; simp only [List.countP_append, List.countP_cons, testPacket, ite_true]; omega
    unfold probeMessages at hInvJ2 hInvJ21
    have hStX : (r.stateAt (j2 + 1) (.inl (W.source p))).status p = (r.stateAt j2 (.inl (W.source p))).status p := by
      rw [hSrcP, hPostX]; rfl
    have hStY : (r.stateAt (j2 + 1) (.inl (W.target p))).status (W.reverse p) = .rejected := by
      rw [hPostY]; exact hRejY
    rw [hStX, hStY, hCount1, hCount2] at hInvJ21
    rw [hRejY] at hInvJ2
    simp only [↓reduceIte] at hInvJ21 hInvJ2
    omega
  -- Helper: handle a pending reply or crossed-test at step `t0 ≥ t` when `testing(t0, x) = some p`
  -- and `countOn (r.stateAt t0) p testPacket = 0`!
  have hResolveFromNonTestOut : ∀ {t t0 : Nat} {p : Port}, m1 ≤ t → t ≤ t0 →
      completedLevels W r t x = l →
      completedLevels W r t0 x = l →
      (r.stateAt t (.inl x)).testing = some p →
      (r.stateAt t0 (.inl x)).testing = some p →
      (0 < countOn W.toLinks (r.stateAt t0) (W.reverse p) testReply ∨
       ((r.stateAt t0 (.inl (W.target p))).status (W.reverse p) = .rejected ∧
         0 < countOn W.toLinks (r.stateAt t0) (W.reverse p) testPacket)) →
      ∃ t' ≥ t, time t' ≤ time t0 + Δ ∧
        ((CompletedJoinGraph W r t').Preconnected ∨
          l + 1 ≤ completedLevels W r t' x ∨
          (r.stateAt t' (.inl x)).testing = none ∨
          meas t' < meas t) := by
    intro t t0 p hm1t htt0 hCompT hCompT0 hTt hTt0 hCase23
    have hSrcP : W.source p = x := test_slot_owner_invariant.stateAt run t0 x p hTt0
    rcases hCase23 with hReply | ⟨hRejTgt, hCrossTest⟩
    · obtain ⟨pkt, hPendPkt, hIsRep⟩ := List.countP_pos_iff.mp hReply
      rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
          sendCaps handleCaps wireCaps live hPendPkt
          (fun k hk => by rw [W.target_reverse, hSrcP]; exact hAwakeFrom x k ((hm1t.trans htt0).trans hk)) with
        ⟨h, ht0h, hTh, hH⟩ | ⟨j2, ht0j2, v2, tl2, hEv2, hHd2, hTj2⟩
      · rw [W.target_reverse, hSrcP] at hH
        exact ⟨h, htt0.trans ht0h, hTh, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h x hH)⟩
      · rw [W.target_reverse, hSrcP] at hEv2 hHd2
        rw [W.reverse_reverse] at hHd2
        cases pkt with
        | connect _ | initiate _ _ _ | test _ _ | report _ | changeRoot => simp [testReply] at hIsRep
        | accept =>
          have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
          have hEff2 := service_head_effect run.2 hEv2 hHd2
          have hNone2 : (r.stateAt (j2 + 1) (.inl x)).testing = none := by
            rw [hPost2, hEff2]
            let s2 : State Port := {r.stateAt j2 (.inl x) with inbox := tl2}
            change (dispatch (W.incident x) W.weight s2 p .accept).testing = none
            unfold dispatch; dsimp only
            have hRelT : ∀ st : State Port, st.testing = none → (relayReport st).testing = none := by
              intro st hT; unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hT]
              · exact hT
            exact hRelT _ (by unfold updateBest; split_ifs <;> rfl)
          exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inr (Or.inl hNone2))⟩
        | reject =>
          by_cases hTj2Eq : (r.stateAt j2 (.inl x)).testing = some p
          · have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
            have hEff2 := service_head_effect run.2 hEv2 hHd2
            have hEqPr : r.stateAt (j2 + 1) (.inl x) =
                probe (W.incident x) W.weight (rejectBasic {r.stateAt j2 (.inl x) with inbox := (r.stateAt j2 (.inl x)).inbox.tail} p) := by
              rw [hPost2, hEff2, hHd2]; rfl
            rcases hRejectOrProbeDrops (htt0.trans ht0j2) hTt hTj2Eq hEqPr with hNone | hLtM
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inr (Or.inl hNone))⟩
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inr (Or.inr hLtM))⟩
          · rcases hTestingChangeProgress hm1t (htt0.trans ht0j2) hCompT hTt hTj2Eq with hComp2 | ⟨t', htt', ht'j2, hRes'⟩
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inl (hComp2.trans (completedLevels_mono (r := r) W (Nat.le_succ j2) x)))⟩
            · exact ⟨t', htt', (clock.mono (ht'j2.trans (Nat.le_succ j2))).trans hTj2, Or.inr (Or.inr hRes')⟩
    · obtain ⟨pkt, hPendPkt, hIsTest⟩ := List.countP_pos_iff.mp hCrossTest
      cases pkt with
      | connect _ | initiate _ _ _ | accept | reject | report _ | changeRoot => simp [testPacket] at hIsTest
      | test lt' ft' =>
        have hReachXY : (CompletedJoinGraph W r t0).Reachable (W.target p) x := by
          have hRejTgt' : (r.stateAt t0 (.inl (W.source (W.reverse p)))).status (W.reverse p) = .rejected := by
            rwa [W.source_reverse]
          have hR := rejected_port_endpoints_completed_connected run distinct
            (fun b _ p0 l0 f0 m0 t0' hEv => (hCert b).ext.boundary.completedInitiate p0 l0 f0 m0 t0' hEv)
            hRejTgt'
          simpa [W.source_reverse, W.target_reverse, hSrcP] using hR
        have hCompY : completedLevels W r t0 (W.target p) = l :=
          (completedLevels_eq_of_reachable W hReachXY).trans hCompT0
        have hLtLe : lt' ≤ l := by
          have h1 := pending_test_level_le run minimum distinct onePort hPendPkt
          rw [W.source_reverse] at h1
          have hUp := (hCert t0).ext.boundary.upper (W.target p)
          omega
        rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
            sendCaps handleCaps wireCaps live hPendPkt
            (fun k hk => by rw [W.target_reverse, hSrcP]; exact hAwakeFrom x k ((hm1t.trans htt0).trans hk)) with
          ⟨h, ht0h, hTh, hH⟩ | ⟨j2, ht0j2, v2, tl2, hEv2, hHd2, hTj2⟩
        · rw [W.target_reverse, hSrcP] at hH
          exact ⟨h, htt0.trans ht0h, hTh, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h x hH)⟩
        · rw [W.target_reverse, hSrcP] at hEv2 hHd2
          rw [W.reverse_reverse] at hHd2
          by_cases hTj2Eq : (r.stateAt j2 (.inl x)).testing = some p
          · have hAw2 := hAwakeFrom x j2 ((hm1t.trans htt0).trans ht0j2)
            let s2 : State Port := {r.stateAt j2 (.inl x) with inbox := tl2}
            have hWk2 : wake (W.incident x) W.weight s2 = s2 := by unfold wake; simp [s2, hAw2]
            have hNotGt2 : ¬ lt' > (r.stateAt j2 (.inl x)).level := by
              have hM := (hAllLe x).trans (hNoDropMono x ((hm1t.trans htt0).trans ht0j2)); omega
            have hRejY2 : (r.stateAt j2 (.inl (W.target p))).status (W.reverse p) = .rejected := by
              have hNb2 : (r.stateAt j2 (.inl (W.target p))).status (W.reverse p) ≠ .basic :=
                non_basic_persists_cc run ht0j2 (by rw [hRejTgt]; decide)
              cases hSt2 : (r.stateAt j2 (.inl (W.target p))).status (W.reverse p) with
              | basic => exact (hNb2 hSt2).elim
              | rejected => rfl
              | branch =>
                exfalso
                -- `CompletedJoinGraph W r t0` already connects `W.target p` and `x`, without edge `p`
                -- (since `status(t0, W.target p, W.reverse p) = .rejected`, contradicting `completed_link_marks_both_ends`),
                -- while `status(j2, W.target p, W.reverse p) = .branch` adds edge `p` to `BranchGraph W (r.stateAt j2)`, creating a cycle!
                have hForest := fun k => minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort k)
                have hNotAdj0 : ¬ (CompletedJoinGraph W r t0).Adj x (W.target p) := by
                  intro hAdj0
                  have hB := (completed_link_marks_both_ends run distinct onePort (hSrcP.symm ▸ hAdj0) (hForest t0)
                    (fun b0 _ => (hCert b0).ext.boundary.completedInitiate)).2
                  unfold HasBranch at hB; rw [hRejTgt] at hB; cases hB
                have hLeBr : CompletedJoinGraph W r t0 ≤ BranchGraph W (r.stateAt j2) :=
                  (completed_join_graph_mono W ht0j2).trans (completed_join_graph_le_branch W run j2)
                obtain ⟨walk⟩ := hReachXY
                let hWalkBr := walk.map (SimpleGraph.Hom.ofLE hLeBr)
                have hNotIn : s(x, W.target p) ∉ hWalkBr.edges := by
                  intro hIn; dsimp only [hWalkBr] at hIn
                  rw [SimpleGraph.Walk.edges_map, List.mem_map] at hIn
                  rcases hIn with ⟨ed, hEdMem, hEdEq⟩
                  have hEdEq' : ed = s(x, W.target p) := by simpa using hEdEq
                  subst hEdEq'; exact hNotAdj0 (walk.adj_of_mem_edges hEdMem)
                let hPath := hWalkBr.toPath
                have hNotInP : s(x, W.target p) ∉ hPath.1.edges :=
                  fun hIn => hNotIn (SimpleGraph.Walk.edges_toPath_subset_edges hWalkBr hIn)
                have hBrJ2 : (BranchGraph W (r.stateAt j2)).Adj x (W.target p) :=
                  Or.inr ⟨W.reverse p, W.source_reverse p, by rw [W.target_reverse, hSrcP], hSt2⟩
                have hCyc : (SimpleGraph.Walk.cons hBrJ2 hPath.1).IsCycle :=
                  ⟨⟨by rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                       exact ⟨hNotInP, hPath.2.isTrail.edges_nodup⟩, by simp⟩, by simp [hPath.2.support_nodup]⟩
                exact hForest j2 _ hCyc
            have hCoreEq2 := hCrossTestCoreEq ((hm1t.trans htt0).trans ht0j2) hSrcP hTj2Eq hRejY2 hEv2 hHd2 hNotGt2
            have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
            have hEff2 := service_head_effect run.2 hEv2 hHd2
            have hEqPr : r.stateAt (j2 + 1) (.inl x) =
                probe (W.incident x) W.weight (rejectBasic {r.stateAt j2 (.inl x) with inbox := (r.stateAt j2 (.inl x)).inbox.tail} p) := by
              rw [hPost2, hEff2, hHd2]
              change dispatch (W.incident x) W.weight s2 p (.test lt' ft') = _
              unfold dispatch receiveTest; dsimp only
              rw [hWk2, ite_eq_right hNotGt2, ite_eq_right (not_not.mpr hCoreEq2), ite_eq_left hTj2Eq]
              rfl
            rcases hRejectOrProbeDrops (htt0.trans ht0j2) hTt hTj2Eq hEqPr with hNone | hLtM
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inr (Or.inl hNone))⟩
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inr (Or.inr hLtM))⟩
          · rcases hTestingChangeProgress hm1t (htt0.trans ht0j2) hCompT hTt hTj2Eq with hComp2 | ⟨t', htt', ht'j2, hRes'⟩
            · exact ⟨j2 + 1, htt0.trans (ht0j2.trans (Nat.le_succ j2)), hTj2, Or.inr (Or.inl (hComp2.trans (completedLevels_mono (r := r) W (Nat.le_succ j2) x)))⟩
            · exact ⟨t', htt', (clock.mono (ht'j2.trans (Nat.le_succ j2))).trans hTj2, Or.inr (Or.inr hRes')⟩
  -- Single progress step: from `t ≥ m1`, within `2 • Δ`, either `Preconnected`, `l + 1 ≤ completedLevels`,
  -- `testing = none`, or `meas t' < meas t`.
  have hOneStep : ∀ t ≥ m1,
      ∃ t' ≥ t, time t' ≤ time t + 2 • Δ ∧
        ((CompletedJoinGraph W r t').Preconnected ∨
          l + 1 ≤ completedLevels W r t' x ∨
          (r.stateAt t' (.inl x)).testing = none ∨
          meas t' < meas t) := by
    intro t hm1t
    have hHopLe2 : Δ ≤ 2 • Δ := by rw [two_nsmul]; exact le_add_of_nonneg_right hHop0
    by_cases hConnT : (CompletedJoinGraph W r t).Preconnected
    · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl hConnT⟩
    by_cases hCompGt : l + 1 ≤ completedLevels W r t x
    · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (Or.inl hCompGt)⟩
    cases hTestT : (r.stateAt t (.inl x)).testing with
    | none => exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (Or.inr (Or.inl hTestT))⟩
    | some p =>
      have hCompEqT : completedLevels W r t x = l := by
        have hM := completedLevels_mono (r := r) W hm1t x; omega
      have hLevEqT : (r.stateAt t (.inl x)).level = l := by
        have hUp := (hCert t).ext.boundary.upper x
        have hLo := (hAllLe x).trans (hNoDropMono x hm1t); omega
      have hSrcP : W.source p = x := test_slot_owner_invariant.stateAt run t x p hTestT
      have hProbeInvT : probeMessages W.toLinks (r.stateAt t) p = 1 := by
        have hInv := (hCert t).ext.boundary.counts p
        rw [hSrcP, hTestT] at hInv; simpa using hInv
      have hUnrejT : (r.stateAt t (.inl x)).status p ≠ .rejected :=
        active_port_unrejected_invariant.stateAt run t x p hTestT
      unfold probeMessages at hProbeInvT
      rw [hSrcP, ite_eq_right hUnrejT] at hProbeInvT
      have hCases3 : 0 < countOn W.toLinks (r.stateAt t) p testPacket ∨
          0 < countOn W.toLinks (r.stateAt t) (W.reverse p) testReply ∨
          ((r.stateAt t (.inl (W.target p))).status (W.reverse p) = .rejected ∧
            0 < countOn W.toLinks (r.stateAt t) (W.reverse p) testPacket) := by
        by_cases h1 : 0 < countOn W.toLinks (r.stateAt t) p testPacket
        · exact Or.inl h1
        · by_cases h2 : 0 < countOn W.toLinks (r.stateAt t) (W.reverse p) testReply
          · exact Or.inr (Or.inl h2)
          · right; right
            by_cases h3 : (r.stateAt t (.inl (W.target p))).status (W.reverse p) = .rejected
            · rw [ite_eq_left h3] at hProbeInvT; exact ⟨h3, by omega⟩
            · rw [ite_eq_right h3] at hProbeInvT; omega
      rcases hCases3 with hTestOut | hCase23
      · -- Case 1: `(p, .test lt ft)` is pending on `p` at `t`!
        obtain ⟨pkt, hPendPkt, hIsTest⟩ := List.countP_pos_iff.mp hTestOut
        cases pkt with
        | connect _ | initiate _ _ _ | accept | reject | report _ | changeRoot => simp [testPacket] at hIsTest
        | test lt ft =>
          have hLtLe : lt ≤ l := by
            have h1 := pending_test_level_le run minimum distinct onePort hPendPkt
            rw [hSrcP, hLevEqT] at h1; exact h1
          rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
              sendCaps handleCaps wireCaps live hPendPkt
              (fun k hk => hAwakeFrom (W.target p) k (hm1t.trans hk)) with
            ⟨h, hth, hTh, hH⟩ | ⟨j1, htj1, v1, tl1, hEv1, hHd1, hTj1⟩
          · refine ⟨h, hth, hTh.trans (add_le_add le_rfl hHopLe2), Or.inl ?_⟩
            exact haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target p) hH
          · have hLevTgtGe : l ≤ (r.stateAt j1 (.inl (W.target p))).level :=
              (hAllLe (W.target p)).trans (hNoDropMono (W.target p) (hm1t.trans htj1))
            have hAw1 : (r.stateAt j1 (.inl (W.target p))).phase ≠ .asleep :=
              hAwakeFrom (W.target p) j1 (hm1t.trans htj1)
            let s1 : State Port := {r.stateAt j1 (.inl (W.target p)) with inbox := tl1}
            have hWk1 : wake (W.incident (W.target p)) W.weight s1 = s1 := by unfold wake; simp [s1, hAw1]
            have hPost1 : r.stateAt (j1 + 1) = v1 := by simp only [Path.stateAt, hEv1]
            have hEff1 := service_head_effect run.2 hEv1 hHd1
            have hNotGt : ¬ lt > s1.level := by simp [s1]; omega
            by_cases hWin1 : (CompletedJoinGraph W r (j1 + 1)).Preconnected ∨
                l + 1 ≤ completedLevels W r (j1 + 1) x ∨
                (r.stateAt (j1 + 1) (.inl x)).testing = none ∨
                meas (j1 + 1) < meas t
            · exact ⟨j1 + 1, htj1.trans (Nat.le_succ j1), hTj1.trans (add_le_add le_rfl hHopLe2), hWin1⟩
            push Not at hWin1
            obtain ⟨_, hNotComp1, hTest1Ne, hNotMeas1⟩ := hWin1
            have hCompEq1 : completedLevels W r (j1 + 1) x = l := by
              have hM : completedLevels W r m1 x ≤ completedLevels W r (j1 + 1) x :=
                completedLevels_mono (r := r) W (hm1t.trans (htj1.trans (Nat.le_succ j1))) x; omega
            by_cases hCoreNe : ft ≠ s1.core
            · have hAccOut : (W.reverse p, Packet.accept) ∈
                  (r.stateAt (j1 + 1) (.inl (W.source (W.reverse p)))).outbox := by
                rw [W.source_reverse, hPost1, hEff1]
                change (W.reverse p, Packet.accept) ∈
                  (dispatch (W.incident (W.target p)) W.weight s1 (W.reverse p) (.test lt ft)).outbox
                unfold dispatch receiveTest; dsimp only; rw [hWk1, ite_eq_right hNotGt, ite_eq_left hCoreNe]
                exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
              rcases ghs_outbox_member_hop_turn_deadline run clock minimum distinct onePort
                  sendCaps handleCaps wireCaps live
                  (fun k hk => by rw [W.target_reverse, hSrcP]; exact hAwakeFrom x k (by omega)) hAccOut with
                ⟨h, hjh, hTh, hH⟩ | ⟨_, _, _, _, j2, hdj2, _, _, v2, tl2, _, _, _, _, hEv2, hHd2, _, hTj2⟩
              · rw [W.target_reverse, hSrcP] at hH
                refine ⟨h, by omega, ?_, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h x hH)⟩
                calc
                  time h ≤ time (j1 + 1) + Δ := hTh
                  _ ≤ (time t + Δ) + Δ := add_le_add hTj1 le_rfl
                  _ = time t + 2 • Δ := by rw [add_assoc, two_nsmul]
              · rw [W.target_reverse, hSrcP] at hEv2 hHd2
                rw [W.reverse_reverse] at hHd2
                have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
                have hEff2 := service_head_effect run.2 hEv2 hHd2
                have hNone2 : (r.stateAt (j2 + 1) (.inl x)).testing = none := by
                  rw [hPost2, hEff2]
                  let s2 : State Port := {r.stateAt j2 (.inl x) with inbox := tl2}
                  change (dispatch (W.incident x) W.weight s2 p .accept).testing = none
                  unfold dispatch; dsimp only
                  have hRelT : ∀ st : State Port, st.testing = none → (relayReport st).testing = none := by
                    intro st hT; unfold relayReport; split_ifs
                    · cases st.parent <;> simp [emit, hT]
                    · exact hT
                  exact hRelT _ (by unfold updateBest; split_ifs <;> rfl)
                refine ⟨j2 + 1, by omega, ?_, Or.inr (Or.inr (Or.inl hNone2))⟩
                calc
                  time (j2 + 1) ≤ time (j1 + 1) + Δ := hTj2
                  _ ≤ (time t + Δ) + Δ := add_le_add hTj1 le_rfl
                  _ = time t + 2 • Δ := by rw [add_assoc, two_nsmul]
            · by_cases hCross : s1.testing = some (W.reverse p)
              · -- Crossed `Test`! Check whether `testing` stayed `some p` at `j1` and `j1 + 1`.
                by_cases hTj1Eq : (r.stateAt (j1 + 1) (.inl x)).testing = some p ∧ (r.stateAt j1 (.inl x)).testing = some p
                · obtain ⟨hT11, hT10⟩ := hTj1Eq
                  -- At `j1 + 1`, `W.target p` just consumed 1 `testPacket` on `p` (from `probeMessages j1 p = 1`)
                  -- and did NOT emit any `testPacket` on `p`, so `countOn (j1 + 1) p testPacket = 0`!
                  have hCount0 : countOn W.toLinks (r.stateAt (j1 + 1)) p testPacket = 0 := by
                    have hInv10 : probeMessages W.toLinks (r.stateAt j1) p = 1 := by
                      have h := (hCert j1).ext.boundary.counts p; rw [hSrcP, hT10] at h; simpa using h
                    have hUnrej10 : (r.stateAt j1 (.inl x)).status p ≠ .rejected :=
                      active_port_unrejected_invariant.stateAt run j1 x p hT10
                    have hLe1 : countOn W.toLinks (r.stateAt j1) p testPacket ≤ 1 := by
                      unfold probeMessages at hInv10; rw [hSrcP, ite_eq_right hUnrej10] at hInv10; omega
                    have hNeXY : x ≠ W.target p := by
                      have hAdj : W.graph.Adj (W.source p) (W.target p) := (W.adjacent_iff _ _).mpr ⟨p, rfl, rfl⟩
                      rw [hSrcP] at hAdj; exact W.graph.ne_of_adj hAdj
                    have hPostX1 : r.stateAt (j1 + 1) (.inl x) = r.stateAt j1 (.inl x) := by
                      rw [hPost1]
                      have hP := (run.2 j1 (.internal (W.target p) ()) v1 hEv1).2 (.inl x)
                      unfold Participates at hP; split at hP
                      · exact hP
                      · exact (hNeXY hP.1.symm).elim
                    have hPostW1 : wirePackets (r.stateAt (j1 + 1)) p = wirePackets (r.stateAt j1) p := by
                      rw [hPost1]
                      have hP := (run.2 j1 (.internal (W.target p) ()) v1 hEv1).2 (.inr p)
                      unfold Participates at hP; split at hP
                      · exact hP
                      · exfalso; simp [PointToPoint.family, LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] at hP
                    have hInb1 : (r.stateAt (j1 + 1) (.inl (W.target p))).inbox = tl1 := by
                      rw [hPost1, hEff1]
                      change (dispatch (W.incident (W.target p)) W.weight s1 (W.reverse p) (.test lt ft)).inbox = tl1
                      unfold dispatch receiveTest; dsimp only
                      rw [hWk1, ite_eq_right hNotGt, ite_eq_right hCoreNe, ite_eq_left hCross]
                      have hRejIn : (rejectBasic s1 (W.reverse p)).inbox = tl1 := by
                        unfold rejectBasic; split_ifs <;> rfl
                      unfold probe; cases least W.weight _ with
                      | none =>
                        unfold relayReport; split_ifs
                        · cases (rejectBasic s1 (W.reverse p)).parent <;> exact hRejIn
                        · exact hRejIn
                      | some _ => exact hRejIn
                    have hDrop1 : countOn W.toLinks (r.stateAt (j1 + 1)) p testPacket + 1 =
                        countOn W.toLinks (r.stateAt j1) p testPacket := by
                      unfold countOn pendingOn
                      rw [hSrcP, hPostX1, hPostW1, hInb1, hHd1, portPayloads_cons_self]
                      simp only [List.countP_append, List.countP_cons, testPacket, ite_true]; omega
                    omega
                  have hInv11 : probeMessages W.toLinks (r.stateAt (j1 + 1)) p = 1 := by
                    have h := (hCert (j1 + 1)).ext.boundary.counts p; rw [hSrcP, hT11] at h; simpa using h
                  have hUnrej11 : (r.stateAt (j1 + 1) (.inl x)).status p ≠ .rejected :=
                    active_port_unrejected_invariant.stateAt run (j1 + 1) x p hT11
                  have hCase23' : 0 < countOn W.toLinks (r.stateAt (j1 + 1)) (W.reverse p) testReply ∨
                      ((r.stateAt (j1 + 1) (.inl (W.target p))).status (W.reverse p) = .rejected ∧
                        0 < countOn W.toLinks (r.stateAt (j1 + 1)) (W.reverse p) testPacket) := by
                    unfold probeMessages at hInv11
                    rw [hSrcP, ite_eq_right hUnrej11, hCount0, Nat.zero_add] at hInv11
                    by_cases h2 : 0 < countOn W.toLinks (r.stateAt (j1 + 1)) (W.reverse p) testReply
                    · exact Or.inl h2
                    · right
                      by_cases h3 : (r.stateAt (j1 + 1) (.inl (W.target p))).status (W.reverse p) = .rejected
                      · rw [ite_eq_left h3] at hInv11; exact ⟨h3, by omega⟩
                      · rw [ite_eq_right h3] at hInv11; omega
                  obtain ⟨t', htt', hTime', hRes'⟩ :=
                    hResolveFromNonTestOut hm1t (htj1.trans (Nat.le_succ j1)) hCompEqT hCompEq1 hTestT hT11 hCase23'
                  refine ⟨t', htt', ?_, hRes'⟩
                  calc
                    time t' ≤ time (j1 + 1) + Δ := hTime'
                    _ ≤ (time t + Δ) + Δ := add_le_add hTj1 le_rfl
                    _ = time t + 2 • Δ := by rw [add_assoc, two_nsmul]
                · -- Either `testing(j1 + 1, x) ≠ some p` or `testing(j1, x) ≠ some p` → `hTestingChangeProgress` wins in `≤ 1 • Δ`!
                  have hChanged : (r.stateAt (j1 + 1) (.inl x)).testing ≠ some p ∨ (r.stateAt j1 (.inl x)).testing ≠ some p := by
                    tauto
                  rcases hChanged with hNe1 | hNe0
                  · rcases hTestingChangeProgress hm1t (htj1.trans (Nat.le_succ j1)) hCompEqT hTestT hNe1 with
                      hComp1 | ⟨t', htt', ht'le, hRes'⟩
                    · exact ⟨j1 + 1, htj1.trans (Nat.le_succ j1), hTj1.trans (add_le_add le_rfl hHopLe2), Or.inr (Or.inl hComp1)⟩
                    · exact ⟨t', htt', ((clock.mono ht'le).trans hTj1).trans (add_le_add le_rfl hHopLe2), Or.inr (Or.inr hRes')⟩
                  · rcases hTestingChangeProgress hm1t htj1 hCompEqT hTestT hNe0 with
                      hComp1 | ⟨t', htt', ht'le, hRes'⟩
                    · exact ⟨j1 + 1, htj1.trans (Nat.le_succ j1), hTj1.trans (add_le_add le_rfl hHopLe2),
                        Or.inr (Or.inl (hComp1.trans (completedLevels_mono (r := r) W (Nat.le_succ j1) x)))⟩
                    · exact ⟨t', htt', ((clock.mono (ht'le.trans (Nat.le_succ j1))).trans hTj1).trans (add_le_add le_rfl hHopLe2),
                        Or.inr (Or.inr hRes')⟩
              · -- `W.target p` queues `(W.reverse p, .reject)` in `outbox(j1 + 1, W.target p)`!
                have hRejOut : (W.reverse p, Packet.reject) ∈
                    (r.stateAt (j1 + 1) (.inl (W.source (W.reverse p)))).outbox := by
                  rw [W.source_reverse, hPost1, hEff1]
                  change (W.reverse p, Packet.reject) ∈
                    (dispatch (W.incident (W.target p)) W.weight s1 (W.reverse p) (.test lt ft)).outbox
                  unfold dispatch receiveTest; dsimp only
                  rw [hWk1, ite_eq_right hNotGt, ite_eq_right hCoreNe, ite_eq_right hCross]
                  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
                rcases ghs_outbox_member_hop_turn_deadline run clock minimum distinct onePort
                    sendCaps handleCaps wireCaps live
                    (fun k hk => by rw [W.target_reverse, hSrcP]; exact hAwakeFrom x k (by omega)) hRejOut with
                  ⟨h, hjh, hTh, hH⟩ | ⟨_, _, _, _, j2, hdj2, _, _, v2, tl2, _, _, _, _, hEv2, hHd2, _, hTj2⟩
                · rw [W.target_reverse, hSrcP] at hH
                  refine ⟨h, by omega, ?_, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h x hH)⟩
                  calc
                    time h ≤ time (j1 + 1) + Δ := hTh
                    _ ≤ (time t + Δ) + Δ := add_le_add hTj1 le_rfl
                    _ = time t + 2 • Δ := by rw [add_assoc, two_nsmul]
                · rw [W.target_reverse, hSrcP] at hEv2 hHd2
                  rw [W.reverse_reverse] at hHd2
                  have hTime2 : time (j2 + 1) ≤ time t + 2 • Δ := by
                    calc
                      time (j2 + 1) ≤ time (j1 + 1) + Δ := hTj2
                      _ ≤ (time t + Δ) + Δ := add_le_add hTj1 le_rfl
                      _ = time t + 2 • Δ := by rw [add_assoc, two_nsmul]
                  by_cases hTj2Eq : (r.stateAt j2 (.inl x)).testing = some p
                  · have hPost2 : r.stateAt (j2 + 1) = v2 := by simp only [Path.stateAt, hEv2]
                    have hEff2 := service_head_effect run.2 hEv2 hHd2
                    have hEqPr : r.stateAt (j2 + 1) (.inl x) =
                        probe (W.incident x) W.weight (rejectBasic {r.stateAt j2 (.inl x) with inbox := (r.stateAt j2 (.inl x)).inbox.tail} p) := by
                      rw [hPost2, hEff2, hHd2]; rfl
                    rcases hRejectOrProbeDrops (by omega) hTestT hTj2Eq hEqPr with hNone | hLtM
                    · exact ⟨j2 + 1, by omega, hTime2, Or.inr (Or.inr (Or.inl hNone))⟩
                    · exact ⟨j2 + 1, by omega, hTime2, Or.inr (Or.inr (Or.inr hLtM))⟩
                  · rcases hTestingChangeProgress hm1t (by omega : t ≤ j2) hCompEqT hTestT hTj2Eq with
                      hComp2 | ⟨t', htt', ht'j2, hRes'⟩
                    · exact ⟨j2 + 1, by omega, hTime2, Or.inr (Or.inl (hComp2.trans (completedLevels_mono (r := r) W (Nat.le_succ j2) x)))⟩
                    · exact ⟨t', htt', (clock.mono (ht'j2.trans (Nat.le_succ j2))).trans hTime2, Or.inr (Or.inr hRes')⟩
      · -- Case 2 or Case 3 at `t`: apply `hResolveFromNonTestOut` directly at `t0 = t`!
        obtain ⟨t', htt', hTime', hRes'⟩ := hResolveFromNonTestOut hm1t le_rfl hCompEqT hCompEqT hTestT hTestT hCase23
        exact ⟨t', htt', hTime'.trans (add_le_add le_rfl hHopLe2), hRes'⟩
  -- Induct on `k` (`meas t ≤ k`) to clear `testing = none` within `(k + 1) * 2 • Δ`!
  have hInd : ∀ k : Nat, ∀ t ≥ m1, meas t ≤ k →
      ∃ m2 ≥ t, time m2 ≤ time t + (2 * (k + 1)) • Δ ∧
        ((CompletedJoinGraph W r m2).Preconnected ∨
          l + 1 ≤ completedLevels W r m2 x ∨
          (r.stateAt m2 (.inl x)).testing = none) := by
    intro k
    induction k with
    | zero =>
      intro t hm1t hM0
      obtain ⟨t', htt', hTime', hRes'⟩ := hOneStep t hm1t
      rcases hRes' with hC | hL | hN | hLt
      · exact ⟨t', htt', hTime', Or.inl hC⟩
      · exact ⟨t', htt', hTime', Or.inr (Or.inl hL)⟩
      · exact ⟨t', htt', hTime', Or.inr (Or.inr hN)⟩
      · omega
    | succ k' ih =>
      intro t hm1t hMk
      obtain ⟨t', htt', hTime', hRes'⟩ := hOneStep t hm1t
      rcases hRes' with hC | hL | hN | hLt
      · exact ⟨t', htt', hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hC⟩
      · exact ⟨t', htt', hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr (Or.inl hL)⟩
      · exact ⟨t', htt', hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr (Or.inr hN)⟩
      · obtain ⟨m2, ht'm2, hTime2, hRes2⟩ := ih t' (hm1t.trans htt') (by omega)
        refine ⟨m2, htt'.trans ht'm2, ?_, hRes2⟩
        calc
          time m2 ≤ time t' + (2 * (k' + 1)) • Δ := hTime2
          _ ≤ (time t + 2 • Δ) + (2 * (k' + 1)) • Δ := add_le_add hTime' le_rfl
          _ = time t + (2 * (k' + 1 + 1)) • Δ := by rw [add_assoc, ← add_nsmul]; congr 2; omega
  obtain ⟨m2, hm1m2, hTime2, hRes2⟩ := hInd (2 * Fintype.card Port + 1) m1 le_rfl (hMeasLe m1)
  have hLe4 : 2 * (2 * Fintype.card Port + 1 + 1) ≤ 4 * Fintype.card Port + 4 := by omega
  exact ⟨m2, hm1m2, hTime2.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 hLe4)), hRes2⟩

end TimedProbeClearing

/-! ### Part 3: Sub-phase 3 — Timed Component Settling (`ghs_timed_component_settled_global`) -/

section TimedComponentSettled

/-- Any packet sent on port `q` at step `a < t` is either already serviced at the head of
`W.target q`'s inbox at some step `j ∈ (a, t)`, or still pending on `q` at step `t`
(either on the wire `q` or in `W.target q`'s inbox). -/
lemma sent_packet_serviced_or_pending
    (run : r.IsExecution (network W.toLinks))
    {a t : Nat} {q : Port} {pkt : Packet} {t_s : Config Node Port}
    (hSend : r.events.get? a = some (.send q pkt, t_s))
    (haLtT : a < t) :
    (∃ d j u_d u tl ltl, a < d ∧ d < j ∧ j < t ∧
      r.events.get? d = some (.receive q pkt, u_d) ∧
      WireOccurrenceMatch r q a d ∧
      r.events.get? j = some (.internal (W.target q) (), u) ∧
      inboxOccurrences W.toLinks r (W.target q) j = (d, W.reverse q, pkt) :: ltl ∧
      (r.stateAt j (.inl (W.target q))).inbox = (W.reverse q, pkt) :: tl) ∨
    pkt ∈ pendingOn W.toLinks (r.stateAt t) q := by
  rcases sent_wire_ordinal_pending_or_delivered run hSend haLtT with hW | ⟨d, had, hdt, u_d, hRecv, hMatch⟩
  · right
    unfold pendingOn
    exact List.mem_append_left _ (List.mem_append_right _ hW)
  · have hInD1 : (d, W.reverse q, pkt) ∈ inboxOccurrences W.toLinks r (W.target q) (d + 1) := by
      simp [inboxOccurrences, hRecv]
    have hTrack : ∀ k, d + 1 ≤ k → k ≤ t →
        (∃ j u tl ltl, d < j ∧ j < k ∧
          r.events.get? j = some (.internal (W.target q) (), u) ∧
          inboxOccurrences W.toLinks r (W.target q) j = (d, W.reverse q, pkt) :: ltl ∧
          (r.stateAt j (.inl (W.target q))).inbox = (W.reverse q, pkt) :: tl) ∨
        (d, W.reverse q, pkt) ∈ inboxOccurrences W.toLinks r (W.target q) k := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => exact Or.inr hInD1
      | succ k' hk' ih =>
        rcases ih (by omega) with ⟨j, u, tl, ltl, hdj, hjk', hEv, hOcc, hHd⟩ | hMem
        · exact Or.inl ⟨j, u, tl, ltl, hdj, hjk'.trans (Nat.lt_succ_self k'), hEv, hOcc, hHd⟩
        · cases hEvK : r.events.get? k' with
          | none => exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
          | some ap =>
            rcases ap with ⟨act, u⟩
            cases act with
            | receive e m =>
              by_cases hT : W.target e = W.target q
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
            | internal y x =>
              cases x
              by_cases hY : y = W.target q
              · subst y
                cases hOcc : inboxOccurrences W.toLinks r (W.target q) k' with
                | nil => rw [hOcc] at hMem; cases hMem
                | cons hd tl =>
                  rw [hOcc] at hMem
                  rcases List.mem_cons.mp hMem with rfl | hTl
                  · left
                    have hEr := (inbox_occurrences_erase W.toLinks run (W.target q) k').symm
                    rw [hOcc, List.map_cons] at hEr
                    exact ⟨k', u, tl.map Prod.snd, tl, by omega, Nat.lt_succ_self k', hEvK, hOcc, hEr⟩
                  · right
                    simp only [inboxOccurrences, hEvK, ↓reduceIte, hOcc]
                    split_ifs
                    · exact List.mem_append_left _ hTl
                    · exact hTl
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hY, hMem])
    rcases hTrack t hdt le_rfl with ⟨j, u, tl, ltl, hdj, hjt, hEv, hOcc, hHd⟩ | hInT
    · exact Or.inl ⟨d, j, u_d, u, tl, ltl, had, hdj, hjt, hRecv, hMatch, hEv, hOcc, hHd⟩
    · right
      have hMemInb : (W.reverse q, pkt) ∈ (r.stateAt t (.inl (W.target q))).inbox := by
        rw [← inbox_occurrences_erase W.toLinks run (W.target q) t]
        exact List.mem_map.mpr ⟨(d, W.reverse q, pkt), hInT, rfl⟩
      unfold pendingOn
      exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads_iff.mpr hMemInb))

/-- Pure safety helper: during a searching epoch at `x` installed by `(p_x, .initiate L f_x .searching)`
at `j_x < n`, any `.initiate l' f' .searching` send by `x` at `a ∈ (j_x, n)` that is subsequently
installed by `y = W.target q` at `j_y < n` with `level(n, y) = L` and `level(n, x) = L` cannot be
sent on `p_x` itself (`q ≠ p_x`). -/
private lemma searching_epoch_initiate_send_ne_parent
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {n L j_x a j_y : Nat} {x : Node} {p_x q : Port} {f_x l' f' : Nat}
    {u_x t_s u_y : Config Node Port} {tl_x tl_y : List (Port × Packet)}
    (hjxLtA : j_x < a) (haLtJy : a < j_y) (hjyLtN : j_y < n)
    (hSrcQ : W.source q = x)
    (hEvX : r.events.get? j_x = some (.internal x (), u_x))
    (hHdX : (r.stateAt j_x (.inl x)).inbox = (p_x, .initiate L f_x .searching) :: tl_x)
    (hNoIX : NoInstallation r x (j_x + 1) n)
    (hSendA : r.events.get? a = some (.send q (.initiate l' f' .searching), t_s))
    (hEvJy : r.events.get? j_y = some (.internal (W.target q) (), u_y))
    (hHdJy : (r.stateAt j_y (.inl (W.target q))).inbox = (W.reverse q, .initiate l' f' .searching) :: tl_y)
    (_hLevX : (r.stateAt n (.inl x)).level = L)
    (_hLevY : (r.stateAt n (.inl (W.target q))).level = L)
    (hL'Eq : l' = L) :
    q ≠ p_x := by
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a0 b0} y, a0 ≤ b0 → (r.stateAt a0 (.inl y)).level ≤ (r.stateAt b0 (.inl y)).level := by
    intro a0 b0 y hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k y)
  have hEmptyJx : (r.stateAt j_x (.inl x)).outbox = [] := by
    have hP := (run.2 j_x _ _ hEvX).2 (.inl x)
    unfold Participates at hP; split at hP
    · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
    · exact hP.2.2.2.2.1
  have haLtN : a < n := haLtJy.trans hjyLtN
  intro hEq
  subst hEq
  obtain ⟨j_s, hjsLtA, u_js, hEvJs, hWinJs, hCasesJs⟩ := sent_initiate_handler_cases_with_branch run hSendA
  rw [hSrcQ] at hEvJs hWinJs hCasesJs
  have hjxLeJs : j_x ≤ j_s := by
    by_contra hLt
    have hMemJx := hWinJs j_x (by omega) (by omega)
    rw [hEmptyJx] at hMemJx; cases hMemJx
  rcases hCasesJs with ⟨_, _, hBrRelay⟩ | ⟨k_t, tl_s, hHdJs, hDoneJs, ⟨_, _⟩ | ⟨_, hSucc, _, _⟩⟩
  · by_cases hEqJs : j_x = j_s
    · subst hEqJs
      have hMem1 := hWinJs (j_x + 1) (Nat.lt_succ_self j_x) (by omega)
      have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
      rw [hPostJ, service_head_effect run.2 hEvX hHdX] at hMem1
      simp only [dispatch, receiveInitiate, ↓reduceIte] at hMem1
      have hPr : ∀ st : State Port, (q, Packet.initiate l' f' .searching) ∈ (probe (W.incident x) W.weight st).outbox →
          (q, Packet.initiate l' f' .searching) ∈ st.outbox := by
        intro st hM; unfold probe at hM
        cases hL : least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident x)) with
        | none =>
          rw [hL] at hM; unfold relayReport at hM; split_ifs at hM
          · cases hP : st.parent with
            | none => rw [hP] at hM; exact hM
            | some _ =>
              rw [hP] at hM; simp only [emit, List.mem_append, List.mem_singleton] at hM
              rcases hM with hO | hEq
              · exact hO
              · cases (Prod.mk.inj hEq).2
          · exact hM
        | some _ =>
          rw [hL] at hM; simp only [emit, List.mem_append, List.mem_singleton] at hM
          rcases hM with hO | hEq
          · exact hO
          · cases (Prod.mk.inj hEq).2
      have hIn := hPr _ hMem1
      rw [hEmptyJx] at hIn
      simp only [List.nil_append, List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne] at hIn
      rcases hIn with ⟨e0, ⟨_, hNe0, _⟩, hEq0⟩
      exact hNe0 (Prod.mk.inj hEq0).1
    · obtain ⟨q_in, tl_i, hHdI⟩ := hBrRelay
      exact hNoIX j_s (by omega) (hjsLtA.trans haLtN) u_js q_in l' f' .searching tl_i hEvJs hHdI.2
  · have hjxLtJs : j_x < j_s := by
      rcases eq_or_lt_of_le hjxLeJs with hE | hL
      · subst hE; rw [hHdX] at hHdJs; cases hHdJs
      · exact hL
    obtain ⟨d0, hd0LtJx, u0, lbl0, hOccJx, hRecv0⟩ :=
      inbox_head_occurrence_has_delivery W.toLinks run hHdX
    obtain ⟨s0, hs0LtD0, t0, hSend0, hMatch0⟩ := receive_has_wire_occurrence run hRecv0
    have hJoinRev : JoinCompletedAt W.toLinks r (W.reverse q) j_s := by
      refine ⟨k_t, u_js, tl_s, ?_, ?_, ?_⟩
      · rwa [W.target_reverse, hSrcQ]
      · rwa [W.target_reverse, hSrcQ, W.reverse_reverse]
      · rwa [W.target_reverse, hSrcQ, W.reverse_reverse]
    obtain ⟨l_c, a_c, d_c, t_c, u_dc, _, lbl_c, hacLtDc, hdcLtJs, hSendC, hRecvC, hOccJs, hMatchC, _, hHdC⟩ :=
      JoinCompletedAt.wire_origin run hJoinRev
    rw [W.target_reverse, hSrcQ, W.reverse_reverse] at hOccJs hHdC
    have hLevS0 : (r.stateAt s0 (.inl (W.target q))).level < L := by
      have hStrictY := wave_boundary_strict_install_global run minimum distinct onePort
        j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvJy hHdJy
      have hLevY1 : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
        rw [show r.stateAt (j_y + 1) = u_y by simp only [Path.stateAt, hEvJy],
            service_head_effect run.2 hEvJy hHdJy]
        exact dispatch_initiate_sets_level ..
      have hLeY := hNoDropMono (W.target q) (by omega : s0 ≤ j_y)
      omega
    obtain ⟨j_b, hjbLtS0, u_b, hEvB, hWinB, hCasesB⟩ := sent_initiate_handler_cases_with_branch run hSend0
    rw [W.source_reverse] at hEvB hWinB hCasesB
    rcases hCasesB with ⟨hEqL, _, _⟩ | ⟨k_x, tl_b, hHdB, hDoneB, ⟨_, hEqL⟩ | ⟨hLeKx, hSuccB, _, _⟩⟩
    · omega
    · omega
    · have hJoinB : JoinCompletedAt W.toLinks r q j_b := ⟨k_x, u_b, tl_b, hEvB, hHdB, hDoneB⟩
      have hBrSrcB : HasBranch (r.stateAt j_b) x q := hSrcQ ▸ hJoinB.sender_branch run
      have hBrD0 : HasBranch (r.stateAt d0) x q := branch_persists run.2 (by omega) hBrSrcB
      have hacLtS0 : a_c < s0 := by
        by_contra hGe
        have hs0LtAc : s0 < a_c := lt_of_le_of_ne (Nat.le_of_not_lt hGe) (fun hE => by
          subst hE; rw [hSend0] at hSendC; cases hSendC)
        obtain ⟨q_c, hqcLtAc, act_c, u_qc, hEvQc, hAbsQc, hWinQc⟩ :=
          sent_connect_has_staging_snapshot run hSendC
        have hEmptyJb : (r.stateAt j_b (.inl (W.target q))).outbox = [] := by
          have hP := (run.2 j_b _ _ hEvB).2 (.inl (W.target q))
          unfold Participates at hP; split at hP
          · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
          · exact hP.2.2.2.2.1
        have hjbLeQc : j_b ≤ q_c := by
          by_contra hLt
          have hMem := (hWinQc j_b (by omega) (by omega)).1
          rw [W.source_reverse, hEmptyJb] at hMem; cases hMem
        rcases eq_or_lt_of_le hjbLeQc with hEqJb | hjbLtQc
        · subst hEqJb
          have hOutB1 : (r.stateAt (j_b + 1) (.inl (W.target q))).outbox =
              [(W.reverse q, Packet.connect 0),
               (W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                 {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                 (W.weight (W.reverse q)) .searching)] := by
            have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, hEvB]
            have hEffB := service_head_effect run.2 hEvB hHdB
            have hSleepB : (r.stateAt j_b (.inl (W.target q))).phase = .asleep := by
              have hEqU : u_qc = u_b := by
                rw [hEvB] at hEvQc; exact (Prod.mk.inj (Option.some.inj hEvQc)).2.symm
              have hStagedB : (W.reverse q, Packet.connect l_c) ∈ (u_qc (.inl (W.source (W.reverse q)))).outbox := by
                rw [hEqU, ← hPostB]; exact (hWinQc (j_b + 1) (Nat.lt_succ_self j_b) hqcLtAc).1
              rcases actual_connect_generation run hEvQc hAbsQc hStagedB with ⟨hEvW, _⟩ | ⟨_, _, _, _, hHdI, hC⟩
              · rw [hEvB] at hEvQc; have hA := (Prod.mk.inj (Option.some.inj hEvQc)).1
                rw [hEvW] at hA; cases hA
              · cases hC with
                | wakingConnect hW | wakingTest hW =>
                  have hW1 : (r.stateAt j_b (.inl (W.source (W.reverse q)))).phase = .asleep := hW.1
                  rwa [W.source_reverse] at hW1
                | parentReport _ | changeRoot _ => rw [W.source_reverse, hHdB] at hHdI; cases (Prod.mk.inj (List.cons.inj hHdI).1).2
            let sB : State Port := {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}
            have hNbB : (wake (W.incident (W.target q)) W.weight sB).status (W.reverse q) ≠ .basic :=
              hDoneB.resolve_left (Nat.not_lt_of_ge hLeKx)
            have hNotLtB : ¬ k_x < (wake (W.incident (W.target q)) W.weight sB).level :=
              Nat.not_lt_of_ge hLeKx
            rw [hPostB, hEffB]
            change (dispatch (W.incident (W.target q)) W.weight sB (W.reverse q) (.connect k_x)).outbox = _
            unfold dispatch receiveConnect; dsimp only
            rw [ite_eq_right hNotLtB, ite_eq_right hNbB]
            simp only [emit]
            have hWakeOut : (wake (W.incident (W.target q)) W.weight sB).outbox =
                [(W.reverse q, Packet.connect 0)] := by
              have hBasicB : sB.status (W.reverse q) = .basic :=
                (sleeping_quiet_at run j_b (W.target q) hSleepB).2.2 (W.reverse q)
              unfold wake at hNbB ⊢
              rw [ite_eq_left hSleepB] at hNbB ⊢
              cases hLst : least W.weight (W.incident (W.target q)) with
              | none => rw [hLst] at hNbB; exact (hNbB hBasicB).elim
              | some q0 =>
                rw [hLst] at hNbB
                simp only [emit, select, Function.update_apply] at hNbB
                split_ifs at hNbB with hq
                · subst hq; simp [emit, select, sB, hEmptyJb]
                · exact (hNbB hBasicB).elim
            rw [hWakeOut]; rfl
          have hStepO : ∀ k, j_b + 1 ≤ k → k ≤ s0 →
              (r.stateAt k (.inl (W.target q))).outbox =
                [(W.reverse q, Packet.connect 0),
                 (W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                   {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                   (W.weight (W.reverse q)) .searching)] ∨
              (r.stateAt k (.inl (W.target q))).outbox =
                [(W.reverse q, Packet.initiate ((wake (W.incident (W.target q)) W.weight
                  {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}).level + 1)
                  (W.weight (W.reverse q)) .searching)] := by
            intro k hk1 hk2
            induction k, hk1 using Nat.le_induction with
            | base => exact Or.inl hOutB1
            | succ m' hm' ih =>
              have hIH := ih (by omega)
              have hNeO : (r.stateAt m' (.inl (W.target q))).outbox ≠ [] := by
                rcases hIH with h1 | h2
                · simp [h1]
                · simp [h2]
              cases hEvM : r.events.get? m' with
              | none => simp only [Path.stateAt, hEvM]; exact hIH
              | some ap =>
                rcases ap with ⟨actM, uM⟩
                have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
                rw [hPM]
                have hPart := (run.2 m' actM uM hEvM).2 (.inl (W.target q))
                unfold Participates at hPart; split at hPart
                · rw [hPart]; exact hIH
                · cases actM with
                  | send e' m'p =>
                    rcases hPart with ⟨_, _, tlO, hHdO, hEqO⟩
                    rw [hEqO]; simp only
                    rcases hIH with h1 | h2
                    · rw [h1] at hHdO; cases (List.cons.inj hHdO).2; exact Or.inr rfl
                    · rw [h2] at hHdO; cases (List.cons.inj hHdO).2
                      exfalso
                      have hMem := (hWinQc (m' + 1) (by omega) (by omega)).1
                      rw [W.source_reverse, hPM, hEqO] at hMem; cases hMem
                  | receive _ _ => rcases hPart with ⟨_, hEqO⟩; rw [hEqO]; exact hIH
                  | stop _ => rcases hPart with ⟨_, hEqO⟩; rw [hEqO]; exact hIH
                  | respond _ x' => exact x'.elim
                  | invoke _ x' =>
                    cases x'; rcases hPart with ⟨_, hEqO⟩
                    have hAw : (r.stateAt m' (.inl (W.target q))).phase ≠ .asleep := by
                      intro hAs
                      have hE := (sleeping_quiet_at run m' (W.target q) hAs).1
                      exact hNeO hE
                    rw [hEqO]; unfold wakeInput wake
                    by_cases hSt : (r.stateAt m' (.inl (W.target q))).stopped = true
                    · simp only [hSt, ↓reduceIte]; exact hIH
                    · simp only [hSt, ↓reduceIte, hAw]; exact hIH
                  | internal _ _ => exact (hNeO hPart.2.2.2.2.1).elim
          have hPartS0 := (run.2 s0 _ _ hSend0).2 (.inl (W.target q))
          have hLocalS0 : localStep W.toLinks (W.target q) (r.stateAt s0 (.inl (W.target q)))
              (.send (W.reverse q) (.initiate L f_x .searching))
              (t0 (.inl (W.target q))) := by
            unfold Participates at hPartS0; split at hPartS0
            · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, W.source_reverse]
            · exact hPartS0
          rcases hLocalS0 with ⟨_, _, tlS0, hHdS0, hEqS0⟩
          have hPostS0 : r.stateAt (s0 + 1) = t0 := by simp only [Path.stateAt, hSend0]
          have hMemS01 := (hWinQc (s0 + 1) (by omega) hs0LtAc).1
          rw [W.source_reverse, hPostS0, hEqS0] at hMemS01
          rcases hStepO s0 hjbLtS0 le_rfl with h1 | h2
          · rw [h1] at hHdS0; cases (Prod.mk.inj (List.cons.inj hHdS0).1).2
          · rw [h2] at hHdS0; cases (List.cons.inj hHdS0).2; cases hMemS01
        · have hNbJb1 : (r.stateAt (j_b + 1) (.inl (W.target q))).status (W.reverse q) ≠ .basic := by
            have hPostB : r.stateAt (j_b + 1) = u_b := by simp only [Path.stateAt, hEvB]
            have hEffB := service_head_effect run.2 hEvB hHdB
            let sB : State Port := {r.stateAt j_b (.inl (W.target q)) with inbox := tl_b}
            rw [hPostB, hEffB]
            change (dispatch (W.incident (W.target q)) W.weight sB (W.reverse q) (.connect k_x)).status (W.reverse q) ≠ .basic
            unfold dispatch receiveConnect; dsimp only
            have hNotLtB : ¬ k_x < (wake (W.incident (W.target q)) W.weight sB).level :=
              Nat.not_lt_of_ge hLeKx
            have hNbB : (wake (W.incident (W.target q)) W.weight sB).status (W.reverse q) ≠ .basic :=
              hDoneB.resolve_left hNotLtB
            rw [ite_eq_right hNotLtB, ite_eq_right hNbB]
            exact hNbB
          have hPostQc : r.stateAt (q_c + 1) = u_qc := by simp only [Path.stateAt, hEvQc]
          have hStagedQc : (W.reverse q, Packet.connect l_c) ∈ (u_qc (.inl (W.source (W.reverse q)))).outbox :=
            hPostQc ▸ (hWinQc (q_c + 1) (Nat.lt_succ_self q_c) hqcLtAc).1
          have hNbQc : (r.stateAt q_c (.inl (W.target q))).status (W.reverse q) ≠ .basic :=
            non_basic_persists_cc run (by omega : j_b + 1 ≤ q_c) hNbJb1
          cases hStQc : (r.stateAt q_c (.inl (W.target q))).status (W.reverse q) with
          | basic => exact hNbQc hStQc
          | branch =>
            have hStQc' : (r.stateAt q_c (.inl (W.source (W.reverse q)))).status (W.reverse q) = .branch := by
              rwa [W.source_reverse]
            rcases actual_connect_generation run hEvQc hAbsQc hStagedQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
            · have hB := (sleeping_quiet_at run q_c (W.source (W.reverse q)) hW.1).2.2 (W.reverse q)
              rw [hB] at hStQc'; cases hStQc'
            · cases hC with
              | wakingConnect hW | wakingTest hW =>
                have hB := (sleeping_quiet_at run q_c (W.source (W.reverse q)) hW.1).2.2 (W.reverse q)
                rw [hB] at hStQc'; cases hStQc'
              | parentReport hR | changeRoot hR => exact hR.2.1 hStQc'
          | rejected =>
            exact wave_boundary_not_rejected_at_connect_staging run minimum distinct onePort
              hEvQc hAbsQc hStagedQc (by rwa [W.source_reverse])
      have hdcLtD0 : d_c < d0 :=
        wire_occurrence_receive_lt_of_send_lt hacLtS0 hSendC hMatchC hMatch0
      have hNotAtJx : (d_c, q, Packet.connect l_c) ∉ inboxOccurrences W.toLinks r x j_x :=
        fifo_connect_before_initiate_leaves_before_install run hSrcQ hdcLtD0 hd0LtJx hRecvC hRecv0 hBrD0 hOccJx
      have hAbsentLater : ∀ k, j_x ≤ k → (d_c, q, Packet.connect l_c) ∉ inboxOccurrences W.toLinks r x k := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => exact hNotAtJx
        | succ m' hm' ih =>
          intro hIn
          cases hEvM : r.events.get? m' with
          | none => simp only [inboxOccurrences, hEvM] at hIn; exact ih hIn
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            cases actM with
            | receive e_r pkt_r =>
              by_cases hT : W.target e_r = x
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn
                rcases hIn with hOld | hEq
                · exact ih hOld
                · have := (Prod.mk.inj hEq).1; omega
              · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte] at hIn; exact ih hIn
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              simp only [inboxOccurrences, hEvM] at hIn; exact ih hIn
            | internal y x' =>
              cases x'
              by_cases hY : y = x
              · subst y
                simp only [inboxOccurrences, hEvM, ↓reduceIte] at hIn
                cases hCur : inboxOccurrences W.toLinks r x m' with
                | nil => rw [hCur] at hIn; simp at hIn
                | cons hd tl =>
                  rw [hCur] at hIn ih
                  split_ifs at hIn
                  · simp only [List.tail_cons, List.take_succ_cons, List.take_zero,
                      List.mem_append, List.mem_singleton] at hIn
                    rcases hIn with hT | hH
                    · exact ih (List.mem_cons_of_mem _ hT)
                    · exact ih (hH ▸ List.mem_cons_self ..)
                  · exact ih (List.mem_cons_of_mem _ hIn)
              · simp only [inboxOccurrences, hEvM, hY, ↓reduceIte] at hIn; exact ih hIn
      exact hAbsentLater j_s hjxLtJs.le (hOccJs ▸ List.mem_cons_self ..)
  · have hLevA : (r.stateAt a (.inl x)).level = L := by
      have h1 := hNoDropMono x (by omega : j_x + 1 ≤ a)
      have h2 := hNoDropMono x (by omega : a ≤ n)
      have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
      have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = L := by
        rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
      omega
    omega

/-- **Sub-phase 3 (Timed Component Settling)**: from a cut `m1` where `0 < l`,
`∀ y, l ≤ level(m1, y)`, and `completedLevels W r m1 i = l`, within
`(4 * Fintype.card Port + 4 * Fintype.card Node + 4) • StaticHopCap` of `m1`,
either `(CompletedJoinGraph W r m3).Preconnected`, or `l + 1 ≤ completedLevels W r m3 i`,
or every node `x` in `i`'s `CompletedJoinGraph W r m1` component has `phase(m3, x) ≠ .searching`. -/
theorem ghs_timed_component_settled_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (ell ellH d : Duration)
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {m1 l : Nat} (hlPos : 0 < l) (i : Node)
    (hAllLe : ∀ y, l ≤ (r.stateAt m1 (.inl y)).level)
    (hCompI : completedLevels W r m1 i = l) :
    ∃ m3 ≥ m1,
      time m3 ≤ time m1 +
        (4 * Fintype.card Port + 4 * Fintype.card Node + 4) •
          StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m3).Preconnected ∨
        l + 1 ≤ completedLevels W r m3 i ∨
        ∀ x, (CompletedJoinGraph W r m1).Reachable i x →
          (r.stateAt m3 (.inl x)).phase ≠ .searching) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have hHop0 : (0 : ℝ≥0) ≤ Δ := zero_le
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b} z, a ≤ b → (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k z)
  have hAwakeFrom : ∀ z k, m1 ≤ k → (r.stateAt k (.inl z)).phase ≠ .asleep := by
    intro z k hk hAs
    have hZ := coreless_level_invariant.stateAt run k z (sleeping_core_invariant.stateAt run k z hAs)
    have hGe := (hAllLe z).trans (hNoDropMono z hk); omega
  have hCompGeL : ∀ t z, m1 ≤ t → l ≤ completedLevels W r t z := fun t z ht =>
    ((hAllLe z).trans (hNoDropMono z ht)).trans ((hCert t).ext.boundary.upper z)
  -- Persistence of `testing = none` while `completedLevels = l`.
  have hTestingNonePersists : ∀ {a b} z, m1 ≤ a → a ≤ b →
      completedLevels W r b z = l →
      (r.stateAt a (.inl z)).testing = none →
      (r.stateAt b (.inl z)).testing = none := by
    intro a b z hm1a hab hCompB hTa
    induction b, hab using Nat.le_induction with
    | base => exact hTa
    | succ k hak ih =>
      have hCompK : completedLevels W r k z = l := by
        have h1 := hCompGeL k z (hm1a.trans hak)
        have h2 : completedLevels W r k z ≤ completedLevels W r (k + 1) z :=
          completedLevels_mono (r := r) W (Nat.le_succ k) z
        omega
      have hTk := ih hCompK
      cases hEv : r.events.get? k with
      | none => simp only [Path.stateAt, hEv]; exact hTk
      | some ap =>
        rcases ap with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart := (run.2 k act u hEv).2 (.inl z)
        unfold Participates at hPart; split at hPart
        · rw [hPart]; exact hTk
        · cases act with
          | send _ _ => rcases hPart with ⟨_, _, _, _, hE⟩; rw [hE]; exact hTk
          | receive _ _ | stop _ => rcases hPart with ⟨_, hE⟩; rw [hE]; exact hTk
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'; rcases hPart with ⟨_, hE⟩; rw [hE]
            unfold wakeInput wake
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            by_cases hS : (r.stateAt k (.inl z)).stopped = true
            · simp [hS, hTk]
            · simp [hS, hAw, hTk]
          | internal y x' =>
            cases x'; rcases hPart with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
            obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
            rw [hE]; unfold handle; rw [hInb]; dsimp only
            let s0 : State Port := {r.stateAt k (.inl z) with inbox := tl}
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            have hWk0 : wake (W.incident z) W.weight s0 = s0 := by unfold wake; simp [s0, hAw]
            have hRelT : ∀ st : State Port, st.testing = none → (relayReport st).testing = none := by
              intro st hT; unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hT]
              · exact hT
            have hFolT : ∀ st : State Port, st.testing = none → (followBest st).testing = none := by
              intro st hT; unfold followBest; cases st.bestHop with
              | none => exact hT
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hT]
            cases pkt with
            | initiate li fi md =>
              exfalso
              have hStrict := wave_boundary_strict_install_global run minimum distinct onePort k z q li fi md tl u hEv hInb
              have hLevK : l ≤ (r.stateAt k (.inl z)).level := (hAllLe z).trans (hNoDropMono z (hm1a.trans hak))
              have hLevK1 : (r.stateAt (k + 1) (.inl z)).level = li := by
                rw [hPost, service_head_effect run.2 hEv hInb]; exact dispatch_initiate_sets_level ..
              have hUp := (hCert (k + 1)).ext.boundary.upper z
              omega
            | connect kc =>
              change (dispatch (W.incident z) W.weight s0 q (.connect kc)).testing = none
              unfold dispatch receiveConnect; dsimp only; rw [hWk0]
              by_cases h1 : kc < s0.level
              · rw [ite_eq_left h1]; cases s0.core with
                | none => exact hTk
                | some _ => dsimp only; split_ifs <;> exact hTk
              · rw [ite_eq_right h1]; by_cases h2 : s0.status q = .basic
                · rw [ite_eq_left h2]; exact hTk
                · rw [ite_eq_right h2]; exact hTk
            | test lt ft =>
              change (dispatch (W.incident z) W.weight s0 q (.test lt ft)).testing = none
              unfold dispatch receiveTest; dsimp only; rw [hWk0]
              by_cases h1 : lt > s0.level
              · rw [ite_eq_left h1]; exact hTk
              · rw [ite_eq_right h1]; by_cases h2 : ft ≠ s0.core
                · rw [ite_eq_left h2]; exact hTk
                · rw [ite_eq_right h2]
                  have hNeT : s0.testing ≠ some q := by rw [show s0.testing = none from hTk]; simp
                  rw [ite_eq_right hNeT]; simp [emit, rejectBasic]; split_ifs <;> exact hTk
            | accept =>
              exfalso
              obtain ⟨_, _, _, _, hOcc, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInb
              obtain ⟨_, _, _, hTgt⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc ▸ List.mem_cons_self ..)
              rw [W.target_reverse] at hTgt
              have hInv := (hCert k).ext.boundary.counts q
              rw [hTgt, hTk] at hInv; simp only [reduceCtorEq, ↓reduceIte] at hInv
              have hPos : 0 < countOn W.toLinks (r.stateAt k) (W.reverse q) testReply := by
                unfold countOn pendingOn
                rw [W.target_reverse, W.reverse_reverse, hTgt, hInb, portPayloads_cons_self]
                simp only [List.countP_append, List.countP_cons, testReply, ite_true]; omega
              unfold probeMessages at hInv; omega
            | reject =>
              exfalso
              obtain ⟨_, _, _, _, hOcc, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInb
              obtain ⟨_, _, _, hTgt⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc ▸ List.mem_cons_self ..)
              rw [W.target_reverse] at hTgt
              have hInv := (hCert k).ext.boundary.counts q
              rw [hTgt, hTk] at hInv; simp only [reduceCtorEq, ↓reduceIte] at hInv
              have hPos : 0 < countOn W.toLinks (r.stateAt k) (W.reverse q) testReply := by
                unfold countOn pendingOn
                rw [W.target_reverse, W.reverse_reverse, hTgt, hInb, portPayloads_cons_self]
                simp only [List.countP_append, List.countP_cons, testReply, ite_true]; omega
              unfold probeMessages at hInv; omega
            | report w =>
              change (dispatch (W.incident z) W.weight s0 q (.report w)).testing = none
              unfold dispatch receiveReport; dsimp only; split_ifs
              · exact hRelT _ (by unfold updateBest; split_ifs <;> exact hTk)
              · exact hTk
              · exact hFolT _ hTk
              · exact hTk
              · exact hTk
            | changeRoot =>
              change (dispatch (W.incident z) W.weight s0 q .changeRoot).testing = none
              unfold dispatch; exact hFolT _ hTk
  -- Persistence of `phase ≠ .searching` while `completedLevels = l`.
  have hNonSearchingPersists : ∀ {a b} z, m1 ≤ a → a ≤ b →
      completedLevels W r b z = l →
      (r.stateAt a (.inl z)).phase ≠ .searching →
      (r.stateAt b (.inl z)).phase ≠ .searching := by
    intro a b z hm1a hab hCompB hNSa
    induction b, hab using Nat.le_induction with
    | base => exact hNSa
    | succ k hak ih =>
      have hCompK : completedLevels W r k z = l := by
        have h1 := hCompGeL k z (hm1a.trans hak)
        have h2 : completedLevels W r k z ≤ completedLevels W r (k + 1) z :=
          completedLevels_mono (r := r) W (Nat.le_succ k) z
        omega
      have hNSk := ih hCompK
      cases hEv : r.events.get? k with
      | none => simp only [Path.stateAt, hEv]; exact hNSk
      | some ap =>
        rcases ap with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart := (run.2 k act u hEv).2 (.inl z)
        unfold Participates at hPart; split at hPart
        · rw [hPart]; exact hNSk
        · cases act with
          | send _ _ => rcases hPart with ⟨_, _, _, _, hE⟩; rw [hE]; exact hNSk
          | receive _ _ | stop _ => rcases hPart with ⟨_, hE⟩; rw [hE]; exact hNSk
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'; rcases hPart with ⟨_, hE⟩; rw [hE]
            unfold wakeInput wake
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            by_cases hS : (r.stateAt k (.inl z)).stopped = true
            · simp [hS, hNSk]
            · simp [hS, hAw, hNSk]
          | internal y x' =>
            cases x'; rcases hPart with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
            obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
            rw [hE]; unfold handle; rw [hInb]; dsimp only
            let s0 : State Port := {r.stateAt k (.inl z) with inbox := tl}
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            have hWk0 : wake (W.incident z) W.weight s0 = s0 := by unfold wake; simp [s0, hAw]
            have hRelNS : ∀ st : State Port, st.phase ≠ .searching → (relayReport st).phase ≠ .searching := by
              intro st hP; unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hP]
              · exact hP
            have hFolNS : ∀ st : State Port, st.phase ≠ .searching → (followBest st).phase ≠ .searching := by
              intro st hP; unfold followBest; cases st.bestHop with
              | none => exact hP
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hP]
            have hPrNS : ∀ st : State Port, st.phase ≠ .searching →
                (probe (W.incident z) W.weight st).phase ≠ .searching := by
              intro st hP; unfold probe
              cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident z)) with
              | none => exact hRelNS {st with testing := none} hP
              | some _ => simp [emit, hP]
            cases pkt with
            | initiate li fi md =>
              exfalso
              have hStrict := wave_boundary_strict_install_global run minimum distinct onePort k z q li fi md tl u hEv hInb
              have hLevK : l ≤ (r.stateAt k (.inl z)).level := (hAllLe z).trans (hNoDropMono z (hm1a.trans hak))
              have hLevK1 : (r.stateAt (k + 1) (.inl z)).level = li := by
                rw [hPost, service_head_effect run.2 hEv hInb]; exact dispatch_initiate_sets_level ..
              have hUp := (hCert (k + 1)).ext.boundary.upper z
              omega
            | connect kc =>
              change (dispatch (W.incident z) W.weight s0 q (.connect kc)).phase ≠ .searching
              unfold dispatch receiveConnect; dsimp only; rw [hWk0]
              by_cases h1 : kc < s0.level
              · rw [ite_eq_left h1]; cases s0.core with
                | none => exact hNSk
                | some _ => dsimp only; split_ifs <;> exact hNSk
              · rw [ite_eq_right h1]; by_cases h2 : s0.status q = .basic
                · rw [ite_eq_left h2]; exact hNSk
                · rw [ite_eq_right h2]; exact hNSk
            | test lt ft =>
              change (dispatch (W.incident z) W.weight s0 q (.test lt ft)).phase ≠ .searching
              unfold dispatch receiveTest; dsimp only; rw [hWk0]
              by_cases h1 : lt > s0.level
              · rw [ite_eq_left h1]; exact hNSk
              · rw [ite_eq_right h1]; by_cases h2 : ft ≠ s0.core
                · rw [ite_eq_left h2]; exact hNSk
                · rw [ite_eq_right h2]; by_cases h3 : s0.testing = some q
                  · rw [ite_eq_left h3]
                    apply hPrNS; unfold rejectBasic; split_ifs <;> exact hNSk
                  · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hNSk
            | accept =>
              change (dispatch (W.incident z) W.weight s0 q .accept).phase ≠ .searching
              unfold dispatch; exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hNSk)
            | reject =>
              change (dispatch (W.incident z) W.weight s0 q .reject).phase ≠ .searching
              unfold dispatch; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hNSk
            | report w =>
              change (dispatch (W.incident z) W.weight s0 q (.report w)).phase ≠ .searching
              unfold dispatch receiveReport; dsimp only; split_ifs
              · exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hNSk)
              · exact hFolNS _ hNSk
              · simp
              · exact hNSk
            | changeRoot =>
              change (dispatch (W.incident z) W.weight s0 q .changeRoot).phase ≠ .searching
              unfold dispatch; exact hFolNS _ hNSk
  -- Step 1: Clear all probes across all level-`l` nodes simultaneously (`m2`, within `(4P + 4) • Δ`).
  have hProbeEach : ∀ x : Node, ∃ mx ≥ m1,
      time mx ≤ time m1 + (4 * Fintype.card Port + 4) • Δ ∧
      (completedLevels W r m1 x = l →
        (CompletedJoinGraph W r mx).Preconnected ∨
        l + 1 ≤ completedLevels W r mx x ∨
        (r.stateAt mx (.inl x)).testing = none) := by
    intro x
    by_cases hCx : completedLevels W r m1 x = l
    · obtain ⟨mx, hmx, hTm, hRes⟩ := ghs_timed_probe_clears_global run clock networkConnected minimum distinct onePort
        sendCaps handleCaps wireCaps live hlPos x hAllLe hCx
      exact ⟨mx, hmx, hTm, fun _ => hRes⟩
    · exact ⟨m1, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), fun h => (hCx h).elim⟩
  choose mx hmxGe hmxTime hmxRes using hProbeEach
  let m2 := max m1 (Finset.univ.sup mx)
  have hm1m2 : m1 ≤ m2 := le_max_left _ _
  have hmxLeM2 : ∀ x, mx x ≤ m2 := fun x => (Finset.le_sup (Finset.mem_univ x)).trans (le_max_right _ _)
  have hTimeM2 : time m2 ≤ time m1 + (4 * Fintype.card Port + 4) • Δ := by
    dsimp only [m2]
    rcases le_total m1 (Finset.univ.sup mx) with hLe | hGe
    · rw [max_eq_right hLe]
      obtain ⟨x0, _, hx0⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty mx
      rw [hx0]; exact hmxTime x0
    · rw [max_eq_left hGe]; exact le_add_of_nonneg_right (nsmul_nonneg hHop0 _)
  -- If `Preconnected` already at `m2`, done!
  by_cases hPreM2 : (CompletedJoinGraph W r m2).Preconnected
  · exact ⟨m2, hm1m2, hTimeM2.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPreM2⟩
  -- Now every node `x` with `completedLevels W r m2 x = l` has `testing(m2, x) = none`!
  have hAllTestingNone : ∀ t ≥ m2, ∀ x, completedLevels W r t x = l →
      (r.stateAt t (.inl x)).testing = none := by
    intro t ht x hCxt
    have hCx1 : completedLevels W r m1 x = l := by
      have h1 := hCompGeL m1 x le_rfl
      have h2 : completedLevels W r m1 x ≤ completedLevels W r t x :=
        completedLevels_mono (r := r) W (hm1m2.trans ht) x
      omega
    rcases hmxRes x hCx1 with hPreX | hUpX | hNoneX
    · exfalso; exact hPreM2 (fun u v => (hPreX u v).mono (completed_join_graph_mono W (hmxLeM2 x)))
    · exfalso
      have hMono : completedLevels W r (mx x) x ≤ completedLevels W r t x :=
        completedLevels_mono (r := r) W ((hmxLeM2 x).trans ht) x
      omega
    · exact hTestingNonePersists x (hmxGe x) ((hmxLeM2 x).trans ht) hCxt hNoneX
  -- Helper: any `.initiate l' f' .searching` send at `a ≥ m1` with `l ≤ l'` forces
  -- either `Preconnected` or `l + 1 ≤ completedLevels W r m' x` within `1 • Δ` of `t` (`a < t`)!
  have hSendInitAfterM1 : ∀ {t a l' f' : Nat} {x : Node} {q : Port} {t_s : Config Node Port},
      m1 ≤ a → a < t → W.source q = x → l ≤ l' →
      r.events.get? a = some (.send q (.initiate l' f' .searching), t_s) →
      ∃ m' ≥ t, time m' ≤ time t + Δ ∧
        ((CompletedJoinGraph W r m').Preconnected ∨ l + 1 ≤ completedLevels W r m' x) := by
    intro t a l' f' x q t_s hm1a hat hSrcQ hlLe hSendA
    have hAdjQ : (CompletedJoinGraph W r t).Adj x (W.target q) := by
      have h1 := (hCert a).ext.boundary.completedInitiate q l' f' .searching t_s hSendA
      rw [hSrcQ] at h1; exact completed_join_graph_mono W hat.le h1
    rcases sent_packet_serviced_or_pending run hSendA hat with ⟨_, j_y, _, u_y, tl_y, _, had, hdj, hjyt, _, _, hEvY, _, hHdY⟩ | hPend
    · have hajy : a < j_y := had.trans hdj
      refine ⟨t, le_rfl, le_add_of_nonneg_right hHop0, Or.inr ?_⟩
      have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
        j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvY hHdY
      have hLevJ : l ≤ (r.stateAt j_y (.inl (W.target q))).level :=
        (hAllLe (W.target q)).trans (hNoDropMono (W.target q) (hm1a.trans hajy.le))
      have hPostY : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
      have hLevY1 : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
        rw [hPostY, service_head_effect run.2 hEvY hHdY]; exact dispatch_initiate_sets_level ..
      have hUp := (hCert (j_y + 1)).ext.boundary.upper (W.target q)
      have hMono : completedLevels W r (j_y + 1) (W.target q) ≤ completedLevels W r t (W.target q) :=
        completedLevels_mono (r := r) W hjyt (W.target q)
      have hEqC := completedLevels_eq_of_reachable W hAdjQ.reachable
      omega
    · rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
          sendCaps handleCaps wireCaps live hPend (fun k hk => hAwakeFrom (W.target q) k ((hm1a.trans hat.le).trans hk)) with
        ⟨h, hth, hTimeH, hHalt⟩ | ⟨j_y, htj, u_y, tl_y, hEvY, hHdY, hTimeY⟩
      · exact ⟨h, hth, hTimeH, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target q) hHalt)⟩
      · refine ⟨j_y + 1, htj.trans (Nat.le_succ j_y), hTimeY, Or.inr ?_⟩
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
          j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvY hHdY
        have hLevJ : l ≤ (r.stateAt j_y (.inl (W.target q))).level :=
          (hAllLe (W.target q)).trans (hNoDropMono (W.target q) ((hm1a.trans hat.le).trans htj))
        have hPostY : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
        have hLevY1 : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
          rw [hPostY, service_head_effect run.2 hEvY hHdY]; exact dispatch_initiate_sets_level ..
        have hUp := (hCert (j_y + 1)).ext.boundary.upper (W.target q)
        have hAdjQ' : (CompletedJoinGraph W r (j_y + 1)).Adj x (W.target q) :=
          completed_join_graph_mono W (htj.trans (Nat.le_succ j_y)) hAdjQ
        have hEqC := completedLevels_eq_of_reachable W hAdjQ'.reachable
        omega
  -- Define the shrinking searching set `S(t)` of all nodes at level `l` still `.searching`.
  let S : Nat → Finset Node := fun t =>
    Finset.univ.filter (fun z => completedLevels W r t z = l ∧ (r.stateAt t (.inl z)).phase = .searching)
  have hSSub : ∀ {a b}, m1 ≤ a → a ≤ b → S b ⊆ S a := by
    intro a b hm1a hab z hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hCa : completedLevels W r a z = l := by
      have h1 := hCompGeL a z hm1a
      have h2 : completedLevels W r a z ≤ completedLevels W r b z := completedLevels_mono (r := r) W hab z
      omega
    refine ⟨hCa, ?_⟩
    by_contra hNSa
    exact hNonSearchingPersists z hm1a hab hz.1 hNSa hz.2
  -- Extract searching installation for any `z ∈ S t`.
  have hSearchInst : ∀ {t} z, m2 ≤ t → z ∈ S t →
      ∃ j_z < t, ∃ p_z f_z u_z tl_z,
        r.events.get? j_z = some (.internal z (), u_z) ∧
        (r.stateAt j_z (.inl z)).inbox = (p_z, .initiate l f_z .searching) :: tl_z ∧
        (r.stateAt t (.inl z)).parent = some p_z ∧
        NoInstallation r z (j_z + 1) t := by
    intro t z hm2t hz
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hz
    have hLevZ : (r.stateAt t (.inl z)).level = l := by
      have h1 := (hAllLe z).trans (hNoDropMono z (hm1m2.trans hm2t))
      have h2 := (hCert t).ext.boundary.upper z
      omega
    obtain ⟨p_0, hPar0, _⟩ := searching_work_invariant.stateAt run t z hz.2
    have hCoreZ : ∃ f_z, (r.stateAt t (.inl z)).core = some f_z := by
      cases hC : (r.stateAt t (.inl z)).core with
      | some f_z => exact ⟨f_z, rfl⟩
      | none =>
        exfalso
        have h0 := coreless_level_invariant.stateAt run t z hC
        omega
    obtain ⟨f_z, hCore⟩ := hCoreZ
    obtain ⟨j_z, hjLt, u_z, p_z, m_z, tl_z, hEvZ, hHdZ, hParZ, hNoIZ⟩ :=
      last_initiate_installs_current_report_tag run hCore
    cases m_z with
    | searching =>
      rw [hLevZ] at hHdZ
      exact ⟨j_z, hjLt, p_z, f_z, u_z, tl_z, hEvZ, hHdZ, hParZ, hNoIZ⟩
    | settled =>
      exfalso
      have hSettledPost : (r.stateAt (j_z + 1) (.inl z)).phase = .settled := by
        have hPost : r.stateAt (j_z + 1) = u_z := by simp only [Path.stateAt, hEvZ]
        rw [hPost, service_head_effect run.2 hEvZ hHdZ]
        simp [dispatch, receiveInitiate]
      have hNotS : ∀ k, j_z + 1 ≤ k → k ≤ t → (r.stateAt k (.inl z)).phase ≠ .searching := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => rw [hSettledPost]; decide
        | succ m' hm' ih =>
          have hIH := ih (by omega)
          cases hEvM : r.events.get? m' with
          | none => simp only [Path.stateAt, hEvM]; exact hIH
          | some ap =>
            rcases ap with ⟨actM, uM⟩
            have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
            rw [hPM]
            have hPartM := (run.2 m' actM uM hEvM).2 (.inl z)
            unfold Participates at hPartM; split at hPartM
            · rw [hPartM]; exact hIH
            · cases actM with
              | send _ _ => rcases hPartM with ⟨_, _, _, _, hE⟩; rw [hE]; exact hIH
              | receive _ _ | stop _ => rcases hPartM with ⟨_, hE⟩; rw [hE]; exact hIH
              | respond _ x' => exact x'.elim
              | invoke _ x' =>
                cases x'; rcases hPartM with ⟨_, hE⟩; rw [hE]; unfold wakeInput wake
                by_cases hS : (r.stateAt m' (.inl z)).stopped = true
                · simp [hS, hIH]
                · by_cases hAs : (r.stateAt m' (.inl z)).phase = .asleep
                  · simp only [hS, Bool.false_eq_true, ↓reduceIte, hAs]
                    cases least W.weight (W.incident z) <;> simp [emit, select]
                  · simp [hS, hAs, hIH]
              | internal y x' =>
                cases x'; rcases hPartM with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
                obtain ⟨⟨qM, pktM⟩, tlM, hInbM⟩ := List.exists_cons_of_ne_nil hNe
                rw [hE]; unfold handle; rw [hInbM]; dsimp only
                let sM : State Port := {r.stateAt m' (.inl z) with inbox := tlM}
                have hWkNS : (wake (W.incident z) W.weight sM).phase ≠ .searching := by
                  unfold wake; by_cases hAs : sM.phase = .asleep
                  · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident z) <;> simp [emit, select]
                  · simp [hAs, sM, hIH]
                have hRelNS : ∀ st : State Port, st.phase ≠ .searching → (relayReport st).phase ≠ .searching := by
                  intro st hP; unfold relayReport; split_ifs
                  · cases st.parent <;> simp [emit, hP]
                  · exact hP
                have hFolNS : ∀ st : State Port, st.phase ≠ .searching → (followBest st).phase ≠ .searching := by
                  intro st hP; unfold followBest; cases st.bestHop with
                  | none => exact hP
                  | some _ => dsimp only; split_ifs <;> simp [emit, select, hP]
                have hPrNS : ∀ st : State Port, st.phase ≠ .searching →
                    (probe (W.incident z) W.weight st).phase ≠ .searching := by
                  intro st hP; unfold probe
                  cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident z)) with
                  | none => exact hRelNS {st with testing := none} hP
                  | some _ => simp [emit, hP]
                cases pktM with
                | initiate lM fM modeM => exact (hNoIZ m' hm' hk2 uM qM lM fM modeM tlM hEvM hInbM).elim
                | connect kc =>
                  change (dispatch (W.incident z) W.weight sM qM (.connect kc)).phase ≠ .searching
                  unfold dispatch receiveConnect; dsimp only
                  by_cases h1 : kc < (wake (W.incident z) W.weight sM).level
                  · rw [ite_eq_left h1]; cases (wake (W.incident z) W.weight sM).core with
                    | none => exact hWkNS
                    | some _ => dsimp only; split_ifs <;> exact hWkNS
                  · rw [ite_eq_right h1]; by_cases h2 : (wake (W.incident z) W.weight sM).status qM = .basic
                    · rw [ite_eq_left h2]; exact hWkNS
                    · rw [ite_eq_right h2]; exact hWkNS
                | test lt ft =>
                  change (dispatch (W.incident z) W.weight sM qM (.test lt ft)).phase ≠ .searching
                  unfold dispatch receiveTest; dsimp only
                  by_cases h1 : lt > (wake (W.incident z) W.weight sM).level
                  · rw [ite_eq_left h1]; exact hWkNS
                  · rw [ite_eq_right h1]; by_cases h2 : ft ≠ (wake (W.incident z) W.weight sM).core
                    · rw [ite_eq_left h2]; exact hWkNS
                    · rw [ite_eq_right h2]; by_cases h3 : (wake (W.incident z) W.weight sM).testing = some qM
                      · rw [ite_eq_left h3]; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hWkNS
                      · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hWkNS
                | accept =>
                  change (dispatch (W.incident z) W.weight sM qM .accept).phase ≠ .searching
                  unfold dispatch; exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hIH)
                | reject =>
                  change (dispatch (W.incident z) W.weight sM qM .reject).phase ≠ .searching
                  unfold dispatch; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hIH
                | report w =>
                  change (dispatch (W.incident z) W.weight sM qM (.report w)).phase ≠ .searching
                  unfold dispatch receiveReport; dsimp only; split_ifs
                  · exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hIH)
                  · exact hFolNS _ hIH
                  · simp
                  · exact hIH
                | changeRoot =>
                  change (dispatch (W.incident z) W.weight sM qM .changeRoot).phase ≠ .searching
                  unfold dispatch; exact hFolNS _ hIH
      exact hNotS t hjLt le_rfl hz.2
  -- Single-step progress: if `S t` is nonempty (`m2 ≤ t`), within `4 • Δ` either `Preconnected` or `(S t').card < (S t).card`!
  have hOneDrop : ∀ t, m2 ≤ t → (S t).Nonempty →
      ∃ t' ≥ t, time t' ≤ time t + 4 • Δ ∧
        ((CompletedJoinGraph W r t').Preconnected ∨ (S t').card < (S t).card) := by
    intro t hm2t hNonempty
    have hCardDrop : ∀ {t'} {x}, t ≤ t' → x ∈ S t → x ∉ S t' → (S t').card < (S t).card := by
      intro t' x htt' hxIn hxOut
      exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨hSSub (hm1m2.trans hm2t) htt', fun hEq => hxOut (hEq ▸ hxIn)⟩)
    -- Pick `x ∈ S t` with MAXIMAL installation time `j_x < t`!
    have hExInst : ∃ k < t, ∃ z ∈ S t, ∃ p_z f_z u_z tl_z,
        r.events.get? k = some (.internal z (), u_z) ∧
        (r.stateAt k (.inl z)).inbox = (p_z, .initiate l f_z .searching) :: tl_z ∧
        (r.stateAt t (.inl z)).parent = some p_z ∧
        NoInstallation r z (k + 1) t := by
      obtain ⟨z0, hz0⟩ := hNonempty
      obtain ⟨j0, hj0, p0, f0, u0, tl0, h1, h2, h3, h4⟩ := hSearchInst z0 hm2t hz0
      exact ⟨j0, hj0, z0, hz0, p0, f0, u0, tl0, h1, h2, h3, h4⟩
    have hMax : ∃ j_x, (j_x < t ∧ ∃ x ∈ S t, ∃ p_x f_x u_x tl_x,
        r.events.get? j_x = some (.internal x (), u_x) ∧
        (r.stateAt j_x (.inl x)).inbox = (p_x, .initiate l f_x .searching) :: tl_x ∧
        (r.stateAt t (.inl x)).parent = some p_x ∧
        NoInstallation r x (j_x + 1) t) ∧
        ∀ k > j_x, ¬ (k < t ∧ ∃ z ∈ S t, ∃ p_z f_z u_z tl_z,
          r.events.get? k = some (.internal z (), u_z) ∧
          (r.stateAt k (.inl z)).inbox = (p_z, .initiate l f_z .searching) :: tl_z ∧
          (r.stateAt t (.inl z)).parent = some p_z ∧
          NoInstallation r z (k + 1) t) := by
      let P : Nat → Prop := fun k =>
        k < t ∧ ∃ z ∈ S t, ∃ p_z f_z u_z tl_z,
          r.events.get? k = some (.internal z (), u_z) ∧
          (r.stateAt k (.inl z)).inbox = (p_z, .initiate l f_z .searching) :: tl_z ∧
          (r.stateAt t (.inl z)).parent = some p_z ∧
          NoInstallation r z (k + 1) t
      have hAux : ∀ d k, P k → t - k ≤ d → ∃ j, P j ∧ ∀ k' > j, ¬ P k' := by
        intro d
        induction d with
        | zero => intro k hk hle; exact ⟨k, hk, fun k' hk' hp => by have := hp.1; omega⟩
        | succ d ih =>
          intro k hk hle
          by_cases hEx : ∃ k' > k, P k'
          · obtain ⟨k', hk', hp'⟩ := hEx
            exact ih k' hp' (by have := hp'.1; omega)
          · push Not at hEx; exact ⟨k, hk, hEx⟩
      obtain ⟨k0, hk0⟩ := hExInst
      exact hAux t k0 hk0 (Nat.sub_le t k0)
    obtain ⟨j_x, ⟨hjxLtT, x, hxSt, p_x, f_x, u_x, tl_x, hEvX, hHdX, hParXt, hNoIXt⟩, hMaxJ⟩ := hMax
    have hOwnPx : W.source p_x = x := by
      obtain ⟨_, _, _, _, hOccPx, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdX
      obtain ⟨_, _, _, hTgtPx⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOccPx ▸ List.mem_cons_self ..)
      rwa [W.target_reverse] at hTgtPx
    have hDueZero : (r.stateAt j_x (.inl x)).reportsDue = 0 :=
      wave_boundary_installation_prestate_reportsDue_zero run minimum distinct onePort hEvX hHdX
    -- Step A (`1 • Δ`): drain `x`'s outbox to `t1 ≥ t`.
    obtain ⟨t1, htt1, hTime1, hOut1⟩ := ghs_timed_outbox_empty_deadline run clock (ellH := ellH) (d := d) sendCaps live (t := t) x
    by_cases hxSt1 : x ∈ S t1
    · -- `x` is still in `S t1`, so `completedLevels W r t1 x = l`, `phase(t1, x) = .searching`, `testing(t1, x) = none`.
      have hCx1 : completedLevels W r t1 x = l := (Finset.mem_filter.mp hxSt1).2.1
      have hNoIX1 : NoInstallation r x (j_x + 1) t1 := by
        intro k hk1 hk2 u q' li fi md tl hEv hHd
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort k x q' li fi md tl u hEv hHd
        have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
        have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = l := by
          rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
        have hPostK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
        have hLevK1 : (r.stateAt (k + 1) (.inl x)).level = li := by
          rw [hPostK, service_head_effect run.2 hEv hHd]; exact dispatch_initiate_sets_level ..
        have h1 := hNoDropMono x hk1
        have h2 := hNoDropMono x (Nat.succ_le_of_lt hk2)
        rw [Nat.succ_eq_add_one] at h2
        have hUp := (hCert t1).ext.boundary.upper x
        omega
      let sends1 := (List.range' (j_x + 1) (t1 - (j_x + 1))).filter (fun k =>
        decide (∃ q l' f' t_s, W.source q = x ∧
          r.events.get? k = some (.send q (.initiate l' f' .searching), t_s)))
      -- Check if ANY `a ∈ sends1` has `a ≥ m1`:
      by_cases hLateSend1 : ∃ a ∈ sends1, m1 ≤ a
      · obtain ⟨a, haMem, hm1a⟩ := hLateSend1
        simp only [sends1, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at haMem
        obtain ⟨⟨haLo, haHi⟩, q, l', f', t_s, hSrcQ, hSendA⟩ := haMem
        have hLevA : (r.stateAt a (.inl x)).level = l := by
          have h1 := (hAllLe x).trans (hNoDropMono x hm1a)
          have h2 := (hNoDropMono x (by omega : a ≤ t1)).trans ((hCert t1).ext.boundary.upper x)
          omega
        have hlLe : l ≤ l' := by
          have hTag := sent_initiate_advertises_current_tag_or_successor run hSendA
          rw [hSrcQ] at hTag; rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
        obtain ⟨m', ht1m', hTm', hPreOrUp⟩ := hSendInitAfterM1 (t := t1) hm1a (by omega) hSrcQ hlLe hSendA
        refine ⟨m', htt1.trans ht1m', ?_, ?_⟩
        · calc time m' ≤ time t1 + Δ := hTm'
            _ ≤ (time t + Δ) + Δ := add_le_add hTime1 le_rfl
            _ ≤ time t + 4 • Δ := by rw [add_assoc, ← two_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
        · rcases hPreOrUp with hPre | hUp
          · exact Or.inl hPre
          · exact Or.inr (hCardDrop (htt1.trans ht1m') hxSt (fun hIn => by
              have := (Finset.mem_filter.mp hIn).2.1; omega))
      · -- All `a ∈ sends1` satisfy `a < m1 ≤ t`!
        push Not at hLateSend1
        -- For each `a ∈ sends1`, within `1 • Δ` of `t1`, either `Preconnected`, `l + 1 ≤ completedLevels W r _ x`,
        -- or `x` debits `(q, .report w)` at some `k_d ∈ (j_x, t2_a)` with `q ≠ p_x`!
        have hEachSend : ∀ a : Nat, ∃ ta ≥ t1, time ta ≤ time t1 + Δ ∧
            (a ∈ sends1 →
              (CompletedJoinGraph W r ta).Preconnected ∨
              l + 1 ≤ completedLevels W r ta x ∨
              ∃ q l' f' t_s d_y j_y u_dy u_y tl_y ltl_y k_d w t_d tl_d,
                W.source q = x ∧ q ≠ p_x ∧
                r.events.get? a = some (.send q (.initiate l' f' .searching), t_s) ∧
                a < d_y ∧ d_y < j_y ∧ j_y < t1 ∧
                r.events.get? d_y = some (.receive q (.initiate l' f' .searching), u_dy) ∧
                WireOccurrenceMatch r q a d_y ∧
                r.events.get? j_y = some (.internal (W.target q) (), u_y) ∧
                inboxOccurrences W.toLinks r (W.target q) j_y = (d_y, W.reverse q, .initiate l' f' .searching) :: ltl_y ∧
                (r.stateAt j_y (.inl (W.target q))).inbox = (W.reverse q, .initiate l' f' .searching) :: tl_y ∧
                j_x < k_d ∧ k_d < ta ∧
                r.events.get? k_d = some (.internal x (), t_d) ∧
                (r.stateAt k_d (.inl x)).inbox = (q, .report w) :: tl_d) := by
          intro a
          by_cases haMem : a ∈ sends1
          · have haLtM1 := hLateSend1 a haMem
            simp only [sends1, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at haMem
            obtain ⟨⟨haLo, haHi⟩, q, l', f', t_s, hSrcQ, hSendA⟩ := haMem
            have haLtT1 : a < t1 := by omega
            have hAdjQ : (CompletedJoinGraph W r t1).Adj x (W.target q) := by
              have h1 := (hCert a).ext.boundary.completedInitiate q l' f' .searching t_s hSendA
              rw [hSrcQ] at h1; exact completed_join_graph_mono W haLtT1.le h1
            have hCy1 : completedLevels W r t1 (W.target q) = l := by
              rw [← completedLevels_eq_of_reachable W hAdjQ.reachable, hCx1]
            have hLevX1 : (r.stateAt t1 (.inl x)).level = l := by
              have h1 := (hAllLe x).trans (hNoDropMono x (hm1m2.trans (hm2t.trans htt1)))
              have h2 := (hCert t1).ext.boundary.upper x; omega
            have hLevY1 : (r.stateAt t1 (.inl (W.target q))).level = l := by
              have h1 := (hAllLe (W.target q)).trans (hNoDropMono (W.target q) (hm1m2.trans (hm2t.trans htt1)))
              have h2 := (hCert t1).ext.boundary.upper (W.target q); omega
            have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
            have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = l := by
              rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
            have hLevA : (r.stateAt a (.inl x)).level = l := by
              have h1 := hNoDropMono x haLo
              have h2 := hNoDropMono x haLtT1.le; omega
            have hl'Ge : l ≤ l' := by
              have hTag := sent_initiate_advertises_current_tag_or_successor run hSendA
              rw [hSrcQ] at hTag; rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
            rcases sent_packet_serviced_or_pending run hSendA haLtT1 with
              ⟨d_y, j_y, u_dy, u_y, tl_y, ltl_y, hady, hdyjy, hjyt1, hRecvY, hMatchY, hEvY, hOccY, hHdY⟩ | hPendInit
            · have hajy : a < j_y := hady.trans hdyjy
              -- `y = W.target q` ALREADY installed `(W.reverse q, .initiate l' f' .searching)` at `j_y < t1`!
              have hPostY : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
              have hLevYPost : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
                rw [hPostY, service_head_effect run.2 hEvY hHdY]; exact dispatch_initiate_sets_level ..
              have hl'Eq : l' = l := by
                have hLe := hNoDropMono (W.target q) hjyt1
                rw [hLevYPost, hLevY1] at hLe; omega
              have hjyLtM1 : j_y < m1 := by
                by_contra hGe; push Not at hGe
                have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
                  j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvY hHdY
                have hLe := (hAllLe (W.target q)).trans (hNoDropMono (W.target q) hGe); omega
              have hjyLtT : j_y < t := hjyLtM1.trans_le (hm1m2.trans hm2t)
              have hNoIYt : NoInstallation r (W.target q) (j_y + 1) t := by
                intro k hk1 hk2 u q' li fi md tl hEv hHd
                have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
                  k (W.target q) q' li fi md tl u hEv hHd
                have hPostK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
                have hLevK1 : (r.stateAt (k + 1) (.inl (W.target q))).level = li := by
                  rw [hPostK, service_head_effect run.2 hEv hHd]; exact dispatch_initiate_sets_level ..
                have h1 := hNoDropMono (W.target q) hk1
                have h2 := hNoDropMono (W.target q) ((Nat.succ_le_of_lt hk2).trans htt1)
                rw [Nat.succ_eq_add_one] at h2; omega
              have hParYt : (r.stateAt t (.inl (W.target q))).parent = some (W.reverse q) := by
                have hMeta := metadata_preserved_without_installation run hjyLtT hNoIYt
                have hStart : (r.stateAt (j_y + 1) (.inl (W.target q))).parent = some (W.reverse q) := by
                  rw [hPostY, service_head_effect run.2 hEvY hHdY]
                  simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
                  cases least W.weight (List.filter (fun e => (r.stateAt j_y (.inl (W.target q))).status e == Status.basic) (W.incident (W.target q))) with
                  | none => split_ifs <;> rfl
                  | some _ => rfl
                exact hMeta.2.2.trans hStart
              have hNotSearchYt : (r.stateAt t (.inl (W.target q))).phase ≠ .searching := by
                intro hSY
                have hCyt : completedLevels W r t (W.target q) = l := by
                  have h1 := hCompGeL t (W.target q) (hm1m2.trans hm2t)
                  have h2 : completedLevels W r t (W.target q) ≤ completedLevels W r t1 (W.target q) :=
                    completedLevels_mono (r := r) W htt1 (W.target q)
                  omega
                exact hMaxJ j_y (by omega) ⟨hjyLtT, W.target q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCyt, hSY⟩,
                  W.reverse q, f', u_y, tl_y, hEvY, hl'Eq ▸ hHdY, hParYt, hNoIYt⟩
              have hNotSearchY1 : (r.stateAt t1 (.inl (W.target q))).phase ≠ .searching :=
                hNonSearchingPersists (W.target q) (hm1m2.trans hm2t) htt1 hCy1 hNotSearchYt
              have hQNePx : q ≠ p_x :=
                searching_epoch_initiate_send_ne_parent run minimum distinct onePort
                  (by omega) hajy hjyt1 hSrcQ hEvX hHdX hNoIX1 hSendA hEvY hHdY hLevX1 hLevY1 hl'Eq
              have hNoIY1 : NoInstallation r (W.target q) (j_y + 1) t1 := by
                intro k hk1 hk2 u q' li fi md tl hEv hHd
                have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
                  k (W.target q) q' li fi md tl u hEv hHd
                have hPostK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
                have hLevK1 : (r.stateAt (k + 1) (.inl (W.target q))).level = li := by
                  rw [hPostK, service_head_effect run.2 hEv hHd]; exact dispatch_initiate_sets_level ..
                have h1 := hNoDropMono (W.target q) hk1
                have h2 := hNoDropMono (W.target q) (Nat.succ_le_of_lt hk2)
                rw [Nat.succ_eq_add_one] at h2; omega
              have hParY1 : (r.stateAt t1 (.inl (W.source (W.reverse q)))).parent = some (W.reverse q) := by
                rw [W.source_reverse]
                have hMeta := metadata_preserved_without_installation run hjyt1 hNoIY1
                have hStart : (r.stateAt (j_y + 1) (.inl (W.target q))).parent = some (W.reverse q) := by
                  rw [hPostY, service_head_effect run.2 hEvY hHdY]
                  simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
                  cases least W.weight (List.filter (fun e => (r.stateAt j_y (.inl (W.target q))).status e == Status.basic) (W.incident (W.target q))) with
                  | none => split_ifs <;> rfl
                  | some _ => rfl
                exact hMeta.2.2.trans hStart
              obtain ⟨hParInstY⟩ := latest_parent_has_precise_initiate run hParY1
              have hInstEqJy : hParInstY.installation = j_y := by
                have h1 : ¬ j_y < hParInstY.installation := fun hLt => by
                  obtain ⟨uP, lP, fP, mP, tlP, hEvP, hHdP⟩ := hParInstY.actual
                  rw [W.source_reverse] at hEvP hHdP
                  exact hNoIY1 hParInstY.installation hLt hParInstY.installedBeforeObservation uP (W.reverse q) lP fP mP tlP hEvP hHdP
                have h2 : ¬ hParInstY.installation < j_y := fun hLt => by
                  have hEp := hParInstY.epoch
                  rw [W.source_reverse] at hEp
                  exact hEp j_y hLt hjyt1 u_y (W.reverse q) l' f' .searching tl_y hEvY hHdY
                omega
              have hModeEqS : hParInstY.mode = .searching := by
                have hEr := (inbox_occurrences_erase W.toLinks run (W.source (W.reverse q)) hParInstY.installation).symm
                rw [hParInstY.installedHead, List.map_cons] at hEr
                rw [W.source_reverse, hInstEqJy, hHdY] at hEr
                exact (Packet.initiate.inj (Prod.mk.inj (List.cons.inj hEr).1).2).2.2.symm
              have hRepY := searching_epoch_nonsearching_has_report_staged_or_sent run hParInstY hModeEqS hInstEqJy
                (by omega : j_y + 1 ≤ t1) le_rfl (by rw [W.source_reverse]; exact hNotSearchY1)
              have hRepStatus : (∃ k_d w t_d tl_d, j_x < k_d ∧ k_d < t1 ∧
                  r.events.get? k_d = some (.internal x (), t_d) ∧
                  (r.stateAt k_d (.inl x)).inbox = (q, .report w) :: tl_d) ∨
                  ∃ w, Packet.report w ∈ pendingOn W.toLinks (r.stateAt t1) (W.reverse q) := by
                rcases hRepY with ⟨w, hOutW⟩ | ⟨s_r, hjySr, hsrT1, w, t_r, hSendR⟩
                · right; refine ⟨w, ?_⟩
                  unfold pendingOn
                  exact List.mem_append_right _ (mem_portPayloads_iff.mpr hOutW)
                · rcases sent_packet_serviced_or_pending run hSendR hsrT1 with
                    ⟨_, k_d, _, t_d, tl_d, _, h1, h2, hkdT1, _, _, hEvKd, _, hHdKd⟩ | hPendR
                  · rw [W.target_reverse, hSrcQ] at hEvKd
                    rw [W.target_reverse, W.reverse_reverse, hSrcQ] at hHdKd
                    exact Or.inl ⟨k_d, w, t_d, tl_d, by omega, hkdT1, hEvKd, hHdKd⟩
                  · exact Or.inr ⟨w, hPendR⟩
              rcases hRepStatus with ⟨k_d, w, t_d, tl_d, h1, h2, h3, h4⟩ | ⟨w, hPendR⟩
              · exact ⟨t1, le_rfl, le_add_of_nonneg_right hHop0, fun _ =>
                  Or.inr (Or.inr ⟨q, l', f', t_s, d_y, j_y, u_dy, u_y, tl_y, ltl_y, k_d, w, t_d, tl_d,
                    hSrcQ, hQNePx, hSendA, hady, hdyjy, hjyt1, hRecvY, hMatchY, hEvY, hOccY, hHdY, h1, h2, h3, h4⟩)⟩
              · rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
                    sendCaps handleCaps wireCaps live hPendR
                    (fun k hk => hAwakeFrom (W.target (W.reverse q)) k ((hm1m2.trans (hm2t.trans htt1)).trans hk)) with
                  ⟨h, ht1h, hTimeH, hHalt⟩ | ⟨k_d, ht1kd, t_d, tl_d, hEvKd, hHdKd, hTimeKd⟩
                · exact ⟨h, ht1h, hTimeH, fun _ =>
                    Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target (W.reverse q)) hHalt)⟩
                · rw [W.target_reverse, hSrcQ] at hEvKd
                  rw [W.target_reverse, W.reverse_reverse, hSrcQ] at hHdKd
                  exact ⟨k_d + 1, ht1kd.trans (Nat.le_succ k_d), hTimeKd, fun _ =>
                    Or.inr (Or.inr ⟨q, l', f', t_s, d_y, j_y, u_dy, u_y, tl_y, ltl_y, k_d, w, t_d, tl_d,
                      hSrcQ, hQNePx, hSendA, hady, hdyjy, hjyt1, hRecvY, hMatchY, hEvY, hOccY, hHdY,
                      by omega, Nat.lt_succ_self k_d, hEvKd, hHdKd⟩)⟩
            · -- `q`'s `.initiate` is STILL pending at `t1`: within `1 • Δ`, `y` handles it → `l + 1 ≤ completedLevels`!
              rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
                  sendCaps handleCaps wireCaps live hPendInit
                  (fun k hk => hAwakeFrom (W.target q) k ((hm1m2.trans (hm2t.trans htt1)).trans hk)) with
                ⟨h, ht1h, hTimeH, hHalt⟩ | ⟨j_y, ht1jy, u_y, tl_y, hEvY, hHdY, hTimeY⟩
              · exact ⟨h, ht1h, hTimeH, fun _ =>
                  Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target q) hHalt)⟩
              · refine ⟨j_y + 1, ht1jy.trans (Nat.le_succ j_y), hTimeY, fun _ => Or.inr (Or.inl ?_)⟩
                have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
                  j_y (W.target q) (W.reverse q) l' f' .searching tl_y u_y hEvY hHdY
                have hLevJ : l ≤ (r.stateAt j_y (.inl (W.target q))).level :=
                  (hAllLe (W.target q)).trans (hNoDropMono (W.target q) ((hm1m2.trans (hm2t.trans htt1)).trans ht1jy))
                have hPostY : r.stateAt (j_y + 1) = u_y := by simp only [Path.stateAt, hEvY]
                have hLevY1 : (r.stateAt (j_y + 1) (.inl (W.target q))).level = l' := by
                  rw [hPostY, service_head_effect run.2 hEvY hHdY]; exact dispatch_initiate_sets_level ..
                have hUp := (hCert (j_y + 1)).ext.boundary.upper (W.target q)
                have hAdjQ' : (CompletedJoinGraph W r (j_y + 1)).Adj x (W.target q) :=
                  completed_join_graph_mono W (ht1jy.trans (Nat.le_succ j_y)) hAdjQ
                have hEqC := completedLevels_eq_of_reachable W hAdjQ'.reachable
                omega
          · exact ⟨t1, le_rfl, le_add_of_nonneg_right hHop0, fun h => (haMem h).elim⟩
        choose ta htaGe htaTime htaRes using hEachSend
        let t2 := max t1 (sends1.toFinset.sup ta)
        have ht1t2 : t1 ≤ t2 := le_max_left _ _
        have htaLeT2 : ∀ a ∈ sends1, ta a ≤ t2 := fun a ha =>
          (Finset.le_sup (List.mem_toFinset.mpr ha)).trans (le_max_right _ _)
        have hTime2 : time t2 ≤ time t1 + Δ := by
          dsimp only [t2]
          rcases le_total t1 (sends1.toFinset.sup ta) with hLe | hGe
          · rw [max_eq_right hLe]
            by_cases hEmp : sends1.toFinset = ∅
            · rw [hEmp, Finset.sup_empty]; exact (clock.mono (Nat.zero_le t1)).trans (le_add_of_nonneg_right hHop0)
            · obtain ⟨a0, _, ha0⟩ := Finset.exists_mem_eq_sup sends1.toFinset (Finset.nonempty_iff_ne_empty.mpr hEmp) ta
              rw [ha0]; exact htaTime a0
          · rw [max_eq_left hGe]; exact le_add_of_nonneg_right hHop0
        -- Step C (`1 • Δ`): drain `x`'s outbox to `t3 ≥ t2`.
        obtain ⟨t3, ht2t3, hTime3, hOut3⟩ := ghs_timed_outbox_empty_deadline run clock (ellH := ellH) (d := d) sendCaps live (t := t2) x
        by_cases hPre3 : (CompletedJoinGraph W r t3).Preconnected
        · refine ⟨t3, htt1.trans (ht1t2.trans ht2t3), ?_, Or.inl hPre3⟩
          calc time t3 ≤ time t2 + Δ := hTime3
            _ ≤ (time t1 + Δ) + Δ := add_le_add hTime2 le_rfl
            _ ≤ ((time t + Δ) + Δ) + Δ := add_le_add (add_le_add hTime1 le_rfl) le_rfl
            _ ≤ time t + 4 • Δ := by
              rw [add_assoc, add_assoc, ← two_nsmul, ← succ_nsmul']
              exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
        · by_cases hxSt3 : x ∈ S t3
          · -- `x` is STILL in `S t3`! Check if any send in `sends3` has `a ≥ m1`:
            have hCx3 : completedLevels W r t3 x = l := (Finset.mem_filter.mp hxSt3).2.1
            let sends3 := (List.range' (j_x + 1) (t3 - (j_x + 1))).filter (fun k =>
              decide (∃ q l' f' t_s, W.source q = x ∧
                r.events.get? k = some (.send q (.initiate l' f' .searching), t_s)))
            by_cases hLateSend3 : ∃ a ∈ sends3, m1 ≤ a
            · obtain ⟨a, haMem, hm1a⟩ := hLateSend3
              simp only [sends3, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at haMem
              obtain ⟨⟨haLo, haHi⟩, q, l', f', t_s, hSrcQ, hSendA⟩ := haMem
              have hLevA : (r.stateAt a (.inl x)).level = l := by
                have h1 := (hAllLe x).trans (hNoDropMono x hm1a)
                have h2 := (hNoDropMono x (by omega : a ≤ t3)).trans ((hCert t3).ext.boundary.upper x)
                omega
              have hlLe : l ≤ l' := by
                have hTag := sent_initiate_advertises_current_tag_or_successor run hSendA
                rw [hSrcQ] at hTag; rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
              obtain ⟨m', ht3m', hTm', hPreOrUp⟩ := hSendInitAfterM1 (t := t3) hm1a (by omega) hSrcQ hlLe hSendA
              refine ⟨m', htt1.trans (ht1t2.trans (ht2t3.trans ht3m')), ?_, ?_⟩
              · calc time m' ≤ time t3 + Δ := hTm'
                  _ ≤ (time t2 + Δ) + Δ := add_le_add hTime3 le_rfl
                  _ ≤ ((time t1 + Δ) + Δ) + Δ := add_le_add (add_le_add hTime2 le_rfl) le_rfl
                  _ ≤ (((time t + Δ) + Δ) + Δ) + Δ := add_le_add (add_le_add (add_le_add hTime1 le_rfl) le_rfl) le_rfl
                  _ = time t + 4 • Δ := by
                    rw [add_assoc, add_assoc, add_assoc, ← two_nsmul, ← succ_nsmul', ← succ_nsmul']
              · rcases hPreOrUp with hPre | hUp
                · exact Or.inl hPre
                · exact Or.inr (hCardDrop (htt1.trans (ht1t2.trans (ht2t3.trans ht3m'))) hxSt
                    (fun hIn => by have := (Finset.mem_filter.mp hIn).2.1; omega))
            · -- IMPOSSIBLE! `sends3 ⊆ sends1` and every `a ∈ sends1` was debited by `t2 ≤ t3`,
              -- contradicting `searching_epoch_positive_reportsDue_has_more_sends_than_debits` at `t3`!
              exfalso
              push Not at hLateSend3
              have hNoIX3 : NoInstallation r x (j_x + 1) t3 := by
                intro k hk1 hk2 u q' li fi md tl hEv hHd
                have hStrict := wave_boundary_strict_install_global run minimum distinct onePort k x q' li fi md tl u hEv hHd
                have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
                have hLevJ1 : (r.stateAt (j_x + 1) (.inl x)).level = l := by
                  rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
                have hPostK : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
                have hLevK1 : (r.stateAt (k + 1) (.inl x)).level = li := by
                  rw [hPostK, service_head_effect run.2 hEv hHd]; exact dispatch_initiate_sets_level ..
                have h1 := hNoDropMono x hk1
                have h2 := hNoDropMono x (Nat.succ_le_of_lt hk2)
                rw [Nat.succ_eq_add_one] at h2
                have hUp := (hCert t3).ext.boundary.upper x; omega
              have hPosDue3 : 0 < (r.stateAt t3 (.inl x)).reportsDue := by
                obtain ⟨_, _, hDue | hTest⟩ := searching_work_invariant.stateAt run t3 x (Finset.mem_filter.mp hxSt3).2.2
                · exact hDue
                · exact (hTest (hAllTestingNone t3 (hm2t.trans (htt1.trans (ht1t2.trans ht2t3))) x hCx3)).elim
              have hMore3 := searching_epoch_positive_reportsDue_has_more_sends_than_debits run
                (by omega : j_x < t3) hOwnPx hEvX hHdX hNoIX3 hDueZero
                (fun m _ hDeb => wave_boundary_positive_reportsDue_global run minimum distinct onePort m x hDeb)
                hOut3 hPosDue3
              let debits3 := (List.range' (j_x + 1) (t3 - (j_x + 1))).filter (fun k =>
                decide (∃ q w t_d tl_d, q ≠ p_x ∧
                  r.events.get? k = some (.internal x (), t_d) ∧
                  (r.stateAt k (.inl x)).inbox = (q, .report w) :: tl_d))
              have hMap3 : ∀ a ∈ sends3, ∃ k_d ∈ debits3, ∃ q l' f' t_s d_y j_y u_dy u_y tl_y ltl_y w t_d tl_d,
                  W.source q = x ∧
                  r.events.get? a = some (.send q (.initiate l' f' .searching), t_s) ∧
                  a < d_y ∧ d_y < j_y ∧ j_y < t1 ∧
                  r.events.get? d_y = some (.receive q (.initiate l' f' .searching), u_dy) ∧
                  WireOccurrenceMatch r q a d_y ∧
                  r.events.get? j_y = some (.internal (W.target q) (), u_y) ∧
                  inboxOccurrences W.toLinks r (W.target q) j_y = (d_y, W.reverse q, .initiate l' f' .searching) :: ltl_y ∧
                  (r.stateAt j_y (.inl (W.target q))).inbox = (W.reverse q, .initiate l' f' .searching) :: tl_y ∧
                  r.events.get? k_d = some (.internal x (), t_d) ∧
                  (r.stateAt k_d (.inl x)).inbox = (q, .report w) :: tl_d := by
                intro a ha3
                have haLtM1 := hLateSend3 a ha3
                have ha1 : a ∈ sends1 := by
                  simp only [sends3, sends1, List.mem_filter, List.mem_range'_1, decide_eq_true_eq] at ha3 ⊢
                  exact ⟨⟨ha3.1.1, by omega⟩, ha3.2⟩
                rcases htaRes a ha1 with hPreA | hUpA | ⟨q, l', f', t_s, d_y, j_y, u_dy, u_y, tl_y, ltl_y, k_d, w, t_d, tl_d,
                  hSrcQ, hQNe, hSendA, hady, hdyjy, hjyt1, hRecvY, hMatchY, hEvY, hOccY, hHdY, hLo, hHi, hEvKd, hHdKd⟩
                · exact (hPre3 (fun u v => (hPreA u v).mono (completed_join_graph_mono W ((htaLeT2 a ha1).trans ht2t3)))).elim
                · have hMono : completedLevels W r (ta a) x ≤ completedLevels W r t3 x :=
                    completedLevels_mono (r := r) W ((htaLeT2 a ha1).trans ht2t3) x
                  omega
                · refine ⟨k_d, ?_, q, l', f', t_s, d_y, j_y, u_dy, u_y, tl_y, ltl_y, w, t_d, tl_d,
                    hSrcQ, hSendA, hady, hdyjy, hjyt1, hRecvY, hMatchY, hEvY, hOccY, hHdY, hEvKd, hHdKd⟩
                  simp only [debits3, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
                  have hkdLt3 : k_d < t3 := lt_of_lt_of_le hHi ((htaLeT2 a ha1).trans ht2t3)
                  exact ⟨⟨by omega, by omega⟩, q, w, t_d, tl_d, hQNe, hEvKd, hHdKd⟩
              -- Injectivity of `a ↦ k_d`: two distinct sends `a1 ≠ a2` cannot share a port `q` (contradicting `wave_boundary_strict_install_global`!).
              have hSendsNodup : sends3.Nodup := (List.nodup_range' ..).filter _
              have hDebitsNodup : debits3.Nodup := (List.nodup_range' ..).filter _
              let fMap : Nat → Nat := fun a =>
                if h : a ∈ sends3 then (hMap3 a h).choose else 0
              have hMapsTo : Set.MapsTo fMap (sends3.toFinset : Set Nat) (debits3.toFinset : Set Nat) := by
                intro a ha
                have ha' : a ∈ sends3 := List.mem_toFinset.mp ha
                simp only [Finset.mem_coe, List.mem_toFinset, fMap, ha', ↓reduceDIte]
                exact (hMap3 a ha').choose_spec.1
              have hInj : Set.InjOn fMap (sends3.toFinset : Set Nat) := by
                intro a1 ha1 a2 ha2 hEqF
                have ha1' : a1 ∈ sends3 := List.mem_toFinset.mp ha1
                have ha2' : a2 ∈ sends3 := List.mem_toFinset.mp ha2
                simp only [fMap, ha1', ha2', ↓reduceDIte] at hEqF
                obtain ⟨_, q1, l1, f1, ts1, d1, j1, ud1, uj1, tl1, ltl1, w1, td1, tld1,
                  hSrc1, hSend1, ha1d1, hd1j1, hj1t1, hRecv1, hMatch1, hEvJ1, hOcc1, hHdJ1, hEv1, hHd1⟩ := (hMap3 a1 ha1').choose_spec
                obtain ⟨_, q2, l2, f2, ts2, d2, j2, ud2, uj2, tl2, ltl2, w2, td2, tld2,
                  hSrc2, hSend2, ha2d2, hd2j2, hj2t1, hRecv2, hMatch2, hEvJ2, hOcc2, hHdJ2, hEv2, hHd2⟩ := (hMap3 a2 ha2').choose_spec
                rw [hEqF] at hHd1; rw [hHd1] at hHd2
                have hQEq : q1 = q2 := (Prod.mk.inj (List.cons.inj hHd2).1).1
                subst hQEq
                by_contra hNe
                have hAdjQ : (CompletedJoinGraph W r t3).Adj x (W.target q1) := by
                  have h1 := (hCert a1).ext.boundary.completedInitiate q1 l1 f1 .searching ts1 hSend1
                  rw [hSrc1] at h1
                  have ha1Lt3 : a1 < t3 := by
                    simp only [sends3, List.mem_filter, List.mem_range'_1] at ha1'; omega
                  exact completed_join_graph_mono W ha1Lt3.le h1
                have hLevY3 : (r.stateAt t3 (.inl (W.target q1))).level = l := by
                  have h1 := (hAllLe (W.target q1)).trans (hNoDropMono (W.target q1) (hm1m2.trans (hm2t.trans (htt1.trans (ht1t2.trans ht2t3)))))
                  have h2 := (hCert t3).ext.boundary.upper (W.target q1)
                  have hEqC := completedLevels_eq_of_reachable W hAdjQ.reachable; omega
                have hLevPostJ : (r.stateAt (j_x + 1) (.inl x)).level = l := by
                  have hPostJ : r.stateAt (j_x + 1) = u_x := by simp only [Path.stateAt, hEvX]
                  rw [hPostJ, service_head_effect run.2 hEvX hHdX]; exact dispatch_initiate_sets_level ..
                have hBothIn : (j_x + 1 ≤ a1 ∧ a1 < t3) ∧ (j_x + 1 ≤ a2 ∧ a2 < t3) := by
                  simp only [sends3, List.mem_filter, List.mem_range'_1] at ha1' ha2'; omega
                have hl1Ge : l ≤ l1 := by
                  have hTag := sent_initiate_advertises_current_tag_or_successor run hSend1
                  rw [hSrc1] at hTag
                  have hLA : (r.stateAt a1 (.inl x)).level = l := by
                    have h1 := hNoDropMono x hBothIn.1.1
                    have h2 := (hNoDropMono x hBothIn.1.2.le).trans ((hCert t3).ext.boundary.upper x); omega
                  rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
                have hl2Ge : l ≤ l2 := by
                  have hTag := sent_initiate_advertises_current_tag_or_successor run hSend2
                  rw [hSrc1] at hTag
                  have hLA : (r.stateAt a2 (.inl x)).level = l := by
                    have h1 := hNoDropMono x hBothIn.2.1
                    have h2 := (hNoDropMono x hBothIn.2.2.le).trans ((hCert t3).ext.boundary.upper x); omega
                  rcases hTag with ⟨_, hEq⟩ | ⟨hSucc, _, _⟩ <;> omega
                have hd1NeD2 : d1 ≠ d2 := by
                  rcases lt_or_gt_of_ne hNe with hlt | hgt
                  · exact (wire_occurrence_receive_lt_of_send_lt hlt hSend1 hMatch1 hMatch2).ne
                  · exact (wire_occurrence_receive_lt_of_send_lt hgt hSend2 hMatch2 hMatch1).ne.symm
                have hj1NeJ2 : j1 ≠ j2 := by
                  intro hE; subst hE; rw [hOcc1] at hOcc2
                  exact hd1NeD2 (Prod.mk.inj (List.cons.inj hOcc2).1).1
                have hj1Lt3 : j1 < t3 := lt_of_lt_of_le hj1t1 (ht1t2.trans ht2t3)
                have hj2Lt3 : j2 < t3 := lt_of_lt_of_le hj2t1 (ht1t2.trans ht2t3)
                rcases lt_or_gt_of_ne hj1NeJ2 with h12 | h21
                · have hPost1 : r.stateAt (j1 + 1) = uj1 := by simp only [Path.stateAt, hEvJ1]
                  have hLev1 : (r.stateAt (j1 + 1) (.inl (W.target q1))).level = l1 := by
                    rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
                  have hStrict2 := wave_boundary_strict_install_global run minimum distinct onePort
                    j2 (W.target q1) (W.reverse q1) l2 f2 .searching tl2 uj2 hEvJ2 hHdJ2
                  have hPost2 : r.stateAt (j2 + 1) = uj2 := by simp only [Path.stateAt, hEvJ2]
                  have hLev2 : (r.stateAt (j2 + 1) (.inl (W.target q1))).level = l2 := by
                    rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
                  have hM1 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt h12)
                  have hM2 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt hj2Lt3)
                  rw [Nat.succ_eq_add_one] at hM1 hM2; omega
                · have hPost2 : r.stateAt (j2 + 1) = uj2 := by simp only [Path.stateAt, hEvJ2]
                  have hLev2 : (r.stateAt (j2 + 1) (.inl (W.target q1))).level = l2 := by
                    rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
                  have hStrict1 := wave_boundary_strict_install_global run minimum distinct onePort
                    j1 (W.target q1) (W.reverse q1) l1 f1 .searching tl1 uj1 hEvJ1 hHdJ1
                  have hPost1 : r.stateAt (j1 + 1) = uj1 := by simp only [Path.stateAt, hEvJ1]
                  have hLev1 : (r.stateAt (j1 + 1) (.inl (W.target q1))).level = l1 := by
                    rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
                  have hM1 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt h21)
                  have hM2 := hNoDropMono (W.target q1) (Nat.succ_le_of_lt hj1Lt3)
                  rw [Nat.succ_eq_add_one] at hM1 hM2; omega
              have hCard := Finset.card_le_card_of_injOn fMap hMapsTo hInj
              rw [List.toFinset_card_of_nodup hSendsNodup, List.toFinset_card_of_nodup hDebitsNodup] at hCard
              have hMore3' : debits3.length < sends3.length := by convert hMore3
              exact Nat.not_lt_of_ge hCard hMore3'
          · refine ⟨t3, htt1.trans (ht1t2.trans ht2t3), ?_, Or.inr (hCardDrop (htt1.trans (ht1t2.trans ht2t3)) hxSt hxSt3)⟩
            calc time t3 ≤ time t2 + Δ := hTime3
              _ ≤ (time t1 + Δ) + Δ := add_le_add hTime2 le_rfl
              _ ≤ ((time t + Δ) + Δ) + Δ := add_le_add (add_le_add hTime1 le_rfl) le_rfl
              _ ≤ time t + 4 • Δ := by
                rw [add_assoc, add_assoc, ← two_nsmul, ← succ_nsmul']
                exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
    · exact ⟨t1, htt1, hTime1.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ 4 by omega))),
        Or.inr (hCardDrop htt1 hxSt hxSt1)⟩
  -- Induct on `(S t).card ≤ Fintype.card Node` from `m2`!
  have hInd : ∀ k t, m2 ≤ t → (S t).card ≤ k →
      ∃ m3 ≥ t, time m3 ≤ time t + (4 * k) • Δ ∧
        ((CompletedJoinGraph W r m3).Preconnected ∨ S m3 = ∅) := by
    intro k
    induction k with
    | zero =>
      intro t _ hLe
      exact ⟨t, le_rfl, by simp, Or.inr (Finset.card_eq_zero.mp (Nat.le_zero.mp hLe))⟩
    | succ k' ih =>
      intro t hm2t hLe
      by_cases hEmp : S t = ∅
      · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr hEmp⟩
      · obtain ⟨t', htt', hTime', hPreOrDrop⟩ := hOneDrop t hm2t (Finset.nonempty_iff_ne_empty.mpr hEmp)
        rcases hPreOrDrop with hPre | hDrop
        · exact ⟨t', htt', hTime'.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPre⟩
        · obtain ⟨m3, ht'm3, hTime3, hRes3⟩ := ih t' (hm2t.trans htt') (by omega)
          refine ⟨m3, htt'.trans ht'm3, ?_, hRes3⟩
          calc time m3 ≤ time t' + (4 * k') • Δ := hTime3
            _ ≤ (time t + 4 • Δ) + (4 * k') • Δ := add_le_add hTime' le_rfl
            _ = time t + (4 * (k' + 1)) • Δ := by rw [add_assoc, ← add_nsmul]; congr 2; omega
  obtain ⟨m3, hm2m3, hTime3, hRes3⟩ := hInd (Fintype.card Node) m2 le_rfl (Finset.card_le_univ _)
  refine ⟨m3, hm1m2.trans hm2m3, ?_, ?_⟩
  · calc time m3 ≤ time m2 + (4 * Fintype.card Node) • Δ := hTime3
      _ ≤ (time m1 + (4 * Fintype.card Port + 4) • Δ) + (4 * Fintype.card Node) • Δ := add_le_add hTimeM2 le_rfl
      _ = time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ := by
        rw [add_assoc, ← add_nsmul]; congr 2; omega
  · rcases hRes3 with hPre | hEmp
    · exact Or.inl hPre
    · by_cases hUpI : l + 1 ≤ completedLevels W r m3 i
      · exact Or.inr (Or.inl hUpI)
      · refine Or.inr (Or.inr fun x hReach => ?_)
        have hCm3I : completedLevels W r m3 i = l := by
          have h1 := hCompGeL m3 i (hm1m2.trans hm2m3); omega
        have hCm3X : completedLevels W r m3 x = l := by
          rw [← completedLevels_eq_of_reachable W (hReach.mono (completed_join_graph_mono W (hm1m2.trans hm2m3))), hCm3I]
        intro hSearch
        have hMem : x ∈ S m3 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hCm3X, hSearch⟩
        rw [hEmp] at hMem; cases hMem

end TimedComponentSettled

/-! ### Part 4: Sub-phase 4 — Timed Component Connect (`ghs_timed_component_connect_global`) -/

section TimedComponentConnect

private lemma dispatch_inbox_of_deferred (ports : List Port) (w : Port → Nat)
    (s : State Port) (q : Port) (pkt : Packet) (tl : List (Port × Packet))
    (hHd : s.inbox = (q, pkt) :: tl)
    (hDef : DeferredAt ports w s q pkt) :
    (dispatch ports w {s with inbox := tl} q pkt).inbox = tl ++ [(q, pkt)] := by
  have hWkInb : (wake ports w {s with inbox := tl}).inbox = tl := by
    unfold wake; split_ifs
    · cases least w ports <;> simp [emit, select]
    · rfl
  cases pkt with
  | initiate _ _ _ | accept | reject | changeRoot => simp [DeferredAt] at hDef
  | connect kc =>
    unfold dispatch receiveConnect; dsimp only
    simp only [DeferredAt, CompletedConnect, not_or, not_lt, not_ne_iff] at hDef
    have hWkEq : wake ports w {s with inbox := tl} = {wake ports w s with inbox := tl} := by
      unfold wake; by_cases hAs : s.phase = .asleep
      · simp only [hAs, ↓reduceIte]; cases least w ports <;> simp [emit, select]
      · simp [hAs]
    have hLevEq : (wake ports w {s with inbox := tl}).level = (wake ports w s).level := by rw [hWkEq]
    have hStEq : (wake ports w {s with inbox := tl}).status q = (wake ports w s).status q := by rw [hWkEq]
    rw [ite_eq_right (by omega : ¬ kc < (wake ports w {s with inbox := tl}).level),
        ite_eq_left (hStEq.trans hDef.2)]
    simp [defer]
  | test lt ft =>
    unfold dispatch receiveTest; dsimp only
    simp only [DeferredAt] at hDef
    have hWkEq : wake ports w {s with inbox := tl} = {wake ports w s with inbox := tl} := by
      unfold wake; by_cases hAs : s.phase = .asleep
      · simp only [hAs, ↓reduceIte]; cases least w ports <;> simp [emit, select]
      · simp [hAs]
    have hLevEq : (wake ports w {s with inbox := tl}).level = (wake ports w s).level := by rw [hWkEq]
    rw [ite_eq_left (hLevEq.symm ▸ hDef)]
    simp [defer]
  | report rw0 =>
    unfold dispatch receiveReport; dsimp only
    simp only [DeferredAt] at hDef
    have hPar : ¬ s.parent ≠ some q := not_not.mpr hDef.1
    rw [ite_eq_right hPar, ite_eq_left hDef.2]
    simp [defer]

private lemma dispatch_initiate_inbox (ports : List Port) (w : Port → Nat)
    (s : State Port) (q : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s q (.initiate l f m)).inbox = s.inbox := by
  unfold dispatch receiveInitiate; dsimp only
  cases m with
  | settled => simp
  | searching =>
    simp only [↓reduceIte]; unfold probe
    cases least w _ with
    | none =>
      unfold relayReport
      split_ifs <;> (cases s.parent <;> simp [emit])
    | some _ => simp [emit]

/-- Any packet sent on port `q` at step `a < t` is either already serviced **non-deferred** at
the head of `W.target q`'s inbox at some step `j ∈ (a, t)`, or still pending on `q` at step `t`. -/
lemma sent_packet_nondeferred_serviced_or_pending
    (run : r.IsExecution (network W.toLinks))
    {a t : Nat} {q : Port} {pkt : Packet} {t_s : Config Node Port}
    (hSend : r.events.get? a = some (.send q pkt, t_s))
    (haLtT : a < t) :
    (∃ d j u_d u tl ltl, a < d ∧ d < j ∧ j < t ∧
      r.events.get? d = some (.receive q pkt, u_d) ∧
      WireOccurrenceMatch r q a d ∧
      r.events.get? j = some (.internal (W.target q) (), u) ∧
      inboxOccurrences W.toLinks r (W.target q) j = (d, W.reverse q, pkt) :: ltl ∧
      (r.stateAt j (.inl (W.target q))).inbox = (W.reverse q, pkt) :: tl ∧
      ¬ DeferredAt (W.incident (W.target q)) W.weight (r.stateAt j (.inl (W.target q))) (W.reverse q) pkt) ∨
    pkt ∈ pendingOn W.toLinks (r.stateAt t) q := by
  rcases sent_wire_ordinal_pending_or_delivered run hSend haLtT with hW | ⟨d, had, hdt, u_d, hRecv, hMatch⟩
  · right; unfold pendingOn; exact List.mem_append_left _ (List.mem_append_right _ hW)
  · have hInD1 : (d, W.reverse q, pkt) ∈ inboxOccurrences W.toLinks r (W.target q) (d + 1) := by
      simp [inboxOccurrences, hRecv]
    have hTrack : ∀ k, d + 1 ≤ k → k ≤ t →
        (∃ j u tl ltl, d < j ∧ j < k ∧
          r.events.get? j = some (.internal (W.target q) (), u) ∧
          inboxOccurrences W.toLinks r (W.target q) j = (d, W.reverse q, pkt) :: ltl ∧
          (r.stateAt j (.inl (W.target q))).inbox = (W.reverse q, pkt) :: tl ∧
          ¬ DeferredAt (W.incident (W.target q)) W.weight (r.stateAt j (.inl (W.target q))) (W.reverse q) pkt) ∨
        (d, W.reverse q, pkt) ∈ inboxOccurrences W.toLinks r (W.target q) k := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => exact Or.inr hInD1
      | succ k' hk' ih =>
        rcases ih (by omega) with ⟨j, u, tl, ltl, hdj, hjk', hEv, hOcc, hHd, hND⟩ | hMem
        · exact Or.inl ⟨j, u, tl, ltl, hdj, hjk'.trans (Nat.lt_succ_self k'), hEv, hOcc, hHd, hND⟩
        · cases hEvK : r.events.get? k' with
          | none => exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
          | some ap =>
            rcases ap with ⟨act, u⟩
            cases act with
            | receive e m =>
              by_cases hT : W.target e = W.target q
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
            | internal y x =>
              cases x
              by_cases hY : y = W.target q
              · subst y
                cases hOcc : inboxOccurrences W.toLinks r (W.target q) k' with
                | nil => rw [hOcc] at hMem; cases hMem
                | cons hd tl =>
                  rw [hOcc] at hMem
                  rcases List.mem_cons.mp hMem with rfl | hTl
                  · by_cases hDef : DeferredAt (W.incident (W.target q)) W.weight
                        (r.stateAt k' (.inl (W.target q))) (W.reverse q) pkt
                    · right
                      have hEr := (inbox_occurrences_erase W.toLinks run (W.target q) k').symm
                      rw [hOcc, List.map_cons] at hEr
                      have hPop : (u (.inl (W.target q))).inbox = tl.map Prod.snd ++ [(W.reverse q, pkt)] := by
                        rw [service_head_effect run.2 hEvK hEr]
                        exact dispatch_inbox_of_deferred _ _ _ _ _ _ hEr hDef
                      simp only [inboxOccurrences, hEvK, ↓reduceIte, hOcc]
                      split_ifs with hCond
                      · exact List.mem_append_right _ (List.mem_singleton_self _)
                      · exfalso
                        have hLenEq : (u (.inl (W.target q))).inbox.length =
                            ((d, W.reverse q, pkt) :: tl).length := by
                          rw [hPop]; simp
                        exact hCond hLenEq
                    · left
                      have hEr := (inbox_occurrences_erase W.toLinks run (W.target q) k').symm
                      rw [hOcc, List.map_cons] at hEr
                      exact ⟨k', u, tl.map Prod.snd, tl, by omega, Nat.lt_succ_self k', hEvK, hOcc, hEr, hDef⟩
                  · right
                    simp only [inboxOccurrences, hEvK, ↓reduceIte, hOcc]
                    split_ifs
                    · exact List.mem_append_left _ hTl
                    · exact hTl
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hY, hMem])
    rcases hTrack t hdt le_rfl with ⟨j, u, tl, ltl, hdj, hjt, hEv, hOcc, hHd, hND⟩ | hInT
    · exact Or.inl ⟨d, j, u_d, u, tl, ltl, had, hdj, hjt, hRecv, hMatch, hEv, hOcc, hHd, hND⟩
    · right
      have hMemInb : (W.reverse q, pkt) ∈ (r.stateAt t (.inl (W.target q))).inbox := by
        rw [← inbox_occurrences_erase W.toLinks run (W.target q) t]
        exact List.mem_map.mpr ⟨(d, W.reverse q, pkt), hInT, rfl⟩
      unfold pendingOn
      exact List.mem_append_left _ (List.mem_append_left _ (mem_portPayloads_iff.mpr hMemInb))

/-- Any packet staged in `outbox(s, W.source q)` at step `s ≤ t` is either already sent and
serviced **non-deferred** at `W.target q` at some step `j ∈ (s, t)`, or still pending on `q` at `t`. -/
lemma outbox_packet_nondeferred_serviced_or_pending
    (run : r.IsExecution (network W.toLinks))
    {s t : Nat} {q : Port} {pkt : Packet}
    (hOut : (q, pkt) ∈ (r.stateAt s (.inl (W.source q))).outbox)
    (hst : s ≤ t) :
    (∃ a d j t_s u_d u tl ltl, s ≤ a ∧ a < d ∧ d < j ∧ j < t ∧
      r.events.get? a = some (.send q pkt, t_s) ∧
      r.events.get? d = some (.receive q pkt, u_d) ∧
      WireOccurrenceMatch r q a d ∧
      r.events.get? j = some (.internal (W.target q) (), u) ∧
      inboxOccurrences W.toLinks r (W.target q) j = (d, W.reverse q, pkt) :: ltl ∧
      (r.stateAt j (.inl (W.target q))).inbox = (W.reverse q, pkt) :: tl ∧
      ¬ DeferredAt (W.incident (W.target q)) W.weight (r.stateAt j (.inl (W.target q))) (W.reverse q) pkt) ∨
    pkt ∈ pendingOn W.toLinks (r.stateAt t) q := by
  have hSentOrOut : ∀ k, s ≤ k → k ≤ t →
      (∃ a t_s, s ≤ a ∧ a < k ∧ r.events.get? a = some (.send q pkt, t_s)) ∨
      (q, pkt) ∈ (r.stateAt k (.inl (W.source q))).outbox := by
    intro k hsk hkt
    induction k, hsk using Nat.le_induction with
    | base => exact Or.inr hOut
    | succ k' hk' ih =>
      rcases ih (by omega) with ⟨a, t_s, hsa, hak', hEvA⟩ | hInK
      · exact Or.inl ⟨a, t_s, hsa, hak'.trans (Nat.lt_succ_self k'), hEvA⟩
      · cases hEvK : r.events.get? k' with
        | none => exact Or.inr (by simp [Path.stateAt, hEvK, hInK])
        | some ap =>
          rcases ap with ⟨act, u⟩
          have hPost : r.stateAt (k' + 1) = u := by simp only [Path.stateAt, hEvK]
          have hPart := (run.2 k' act u hEvK).2 (.inl (W.source q))
          unfold Participates at hPart; split at hPart
          · exact Or.inr (by rw [hPost, hPart]; exact hInK)
          · cases act with
            | send e m =>
              rcases hPart with ⟨_, _, tlO, hHdO, hEqO⟩
              rw [hHdO, List.mem_cons] at hInK
              rcases hInK with hEq | hTl
              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
                exact Or.inl ⟨k', u, hk', Nat.lt_succ_self k', hEvK⟩
              · exact Or.inr (by rw [hPost, hEqO]; exact hTl)
            | receive _ _ | stop _ =>
              rcases hPart with ⟨_, hEq⟩; exact Or.inr (by rw [hPost, hEq]; exact hInK)
            | respond _ x' => exact x'.elim
            | invoke _ x' =>
              cases x'; rcases hPart with ⟨_, hEq⟩
              have hAw : (r.stateAt k' (.inl (W.source q))).phase ≠ .asleep := fun hAs =>
                by rw [(sleeping_quiet_at run k' (W.source q) hAs).1] at hInK; cases hInK
              right; rw [hPost, hEq]; unfold wakeInput wake
              by_cases hSt : (r.stateAt k' (.inl (W.source q))).stopped = true
              · simp [hSt, hInK]
              · simp [hSt, hAw, hInK]
            | internal _ _ => rw [hPart.2.2.2.2.1] at hInK; cases hInK
  rcases hSentOrOut t hst le_rfl with ⟨a, t_s, hsa, hat, hSendA⟩ | hStillOut
  · rcases sent_packet_nondeferred_serviced_or_pending run hSendA hat with
      ⟨d, j, u_d, u, tl, ltl, had, hdj, hjt, hRecv, hMatch, hEvJ, hOccJ, hHdJ, hND⟩ | hPend
    · exact Or.inl ⟨a, d, j, t_s, u_d, u, tl, ltl, hsa, had, hdj, hjt, hSendA, hRecv, hMatch, hEvJ, hOccJ, hHdJ, hND⟩
    · exact Or.inr hPend
  · right; unfold pendingOn; exact List.mem_append_right _ (mem_portPayloads_iff.mpr hStillOut)

/-- Non-deferred inbox FIFO for `Initiate`: if `(d_a, p_a, .initiate ...)` is delivered at `d_a < d_b`
and `(d_b, q_b, .initiate ...)` is at inbox-head at `j_b`, then `j_a < j_b`. -/
private lemma init_fifo_service_order
    (run : r.IsExecution (network W.toLinks))
    {y : Node} {p_a q_b : Port} {d_a d_b j_a j_b la fa lb fb : Nat}
    {ma mb : Mode} {u_a u_b : Config Node Port} {ltl_a ltl_b : List (Nat × Port × Packet)}
    (_hSrcA : W.source p_a = y) (hdab : d_a < d_b) (hdbjb : d_b < j_b) (hdaja : d_a < j_a)
    (_hRa : r.events.get? d_a = some (.receive (W.reverse p_a) (.initiate la fa ma), u_a))
    (hRb : r.events.get? d_b = some (.receive (W.reverse q_b) (.initiate lb fb mb), u_b))
    (hOccA : inboxOccurrences W.toLinks r y j_a = (d_a, p_a, .initiate la fa ma) :: ltl_a)
    (hOccB : inboxOccurrences W.toLinks r y j_b = (d_b, q_b, .initiate lb fb mb) :: ltl_b) :
    j_a < j_b := by
  by_contra hGe; push Not at hGe
  have hNe : j_b ≠ j_a := fun hE => by subst hE; rw [hOccA] at hOccB; have := (Prod.mk.inj (List.cons.inj hOccB).1).1; omega
  have hjbLtJa : j_b < j_a := lt_of_le_of_ne hGe hNe
  have hAbsentPersists : ∀ k, d_a + 1 ≤ k →
      (d_a, p_a, Packet.initiate la fa ma) ∉ inboxOccurrences W.toLinks r y k →
      ∀ k' ≥ k, (d_a, p_a, Packet.initiate la fa ma) ∉ inboxOccurrences W.toLinks r y k' := by
    intro k hk hNot k' hkk'
    induction k', hkk' using Nat.le_induction with
    | base => exact hNot
    | succ m' hm' ih =>
      intro hIn
      cases hEvM : r.events.get? m' with
      | none => simp [inboxOccurrences, hEvM] at hIn; exact ih hIn
      | some ap =>
        rcases ap with ⟨actM, uM⟩
        cases actM with
        | receive e m =>
          by_cases hT : W.target e = y
          · simp only [inboxOccurrences, hEvM, hT, ↓reduceIte, List.mem_append, List.mem_singleton] at hIn
            rcases hIn with hO | hE
            · exact ih hO
            · have := (Prod.mk.inj hE).1; omega
          · simp [inboxOccurrences, hEvM, hT] at hIn; exact ih hIn
        | send _ _ | invoke _ _ | stop _ | respond _ _ => simp [inboxOccurrences, hEvM] at hIn; exact ih hIn
        | internal y' x' =>
          cases x'; by_cases hY : y' = y
          · subst y'; simp only [inboxOccurrences, hEvM, ↓reduceIte] at hIn
            cases hC : inboxOccurrences W.toLinks r y m' with
            | nil => rw [hC] at hIn; simp at hIn
            | cons hd tl =>
              rw [hC] at hIn ih; split_ifs at hIn
              · simp only [List.tail_cons, List.take_succ_cons, List.take_zero, List.mem_append, List.mem_singleton] at hIn
                rcases hIn with hT | hH
                · exact ih (List.mem_cons_of_mem _ hT)
                · exact ih (hH ▸ List.mem_cons_self ..)
              · exact ih (List.mem_cons_of_mem _ hIn)
          · simp [inboxOccurrences, hEvM, hY] at hIn; exact ih hIn
  have hInDb : (d_a, p_a, Packet.initiate la fa ma) ∈ inboxOccurrences W.toLinks r y d_b := by
    by_contra hNot
    exact hAbsentPersists d_b hdab hNot j_a (hdbjb.trans hjbLtJa).le (hOccA ▸ List.mem_cons_self ..)
  have hTgtQb : W.target (W.reverse q_b) = y := by
    have hEr := (inbox_occurrences_erase W.toLinks run y j_b).symm
    rw [hOccB, List.map_cons] at hEr
    obtain ⟨_, _, _, _, hOcc', _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hEr
    obtain ⟨_, _, _, hT⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc' ▸ List.mem_cons_self ..)
    exact hT
  have hOrder : ∀ k, d_b + 1 ≤ k → k ≤ j_b →
      ∃ l1 l2 l3, inboxOccurrences W.toLinks r y k =
        l1 ++ (d_a, p_a, Packet.initiate la fa ma) :: l2 ++ (d_b, q_b, Packet.initiate lb fb mb) :: l3 := by
    intro k hk1 hk2
    induction k, hk1 using Nat.le_induction with
    | base =>
      obtain ⟨l1, l2, hSplit⟩ := List.append_of_mem hInDb
      refine ⟨l1, l2, [], ?_⟩
      simp only [inboxOccurrences, hRb, hTgtQb, ↓reduceIte, W.reverse_reverse, hSplit, List.append_assoc, List.cons_append]
    | succ m' hm' ih =>
      obtain ⟨l1, l2, l3, hEq⟩ := ih (by omega)
      cases hEvM : r.events.get? m' with
      | none => exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hEq]⟩
      | some ap =>
        rcases ap with ⟨actM, uM⟩
        cases actM with
        | receive e m =>
          by_cases hT : W.target e = y
          · exact ⟨l1, l2, l3 ++ [(m', W.reverse e, m)], by simp [inboxOccurrences, hEvM, hT, hEq, List.append_assoc]⟩
          · exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hT, hEq]⟩
        | send _ _ | invoke _ _ | stop _ | respond _ _ =>
          exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hEq]⟩
        | internal y' x' =>
          cases x'; by_cases hY : y' = y
          · subst y'
            cases l1 with
            | nil =>
              exfalso
              have hHdM : (r.stateAt m' (.inl y)).inbox = (p_a, .initiate la fa ma) :: (l2 ++ (d_b, q_b, .initiate lb fb mb) :: l3).map Prod.snd := by
                have hEr := (inbox_occurrences_erase W.toLinks run y m').symm
                rw [hEq] at hEr; simpa using hEr
              have hPopM : (uM (.inl y)).inbox = (l2 ++ (d_b, q_b, .initiate lb fb mb) :: l3).map Prod.snd := by
                rw [service_head_effect run.2 hEvM hHdM]; exact dispatch_initiate_inbox ..
              have hNotNext : (d_a, p_a, Packet.initiate la fa ma) ∉ inboxOccurrences W.toLinks r y (m' + 1) := by
                have hLenNe : (uM (.inl y)).inbox.length ≠ ((d_a, p_a, Packet.initiate la fa ma) :: (l2 ++ (d_b, q_b, .initiate lb fb mb) :: l3)).length := by
                  rw [hPopM]; simp
                have hNodup := inbox_occurrences_nodup' (r := r) W.toLinks y m'
                rw [hEq] at hNodup
                simp only [inboxOccurrences, hEvM, ↓reduceIte, hEq, List.nil_append]
                split_ifs with hC
                · exact (hLenNe hC).elim
                · exact (List.nodup_cons.mp hNodup).1
              exact hAbsentPersists (m' + 1) (by omega) hNotNext j_a (by omega) (hOccA ▸ List.mem_cons_self ..)
            | cons hd tl1 =>
              simp only [inboxOccurrences, hEvM, ↓reduceIte, hEq, List.cons_append]
              split_ifs
              · exact ⟨tl1, l2, l3 ++ [hd], by simp [List.append_assoc]⟩
              · exact ⟨tl1, l2, l3, by simp [List.append_assoc]⟩
          · exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hY, hEq]⟩
  obtain ⟨l1, l2, l3, hEqB⟩ := hOrder j_b hdbjb le_rfl
  have hNodup := inbox_occurrences_nodup' (r := r) W.toLinks y j_b
  rw [hOccB] at hEqB hNodup
  cases l1 with
  | nil => have := (Prod.mk.inj (List.cons.inj hEqB).1).1; omega
  | cons _ tl1 =>
    have hEqTl := (List.cons.inj hEqB).2
    exact (List.nodup_cons.mp hNodup).1 (by rw [hEqTl]; simp)

/-- Once `phase ≠ .searching` with `NoInstallation`, `phase ≠ .searching` persists. -/
private lemma nonsearching_persists_no_install
    (run : r.IsExecution (network W.toLinks))
    {z : Node} {a b : Nat} (_hab : a ≤ b)
    (hNSa : (r.stateAt a (.inl z)).phase ≠ .searching)
    (hNoI : NoInstallation r z a b) :
    ∀ k, a ≤ k → k ≤ b → (r.stateAt k (.inl z)).phase ≠ .searching := by
  intro k hak hkb
  induction k, hak using Nat.le_induction with
  | base => exact hNSa
  | succ m' hm' ih =>
    have hIH := ih (by omega)
    cases hEvM : r.events.get? m' with
    | none => simp only [Path.stateAt, hEvM]; exact hIH
    | some ap =>
      rcases ap with ⟨actM, uM⟩
      have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
      rw [hPM]; have hPartM := (run.2 m' actM uM hEvM).2 (.inl z)
      unfold Participates at hPartM; split at hPartM
      · rw [hPartM]; exact hIH
      · cases actM with
        | send _ _ => rcases hPartM with ⟨_, _, _, _, hE⟩; rw [hE]; exact hIH
        | receive _ _ | stop _ => rcases hPartM with ⟨_, hE⟩; rw [hE]; exact hIH
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPartM with ⟨_, hE⟩; rw [hE]; unfold wakeInput wake
          by_cases hS : (r.stateAt m' (.inl z)).stopped = true
          · simp [hS, hIH]
          · by_cases hAs : (r.stateAt m' (.inl z)).phase = .asleep
            · simp only [hS, Bool.false_eq_true, ↓reduceIte, hAs]; cases least W.weight (W.incident z) <;> simp [emit, select]
            · simp [hS, hAs, hIH]
        | internal y x' =>
          cases x'; rcases hPartM with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
          obtain ⟨⟨qM, pktM⟩, tlM, hInbM⟩ := List.exists_cons_of_ne_nil hNe
          rw [hE]; unfold handle; rw [hInbM]; dsimp only
          let sM : State Port := {r.stateAt m' (.inl z) with inbox := tlM}
          have hWkNS : (wake (W.incident z) W.weight sM).phase ≠ .searching := by
            unfold wake; by_cases hAs : sM.phase = .asleep
            · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident z) <;> simp [emit, select]
            · simp [hAs, sM, hIH]
          have hRelNS : ∀ st : State Port, st.phase ≠ .searching → (relayReport st).phase ≠ .searching := by
            intro st hP; unfold relayReport; split_ifs
            · cases st.parent <;> simp [emit, hP]
            · exact hP
          have hFolNS : ∀ st : State Port, st.phase ≠ .searching → (followBest st).phase ≠ .searching := by
            intro st hP; unfold followBest; cases st.bestHop with
            | none => exact hP
            | some _ => dsimp only; split_ifs <;> simp [emit, select, hP]
          have hPrNS : ∀ st : State Port, st.phase ≠ .searching → (probe (W.incident z) W.weight st).phase ≠ .searching := by
            intro st hP; unfold probe
            cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident z)) with
            | none => exact hRelNS {st with testing := none} hP
            | some _ => simp [emit, hP]
          cases pktM with
          | initiate lM fM modeM => exact (hNoI m' hm' hkb uM qM lM fM modeM tlM hEvM hInbM).elim
          | connect kc =>
            change (dispatch (W.incident z) W.weight sM qM (.connect kc)).phase ≠ .searching
            unfold dispatch receiveConnect; dsimp only
            by_cases h1 : kc < (wake (W.incident z) W.weight sM).level
            · rw [ite_eq_left h1]; cases (wake (W.incident z) W.weight sM).core with
              | none => exact hWkNS
              | some _ => dsimp only; split_ifs <;> exact hWkNS
            · rw [ite_eq_right h1]; by_cases h2 : (wake (W.incident z) W.weight sM).status qM = .basic
              · rw [ite_eq_left h2]; exact hWkNS
              · rw [ite_eq_right h2]; exact hWkNS
          | test lt ft =>
            change (dispatch (W.incident z) W.weight sM qM (.test lt ft)).phase ≠ .searching
            unfold dispatch receiveTest; dsimp only
            by_cases h1 : lt > (wake (W.incident z) W.weight sM).level
            · rw [ite_eq_left h1]; exact hWkNS
            · rw [ite_eq_right h1]; by_cases h2 : ft ≠ (wake (W.incident z) W.weight sM).core
              · rw [ite_eq_left h2]; exact hWkNS
              · rw [ite_eq_right h2]; by_cases h3 : (wake (W.incident z) W.weight sM).testing = some qM
                · rw [ite_eq_left h3]; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hWkNS
                · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hWkNS
          | accept =>
            change (dispatch (W.incident z) W.weight sM qM .accept).phase ≠ .searching
            unfold dispatch; exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hIH)
          | reject =>
            change (dispatch (W.incident z) W.weight sM qM .reject).phase ≠ .searching
            unfold dispatch; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hIH
          | report w =>
            change (dispatch (W.incident z) W.weight sM qM (.report w)).phase ≠ .searching
            unfold dispatch receiveReport; dsimp only; split_ifs
            · exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hIH)
            · exact hFolNS _ hIH
            · simp
            · exact hIH
          | changeRoot =>
            change (dispatch (W.incident z) W.weight sM qM .changeRoot).phase ≠ .searching
            unfold dispatch; exact hFolNS _ hIH

/-- Once `phase ≠ .searching` with `NoInstallation`, `bestWeight` is frozen. -/
private lemma bestWeight_frozen_while_nonsearching [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {z : Node} {a b : Nat} (hab : a ≤ b)
    (hNSa : (r.stateAt a (.inl z)).phase ≠ .searching)
    (hNoI : NoInstallation r z a b) :
    (r.stateAt b (.inl z)).bestWeight = (r.stateAt a (.inl z)).bestWeight := by
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hNSall := nonsearching_persists_no_install run hab hNSa hNoI
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ k hak ih =>
    have hEqK := ih (fun k' h1 h2 => hNoI k' h1 (h2.trans (Nat.lt_succ_self k)))
      (fun k' h1 h2 => hNSall k' h1 (h2.trans (Nat.le_succ k)))
    have hNSk := hNSall k hak (Nat.le_succ k)
    cases hEv : r.events.get? k with
    | none => simp only [Path.stateAt, hEv]; exact hEqK
    | some ap =>
      rcases ap with ⟨act, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
      rw [hPost]; have hPart := (run.2 k act u hEv).2 (.inl z)
      unfold Participates at hPart; split at hPart
      · rw [hPart]; exact hEqK
      · cases act with
        | send _ _ => rcases hPart with ⟨_, _, _, _, hE⟩; rw [hE]; exact hEqK
        | receive _ _ | stop _ => rcases hPart with ⟨_, hE⟩; rw [hE]; exact hEqK
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPart with ⟨_, hE⟩; rw [hE]; unfold wakeInput wake
          by_cases hS : (r.stateAt k (.inl z)).stopped = true
          · simp [hS, hEqK]
          · by_cases hAs : (r.stateAt k (.inl z)).phase = .asleep
            · simp only [hS, Bool.false_eq_true, ↓reduceIte, hAs]; cases least W.weight (W.incident z) <;> simp [emit, select, hEqK]
            · simp [hS, hAs, hEqK]
        | internal y x' =>
          cases x'; rcases hPart with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
          obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
          rw [hE]; unfold handle; rw [hInb]; dsimp only
          let s0 : State Port := {r.stateAt k (.inl z) with inbox := tl}
          have hWkBw : (wake (W.incident z) W.weight s0).bestWeight = (r.stateAt k (.inl z)).bestWeight := by
            unfold wake; by_cases hAs : s0.phase = .asleep
            · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident z) <;> simp [emit, select, s0]
            · simp [hAs, s0]
          have hRelBw : ∀ st : State Port, (relayReport st).bestWeight = st.bestWeight := by
            intro st; unfold relayReport; split_ifs
            · cases st.parent <;> simp [emit]
            · rfl
          have hFolBw : ∀ st : State Port, (followBest st).bestWeight = st.bestWeight := by
            intro st; unfold followBest; cases st.bestHop with
            | none => rfl
            | some _ => dsimp only; split_ifs <;> simp [emit, select]
          have hPrBw : ∀ st : State Port, (probe (W.incident z) W.weight st).bestWeight = st.bestWeight := by
            intro st; unfold probe
            cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident z)) with
            | none => exact hRelBw {st with testing := none}
            | some _ => simp [emit]
          cases pkt with
          | initiate li fi md => exact (hNoI k hak (Nat.lt_succ_self k) u q li fi md tl hEv hInb).elim
          | connect kc =>
            change (dispatch (W.incident z) W.weight s0 q (.connect kc)).bestWeight = _
            unfold dispatch receiveConnect; dsimp only
            by_cases h1 : kc < (wake (W.incident z) W.weight s0).level
            · rw [ite_eq_left h1]; cases (wake (W.incident z) W.weight s0).core with
              | none => simp [select, hWkBw, hEqK]
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hWkBw, hEqK]
            · rw [ite_eq_right h1]; by_cases h2 : (wake (W.incident z) W.weight s0).status q = .basic
              · rw [ite_eq_left h2]; simp [defer, hWkBw, hEqK]
              · rw [ite_eq_right h2]; simp [emit, hWkBw, hEqK]
          | test lt ft =>
            change (dispatch (W.incident z) W.weight s0 q (.test lt ft)).bestWeight = _
            unfold dispatch receiveTest; dsimp only
            by_cases h1 : lt > (wake (W.incident z) W.weight s0).level
            · rw [ite_eq_left h1]; simp [defer, hWkBw, hEqK]
            · rw [ite_eq_right h1]; by_cases h2 : ft ≠ (wake (W.incident z) W.weight s0).core
              · rw [ite_eq_left h2]; simp [emit, hWkBw, hEqK]
              · rw [ite_eq_right h2]; by_cases h3 : (wake (W.incident z) W.weight s0).testing = some q
                · rw [ite_eq_left h3, hPrBw]; unfold rejectBasic; split_ifs <;> (rw [hWkBw]; exact hEqK)
                · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> (rw [hWkBw]; exact hEqK)
          | accept =>
            exfalso
            have hTN : (r.stateAt k (.inl z)).testing = none := by
              by_contra hNeT; exact hNSk (wave_boundary_testing_some_implies_searching run minimum distinct onePort k z hNeT)
            obtain ⟨_, _, _, _, hOcc, _⟩ := inbox_head_occurrence_has_delivery W.toLinks run hInb
            obtain ⟨_, _, _, hTgt⟩ := inbox_occurrence_label_is_delivery W.toLinks (hOcc ▸ List.mem_cons_self ..)
            rw [W.target_reverse] at hTgt
            have hInv := (hCert k).ext.boundary.counts q
            rw [hTgt, hTN] at hInv; simp only [reduceCtorEq, ↓reduceIte] at hInv
            have hPos : 0 < countOn W.toLinks (r.stateAt k) (W.reverse q) testReply := by
              unfold countOn pendingOn; rw [W.target_reverse, W.reverse_reverse, hTgt, hInb, portPayloads_cons_self]
              simp only [List.countP_append, List.countP_cons, testReply, ite_true]; omega
            unfold probeMessages at hInv; omega
          | reject =>
            change (dispatch (W.incident z) W.weight s0 q .reject).bestWeight = _
            unfold dispatch; rw [hPrBw]; unfold rejectBasic; split_ifs <;> exact hEqK
          | report w =>
            change (dispatch (W.incident z) W.weight s0 q (.report w)).bestWeight = _
            unfold dispatch receiveReport; dsimp only; split_ifs with h1
            · exfalso
              have hDeb : ChildReportDebit r z k := ⟨q, w, u, tl, hEv, hInb, h1⟩
              have hPos := wave_boundary_positive_reportsDue_global run minimum distinct onePort k z hDeb
              have hZero := wave_boundary_nonsearching_reportsDue_zero run minimum distinct onePort k z hNSk
              omega
            · exact hFolBw s0 ▸ hEqK
            · exact hEqK
            · exact hEqK
          | changeRoot =>
            change (dispatch (W.incident z) W.weight s0 q .changeRoot).bestWeight = _
            unfold dispatch; exact hFolBw s0 ▸ hEqK

/-- `bestWeight ≠ none` persists while `NoInstallation`. -/
private lemma bestWeight_nonnone_persists_no_install
    (run : r.IsExecution (network W.toLinks))
    {y : Node} {a b : Nat} (hab : a ≤ b)
    (hNoI : NoInstallation r y a b)
    (hBwA : (r.stateAt a (.inl y)).bestWeight ≠ none) :
    (r.stateAt b (.inl y)).bestWeight ≠ none := by
  induction b, hab using Nat.le_induction with
  | base => exact hBwA
  | succ m' hm' ih =>
    have hIH := ih (fun k0 h1 h2 => hNoI k0 h1 (h2.trans (Nat.lt_succ_self m')))
    cases hEvM : r.events.get? m' with
    | none => simp only [Path.stateAt, hEvM]; exact hIH
    | some ap =>
      rcases ap with ⟨actM, uM⟩
      have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
      rw [hPM]; have hPartM := (run.2 m' actM uM hEvM).2 (.inl y)
      unfold Participates at hPartM; split at hPartM
      · rw [hPartM]; exact hIH
      · cases actM with
        | send _ _ => rcases hPartM with ⟨_, _, _, _, hE⟩; rw [hE]; exact hIH
        | receive _ _ | stop _ => rcases hPartM with ⟨_, hE⟩; rw [hE]; exact hIH
        | respond _ x' => exact x'.elim
        | invoke _ x' =>
          cases x'; rcases hPartM with ⟨_, hE⟩; rw [hE]; unfold wakeInput wake
          by_cases hS : (r.stateAt m' (.inl y)).stopped = true
          · simp [hS, hIH]
          · by_cases hAs : (r.stateAt m' (.inl y)).phase = .asleep
            · simp only [hS, Bool.false_eq_true, ↓reduceIte, hAs]; cases least W.weight (W.incident y) <;> simp [emit, select, hIH]
            · simp [hS, hAs, hIH]
        | internal y' x' =>
          cases x'; rcases hPartM with ⟨hEqY, _, _, hNe, _, hE⟩; subst y'
          obtain ⟨⟨qM, pktM⟩, tlM, hInbM⟩ := List.exists_cons_of_ne_nil hNe
          rw [hE]; unfold handle; rw [hInbM]; dsimp only
          let sM : State Port := {r.stateAt m' (.inl y) with inbox := tlM}
          have hWkBw : (wake (W.incident y) W.weight sM).bestWeight ≠ none := by
            unfold wake; by_cases hAs : sM.phase = .asleep
            · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident y) <;> simp [emit, select, sM, hIH]
            · simp [hAs, sM, hIH]
          have hRelBw : ∀ st : State Port, st.bestWeight ≠ none → (relayReport st).bestWeight ≠ none := by
            intro st hB; unfold relayReport; split_ifs
            · cases st.parent <;> simp [emit, hB]
            · exact hB
          have hFolBw : ∀ st : State Port, st.bestWeight ≠ none → (followBest st).bestWeight ≠ none := by
            intro st hB; unfold followBest; cases st.bestHop with
            | none => exact hB
            | some _ => dsimp only; split_ifs <;> simp [emit, select, hB]
          have hPrBw : ∀ st : State Port, st.bestWeight ≠ none → (probe (W.incident y) W.weight st).bestWeight ≠ none := by
            intro st hB; unfold probe
            cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident y)) with
            | none => exact hRelBw {st with testing := none} hB
            | some _ => simp [emit, hB]
          have hUpdBw : ∀ st : State Port, ∀ q0 w0, st.bestWeight ≠ none → (updateBest st q0 w0).bestWeight ≠ none := by
            intro st q0 w0 hB; unfold updateBest; split_ifs with hOpt
            · cases w0 <;> simp [improves] at hOpt ⊢
            · exact hB
          cases pktM with
          | initiate lM fM modeM => exact (hNoI m' hm' (Nat.lt_succ_self m') uM qM lM fM modeM tlM hEvM hInbM).elim
          | connect kc =>
            change (dispatch (W.incident y) W.weight sM qM (.connect kc)).bestWeight ≠ none
            unfold dispatch receiveConnect; dsimp only
            by_cases h1 : kc < (wake (W.incident y) W.weight sM).level
            · rw [ite_eq_left h1]; cases (wake (W.incident y) W.weight sM).core with
              | none => exact hWkBw
              | some _ => dsimp only; split_ifs <;> exact hWkBw
            · rw [ite_eq_right h1]; by_cases h2 : (wake (W.incident y) W.weight sM).status qM = .basic
              · rw [ite_eq_left h2]; exact hWkBw
              · rw [ite_eq_right h2]; exact hWkBw
          | test lt ft =>
            change (dispatch (W.incident y) W.weight sM qM (.test lt ft)).bestWeight ≠ none
            unfold dispatch receiveTest; dsimp only
            by_cases h1 : lt > (wake (W.incident y) W.weight sM).level
            · rw [ite_eq_left h1]; exact hWkBw
            · rw [ite_eq_right h1]; by_cases h2 : ft ≠ (wake (W.incident y) W.weight sM).core
              · rw [ite_eq_left h2]; exact hWkBw
              · rw [ite_eq_right h2]; by_cases h3 : (wake (W.incident y) W.weight sM).testing = some qM
                · rw [ite_eq_left h3]; apply hPrBw; unfold rejectBasic; split_ifs <;> exact hWkBw
                · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hWkBw
          | accept =>
            change (dispatch (W.incident y) W.weight sM qM .accept).bestWeight ≠ none
            unfold dispatch; exact hRelBw _ (hUpdBw _ _ _ hIH)
          | reject =>
            change (dispatch (W.incident y) W.weight sM qM .reject).bestWeight ≠ none
            unfold dispatch; apply hPrBw; unfold rejectBasic; split_ifs <;> exact hIH
          | report w =>
            change (dispatch (W.incident y) W.weight sM qM (.report w)).bestWeight ≠ none
            unfold dispatch receiveReport; dsimp only; split_ifs
            · exact hRelBw _ (hUpdBw _ _ _ hIH)
            · exact hIH
            · exact hFolBw _ hIH
            · exact hIH
            · exact hIH
          | changeRoot =>
            change (dispatch (W.incident y) W.weight sM qM .changeRoot).bestWeight ≠ none
            unfold dispatch; exact hFolBw _ hIH

/-- Staging `(e, .report (some v))` at step `q_r` sets `bestWeight(q_r + 1, W.source e) = some v`. -/
private lemma report_staging_sets_bestWeight [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {q_r v : Nat} {e : Port} {act_r : Action Node Port} {u_r : Config Node Port}
    (hEvQr : r.events.get? q_r = some (act_r, u_r))
    (hAbsQr : (e, Packet.report (some v)) ∉ (r.stateAt q_r (.inl (W.source e))).outbox)
    (hStagedQr : (e, Packet.report (some v)) ∈ (u_r (.inl (W.source e))).outbox) :
    (r.stateAt (q_r + 1) (.inl (W.source e))).bestWeight = some v := by
  have hPostQr : r.stateAt (q_r + 1) = u_r := by simp only [Path.stateAt, hEvQr]
  rw [hPostQr]
  have hPartQr := (run.2 q_r act_r u_r hEvQr).2 (.inl (W.source e))
  unfold Participates at hPartQr; split at hPartQr
  · rw [hPartQr] at hStagedQr; exact (hAbsQr hStagedQr).elim
  · cases act_r with
    | send _ _ =>
      rcases hPartQr with ⟨_, _, _, hHdO, hEqO⟩
      rw [hEqO] at hStagedQr
      exact (hAbsQr (by rw [hHdO]; exact List.mem_cons_of_mem _ hStagedQr)).elim
    | receive _ _ | stop _ =>
      rcases hPartQr with ⟨_, hEq⟩; rw [hEq] at hStagedQr; exact (hAbsQr hStagedQr).elim
    | respond _ x' => exact x'.elim
    | invoke _ x' =>
      cases x'; rcases hPartQr with ⟨_, hEq⟩; rw [hEq] at hStagedQr
      exfalso; unfold wakeInput wake at hStagedQr
      by_cases hS : (r.stateAt q_r (.inl (W.source e))).stopped = true
      · simp [hS] at hStagedQr; exact hAbsQr hStagedQr
      · by_cases hAs : (r.stateAt q_r (.inl (W.source e))).phase = .asleep
        · simp only [hS, Bool.false_eq_true, ↓reduceIte, hAs] at hStagedQr
          cases hL : least W.weight (W.incident (W.source e)) with
          | none => rw [hL] at hStagedQr; exact hAbsQr hStagedQr
          | some _ =>
            rw [hL] at hStagedQr
            simp only [emit, select, List.mem_append, List.mem_singleton] at hStagedQr
            rcases hStagedQr with hO | hE
            · exact hAbsQr hO
            · cases (Prod.mk.inj hE).2
        · simp [hS, hAs] at hStagedQr; exact hAbsQr hStagedQr
    | internal y x' =>
      cases x'; rcases hPartQr with ⟨hEqY, _, _, hNe, hOutE, hE⟩; subst y
      obtain ⟨⟨q0, pkt0⟩, tl0, hInb0⟩ := List.exists_cons_of_ne_nil hNe
      rw [hE] at hStagedQr ⊢; unfold handle at hStagedQr ⊢; rw [hInb0] at hStagedQr ⊢; dsimp only at hStagedQr ⊢
      let s0 : State Port := {r.stateAt q_r (.inl (W.source e)) with inbox := tl0}
      change (e, Packet.report (some v)) ∈ (dispatch (W.incident (W.source e)) W.weight s0 q0 pkt0).outbox at hStagedQr
      change (dispatch (W.incident (W.source e)) W.weight s0 q0 pkt0).bestWeight = some v
      have hs0Out : s0.outbox = [] := hOutE
      have hRelRep : ∀ st : State Port, st.outbox = [] →
          (e, Packet.report (some v)) ∈ (relayReport st).outbox → (relayReport st).bestWeight = some v := by
        intro st hO hM; unfold relayReport at hM ⊢; split_ifs at hM ⊢
        · cases hP : st.parent with
          | none => rw [hP, hO] at hM; cases hM
          | some _ =>
            rw [hP] at hM; simp only [emit, hO, List.nil_append, List.mem_singleton] at hM
            exact (Packet.report.inj (Prod.mk.inj hM).2).symm
        · rw [hO] at hM; cases hM
      have hPrRep : ∀ st : State Port, st.outbox = [] →
          (e, Packet.report (some v)) ∈ (probe (W.incident (W.source e)) W.weight st).outbox →
          (probe (W.incident (W.source e)) W.weight st).bestWeight = some v := by
        intro st hO hM; unfold probe at hM ⊢
        generalize hL : least W.weight (List.filter (fun e0 => st.status e0 == Status.basic) (W.incident (W.source e))) = opt at hM ⊢
        cases opt with
        | none => exact hRelRep {st with testing := none} hO hM
        | some _ => simp only [emit, hO, List.nil_append, List.mem_singleton] at hM; cases (Prod.mk.inj hM).2
      have hWkNoRep : (e, Packet.report (some v)) ∉ (wake (W.incident (W.source e)) W.weight s0).outbox := by
        intro hM; unfold wake at hM; by_cases hAs : s0.phase = .asleep
        · simp only [hAs, ↓reduceIte] at hM
          cases hL : least W.weight (W.incident (W.source e)) with
          | none => rw [hL] at hM; simp [hs0Out] at hM
          | some _ => rw [hL] at hM; simp [emit, select, hs0Out] at hM
        · simp only [hAs, ↓reduceIte] at hM; simp [hs0Out] at hM
      have hFolNoRep : ∀ st : State Port, (e, Packet.report (some v)) ∉ st.outbox →
          (e, Packet.report (some v)) ∉ (followBest st).outbox := by
        intro st hNo hM; unfold followBest at hM; cases hB : st.bestHop with
        | none => rw [hB] at hM; exact hNo hM
        | some _ =>
          rw [hB] at hM; dsimp only at hM; split_ifs at hM <;>
          · simp only [emit, select, List.mem_append, List.mem_singleton] at hM
            rcases hM with hO | hE
            · exact hNo hO
            · cases (Prod.mk.inj hE).2
      cases pkt0 with
      | initiate li fi md =>
        exfalso; unfold dispatch receiveInitiate at hStagedQr; dsimp only at hStagedQr
        cases md with
        | settled =>
          simp only [reduceCtorEq, ↓reduceIte, hs0Out, List.nil_append, List.mem_map] at hStagedQr
          rcases hStagedQr with ⟨_, _, hE⟩; cases (Prod.mk.inj hE).2
        | searching =>
          simp only [↓reduceIte] at hStagedQr; unfold probe at hStagedQr
          cases hL : least W.weight _ with
          | none =>
            rw [hL] at hStagedQr; unfold relayReport at hStagedQr; split_ifs at hStagedQr
            · simp only [emit, hs0Out, List.nil_append, List.mem_append, List.mem_map, List.mem_singleton] at hStagedQr
              rcases hStagedQr with ⟨_, _, hE⟩ | hE <;> cases (Prod.mk.inj hE).2
            · simp only [hs0Out, List.nil_append, List.mem_map] at hStagedQr
              rcases hStagedQr with ⟨_, _, hE⟩; cases (Prod.mk.inj hE).2
          | some _ =>
            rw [hL] at hStagedQr
            simp only [emit, hs0Out, List.nil_append, List.mem_append, List.mem_map, List.mem_singleton] at hStagedQr
            rcases hStagedQr with ⟨_, _, hE⟩ | hE <;> cases (Prod.mk.inj hE).2
      | connect kc =>
        exfalso; unfold dispatch receiveConnect at hStagedQr; dsimp only at hStagedQr
        by_cases h1 : kc < (wake (W.incident (W.source e)) W.weight s0).level
        · rw [ite_eq_left h1] at hStagedQr
          cases hC : (wake (W.incident (W.source e)) W.weight s0).core with
          | none => rw [hC] at hStagedQr; exact hWkNoRep hStagedQr
          | some _ =>
            rw [hC] at hStagedQr; dsimp only at hStagedQr; split_ifs at hStagedQr <;>
            · simp only [emit, select, List.mem_append, List.mem_singleton] at hStagedQr
              rcases hStagedQr with hO | hE
              · exact hWkNoRep hO
              · cases (Prod.mk.inj hE).2
        · rw [ite_eq_right h1] at hStagedQr
          by_cases h2 : (wake (W.incident (W.source e)) W.weight s0).status q0 = .basic
          · rw [ite_eq_left h2] at hStagedQr; exact hWkNoRep hStagedQr
          · rw [ite_eq_right h2] at hStagedQr
            simp only [emit, List.mem_append, List.mem_singleton] at hStagedQr
            rcases hStagedQr with hO | hE
            · exact hWkNoRep hO
            · cases (Prod.mk.inj hE).2
      | test lt ft =>
        unfold dispatch receiveTest at hStagedQr ⊢; dsimp only at hStagedQr ⊢
        by_cases h1 : lt > (wake (W.incident (W.source e)) W.weight s0).level
        · exfalso; rw [ite_eq_left h1] at hStagedQr; exact hWkNoRep hStagedQr
        · rw [ite_eq_right h1] at hStagedQr ⊢
          by_cases h2 : ft ≠ (wake (W.incident (W.source e)) W.weight s0).core
          · exfalso; rw [ite_eq_left h2] at hStagedQr
            simp only [emit, List.mem_append, List.mem_singleton] at hStagedQr
            rcases hStagedQr with hO | hE
            · exact hWkNoRep hO
            · cases (Prod.mk.inj hE).2
          · rw [ite_eq_right h2] at hStagedQr ⊢
            by_cases h3 : (wake (W.incident (W.source e)) W.weight s0).testing = some q0
            · rw [ite_eq_left h3] at hStagedQr ⊢
              have hAw0 : s0.phase ≠ .asleep := fun hAs => by
                unfold wake at h3; simp only [hAs, ↓reduceIte] at h3
                have hTN : s0.testing = none := by
                  by_contra hNt; have hS := wave_boundary_testing_some_implies_searching run minimum distinct onePort q_r (W.source e) hNt; rw [hAs] at hS; cases hS
                cases hL : least W.weight (W.incident (W.source e)) with
                | none => rw [hL, hTN] at h3; cases h3
                | some _ => rw [hL] at h3; simp [emit, select, hTN] at h3
              have hWkO : (wake (W.incident (W.source e)) W.weight s0).outbox = [] := by unfold wake; simp [hAw0, hs0Out]
              have hRejO : (rejectBasic (wake (W.incident (W.source e)) W.weight s0) q0).outbox = [] := by unfold rejectBasic; split_ifs <;> exact hWkO
              exact hPrRep _ hRejO hStagedQr
            · exfalso; rw [ite_eq_right h3] at hStagedQr
              simp only [emit, List.mem_append, List.mem_singleton] at hStagedQr
              rcases hStagedQr with hO | hE
              · unfold rejectBasic at hO; split_ifs at hO <;> exact hWkNoRep hO
              · cases (Prod.mk.inj hE).2
      | accept =>
        unfold dispatch at hStagedQr ⊢
        exact hRelRep _ (by unfold updateBest; split_ifs <;> exact hs0Out) hStagedQr
      | reject =>
        unfold dispatch at hStagedQr ⊢
        exact hPrRep _ (by unfold rejectBasic; split_ifs <;> exact hs0Out) hStagedQr
      | report w0 =>
        unfold dispatch receiveReport at hStagedQr ⊢; dsimp only at hStagedQr ⊢
        split_ifs at hStagedQr ⊢
        · exact hRelRep _ (by unfold updateBest; split_ifs <;> exact hs0Out) hStagedQr
        · exfalso; rw [show (defer s0 q0 (.report w0)).outbox = [] from hs0Out] at hStagedQr; cases hStagedQr
        · exfalso; exact hFolNoRep s0 (by rw [hs0Out]; simp) hStagedQr
        · exfalso; rw [hs0Out] at hStagedQr; cases hStagedQr
        · exfalso; rw [hs0Out] at hStagedQr; cases hStagedQr
      | changeRoot =>
        exfalso; unfold dispatch at hStagedQr; exact hFolNoRep s0 (by rw [hs0Out]; simp) hStagedQr

/-- Walk the `followBest` / `ChangeRoot` chain from `(k_0, z_0)` at cut `m3'` to a pending
level-`l` `Connect` crossing out of `i`'s `m1`-component (or `Preconnected` / `completedLevels ≥ l + 1`)
within `(Fintype.card Node + 3) • Δ` of `m3'`. -/
private lemma ghs_timed_changeroot_chain_to_connect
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
    {m1 m3' l : Nat} {i : Node}
    (hlPos : 0 < l)
    (hAllLe : ∀ y, l ≤ (r.stateAt m1 (.inl y)).level)
    (hCompI : completedLevels W r m1 i = l)
    (hm1m3' : m1 ≤ m3')
    {k_0 : Nat} {z_0 : Node}
    (hk0Lt : k_0 < m3')
    (hReach0 : (CompletedJoinGraph W r m1).Reachable i z_0)
    (hLev0 : (r.stateAt k_0 (.inl z_0)).level = l)
    (hBw0 : (r.stateAt k_0 (.inl z_0)).bestWeight ≠ none)
    (hAct0 : ∀ (q_f : Port), (r.stateAt k_0 (.inl z_0)).bestHop = some q_f →
      ((r.stateAt k_0 (.inl z_0)).status q_f = .branch →
        (q_f, Packet.changeRoot) ∈ (r.stateAt (k_0 + 1) (.inl z_0)).outbox) ∧
      ((r.stateAt k_0 (.inl z_0)).status q_f ≠ .branch →
        (q_f, Packet.connect l) ∈ (r.stateAt (k_0 + 1) (.inl z_0)).outbox ∧
        HasBranch (r.stateAt (k_0 + 1)) z_0 q_f)) :
    ∃ m4 ≥ m3',
      time m4 ≤ time m3' + (Fintype.card Node + 1 + 2) • StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m4).Preconnected ∨
        l + 1 ≤ completedLevels W r m4 i ∨
        ∃ z' q_f, (CompletedJoinGraph W r m1).Reachable i z' ∧
          W.source q_f = z' ∧
          ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
          Packet.connect l ∈ pendingOn W.toLinks (r.stateAt m4) q_f) := by
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have hHop0 : (0 : ℝ≥0) ≤ Δ := zero_le
  have hCert : ∀ n, WaveBoundaryCertificate W r n :=
    fun n => wave_boundary_certificate_global run minimum distinct onePort n
  have hTrig := wave_boundary_trigger_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ (x : Node) {a b : Nat}, a ≤ b →
      (r.stateAt a (.inl x)).level ≤ (r.stateAt b (.inl x)).level := by
    intro x a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k x)
  have hCompGeL : ∀ n ≥ m1, ∀ y, l ≤ completedLevels W r n y := by
    intro n hmn y
    calc l ≤ (r.stateAt m1 (.inl y)).level := hAllLe y
      _ ≤ (r.stateAt n (.inl y)).level := hNoDropMono y hmn
      _ ≤ completedLevels W r n y := (hCert n).ext.boundary.upper y
  have hAwakeFrom : ∀ y, ∀ k ≥ m1, (r.stateAt k (.inl y)).phase ≠ .asleep := by
    intro y k hmk hAs
    have hZ := coreless_level_invariant.stateAt run k y (sleeping_core_invariant.stateAt run k y hAs)
    have hGe := (hAllLe y).trans (hNoDropMono y hmk); omega
  have hChain : ∀ rem (visited : Finset Node) (t : Nat),
      m3' ≤ t → Fintype.card Node + 1 - visited.card ≤ rem →
      ∀ k z,
        k < t → (∀ z' ∈ visited, ∃ s_cr p_cr t_cr, s_cr ≤ k ∧ W.source p_cr = z' ∧
          r.events.get? s_cr = some (.send p_cr .changeRoot, t_cr) ∧
          (r.stateAt s_cr (.inl z')).level = l) →
        (CompletedJoinGraph W r m1).Reachable i z →
        (r.stateAt k (.inl z)).level = l →
        (r.stateAt k (.inl z)).bestWeight ≠ none →
        (∀ (q_f : Port), (r.stateAt k (.inl z)).bestHop = some q_f →
          ((r.stateAt k (.inl z)).status q_f = .branch →
            (q_f, Packet.changeRoot) ∈ (r.stateAt (k + 1) (.inl z)).outbox) ∧
          ((r.stateAt k (.inl z)).status q_f ≠ .branch →
            (q_f, Packet.connect l) ∈ (r.stateAt (k + 1) (.inl z)).outbox ∧
            HasBranch (r.stateAt (k + 1)) z q_f)) →
        ∃ m4 ≥ t, time m4 ≤ time t + (rem + 2) • Δ ∧
          ((CompletedJoinGraph W r m4).Preconnected ∨
            l + 1 ≤ completedLevels W r m4 i ∨
            ∃ z' q_f, (CompletedJoinGraph W r m1).Reachable i z' ∧
              W.source q_f = z' ∧
              ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
              Packet.connect l ∈ pendingOn W.toLinks (r.stateAt m4) q_f) := by
    intro rem
    induction rem with
    | zero =>
      intro visited _ _ hRem; exfalso; have := Finset.card_le_univ visited; omega
    | succ rem' ih =>
      intro visited t hm3't hRem k z hkLt hVisK hReachZ hLevK hBwZ hActZ
      by_cases hPreT : (CompletedJoinGraph W r t).Preconnected
      · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inl hPreT⟩
      by_cases hUpT : l + 1 ≤ completedLevels W r t i
      · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _), Or.inr (Or.inl hUpT)⟩
      have hCompTI : completedLevels W r t i = l := by
        have h1 := hCompGeL t (hm1m3'.trans hm3't) i; omega
      have hHopNe : (r.stateAt k (.inl z)).bestHop ≠ none :=
        (bestWeight_some_has_bestHop_invariant W.toLinks).stateAt run k z hBwZ
      cases hHop : (r.stateAt k (.inl z)).bestHop with
      | none => exact (hHopNe hHop).elim
      | some q_f =>
        by_cases hBrQf : (r.stateAt k (.inl z)).status q_f = .branch
        · have hOutCR := (hActZ q_f hHop).1 hBrQf
          have hSrcQf : W.source q_f = z := outbox_packet_at_source run hOutCR
          have hStepCR : ∃ t' ≥ t, time t' ≤ time t + Δ ∧
              ((CompletedJoinGraph W r t').Preconnected ∨
                l + 1 ≤ completedLevels W r t' i ∨
                ∃ s_cr k' t_cr u' tl', k + 1 ≤ s_cr ∧ s_cr < k' ∧ k' < t' ∧
                  r.events.get? s_cr = some (.send q_f .changeRoot, t_cr) ∧
                  r.events.get? k' = some (.internal (W.target q_f) (), u') ∧
                  (r.stateAt k' (.inl (W.target q_f))).inbox = (W.reverse q_f, .changeRoot) :: tl') := by
            rcases outbox_packet_nondeferred_serviced_or_pending run (hSrcQf.symm ▸ hOutCR) (Nat.succ_le_of_lt hkLt) with
              ⟨s_cr, _, k', t_cr, _, u', tl', _, hks, hsd, hdk, hk't, hSendCR, _, _, hEvK', _, hHdK', _⟩ | _
            · exact ⟨t, le_rfl, le_add_of_nonneg_right hHop0,
                Or.inr (Or.inr ⟨s_cr, k', t_cr, u', tl', hks, hsd.trans hdk, hk't, hSendCR, hEvK', hHdK'⟩)⟩
            · rcases ghs_outbox_member_hop_turn_deadline_from_awake_cut run clock minimum distinct onePort
                  sendCaps handleCaps wireCaps live (Nat.succ_le_of_lt hkLt) (hm1m3'.trans hm3't)
                  (hAwakeFrom (W.target q_f)) (hSrcQf.symm ▸ hOutCR) with
                ⟨h, _, hTimeH, hHalt⟩ | ⟨s_cr, hks, _, hsd, k', hdk, t_cr, _, u', tl', _, hSendCR, _, _, hEvK', hHdK', _, hTimeK'⟩
              · exact ⟨max t h, le_max_left _ _, by
                  rcases le_total t h with hLe | hGe
                  · rw [max_eq_right hLe]; exact hTimeH
                  · rw [max_eq_left hGe]; exact le_add_of_nonneg_right hHop0,
                  Or.inl ((haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target q_f) hHalt).mono
                    (completed_join_graph_mono W (le_max_right t h)))⟩
              · exact ⟨max t (k' + 1), le_max_left _ _, by
                  rcases le_total t (k' + 1) with hLe | hGe
                  · rw [max_eq_right hLe]; exact hTimeK'
                  · rw [max_eq_left hGe]; exact le_add_of_nonneg_right hHop0,
                  Or.inr (Or.inr ⟨s_cr, k', t_cr, u', tl', hks, hsd.trans hdk, lt_of_lt_of_le (Nat.lt_succ_self k') (le_max_right _ _), hSendCR, hEvK', hHdK'⟩)⟩
          obtain ⟨t', htt', hTimeT', hResCR⟩ := hStepCR
          rcases hResCR with hPre' | hUp' | ⟨s_cr, k', t_cr, u', tl', hks, hsk', hk't', hSendCR, hEvK', hHdK'⟩
          · exact ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))), Or.inl hPre'⟩
          · exact ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))), Or.inr (Or.inl hUp')⟩
          by_cases hPre' : (CompletedJoinGraph W r t').Preconnected
          · exact ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))), Or.inl hPre'⟩
          by_cases hUp' : l + 1 ≤ completedLevels W r t' i
          · exact ⟨t', htt', hTimeT'.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))), Or.inr (Or.inl hUp')⟩
          have hCompT'I : completedLevels W r t' i = l := by
            have h1 := hCompGeL t' ((hm1m3'.trans hm3't).trans htt') i; omega
          have hLevScr : (r.stateAt s_cr (.inl z)).level = l := by
            have h1 := hNoDropMono z (by omega : k ≤ s_cr)
            have h2 := (hNoDropMono z (hsk'.trans hk't').le).trans ((hCert t').ext.boundary.upper z)
            have hEq := completedLevels_eq_of_reachable W (hReachZ.mono (completed_join_graph_mono W ((hm1m3'.trans hm3't).trans htt')))
            omega
          have hzNotVis : z ∉ visited := by
            intro hzIn
            obtain ⟨s_old, p_old, t_old, hsoldK, hSrcOld, hEvOld, hLevOld⟩ := hVisK z hzIn
            have hLtLev := oneChangeRootPerLevel_global run minimum distinct onePort s_old s_cr (by omega)
              p_old q_f t_old t_cr (hSrcOld.trans hSrcQf.symm) hEvOld hSendCR
            rw [hSrcOld, hSrcQf, hLevOld, hLevScr] at hLtLev; omega
          obtain ⟨j_y, hjyLtScr, u_y, p_y, m_y, tl_y, hEvJy, hHdJy, _, _, hTrigJy, hWinJy, hArmCR⟩ :=
            wave_boundary_changeRoot_window_requires_report_or_earlier_double_trigger run onePort
              (Nat.lt_succ_self s_cr) (fun b _ => hCert b) hSendCR
          rw [hSrcQf] at hEvJy hHdJy hTrigJy hWinJy hArmCR
          rcases hArmCR with ⟨c_m, hcmLt, u_c, p_c, m_c, tl_c, hEvC, hHdC, hNoIC, hTrigC⟩ |
            ⟨a_bh, habhLt, u_a, v_a, tl_a, hEvA, hHdA, hNotParA, hNoIA, _⟩
          · exact ((hTrig j_y).1 z c_m u_c p_c m_c tl_c u_y p_y m_y tl_y hcmLt hNoIC hEvC hHdC hTrigC hEvJy hHdJy hTrigJy).elim
          · have hDebA : ChildReportDebit r z a_bh := ⟨q_f, some v_a, u_a, tl_a, hEvA, hHdA, hNotParA⟩
            obtain ⟨orig⟩ := (hCert a_bh).ext.boundary.origins z hDebA
            have hQEq : orig.debit.port = q_f := by
              have hEr := inbox_occurrences_erase W.toLinks run z a_bh
              rw [orig.debit.head, List.map_cons, hHdA] at hEr
              exact (Prod.mk.inj (List.cons.inj hEr).1).1
            have hAdjNext : (CompletedJoinGraph W r t').Adj z (W.target q_f) := by
              have h1 := (hCert orig.epoch.requestSend).ext.boundary.completedInitiate
                orig.debit.port orig.epoch.level orig.epoch.core orig.epoch.mode orig.epoch.sendState orig.epoch.sendEvent
              rw [hQEq, hSrcQf] at h1
              have hLt : orig.epoch.requestSend < t' :=
                (orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
                  (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))).trans
                  (habhLt.trans (hjyLtScr.trans (hsk'.trans hk't')))
              exact completed_join_graph_mono W hLt.le h1
            have hEvNext := orig.epoch.installationEvent; rw [hQEq] at hEvNext
            have hHdNext : (r.stateAt orig.epoch.installation (.inl (W.target q_f))).inbox =
                (W.reverse q_f, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
                  orig.epoch.installationLabels.map Prod.snd := by
              have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
              rw [orig.epoch.installationHead, List.map_cons, hQEq] at hEr; exact hEr.symm
            have hjNextLtK' : orig.epoch.installation < k' :=
              (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)).trans
                (habhLt.trans (hjyLtScr.trans hsk'))
            have hReachNext1 : (CompletedJoinGraph W r m1).Reachable i (W.target q_f) := by
              have hReqLtM1 : orig.epoch.requestSend < m1 := by
                by_contra hGe; push Not at hGe
                have hStInst := wave_boundary_strict_install_global run minimum distinct onePort
                  orig.epoch.installation (W.target q_f) (W.reverse q_f) orig.epoch.level orig.epoch.core orig.epoch.mode
                  _ orig.epoch.installedState hEvNext hHdNext
                have hPInst : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvNext]
                have hLInst : (r.stateAt (orig.epoch.installation + 1) (.inl (W.target q_f))).level = orig.epoch.level := by
                  rw [hPInst, service_head_effect run.2 hEvNext hHdNext]; exact dispatch_initiate_sets_level ..
                have hLe1 := (hAllLe (W.target q_f)).trans (hNoDropMono (W.target q_f)
                  (hGe.trans (orig.epoch.beforeDelivery.trans orig.epoch.beforeInstallation).le))
                have hLe2 := (hNoDropMono (W.target q_f) (Nat.succ_le_of_lt (hjNextLtK'.trans hk't'))).trans ((hCert t').ext.boundary.upper (W.target q_f))
                have hEq := completedLevels_eq_of_reachable W
                  ((hReachZ.mono (completed_join_graph_mono W ((hm1m3'.trans hm3't).trans htt'))).trans hAdjNext.reachable)
                rw [Nat.succ_eq_add_one] at hLe2; omega
              have h1 := (hCert orig.epoch.requestSend).ext.boundary.completedInitiate
                orig.debit.port orig.epoch.level orig.epoch.core orig.epoch.mode orig.epoch.sendState orig.epoch.sendEvent
              rw [hQEq, hSrcQf] at h1
              exact hReachZ.trans (completed_join_graph_mono W hReqLtM1.le h1).reachable
            have hOrigLev : orig.epoch.level = l := by
              have hCoreZ : ∃ f_z, (r.stateAt k (.inl z)).core = some f_z := by
                cases hC : (r.stateAt k (.inl z)).core with
                | some f_z => exact ⟨f_z, rfl⟩
                | none => exfalso; have := coreless_level_invariant.stateAt run k z hC; omega
              obtain ⟨f_z, hCz⟩ := hCoreZ
              obtain ⟨j_z, hjzLtK, u_z, p_z, m_z, tl_z, hEvJz, hHdJz, _, _⟩ :=
                last_initiate_installs_current_report_tag run hCz
              rw [hLevK] at hHdJz
              have hNoIZt' : NoInstallation r z (j_z + 1) t' := by
                intro z' hz1 hz2 uz' qz' lz' fz' mz' tlz' hez' hhz'
                have hSt := wave_boundary_strict_install_global run minimum distinct onePort z' z qz' lz' fz' mz' tlz' uz' hez' hhz'
                have hPJ : r.stateAt (j_z + 1) = u_z := by simp only [Path.stateAt, hEvJz]
                have hLJ : (r.stateAt (j_z + 1) (.inl z)).level = l := by
                  rw [hPJ, service_head_effect run.2 hEvJz hHdJz]; exact dispatch_initiate_sets_level ..
                have hPZ' : r.stateAt (z' + 1) = uz' := by simp only [Path.stateAt, hez']
                have hLZ' : (r.stateAt (z' + 1) (.inl z)).level = lz' := by
                  rw [hPZ', service_head_effect run.2 hez' hhz']; exact dispatch_initiate_sets_level ..
                have h1 := hNoDropMono z hz1
                have h2 := (hNoDropMono z (Nat.succ_le_of_lt hz2)).trans ((hCert t').ext.boundary.upper z)
                have hEq := completedLevels_eq_of_reachable W (hReachZ.mono (completed_join_graph_mono W ((hm1m3'.trans hm3't).trans htt')))
                rw [Nat.succ_eq_add_one] at h2; omega
              have hEmptyJz : (r.stateAt j_z (.inl z)).outbox = [] := by
                have hP := (run.2 j_z _ _ hEvJz).2 (.inl z)
                unfold Participates at hP; split at hP
                · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control]
                · exact hP.2.2.2.2.1
              have hjzLtAbh : j_z < a_bh := by
                by_contra hLe'
                have hNe' : a_bh ≠ j_z := fun hE => by subst hE; rw [hHdJz] at hHdA; cases (Prod.mk.inj (List.cons.inj hHdA).1).2
                have habhLtJz : a_bh < j_z := lt_of_le_of_ne (Nat.le_of_not_gt hLe') hNe'
                have hjzLtJy : j_z < j_y := by
                  by_contra hLe''
                  rcases eq_or_lt_of_le (Nat.le_of_not_gt hLe'') with hE | hLt
                  · subst hE; rw [hHdJz] at hHdJy
                    rcases hTrigJy with ⟨_, rfl⟩ | ⟨_, rfl, _⟩ <;> cases (Prod.mk.inj (List.cons.inj hHdJy).1).2
                  · have hMem := hWinJy j_z hLt (by omega)
                    rw [hEmptyJz] at hMem; cases hMem
                exact hNoIA j_z habhLtJz.le hjzLtJy u_z p_z l f_z m_z tl_z hEvJz hHdJz
              have hReqGt : j_z < orig.epoch.requestSend :=
                wave_boundary_no_stale_child_report_debit run minimum distinct onePort
                  hjzLtAbh ⟨p_z, u_z, l, f_z, m_z, tl_z, hEvJz, hHdJz⟩ orig
              have hReqLtAbh : orig.epoch.requestSend < a_bh :=
                orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
                  (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))
              have hPJ : r.stateAt (j_z + 1) = u_z := by simp only [Path.stateAt, hEvJz]
              have hLJ : (r.stateAt (j_z + 1) (.inl z)).level = l := by
                rw [hPJ, service_head_effect run.2 hEvJz hHdJz]; exact dispatch_initiate_sets_level ..
              have hMetaReq := metadata_preserved_without_installation run (Nat.succ_le_of_lt hReqGt)
                (fun z' hz1 hz2 => hNoIZt' z' hz1 (hz2.trans (hReqLtAbh.trans (habhLt.trans (hjyLtScr.trans (hsk'.trans hk't'))))))
              obtain ⟨q_s, l_s, f_s, t_s, hEvS, _, hLevS⟩ := orig.counted
              have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
              have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
              rw [← hPktEq.1, hLevS, hMetaReq.2.1, hLJ]
            have hLevK' : (r.stateAt k' (.inl (W.target q_f))).level = l := by
              have hPostInst : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvNext]
              have hLevInst : (r.stateAt (orig.epoch.installation + 1) (.inl (W.target q_f))).level = orig.epoch.level := by
                rw [hPostInst, service_head_effect run.2 hEvNext hHdNext]; exact dispatch_initiate_sets_level ..
              have h1 := hNoDropMono (W.target q_f) (Nat.succ_le_of_lt hjNextLtK')
              have h2 := (hNoDropMono (W.target q_f) hk't'.le).trans ((hCert t').ext.boundary.upper (W.target q_f))
              have hEq := completedLevels_eq_of_reachable W (hReachNext1.mono (completed_join_graph_mono W ((hm1m3'.trans hm3't).trans htt')))
              rw [Nat.succ_eq_add_one] at h1; omega
            have hNextFollow : ∀ (q' : Port), (r.stateAt k' (.inl (W.target q_f))).bestHop = some q' →
                ((r.stateAt k' (.inl (W.target q_f))).status q' = .branch →
                  (q', Packet.changeRoot) ∈ (r.stateAt (k' + 1) (.inl (W.target q_f))).outbox) ∧
                ((r.stateAt k' (.inl (W.target q_f))).status q' ≠ .branch →
                  (q', Packet.connect l) ∈ (r.stateAt (k' + 1) (.inl (W.target q_f))).outbox ∧
                  HasBranch (r.stateAt (k' + 1)) (W.target q_f) q') := by
              intro q' hHop'
              have hPostK' : r.stateAt (k' + 1) = u' := by simp only [Path.stateAt, hEvK']
              have hEffK' := service_head_effect run.2 hEvK' hHdK'
              have hEqK' : r.stateAt (k' + 1) (.inl (W.target q_f)) =
                  followBest {r.stateAt k' (.inl (W.target q_f)) with inbox := tl'} := by
                rw [hPostK', hEffK']; rfl
              constructor
              · intro hBr'; rw [hEqK']; unfold followBest; simp [hHop', hBr', emit]
              · intro hNBr'; dsimp only [HasBranch]; rw [hEqK']; unfold followBest; simp [hHop', hNBr', emit, select, hLevK']
            have hNoINext : NoInstallation r (W.target q_f) (orig.epoch.installation + 1) t' := by
              intro z' hz1 hz2 uz' qz' lz' fz' mz' tlz' hez' hhz'
              have hSt := wave_boundary_strict_install_global run minimum distinct onePort z' (W.target q_f) qz' lz' fz' mz' tlz' uz' hez' hhz'
              have hPostInst : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvNext]
              have hLevInst : (r.stateAt (orig.epoch.installation + 1) (.inl (W.target q_f))).level = orig.epoch.level := by
                rw [hPostInst, service_head_effect run.2 hEvNext hHdNext]; exact dispatch_initiate_sets_level ..
              have hPZ' : r.stateAt (z' + 1) = uz' := by simp only [Path.stateAt, hez']
              have hLZ' : (r.stateAt (z' + 1) (.inl (W.target q_f))).level = lz' := by
                rw [hPZ', service_head_effect run.2 hez' hhz']; exact dispatch_initiate_sets_level ..
              have h1 := hNoDropMono (W.target q_f) hz1
              have h2 := (hNoDropMono (W.target q_f) (Nat.succ_le_of_lt hz2)).trans ((hCert t').ext.boundary.upper (W.target q_f))
              have hEq := completedLevels_eq_of_reachable W (hReachNext1.mono (completed_join_graph_mono W ((hm1m3'.trans hm3't).trans htt')))
              rw [Nat.succ_eq_add_one] at h2; omega
            have hBwNext : (r.stateAt k' (.inl (W.target q_f))).bestWeight ≠ none := by
              have hValEq : orig.debit.value = some v_a := by
                have hEr := inbox_occurrences_erase W.toLinks run z a_bh
                rw [orig.debit.head, List.map_cons, hHdA] at hEr
                exact Packet.report.inj (Prod.mk.inj (List.cons.inj hEr).1).2
              have hSendRep' : r.events.get? orig.debit.sentAt = some (.send (W.reverse q_f) (.report (some v_a)), orig.debit.sentState) := by
                rw [← hQEq, ← hValEq]; exact orig.debit.sendEvent
              have hBwSent : (r.stateAt orig.debit.sentAt (.inl (W.target q_f))).bestWeight = some v_a := by
                have h := (sent_report_has_ready_minimum run hSendRep').1
                rwa [W.source_reverse] at h
              have hSentLtK' : orig.debit.sentAt < k' :=
                (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService).trans (habhLt.trans (hjyLtScr.trans hsk'))
              exact bestWeight_nonnone_persists_no_install run hSentLtK'.le
                (fun k0 h1 h2 => hNoINext k0 (orig.epoch.beforeReport.trans_le h1) (h2.trans hk't')) (by rw [hBwSent]; simp)
            have hVisK' : ∀ z' ∈ insert z visited, ∃ s_c p_c t_c, s_c ≤ k' ∧ W.source p_c = z' ∧
                r.events.get? s_c = some (.send p_c .changeRoot, t_c) ∧ (r.stateAt s_c (.inl z')).level = l := by
              intro z' hz'
              rcases Finset.mem_insert.mp hz' with rfl | hOld
              · exact ⟨s_cr, q_f, t_cr, hsk'.le, hSrcQf, hSendCR, hLevScr⟩
              · obtain ⟨s_c, p_c, t_c, h1, h2, h3, h4⟩ := hVisK z' hOld
                exact ⟨s_c, p_c, t_c, by omega, h2, h3, h4⟩
            have hRem' : Fintype.card Node + 1 - (insert z visited).card ≤ rem' := by
              rw [Finset.card_insert_of_notMem hzNotVis]; omega
            obtain ⟨m4, ht'm4, hTime4, hRes4⟩ := ih (insert z visited) t' (hm3't.trans htt') hRem'
              k' (W.target q_f) hk't' hVisK' hReachNext1 hLevK' hBwNext hNextFollow
            refine ⟨m4, htt'.trans ht'm4, ?_, hRes4⟩
            calc time m4 ≤ time t' + (rem' + 2) • Δ := hTime4
              _ ≤ (time t + Δ) + (rem' + 2) • Δ := add_le_add hTimeT' le_rfl
              _ = time t + (rem' + 1 + 2) • Δ := by rw [add_assoc, add_comm Δ, ← succ_nsmul]
        · obtain ⟨hOutConn, hBrK1⟩ := (hActZ q_f hHop).2 hBrQf
          have hSrcQf : W.source q_f = z := outbox_packet_at_source run hOutConn
          have hConnectRaises : ∀ {n0 a_c d_c j_c : Nat} {t_c u_c : Config Node Port} {tl_c : List (Port × Packet)},
              a_c < d_c → d_c < j_c → j_c < n0 → m1 ≤ n0 →
              r.events.get? a_c = some (.send q_f (.connect l), t_c) →
              r.events.get? j_c = some (.internal (W.target q_f) (), u_c) →
              (r.stateAt j_c (.inl (W.target q_f))).inbox = (W.reverse q_f, .connect l) :: tl_c →
              ¬ DeferredAt (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f))) (W.reverse q_f) (.connect l) →
              ∃ m' ≥ n0, time m' ≤ time n0 + Δ ∧
                ((CompletedJoinGraph W r m').Preconnected ∨ l + 1 ≤ completedLevels W r m' i) := by
            intro n0 a_c d_c j_c t_c u_c tl_c had hdj hjn hm1n0 hSendC hEvJc hHdJc hNDJc
            have hLevTgt : l ≤ (r.stateAt j_c (.inl (W.target q_f))).level :=
              wave_boundary_sent_connect_level_le_target run minimum distinct onePort hSendC (had.trans hdj).le
            have hWkEq : wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c} =
                {wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f))) with inbox := tl_c} := by
              unfold wake; by_cases hAs : (r.stateAt j_c (.inl (W.target q_f))).phase = .asleep
              · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident (W.target q_f)) <;> simp [emit, select]
              · simp [hAs]
            have hWkLev : (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).level =
                (r.stateAt j_c (.inl (W.target q_f))).level :=
              wake_keeps_level_of_sleep_zero (fun hAs => coreless_level_invariant.stateAt run j_c (W.target q_f) (sleeping_core_invariant.stateAt run j_c (W.target q_f) hAs))
            have hWkLev0 : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).level =
                (r.stateAt j_c (.inl (W.target q_f))).level := by
              have h := congrArg State.level hWkEq; exact h.symm.trans hWkLev
            have hJoinC : JoinCompletedAt W.toLinks r q_f j_c := by
              refine ⟨l, u_c, tl_c, hEvJc, hHdJc, ?_⟩
              by_cases hLt : l < (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).level
              · exact Or.inl hLt
              · refine Or.inr (fun hBas => hNDJc ?_)
                simp only [DeferredAt, CompletedConnect, not_or]
                have hBas0 : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).status (W.reverse q_f) = .basic := by
                  rw [hWkEq] at hBas; exact hBas
                exact ⟨by omega, not_not.mpr hBas0⟩
            have hAdjN0 : (CompletedJoinGraph W r n0).Adj z (W.target q_f) := by
              have hAdj1 : (CompletedJoinGraph W r (j_c + 1)).Adj (W.source q_f) (W.target q_f) :=
                Or.inl ⟨q_f, rfl, rfl, j_c, Nat.lt_succ_self j_c, hJoinC⟩
              rw [hSrcQf] at hAdj1; exact completed_join_graph_mono W hjn hAdj1
            have hEqC : completedLevels W r n0 i = completedLevels W r n0 (W.target q_f) :=
              completedLevels_eq_of_reachable W ((hReachZ.mono (completed_join_graph_mono W hm1n0)).trans hAdjN0.reachable)
            by_cases hGt : l < (r.stateAt j_c (.inl (W.target q_f))).level
            · refine ⟨n0, le_rfl, le_add_of_nonneg_right hHop0, Or.inr ?_⟩
              have hUp := (hCert n0).ext.boundary.upper (W.target q_f)
              have hM := hNoDropMono (W.target q_f) hjn.le; omega
            · have hEqL : (r.stateAt j_c (.inl (W.target q_f))).level = l := by omega
              have hNbJc : (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).status (W.reverse q_f) ≠ .basic := by
                intro hBas; apply hNDJc; simp only [DeferredAt, CompletedConnect, not_or]
                have hBas0 : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).status (W.reverse q_f) = .basic := by
                  rw [hWkEq] at hBas; exact hBas
                exact ⟨by omega, not_not.mpr hBas0⟩
              have hOutInit : (W.reverse q_f, Packet.initiate (l + 1) (W.weight (W.reverse q_f)) .searching) ∈
                  (r.stateAt (j_c + 1) (.inl (W.source (W.reverse q_f)))).outbox := by
                have hPostJ : r.stateAt (j_c + 1) = u_c := by simp only [Path.stateAt, hEvJc]
                rw [W.source_reverse, hPostJ, service_head_effect run.2 hEvJc hHdJc]
                change (W.reverse q_f, Packet.initiate (l + 1) (W.weight (W.reverse q_f)) .searching) ∈
                  (receiveConnect (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c} (W.reverse q_f) l).outbox
                unfold receiveConnect; dsimp only
                have hNL : ¬ l < (wake (W.incident (W.target q_f)) W.weight {r.stateAt j_c (.inl (W.target q_f)) with inbox := tl_c}).level := by omega
                rw [ite_eq_right hNL, ite_eq_right hNbJc, hWkLev, hEqL]; simp [emit]
              rcases outbox_packet_nondeferred_serviced_or_pending run hOutInit hjn with
                ⟨_, _, j_i, _, _, u_i, tl_i, _, _, _, _, hjiLt, _, _, _, hEvJi, _, hHdJi, _⟩ | hPendI
              · refine ⟨n0, le_rfl, le_add_of_nonneg_right hHop0, Or.inr ?_⟩
                rw [W.target_reverse, hSrcQf] at hEvJi hHdJi
                have hPostI : r.stateAt (j_i + 1) = u_i := by simp only [Path.stateAt, hEvJi]
                have hLevI : (r.stateAt (j_i + 1) (.inl z)).level = l + 1 := by
                  rw [hPostI, service_head_effect run.2 hEvJi hHdJi]; exact dispatch_initiate_sets_level ..
                have hM := (hNoDropMono z hjiLt).trans ((hCert n0).ext.boundary.upper z)
                have hEqZ := completedLevels_eq_of_reachable W (hReachZ.mono (completed_join_graph_mono W hm1n0))
                rw [Nat.succ_eq_add_one] at hM; omega
              · rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
                    sendCaps handleCaps wireCaps live hPendI (fun k0 hk0 => hAwakeFrom (W.target (W.reverse q_f)) k0 (hm1n0.trans hk0)) with
                  ⟨h, hn0h, hTimeH, hHalt⟩ | ⟨j_i, hn0ji, u_i, tl_i, hEvJi, hHdJi, hTimeI⟩
                · exact ⟨h, hn0h, hTimeH, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target (W.reverse q_f)) hHalt)⟩
                · refine ⟨j_i + 1, hn0ji.trans (Nat.le_succ j_i), hTimeI, Or.inr ?_⟩
                  rw [W.target_reverse, hSrcQf] at hEvJi hHdJi
                  have hPostI : r.stateAt (j_i + 1) = u_i := by simp only [Path.stateAt, hEvJi]
                  have hLevI : (r.stateAt (j_i + 1) (.inl z)).level = l + 1 := by
                    rw [hPostI, service_head_effect run.2 hEvJi hHdJi]; exact dispatch_initiate_sets_level ..
                  have hUp := (hCert (j_i + 1)).ext.boundary.upper z
                  have hEqZ := completedLevels_eq_of_reachable W (hReachZ.mono (completed_join_graph_mono W (hm1n0.trans (hn0ji.trans (Nat.le_succ j_i)))))
                  rw [Nat.succ_eq_add_one] at hEqZ; omega
          rcases outbox_packet_nondeferred_serviced_or_pending run (hSrcQf.symm ▸ hOutConn) (Nat.succ_le_of_lt hkLt) with
            ⟨a_c, d_c, j_c, t_c, _, u_c, tl_c, _, _, had, hdj, hjcLtT, hSendC, _, _, hEvJc, _, hHdJc, hNDJc⟩ | hPendC
          · obtain ⟨m', htm', hTimeM', hRes'⟩ := hConnectRaises had hdj hjcLtT (hm1m3'.trans hm3't) hSendC hEvJc hHdJc hNDJc
            exact ⟨m', htm', hTimeM'.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))),
              hRes'.imp id Or.inl⟩
          · by_cases hNotReachTgt : ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f)
            · exact ⟨t, le_rfl, le_add_of_nonneg_right (nsmul_nonneg hHop0 _),
                Or.inr (Or.inr ⟨z, q_f, hReachZ, hSrcQf, hNotReachTgt, hPendC⟩)⟩
            · push Not at hNotReachTgt
              by_cases hAdj1 : (CompletedJoinGraph W r m1).Adj z (W.target q_f)
              · have hForest1 : (BranchGraph W (r.stateAt m1)).IsAcyclic :=
                  minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort m1)
                have hBrTgt1 : HasBranch (r.stateAt m1) (W.target q_f) (W.reverse q_f) :=
                  (completed_link_marks_both_ends run distinct onePort (hSrcQf.symm ▸ hAdj1) hForest1
                    (fun b0 _ => (hCert b0).ext.boundary.completedInitiate)).2
                rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
                    sendCaps handleCaps wireCaps live hPendC (fun k0 hk0 => hAwakeFrom (W.target q_f) k0 ((hm1m3'.trans hm3't).trans hk0)) with
                  ⟨h, hth, hTimeH, hHalt⟩ | ⟨j_c, htjc, u_c, tl_c, hEvJc, hHdJc, hTimeJc⟩
                · exact ⟨h, hth, hTimeH.trans (add_le_add le_rfl (by simpa only [one_nsmul] using nsmul_le_nsmul_left hHop0 (show 1 ≤ rem' + 1 + 2 by omega))),
                    Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target q_f) hHalt)⟩
                · obtain ⟨d_c, hdj, _, _, _, hRecvC⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdJc
                  rw [W.reverse_reverse] at hRecvC
                  obtain ⟨a_c, had, t_c, hSendC, _⟩ := receive_has_wire_occurrence run hRecvC
                  have hm1jc : m1 ≤ j_c := (hm1m3'.trans hm3't).trans htjc
                  have hNDJc : ¬ DeferredAt (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f))) (W.reverse q_f) (.connect l) := by
                    intro hDef; simp only [DeferredAt, CompletedConnect, not_or, not_ne_iff] at hDef
                    have hBrJc : (r.stateAt j_c (.inl (W.target q_f))).status (W.reverse q_f) = .branch :=
                      branch_persists run.2 hm1jc hBrTgt1
                    have hAwJc := hAwakeFrom (W.target q_f) j_c hm1jc
                    have hWkSt : (wake (W.incident (W.target q_f)) W.weight (r.stateAt j_c (.inl (W.target q_f)))).status (W.reverse q_f) = .branch := by
                      unfold wake; simp [hAwJc, hBrJc]
                    rw [hWkSt] at hDef; cases hDef.2
                  obtain ⟨m', ht1m', hTimeM', hRes'⟩ := hConnectRaises had hdj (Nat.lt_succ_self j_c)
                    (hm1jc.trans (Nat.le_succ j_c)) hSendC hEvJc hHdJc hNDJc
                  refine ⟨m', (htjc.trans (Nat.le_succ j_c)).trans ht1m', ?_, hRes'.imp id Or.inl⟩
                  calc time m' ≤ time (j_c + 1) + Δ := hTimeM'
                    _ ≤ (time t + Δ) + Δ := add_le_add hTimeJc le_rfl
                    _ ≤ time t + (rem' + 1 + 2) • Δ := by
                      rw [add_assoc, ← two_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
              · exfalso
                have hMax : m1 ≤ max m1 (k + 1) := le_max_left _ _
                have hForestM : (BranchGraph W (r.stateAt (max m1 (k + 1)))).IsAcyclic :=
                  minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort (max m1 (k + 1)))
                have hLeBr : CompletedJoinGraph W r m1 ≤ BranchGraph W (r.stateAt (max m1 (k + 1))) :=
                  (completed_join_graph_mono W hMax).trans (completed_join_graph_le_branch W run (max m1 (k + 1)))
                obtain ⟨walk⟩ := hReachZ.symm.trans hNotReachTgt
                let hWalkBr := walk.map (SimpleGraph.Hom.ofLE hLeBr)
                have hNotIn : s(z, W.target q_f) ∉ hWalkBr.edges := by
                  intro hMem
                  rw [SimpleGraph.Walk.edges_map, List.mem_map] at hMem
                  obtain ⟨e', he', hEqE⟩ := hMem
                  have hAdjE : (CompletedJoinGraph W r m1).Adj z (W.target q_f) := by
                    have hIn := walk.edges_subset_edgeSet he'
                    have hEqE' : e' = s(z, W.target q_f) := by
                      simpa [SimpleGraph.Hom.ofLE_apply, Sym2.map_id'] using hEqE
                    rw [hEqE'] at hIn; exact hIn
                  exact hAdj1 hAdjE
                let hPath := hWalkBr.toPath
                have hNotInP : s(z, W.target q_f) ∉ hPath.1.edges := fun hM => hNotIn (SimpleGraph.Walk.edges_toPath_subset_edges hWalkBr hM)
                have hBrM : (BranchGraph W (r.stateAt (max m1 (k + 1)))).Adj z (W.target q_f) :=
                  Or.inl ⟨q_f, hSrcQf, rfl, branch_persists run.2 (le_max_right _ _) hBrK1⟩
                have hCyc : (SimpleGraph.Walk.cons hBrM hPath.1.reverse).IsCycle :=
                  ⟨⟨by rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_cons, List.nodup_cons]
                       refine ⟨?_, hPath.2.reverse.isTrail.edges_nodup⟩
                       rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]; exact hNotInP, by simp⟩,
                   by simp⟩
                exact hForestM _ hCyc
  exact hChain (Fintype.card Node + 1) ∅ m3' le_rfl (by simp) k_0 z_0 hk0Lt (by simp) hReach0 hLev0 hBw0 hAct0

/-- Two distinct sides of a level-`l` core bridge cannot both report the same finite `bestWeight = some v`. -/
private lemma equal_core_bestWeight_impossible
    [Fintype Node]
    (run : r.IsExecution (network W.toLinks))
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {m1 m3' l j1 j2 h1 h2 v1 : Nat} {i : Node} {core : Port}
    {u1 u2 : Config Node Port} {tl1 tl2 : List (Port × Packet)}
    (hlPos : 0 < l)
    (hAllLe : ∀ y, l ≤ (r.stateAt m1 (.inl y)).level)
    (hm1m3' : m1 ≤ m3')
    (hComp3'I : completedLevels W r m3' i = l)
    (hCoreAdj3' : (CompletedJoinGraph W r m3').Adj (W.source core) (W.target core))
    (hReachX1 : (CompletedJoinGraph W r m3').Reachable i (W.source core))
    (hReachX2 : (CompletedJoinGraph W r m3').Reachable i (W.target core))
    (hj1LtM3' : j1 < m3') (hj2LtM3' : j2 < m3')
    (hj1LtH1 : j1 + 1 ≤ h1) (hj2LtH2 : j2 + 1 ≤ h2)
    (hh1LtM3' : h1 < m3') (hh2LtM3' : h2 < m3')
    (hEvJ1 : r.events.get? j1 = some (.internal (W.source core) (), u1))
    (hHdJ1 : (r.stateAt j1 (.inl (W.source core))).inbox = (core, .initiate l (W.weight core) .searching) :: tl1)
    (hEvJ2 : r.events.get? j2 = some (.internal (W.target core) (), u2))
    (hHdJ2 : (r.stateAt j2 (.inl (W.target core))).inbox = (W.reverse core, .initiate l (W.weight core) .searching) :: tl2)
    (hNoI1 : NoInstallation r (W.source core) (j1 + 1) h1)
    (hNoI2 : NoInstallation r (W.target core) (j2 + 1) h2)
    (hBw1 : (r.stateAt h1 (.inl (W.source core))).bestWeight = some v1)
    (hBw2 : (r.stateAt h2 (.inl (W.target core))).bestWeight = some v1) :
    False := by
  let x1 := W.source core
  let x2 := W.target core
  have hCert : ∀ n, WaveBoundaryCertificate W r n :=
    fun n => wave_boundary_certificate_global run minimum distinct onePort n
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ (x : Node) {a b : Nat}, a ≤ b →
      (r.stateAt a (.inl x)).level ≤ (r.stateAt b (.inl x)).level := by
    intro x a b hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k x)
  have hLevCore1 : (r.stateAt m3' (.inl x1)).level = l := by
    have h1' := (hAllLe x1).trans (hNoDropMono x1 hm1m3')
    have h2' := (hCert m3').ext.boundary.upper x1
    have hEq := completedLevels_eq_of_reachable W hReachX1
    dsimp only [x1] at h1' h2' ⊢; omega
  have hLevCore2 : (r.stateAt m3' (.inl x2)).level = l := by
    have h1' := (hAllLe x2).trans (hNoDropMono x2 hm1m3')
    have h2' := (hCert m3').ext.boundary.upper x2
    have hEq := completedLevels_eq_of_reachable W hReachX2
    dsimp only [x2] at h1' h2' ⊢; omega
  obtain ⟨m_1, hm1Lt, y1, q1, acc1, hwq1, hCut1, hTl1, hTc1⟩ :=
    wave_boundary_searching_epoch_bestWeight_to_cut_accept run minimum distinct onePort
      hCoreAdj3' ⟨j1, u1, tl1, hj1LtM3', hEvJ1, hHdJ1⟩ ⟨j2, u2, tl2, hj2LtM3', hEvJ2, hHdJ2⟩
      hLevCore1 hLevCore2 hh1LtM3'.le hj1LtH1 hEvJ1 hHdJ1 hNoI1 (SimpleGraph.Reachable.refl _) hBw1
  obtain ⟨m_2, hm2Lt, y2, q2, acc2, hwq2, hCut2, hTl2, hTc2⟩ :=
    wave_boundary_searching_epoch_bestWeight_to_cut_accept run minimum distinct onePort
      hCoreAdj3' ⟨j1, u1, tl1, hj1LtM3', hEvJ1, hHdJ1⟩ ⟨j2, u2, tl2, hj2LtM3', hEvJ2, hHdJ2⟩
      hLevCore1 hLevCore2 hh2LtM3'.le hj2LtH2 hEvJ2 hHdJ2 hNoI2 (SimpleGraph.Reachable.refl _) hBw2
  have hEdge1 : s(W.source q1, W.target q1) ∈ W.graph.edgeSet := (W.adjacent_iff _ _).mpr ⟨q1, rfl, rfl⟩
  have hEdge2 : s(W.source q2, W.target q2) ∈ W.graph.edgeSet := (W.adjacent_iff _ _).mpr ⟨q2, rfl, rfl⟩
  have hW1 : W.edgeWeight s(W.source q1, W.target q1) = v1 := (W.correct_weight q1).symm.trans hwq1
  have hW2 : W.edgeWeight s(W.source q2, W.target q2) = v1 := (W.correct_weight q2).symm.trans hwq2
  have hEqEdge := distinct hEdge1 hEdge2 (hW1.trans hW2.symm)
  have hForest3' : (CompletedJoinGraph W r m3').IsAcyclic :=
    (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort m3')).anti
      (completed_join_graph_le_branch W run m3')
  have hApart : ¬ ((CompletedJoinGraph W r m3').deleteEdges {s(x1, x2)}).Reachable x1 x2 :=
    isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hForest3') hCoreAdj3')
  have hSrc1 : W.source q1 = y1 := acc1.sourcePort
  have hSrc2 : W.source q2 = y2 := acc2.sourcePort
  rcases Sym2.eq_iff.mp hEqEdge with ⟨hSS, _⟩ | ⟨_, hTS⟩
  · rw [hSrc1, hSrc2] at hSS; subst hSS
    exact hApart (hCut1.trans hCut2.symm)
  · have hCoreSameAtL : ∀ {a b : Nat}, a ≤ b → b ≤ m3' →
        (r.stateAt a (.inl y2)).level = l → (r.stateAt b (.inl y2)).level = l →
        (r.stateAt b (.inl y2)).core = (r.stateAt a (.inl y2)).core := by
      intro a b hab hb3' hLa hLb
      have hNoI : NoInstallation r y2 a b := by
        intro k hk1 hk2 uk qk lk fk mk tlk hEvk hHdk
        have hSt := wave_boundary_strict_install_global run minimum distinct onePort k y2 qk lk fk mk tlk uk hEvk hHdk
        have hPk : r.stateAt (k + 1) = uk := by simp only [Path.stateAt, hEvk]
        have hLk : (r.stateAt (k + 1) (.inl y2)).level = lk := by
          rw [hPk, service_head_effect run.2 hEvk hHdk]; exact dispatch_initiate_sets_level ..
        have h1' := hNoDropMono y2 hk1; have h2' := hNoDropMono y2 (Nat.succ_le_of_lt hk2)
        rw [Nat.succ_eq_add_one] at h2'; omega
      exact (metadata_preserved_without_installation run hab hNoI).1
    have hY2Reach : (CompletedJoinGraph W r m3').Reachable i y2 :=
      hReachX2.trans (hCut2.mono (SimpleGraph.deleteEdges_le _))
    have hLevY2M3' : (r.stateAt m3' (.inl y2)).level = l := by
      have h1' := (hAllLe y2).trans (hNoDropMono y2 hm1m3')
      have h2' := (hCert m3').ext.boundary.upper y2
      have hEq := completedLevels_eq_of_reachable W hY2Reach; omega
    have hRepLt : acc1.replyService < m3' :=
      (acc1.timeSend.trans (acc1.timeDelivery.trans acc1.timeBuffered)).trans (hm1Lt.trans hh1LtM3')
    have hTSendLt : acc2.testSend < m3' :=
      (acc2.timeTest.trans (acc2.timeReply.trans (acc2.timeSend.trans (acc2.timeDelivery.trans acc2.timeBuffered)))).trans (hm2Lt.trans hh2LtM3')
    have hWkRepL : (wake (W.incident (W.target q1)) W.weight {r.stateAt acc1.replyService (.inl (W.target q1)) with inbox := acc1.replyTail}).level =
        (r.stateAt acc1.replyService (.inl y2)).level := by
      rw [hTS, hSrc2]
      exact wake_keeps_level_of_sleep_zero (fun hAs => coreless_level_invariant.stateAt run acc1.replyService y2
        (sleeping_core_invariant.stateAt run acc1.replyService y2 hAs))
    have hLevA1 : (r.stateAt acc1.replyService (.inl y2)).level = l := by
      have hGe := acc1.replyReady; rw [hWkRepL, hTl1] at hGe
      have hLe := hNoDropMono y2 hRepLt.le; omega
    have hAwA1 : (r.stateAt acc1.replyService (.inl y2)).phase ≠ .asleep := fun hAs => by
      have := coreless_level_invariant.stateAt run acc1.replyService y2 (sleeping_core_invariant.stateAt run acc1.replyService y2 hAs); omega
    have hCoreA1 : (r.stateAt acc1.replyService (.inl y2)).core ≠ some (W.weight core) := by
      have hNe := acc1.replyForeign; rw [hTS, hSrc2, hTc1] at hNe
      have hWkC : (wake (W.incident y2) W.weight {r.stateAt acc1.replyService (.inl y2) with inbox := acc1.replyTail}).core =
          (r.stateAt acc1.replyService (.inl y2)).core := by unfold wake; simp [hAwA1]
      rw [hWkC] at hNe; exact Ne.symm hNe
    have hMetaA2 := sent_test_has_current_metadata run acc2.testSendEvent
    rw [hSrc2, hTl2, hTc2] at hMetaA2
    have hEq1 := hCoreSameAtL hRepLt.le le_rfl hLevA1 hLevY2M3'
    have hEq2 := hCoreSameAtL hTSendLt.le le_rfl hMetaA2.1 hLevY2M3'
    exact hCoreA1 (hEq1.symm.trans (hEq2.trans hMetaA2.2))

/-- **Sub-phase 4 (Timed Component Connect)**: from a cut `m1` where `0 < l`,
`∀ y, l ≤ level(m1, y)`, and `completedLevels W r m1 i = l`, within
`(4 * Fintype.card Port + 5 * Fintype.card Node + 6) • StaticHopCap` of `m1`,
either `(CompletedJoinGraph W r m4).Preconnected`, or `l + 1 ≤ completedLevels W r m4 i`,
or some node `z` in `i`'s `CompletedJoinGraph W r m1` component has a pending
`Packet.connect l` on a cut port `q_f` exiting `i`'s `CompletedJoinGraph W r m1` component. -/
theorem ghs_timed_component_connect_global
    [Fintype Port] [Fintype Node] [Nonempty Node]
    {bound : (tasks W.toLinks).Task → Option Duration} {time : Nat → ℝ≥0}
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    (networkConnected : W.graph.Connected)
    {T : SimpleGraph Node}
    (minimum : GHS.IsMinimumTree W.graph W.edgeWeight T)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    (ell ellH d : Duration)
    (sendCaps : ∀ p, bound (sendTask W.toLinks p) = some ell)
    (handleCaps : ∀ i, bound (nodeHandleTask W.toLinks i) = some ellH)
    (wireCaps : ∀ p, bound (wireDeliveryTask W.toLinks p) = some d)
    (live : ∀ m x, (r.stateAt m (.inl x)).stopped = false)
    {m1 l : Nat} (hlPos : 0 < l) (i : Node)
    (hAllLe : ∀ y, l ≤ (r.stateAt m1 (.inl y)).level)
    (hCompI : completedLevels W r m1 i = l) :
    ∃ m4 ≥ m1,
      time m4 ≤ time m1 +
        (4 * Fintype.card Port + 5 * Fintype.card Node + 10) •
          StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d ∧
      ((CompletedJoinGraph W r m4).Preconnected ∨
        l + 1 ≤ completedLevels W r m4 i ∨
        ∃ z q_f, (CompletedJoinGraph W r m1).Reachable i z ∧
          W.source q_f = z ∧
          ¬ (CompletedJoinGraph W r m1).Reachable i (W.target q_f) ∧
          Packet.connect l ∈ pendingOn W.toLinks (r.stateAt m4) q_f) := by
  classical
  let Δ := StaticHopCap (Fintype.card Node) (Fintype.card Port) ell ellH d
  have hHop0 : (0 : ℝ≥0) ≤ Δ := zero_le
  have hCert := wave_boundary_certificate_global run minimum distinct onePort
  have hTrig := wave_boundary_trigger_global run minimum distinct onePort
  have hNoDrop := wave_boundary_no_level_drop_global run minimum distinct onePort
  have hNoDropMono : ∀ {a b} z, a ≤ b → (r.stateAt a (.inl z)).level ≤ (r.stateAt b (.inl z)).level := by
    intro a b z hab
    induction hab with
    | refl => exact le_rfl
    | @step k _ ih => exact ih.trans (hNoDrop k z)
  have hAwakeFrom : ∀ z k, m1 ≤ k → (r.stateAt k (.inl z)).phase ≠ .asleep := by
    intro z k hk hAs
    have hZ := coreless_level_invariant.stateAt run k z (sleeping_core_invariant.stateAt run k z hAs)
    have hGe := (hAllLe z).trans (hNoDropMono z hk); omega
  have hCompGeL : ∀ t z, m1 ≤ t → l ≤ completedLevels W r t z := fun t z ht =>
    ((hAllLe z).trans (hNoDropMono z ht)).trans ((hCert t).ext.boundary.upper z)
  -- Step 1: Run Sub-phase 3 to settle `i`'s component (`m3`, within `(4P + 4N + 4) • Δ`).
  obtain ⟨m3, hm1m3, hTime3, hSettled3⟩ :=
    ghs_timed_component_settled_global run clock networkConnected minimum distinct onePort
      ell ellH d sendCaps handleCaps wireCaps live hlPos i hAllLe hCompI
  rcases hSettled3 with hPre3 | hUp3 | hNoSearch3
  · exact ⟨m3, hm1m3, hTime3.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPre3⟩
  · exact ⟨m3, hm1m3, hTime3.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr (Or.inl hUp3)⟩
  by_cases hPre3 : (CompletedJoinGraph W r m3).Preconnected
  · exact ⟨m3, hm1m3, hTime3.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inl hPre3⟩
  by_cases hUp3 : l + 1 ≤ completedLevels W r m3 i
  · exact ⟨m3, hm1m3, hTime3.trans (add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))), Or.inr (Or.inl hUp3)⟩
  have hCompM3I : completedLevels W r m3 i = l := by
    have h1 := hCompGeL m3 i hm1m3; omega
  -- Helper: persistence of `phase ≠ .searching` while `completedLevels = l`.
  have hNonSearchingPersists : ∀ {a b} z, m1 ≤ a → a ≤ b →
      completedLevels W r b z = l →
      (r.stateAt a (.inl z)).phase ≠ .searching →
      (r.stateAt b (.inl z)).phase ≠ .searching := by
    intro a b z hm1a hab hCompB hNSa
    induction b, hab using Nat.le_induction with
    | base => exact hNSa
    | succ k hak ih =>
      have hCompK : completedLevels W r k z = l := by
        have h1 := hCompGeL k z (hm1a.trans hak)
        have h2 : completedLevels W r k z ≤ completedLevels W r (k + 1) z :=
          completedLevels_mono (r := r) W (Nat.le_succ k) z
        omega
      have hNSk := ih hCompK
      cases hEv : r.events.get? k with
      | none => simp only [Path.stateAt, hEv]; exact hNSk
      | some ap =>
        rcases ap with ⟨act, u⟩
        have hPost : r.stateAt (k + 1) = u := by simp only [Path.stateAt, hEv]
        rw [hPost]
        have hPart := (run.2 k act u hEv).2 (.inl z)
        unfold Participates at hPart; split at hPart
        · rw [hPart]; exact hNSk
        · cases act with
          | send _ _ => rcases hPart with ⟨_, _, _, _, hE⟩; rw [hE]; exact hNSk
          | receive _ _ | stop _ => rcases hPart with ⟨_, hE⟩; rw [hE]; exact hNSk
          | respond _ x' => exact x'.elim
          | invoke _ x' =>
            cases x'; rcases hPart with ⟨_, hE⟩; rw [hE]; unfold wakeInput wake
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            by_cases hS : (r.stateAt k (.inl z)).stopped = true
            · simp [hS, hNSk]
            · simp [hS, hAw, hNSk]
          | internal y x' =>
            cases x'; rcases hPart with ⟨hEqY, _, _, hNe, _, hE⟩; subst y
            obtain ⟨⟨q, pkt⟩, tl, hInb⟩ := List.exists_cons_of_ne_nil hNe
            rw [hE]; unfold handle; rw [hInb]; dsimp only
            let s0 : State Port := {r.stateAt k (.inl z) with inbox := tl}
            have hAw := hAwakeFrom z k (hm1a.trans hak)
            have hWk0 : wake (W.incident z) W.weight s0 = s0 := by unfold wake; simp [s0, hAw]
            have hRelNS : ∀ st : State Port, st.phase ≠ .searching → (relayReport st).phase ≠ .searching := by
              intro st hP; unfold relayReport; split_ifs
              · cases st.parent <;> simp [emit, hP]
              · exact hP
            have hFolNS : ∀ st : State Port, st.phase ≠ .searching → (followBest st).phase ≠ .searching := by
              intro st hP; unfold followBest; cases st.bestHop with
              | none => exact hP
              | some _ => dsimp only; split_ifs <;> simp [emit, select, hP]
            have hPrNS : ∀ st : State Port, st.phase ≠ .searching →
                (probe (W.incident z) W.weight st).phase ≠ .searching := by
              intro st hP; unfold probe
              cases least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident z)) with
              | none => exact hRelNS {st with testing := none} hP
              | some _ => simp [emit, hP]
            cases pkt with
            | initiate li fi md =>
              exfalso
              have hStrict := wave_boundary_strict_install_global run minimum distinct onePort k z q li fi md tl u hEv hInb
              have hLevK : l ≤ (r.stateAt k (.inl z)).level := (hAllLe z).trans (hNoDropMono z (hm1a.trans hak))
              have hLevK1 : (r.stateAt (k + 1) (.inl z)).level = li := by
                rw [hPost, service_head_effect run.2 hEv hInb]; exact dispatch_initiate_sets_level ..
              have hUp := (hCert (k + 1)).ext.boundary.upper z; omega
            | connect kc =>
              change (dispatch (W.incident z) W.weight s0 q (.connect kc)).phase ≠ .searching
              unfold dispatch receiveConnect; dsimp only; rw [hWk0]
              by_cases h1 : kc < s0.level
              · rw [ite_eq_left h1]; cases s0.core with
                | none => exact hNSk
                | some _ => dsimp only; split_ifs <;> exact hNSk
              · rw [ite_eq_right h1]; by_cases h2 : s0.status q = .basic
                · rw [ite_eq_left h2]; exact hNSk
                · rw [ite_eq_right h2]; exact hNSk
            | test lt ft =>
              change (dispatch (W.incident z) W.weight s0 q (.test lt ft)).phase ≠ .searching
              unfold dispatch receiveTest; dsimp only; rw [hWk0]
              by_cases h1 : lt > s0.level
              · rw [ite_eq_left h1]; exact hNSk
              · rw [ite_eq_right h1]; by_cases h2 : ft ≠ s0.core
                · rw [ite_eq_left h2]; exact hNSk
                · rw [ite_eq_right h2]; by_cases h3 : s0.testing = some q
                  · rw [ite_eq_left h3]; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hNSk
                  · rw [ite_eq_right h3]; simp [emit, rejectBasic]; split_ifs <;> exact hNSk
            | accept =>
              change (dispatch (W.incident z) W.weight s0 q .accept).phase ≠ .searching
              unfold dispatch; exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hNSk)
            | reject =>
              change (dispatch (W.incident z) W.weight s0 q .reject).phase ≠ .searching
              unfold dispatch; apply hPrNS; unfold rejectBasic; split_ifs <;> exact hNSk
            | report w =>
              change (dispatch (W.incident z) W.weight s0 q (.report w)).phase ≠ .searching
              unfold dispatch receiveReport; dsimp only; split_ifs
              · exact hRelNS _ (by unfold updateBest; split_ifs <;> exact hNSk)
              · exact hFolNS _ hNSk
              · simp
              · exact hNSk
            | changeRoot =>
              change (dispatch (W.incident z) W.weight s0 q .changeRoot).phase ≠ .searching
              unfold dispatch; exact hFolNS _ hNSk
  -- Step 2: Extract the LogicalParticipationCore `core` at `m1` (with `x1 = W.source core`, `x2 = W.target core`).
  obtain ⟨core, birth, hCore1⟩ := positive_rank_has_logical_participation_core (by rw [hCompI]; exact hlPos)
  let x1 := W.source core
  let x2 := W.target core
  have hCoreAdj1 : (CompletedJoinGraph W r m1).Adj x1 x2 := hCore1.origin.edge_after hCore1.earlier
  have hReachX1 : (CompletedJoinGraph W r m1).Reachable i x1 := hCore1.attached
  have hReachX2 : (CompletedJoinGraph W r m1).Reachable i x2 := hReachX1.trans hCoreAdj1.reachable
  have hForestM3 : (BranchGraph W (r.stateAt m3)).IsAcyclic :=
    minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort m3)
  have hCompForestM3 : (CompletedJoinGraph W r m3).IsAcyclic :=
    hForestM3.anti (completed_join_graph_le_branch W run m3)
  have hLevComp3 : ∀ y, (CompletedJoinGraph W r m1).Reachable i y → (r.stateAt m3 (.inl y)).level = l := by
    intro y hRy
    have h1 := (hAllLe y).trans (hNoDropMono y hm1m3)
    have h2 := (hCert m3).ext.boundary.upper y
    have hEq := completedLevels_eq_of_reachable W (hRy.mono (completed_join_graph_mono W hm1m3))
    omega
  -- Extract `x2`'s staged `(W.reverse core, .initiate l (W.weight core) .searching)` at `birth + 1`:
  obtain ⟨tag, afterB, tailB, hEvB, hHdB, hDoneB⟩ := hCore1.origin.completed
  obtain ⟨l_c, a_c, d_c, t_c, _, _, _, hacLtDc, hdcLtB, hSendAc, _, _, _, _, hHeadAc⟩ :=
    JoinCompletedAt.wire_origin run hCore1.origin.completed
  have hTagEq : tag = l_c := by
    rw [hHdB] at hHeadAc; exact Packet.connect.inj (Prod.mk.inj (List.cons.inj hHeadAc).1).2
  obtain ⟨q_c, hqLtAc, act_c, u_c, evQc, absQc, winQc⟩ := sent_connect_has_staging_snapshot run hSendAc
  have hPostQc : r.stateAt (q_c + 1) = u_c := by simp only [Path.stateAt, evQc]
  have hQueQc : (core, Packet.connect l_c) ∈ (u_c (.inl x1)).outbox :=
    hPostQc ▸ (winQc (q_c + 1) (Nat.lt_succ_self q_c) hqLtAc).1
  have hCompRank1 : completedLevels W r birth x1 = l_c :=
    wave_boundary_connect_pending_no_rank_increase run distinct onePort
      (fun b _ => hCert b) (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort birth))
      birth le_rfl q_c core l_c act_c u_c (hqLtAc.trans (hacLtDc.trans hdcLtB))
      evQc absQc hQueQc hCore1.origin.fresh
  have hSucc : l = completedLevels W r birth x1 + 1 := by
    have hS := hCore1.origin.successor; rwa [hCompI] at hS
  have hTagL1 : tag = l - 1 := by omega
  let uB := wake (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
  have hWakeLevB : uB.level = (r.stateAt birth (.inl x2)).level :=
    wake_keeps_level_of_sleep_zero
      (s := {r.stateAt birth (.inl x2) with inbox := tailB})
      (fun asleep => coreless_level_invariant.stateAt run birth x2
        (sleeping_core_invariant.stateAt run birth x2 asleep))
  have hUBLe : uB.level ≤ l - 1 := by
    have hUp := (hCert birth).ext.boundary.upper x2
    have hEq := hCore1.origin.equalBelow; dsimp only [x1, x2] at hSucc hUp hWakeLevB; omega
  have hUBGe : l - 1 ≤ uB.level := by
    have hLeB := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
      hSendAc (Nat.le_of_lt (hacLtDc.trans hdcLtB))
    dsimp only [x2] at hWakeLevB; omega
  have hUBEq : uB.level = l - 1 := le_antisymm hUBLe hUBGe
  have hUBNb : uB.status (W.reverse core) ≠ .basic :=
    hDoneB.resolve_left (show ¬ tag < uB.level by omega)
  have hPostB : r.stateAt (birth + 1) = afterB := by simp only [Path.stateAt, hEvB]
  have hOutB : (W.reverse core, Packet.initiate l (W.weight core) .searching) ∈
      (r.stateAt (birth + 1) (.inl (W.source (W.reverse core)))).outbox := by
    rw [W.source_reverse, hPostB, service_head_effect run.2 hEvB hHdB]
    change (W.reverse core, Packet.initiate l (W.weight core) .searching) ∈
      (receiveConnect (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
        (W.reverse core) tag).outbox
    unfold receiveConnect; dsimp only
    have hNotLt : ¬ tag < uB.level := by omega
    rw [ite_eq_right hNotLt, ite_eq_right hUBNb]
    simp only [emit, List.mem_append, List.mem_singleton]
    right; have hEqL : uB.level + 1 = l := by omega
    rw [hEqL, W.weight_reverse]
  -- Helper: any staged level-`l` `Initiate` from `birth + 1 ≤ m3` MUST already be serviced before `m3`
  -- (otherwise within `1 • Δ` of `m3` it hits `Preconnected` or contradicts `wave_boundary_strict_install_global` + `hAllLe`)!
  have hOutInitServicedOrPre : ∀ {s0 : Nat} {e0 : Port} {f0 : Nat},
      s0 ≤ m3 →
      (e0, Packet.initiate l f0 .searching) ∈ (r.stateAt s0 (.inl (W.source e0))).outbox →
      (∃ h ≥ m3, time h ≤ time m3 + Δ ∧ (CompletedJoinGraph W r h).Preconnected) ∨
      ∃ a d j t_s u_d u tl ltl, s0 ≤ a ∧ a < d ∧ d < j ∧ j < m3 ∧
        r.events.get? a = some (.send e0 (.initiate l f0 .searching), t_s) ∧
        r.events.get? d = some (.receive e0 (.initiate l f0 .searching), u_d) ∧
        WireOccurrenceMatch r e0 a d ∧
        r.events.get? j = some (.internal (W.target e0) (), u) ∧
        inboxOccurrences W.toLinks r (W.target e0) j = (d, W.reverse e0, .initiate l f0 .searching) :: ltl ∧
        (r.stateAt j (.inl (W.target e0))).inbox = (W.reverse e0, .initiate l f0 .searching) :: tl := by
    intro s0 e0 f0 hs0 hOut0
    rcases outbox_packet_nondeferred_serviced_or_pending run hOut0 hs0 with
      ⟨a, d, j, t_s, u_d, u, tl, ltl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, _⟩ | hPend
    · exact Or.inr ⟨a, d, j, t_s, u_d, u, tl, ltl, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    · rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
          sendCaps handleCaps wireCaps live hPend (fun k hk => hAwakeFrom (W.target e0) k (hm1m3.trans hk)) with
        ⟨h, hm3h, hTimeH, hHalt⟩ | ⟨j, hm3j, u, tl, hEvJ, hHdJ, _⟩
      · exact Or.inl ⟨h, hm3h, hTimeH, haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target e0) hHalt⟩
      · exfalso
        have hStrict := wave_boundary_strict_install_global run minimum distinct onePort
          j (W.target e0) (W.reverse e0) l f0 .searching tl u hEvJ hHdJ
        have hPostJ : r.stateAt (j + 1) = u := by simp only [Path.stateAt, hEvJ]
        have hLev1 : (r.stateAt (j + 1) (.inl (W.target e0))).level = l := by
          rw [hPostJ, service_head_effect run.2 hEvJ hHdJ]; exact dispatch_initiate_sets_level ..
        have hGe := (hAllLe (W.target e0)).trans (hNoDropMono (W.target e0) (hm1m3.trans hm3j))
        omega
  -- Apply to `x2 → x1` (`j1 < m3`):
  rcases hOutInitServicedOrPre (Nat.succ_le_of_lt (hCore1.earlier.trans_le hm1m3)) hOutB with
    ⟨h, hm3h, hTimeH, hPreH⟩ |
    ⟨s_i2, d_i2, j1, t_i2, u_i2, u1, tl1, ltl1, hbLeSi2, hsi2LtDi2, hdi2LtJ1, hj1LtM3,
      hSendI2, hRecvI2, hMatchI2, hEvJ1, hOccJ1, hHdJ1⟩
  · refine ⟨h, hm1m3.trans hm3h, ?_, Or.inl hPreH⟩
    calc time h ≤ time m3 + Δ := hTimeH
      _ ≤ (time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ := add_le_add hTime3 le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, ← succ_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  rw [W.target_reverse] at hEvJ1 hOccJ1 hHdJ1
  rw [W.reverse_reverse] at hOccJ1 hHdJ1
  have hNoI1 : NoInstallation r x1 (j1 + 1) m3 := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x1 qz lz fz mz tlz uz hez hhz
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x1)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x1 hz1
    have hM2 := hNoDropMono x1 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2; have hLx1 := hLevComp3 x1 hReachX1; omega
  -- Get `x2`'s `Connect (l - 1)` sent at `a_c2 < s_i2`, so `x1` handles it BEFORE `j1` and stages `Initiate l` to `x2`!
  have hEmptyB : (r.stateAt birth (.inl x2)).outbox = [] := by
    have hP := (run.2 birth _ _ hEvB).2 (.inl x2)
    unfold Participates at hP; split at hP
    · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, x2]
    · exact hP.2.2.2.2.1
  have hSendC2 : ∃ a_c2 t_c2, a_c2 < s_i2 ∧
      r.events.get? a_c2 = some (.send (W.reverse core) (.connect (l - 1)), t_c2) := by
    cases hSt : (r.stateAt birth (.inl x2)).status (W.reverse core) with
    | rejected =>
      exfalso
      have hAdj := rejected_port_endpoints_completed_connected run distinct
        (fun b _ e lb fb mb tb ev => (hCert b).ext.boundary.completedInitiate e lb fb mb tb ev)
        (by rwa [W.source_reverse] : (r.stateAt birth (.inl (W.source (W.reverse core)))).status (W.reverse core) = .rejected)
      rw [W.source_reverse, W.target_reverse] at hAdj
      have hCycle := completed_join_graph_mono W (r := r) (Nat.le_of_lt (hCore1.earlier.trans_le hm1m3))
      have hCutLeB : CompletedJoinGraph W r birth ≤ (CompletedJoinGraph W r m3).deleteEdges {s(x1, x2)} := by
        intro u v huv; refine ⟨hCycle huv, ?_⟩
        intro hEq
        rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp hEq.1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hCore1.origin.fresh huv
        · exact hCore1.origin.fresh huv.symm
      have hCutB : ((CompletedJoinGraph W r m3).deleteEdges {s(x1, x2)}).Reachable x1 x2 := by
        obtain ⟨p⟩ := hAdj.symm; exact ⟨p.mapLe hCutLeB⟩
      exact (isBridge_iff.mp ((isAcyclic_iff_forall_adj_isBridge.mp hCompForestM3)
        (completed_join_graph_mono W hm1m3 hCoreAdj1))) hCutB
    | basic =>
      have hSleepB : (r.stateAt birth (.inl x2)).phase = .asleep := by
        by_contra hAw
        have hEqU : uB = {r.stateAt birth (.inl x2) with inbox := tailB} := by unfold uB wake; simp [hAw]
        rw [hEqU] at hUBNb; exact hUBNb hSt
      have hL1Zero : l - 1 = 0 := by
        have hZero := coreless_level_invariant.stateAt run birth x2
          (sleeping_core_invariant.stateAt run birth x2 hSleepB)
        omega
      have hOutExact : (r.stateAt (birth + 1) (.inl x2)).outbox =
          [(W.reverse core, Packet.connect 0),
           (W.reverse core, Packet.initiate l (W.weight core) .searching)] := by
        rw [hPostB, service_head_effect run.2 hEvB hHdB]
        change (receiveConnect (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tailB}
          (W.reverse core) tag).outbox = _
        unfold receiveConnect; dsimp only
        have hNotLt : ¬ tag < uB.level := by omega
        rw [ite_eq_right hNotLt, ite_eq_right hUBNb]
        have hLeast : least W.weight (W.incident x2) = some (W.reverse core) := by
          unfold uB wake at hUBNb; simp only [hSleepB, ↓reduceIte] at hUBNb
          cases hLst : least W.weight (W.incident x2) with
          | none => rw [hLst] at hUBNb; exact (hUBNb hSt).elim
          | some p0 =>
            rw [hLst] at hUBNb
            by_cases hEqP : p0 = W.reverse core
            · exact hEqP ▸ rfl
            · simp [emit, select, Ne.symm hEqP, hSt] at hUBNb
        have hWakeOut : uB.outbox = [(W.reverse core, Packet.connect 0)] := by
          unfold uB wake; simp [hSleepB, hLeast, emit, select, hEmptyB]
        have hEqL : uB.level + 1 = l := by omega
        change (emit uB (W.reverse core) (Packet.initiate (uB.level + 1) (W.weight (W.reverse core)) Mode.searching)).outbox = _
        simp only [emit, hWakeOut, hEqL, W.weight_reverse]; rfl
      have hDrain : ∀ k, birth + 1 ≤ k → k ≤ s_i2 →
          (r.stateAt k (.inl x2)).outbox =
            [(W.reverse core, Packet.connect 0), (W.reverse core, Packet.initiate l (W.weight core) .searching)] ∨
          ∃ a0 t0, a0 < k ∧ r.events.get? a0 = some (.send (W.reverse core) (.connect 0), t0) := by
        intro k hk1 hk2
        induction k, hk1 using Nat.le_induction with
        | base => exact Or.inl hOutExact
        | succ m' hm' ih =>
          rcases ih (by omega) with hBoth | ⟨a0, t0, ha0, hEv0⟩
          · have hNeO : (r.stateAt m' (.inl x2)).outbox ≠ [] := by simp [hBoth]
            cases hEvM : r.events.get? m' with
            | none => exact Or.inl (by simp [Path.stateAt, hEvM, hBoth])
            | some ap =>
              rcases ap with ⟨actM, uM⟩
              have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
              have hPart := (run.2 m' actM uM hEvM).2 (.inl x2)
              unfold Participates at hPart; split at hPart
              · exact Or.inl (by rw [hPM, hPart]; exact hBoth)
              · cases actM with
                | send e' pkt' =>
                  rcases hPart with ⟨_, _, _, hHdO, _⟩
                  rw [hBoth] at hHdO
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.cons.inj hHdO).1
                  exact Or.inr ⟨m', uM, Nat.lt_succ_self m', hEvM⟩
                | receive _ _ | stop _ =>
                  rcases hPart with ⟨_, hEq⟩; exact Or.inl (by rw [hPM, hEq]; exact hBoth)
                | respond _ x' => exact x'.elim
                | invoke _ x' =>
                  cases x'; rcases hPart with ⟨_, hEq⟩
                  have hAw : (r.stateAt m' (.inl x2)).phase ≠ .asleep := fun hAs =>
                    hNeO (sleeping_quiet_at run m' x2 hAs).1
                  left; rw [hPM, hEq]; unfold wakeInput wake
                  by_cases hStp : (r.stateAt m' (.inl x2)).stopped = true
                  · simp [hStp, hBoth]
                  · simp [hStp, hAw, hBoth]
                | internal _ _ => exact (hNeO hPart.2.2.2.2.1).elim
          · exact Or.inr ⟨a0, t0, ha0.trans (Nat.lt_succ_self m'), hEv0⟩
      rcases hDrain s_i2 hbLeSi2 le_rfl with hBoth | ⟨a0, t0, ha0, hEv0⟩
      · exfalso
        have hPartS := (run.2 s_i2 _ _ hSendI2).2 (.inl x2)
        unfold Participates at hPartS; split at hPartS
        · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, W.source_reverse, x2]
        · rcases hPartS with ⟨_, _, _, hHdS, _⟩
          rw [hBoth] at hHdS; cases (Prod.mk.inj (List.cons.inj hHdS).1).2
      · exact ⟨a0, t0, ha0, hL1Zero.symm ▸ hEv0⟩
    | branch =>
      obtain ⟨j_b2, hjb2Lt, a_b2, t_b2, pkt_b2, hEvB2, hCtrlB2, hQueB2⟩ :=
        branch_mark_has_control_staging run birth hSt
      have hPostB2 : r.stateAt (j_b2 + 1) = t_b2 := by simp only [Path.stateAt, hEvB2]
      have hQue2 : (W.reverse core, pkt_b2) ∈ (r.stateAt (j_b2 + 1) (.inl x2)).outbox := hPostB2 ▸ hQueB2
      have hSentBefore : ∀ k, j_b2 + 1 ≤ k → k ≤ birth →
          (W.reverse core, pkt_b2) ∉ (r.stateAt k (.inl x2)).outbox →
          ∃ a_s t_s, a_s < k ∧ r.events.get? a_s = some (.send (W.reverse core) pkt_b2, t_s) := by
        intro k hk1 hk2 hNotK
        induction k, hk1 using Nat.le_induction with
        | base => exact (hNotK hQue2).elim
        | succ m' hm' ih =>
          by_cases hInM : (W.reverse core, pkt_b2) ∈ (r.stateAt m' (.inl x2)).outbox
          · cases hEvM : r.events.get? m' with
            | none => exact (hNotK (by simpa [Path.stateAt, hEvM] using hInM)).elim
            | some ap =>
              rcases ap with ⟨actM, uM⟩
              have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
              have hPart := (run.2 m' actM uM hEvM).2 (.inl x2)
              unfold Participates at hPart; split at hPart
              · exact (hNotK (by rw [hPM, hPart]; exact hInM)).elim
              · cases actM with
                | send e' pkt' =>
                  rcases hPart with ⟨_, _, tlO, hHdO, hEqO⟩
                  rw [hHdO, List.mem_cons] at hInM
                  rcases hInM with hEq | hTl
                  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq; exact ⟨m', uM, Nat.lt_succ_self m', hEvM⟩
                  · exact (hNotK (by rw [hPM, hEqO]; exact hTl)).elim
                | receive _ _ | stop _ =>
                  rcases hPart with ⟨_, hEq⟩; exact (hNotK (by rw [hPM, hEq]; exact hInM)).elim
                | respond _ x' => exact x'.elim
                | invoke _ x' =>
                  cases x'; rcases hPart with ⟨_, hEq⟩
                  have hAw : (r.stateAt m' (.inl x2)).phase ≠ .asleep := fun hAs =>
                    by rw [(sleeping_quiet_at run m' x2 hAs).1] at hInM; cases hInM
                  rw [hPM, hEq] at hNotK; unfold wakeInput wake at hNotK
                  by_cases hStp : (r.stateAt m' (.inl x2)).stopped = true
                  · simp [hStp] at hNotK; exact (hNotK hInM).elim
                  · simp [hStp, hAw] at hNotK; exact (hNotK hInM).elim
                | internal _ _ => rw [hPart.2.2.2.2.1] at hInM; cases hInM
          · obtain ⟨a0, t0, ha0, hEv0⟩ := ih (by omega) hInM
            exact ⟨a0, t0, ha0.trans (Nat.lt_succ_self m'), hEv0⟩
      obtain ⟨a_s, t_s, hasLtB, hEvS⟩ := hSentBefore birth hjb2Lt le_rfl (by rw [hEmptyB]; simp)
      cases pkt_b2 with
      | connect l2 =>
        obtain ⟨q_c2, hq2Lt, act_c2, u_c2, evQc2, absQc2, winQc2⟩ := sent_connect_has_staging_snapshot run hEvS
        have hPostQc2 : r.stateAt (q_c2 + 1) = u_c2 := by simp only [Path.stateAt, evQc2]
        have hQueQc2 : (W.reverse core, Packet.connect l2) ∈ (u_c2 (.inl (W.source (W.reverse core)))).outbox :=
          hPostQc2 ▸ (winQc2 (q_c2 + 1) (Nat.lt_succ_self q_c2) hq2Lt).1
        have hFreshRev : ¬ (CompletedJoinGraph W r birth).Adj (W.source (W.reverse core)) (W.target (W.reverse core)) := by
          rw [W.source_reverse, W.target_reverse]; exact fun h => hCore1.origin.fresh h.symm
        have hCompRank2 : completedLevels W r birth (W.source (W.reverse core)) = l2 :=
          wave_boundary_connect_pending_no_rank_increase run distinct onePort
            (fun b _ => hCert b) (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort birth))
            birth le_rfl q_c2 (W.reverse core) l2 act_c2 u_c2 (hq2Lt.trans hasLtB)
            evQc2 absQc2 hQueQc2 hFreshRev
        rw [W.source_reverse] at hCompRank2
        have hEqL2 : l2 = l - 1 := by have hEq := hCore1.origin.equalBelow; dsimp only [x1, x2] at hEq hSucc hCompRank2; omega
        exact ⟨a_s, t_s, hasLtB.trans (by omega), hEqL2 ▸ hEvS⟩
      | initiate l2 f2 m2' =>
        exfalso
        have hAdj := (hCert a_s).ext.boundary.completedInitiate (W.reverse core) l2 f2 m2' t_s hEvS
        rw [W.source_reverse, W.target_reverse] at hAdj
        exact hCore1.origin.fresh (completed_join_graph_mono W hasLtB.le hAdj.symm)
      | test _ _ | accept | reject | report _ | changeRoot =>
        exfalso; cases hCtrlB2
  obtain ⟨a_c2, t_c2, hac2LtSi2, hSendC2'⟩ := hSendC2
  -- Since `a_c2 < s_i2 < d_i2 < j1 < m3`, by FIFO `Connect (l - 1)` was delivered at `d_c2 < d_i2`
  -- and serviced non-deferred at `b_rev < j1` (by `fifo_connect_before_initiate_leaves_before_install`)!
  obtain ⟨d_c2, hac2LtDc2, hdc2LtDi2, u_c2, hRecvC2, hMatchC2⟩ :=
    wire_occurrence_earlier_sends_matched run hsi2LtDi2 hMatchI2 hac2LtSi2 hSendC2'
  have hBrDi2 : HasBranch (r.stateAt d_i2) x1 core := by
    have hJoin := hCore1.origin.completed
    have hBrB : HasBranch (r.stateAt birth) x1 core := hJoin.sender_branch run
    exact branch_persists run.2 (by omega : birth ≤ d_i2) hBrB
  have hNotAtJ1 : (d_c2, core, Packet.connect (l - 1)) ∉ inboxOccurrences W.toLinks r x1 j1 :=
    fifo_connect_before_initiate_leaves_before_install run rfl hdc2LtDi2 hdi2LtJ1 hRecvC2 hRecvI2 hBrDi2 hOccJ1
  -- So `(d_c2, core, .connect (l - 1))` left `x1`'s inbox non-deferred at some `b_rev ∈ (d_c2, j1)`!
  have hBrevEx : ∃ b_rev u_rev tl_rev, d_c2 < b_rev ∧ b_rev < j1 ∧
      r.events.get? b_rev = some (.internal x1 (), u_rev) ∧
      (r.stateAt b_rev (.inl x1)).inbox = (core, .connect (l - 1)) :: tl_rev ∧
      ¬ DeferredAt (W.incident x1) W.weight (r.stateAt b_rev (.inl x1)) core (.connect (l - 1)) := by
    have hInDc2 : (d_c2, core, Packet.connect (l - 1)) ∈ inboxOccurrences W.toLinks r x1 (d_c2 + 1) := by
      simp [inboxOccurrences, hRecvC2, W.target_reverse, W.reverse_reverse, x1]
    have hTrack : ∀ k, d_c2 + 1 ≤ k → k ≤ j1 →
        (∃ b_rev u_rev tl_rev, d_c2 < b_rev ∧ b_rev < k ∧
          r.events.get? b_rev = some (.internal x1 (), u_rev) ∧
          (r.stateAt b_rev (.inl x1)).inbox = (core, .connect (l - 1)) :: tl_rev ∧
          ¬ DeferredAt (W.incident x1) W.weight (r.stateAt b_rev (.inl x1)) core (.connect (l - 1))) ∨
        (d_c2, core, Packet.connect (l - 1)) ∈ inboxOccurrences W.toLinks r x1 k := by
      intro k hk1 hk2
      induction k, hk1 using Nat.le_induction with
      | base => exact Or.inr hInDc2
      | succ k' hk' ih =>
        rcases ih (by omega) with ⟨b_rev, u_rev, tl_rev, h1, h2, h3, h4, h5⟩ | hMem
        · exact Or.inl ⟨b_rev, u_rev, tl_rev, h1, h2.trans (Nat.lt_succ_self k'), h3, h4, h5⟩
        · cases hEvK : r.events.get? k' with
          | none => exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
          | some ap =>
            rcases ap with ⟨act, u⟩
            cases act with
            | receive e m =>
              by_cases hT : W.target e = x1
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hT, hMem])
            | send _ _ | invoke _ _ | stop _ | respond _ _ =>
              exact Or.inr (by simp [inboxOccurrences, hEvK, hMem])
            | internal y x' =>
              cases x'
              by_cases hY : y = x1
              · subst y
                cases hOcc : inboxOccurrences W.toLinks r x1 k' with
                | nil => rw [hOcc] at hMem; cases hMem
                | cons hd tl =>
                  rw [hOcc] at hMem
                  rcases List.mem_cons.mp hMem with rfl | hTl
                  · by_cases hDef : DeferredAt (W.incident x1) W.weight (r.stateAt k' (.inl x1)) core (.connect (l - 1))
                    · right
                      have hEr := (inbox_occurrences_erase W.toLinks run x1 k').symm
                      rw [hOcc, List.map_cons] at hEr
                      have hPop : (u (.inl x1)).inbox = tl.map Prod.snd ++ [(core, .connect (l - 1))] := by
                        rw [service_head_effect run.2 hEvK hEr]
                        exact dispatch_inbox_of_deferred _ _ _ _ _ _ hEr hDef
                      simp only [inboxOccurrences, hEvK, ↓reduceIte, hOcc]
                      split_ifs with hCond
                      · exact List.mem_append_right _ (List.mem_singleton_self _)
                      · exfalso
                        have hLenEq : (u (.inl x1)).inbox.length =
                            ((d_c2, core, Packet.connect (l - 1)) :: tl).length := by
                          rw [hPop]; simp
                        exact hCond hLenEq
                    · left
                      have hEr := (inbox_occurrences_erase W.toLinks run x1 k').symm
                      rw [hOcc, List.map_cons] at hEr
                      exact ⟨k', u, tl.map Prod.snd, by omega, Nat.lt_succ_self k', hEvK, hEr, hDef⟩
                  · right; simp only [inboxOccurrences, hEvK, ↓reduceIte, hOcc]; split_ifs
                    · exact List.mem_append_left _ hTl
                    · exact hTl
              · exact Or.inr (by simp [inboxOccurrences, hEvK, hY, hMem])
    rcases hTrack j1 (by omega) le_rfl with hFound | hInJ1
    · exact hFound
    · exact (hNotAtJ1 hInJ1).elim
  obtain ⟨b_rev, u_rev, tl_rev, hdc2LtBrev, hbrevLtJ1, hEvBrev, hHdBrev, hNDBrev⟩ := hBrevEx
  -- At `b_rev < j1`, `x1` has `level = l - 1` (since `< l` by `wave_boundary_strict_install_global` at `j1`,
  -- and `≥ l - 1` by `wave_boundary_sent_connect_level_le_target`!), so `x1` stages `(core, .initiate l (W.weight core) .searching)`!
  have hOutBrev : (core, Packet.initiate l (W.weight core) .searching) ∈
      (r.stateAt (b_rev + 1) (.inl (W.source core))).outbox := by
    have hPostR : r.stateAt (b_rev + 1) = u_rev := by simp only [Path.stateAt, hEvBrev]
    let sR := wake (W.incident x1) W.weight {r.stateAt b_rev (.inl x1) with inbox := tl_rev}
    have hWakeLevR : sR.level = (r.stateAt b_rev (.inl x1)).level :=
      wake_keeps_level_of_sleep_zero
        (s := {r.stateAt b_rev (.inl x1) with inbox := tl_rev})
        (fun asleep => coreless_level_invariant.stateAt run b_rev x1
          (sleeping_core_invariant.stateAt run b_rev x1 asleep))
    have hSRLe : sR.level ≤ l - 1 := by
      have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
        j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
      have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
      have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
        rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
      have hM := hNoDropMono x1 hbrevLtJ1.le; omega
    have hSRGe : l - 1 ≤ sR.level := by
      have hLe := wave_boundary_sent_connect_level_le_target run minimum distinct onePort
        hSendC2' (Nat.le_of_lt (hac2LtDc2.trans hdc2LtBrev))
      rw [W.target_reverse] at hLe; dsimp only [x1] at hWakeLevR; omega
    have hSREq : sR.level = l - 1 := le_antisymm hSRLe hSRGe
    have hNotLtR : ¬ l - 1 < sR.level := by omega
    have hNbR : sR.status core ≠ .basic := by
      intro hBas; apply hNDBrev
      simp only [DeferredAt]
      intro hComp; rcases hComp with hLt | hNb
      · have hWkEq : (wake (W.incident x1) W.weight (r.stateAt b_rev (.inl x1))).level = sR.level := by
          unfold sR wake; by_cases hAs : (r.stateAt b_rev (.inl x1)).phase = .asleep
          · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident x1) <;> simp [emit, select]
          · simp [hAs]
        omega
      · have hWkEq : (wake (W.incident x1) W.weight (r.stateAt b_rev (.inl x1))).status core = sR.status core := by
          unfold sR wake; by_cases hAs : (r.stateAt b_rev (.inl x1)).phase = .asleep
          · simp only [hAs, ↓reduceIte]; cases least W.weight (W.incident x1) <;> simp [emit, select]
          · simp [hAs]
        exact hNb (hWkEq.trans hBas)
    rw [hPostR, service_head_effect run.2 hEvBrev hHdBrev]
    change (core, Packet.initiate l (W.weight core) .searching) ∈
      (receiveConnect (W.incident x1) W.weight {r.stateAt b_rev (.inl x1) with inbox := tl_rev} core (l - 1)).outbox
    unfold receiveConnect; dsimp only
    rw [ite_eq_right hNotLtR, ite_eq_right hNbR]
    simp only [emit, List.mem_append, List.mem_singleton]
    right; have hEqL : sR.level + 1 = l := by omega
    rw [hEqL]
  -- Apply `hOutInitServicedOrPre` to `x1 → x2` (`j2 < m3`):
  rcases hOutInitServicedOrPre (by omega : b_rev + 1 ≤ m3) hOutBrev with
    ⟨h, hm3h, hTimeH, hPreH⟩ |
    ⟨s_i1, d_i1, j2, t_i1, u_i1, u2, tl2, ltl2, hbrLeSi1, hsi1LtDi1, hdi1LtJ2, hj2LtM3,
      hSendI1, hRecvI1, hMatchI1, hEvJ2, hOccJ2, hHdJ2⟩
  · refine ⟨h, hm1m3.trans hm3h, ?_, Or.inl hPreH⟩
    calc time h ≤ time m3 + Δ := hTimeH
      _ ≤ (time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ := add_le_add hTime3 le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, ← succ_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  have hNoI2 : NoInstallation r x2 (j2 + 1) m3 := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x2 qz lz fz mz tlz uz hez hhz
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x2)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x2 hz1
    have hM2 := hNoDropMono x2 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2; have hLx2 := hLevComp3 x2 hReachX2; omega
  -- Step 3: Drain `x1` and `x2`'s outboxes (`1 • Δ` to `m3a`, in parallel) so both have sent their
  -- `Report` with exact `bestWeight`, then wait `1 • Δ` (`m3'`) for both to handle each other's `Report` non-deferred!
  obtain ⟨m3a1, hm3a1, hTime3a1, hOut3a1⟩ := ghs_timed_outbox_empty_deadline run clock (ellH := ellH) (d := d) sendCaps live (t := m3) x1
  obtain ⟨m3a2, hm3a2, hTime3a2, hOut3a2⟩ := ghs_timed_outbox_empty_deadline run clock (ellH := ellH) (d := d) sendCaps live (t := m3) x2
  let m3a := max m3a1 m3a2
  have hm3m3a : m3 ≤ m3a := hm3a1.trans (le_max_left _ _)
  have hTime3a : time m3a ≤ time m3 + Δ := by
    dsimp only [m3a]; rcases le_total m3a1 m3a2 with h | h
    · rw [max_eq_right h]; exact hTime3a2
    · rw [max_eq_left h]; exact hTime3a1
  by_cases hPre3a : (CompletedJoinGraph W r m3a).Preconnected
  · refine ⟨m3a, hm1m3.trans hm3m3a, ?_, Or.inl hPre3a⟩
    calc time m3a ≤ time m3 + Δ := hTime3a
      _ ≤ (time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ := add_le_add hTime3 le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, ← succ_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  by_cases hUp3a : l + 1 ≤ completedLevels W r m3a i
  · refine ⟨m3a, hm1m3.trans hm3m3a, ?_, Or.inr (Or.inl hUp3a)⟩
    calc time m3a ≤ time m3 + Δ := hTime3a
      _ ≤ (time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ := add_le_add hTime3 le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, ← succ_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  have hComp3aI : completedLevels W r m3a i = l := by
    have h1 := hCompGeL m3a i (hm1m3.trans hm3m3a); omega
  have hNoI1a : NoInstallation r x1 (j1 + 1) m3a1 := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x1 qz lz fz mz tlz uz hez hhz
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x1)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x1 hz1
    have hM2 := hNoDropMono x1 ((Nat.succ_le_of_lt hz2).trans (le_max_left m3a1 m3a2))
    rw [Nat.succ_eq_add_one] at hM2
    have hUp := (hCert m3a).ext.boundary.upper x1
    have hEq := completedLevels_eq_of_reachable W (hReachX1.mono (completed_join_graph_mono W (hm1m3.trans hm3m3a)))
    dsimp only [m3a] at hUp hEq hComp3aI; omega
  have hNoI2a : NoInstallation r x2 (j2 + 1) m3a2 := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x2 qz lz fz mz tlz uz hez hhz
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x2)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x2 hz1
    have hM2 := hNoDropMono x2 ((Nat.succ_le_of_lt hz2).trans (le_max_right m3a1 m3a2))
    rw [Nat.succ_eq_add_one] at hM2
    have hUp := (hCert m3a).ext.boundary.upper x2
    have hEq := completedLevels_eq_of_reachable W (hReachX2.mono (completed_join_graph_mono W (hm1m3.trans hm3m3a)))
    dsimp only [m3a] at hUp hEq hComp3aI; omega
  have hNS1a : (r.stateAt m3a1 (.inl x1)).phase ≠ .searching := by
    have hC : completedLevels W r m3a1 x1 = l := by
      have h1 := hCompGeL m3a1 x1 (hm1m3.trans hm3a1)
      have h2 : completedLevels W r m3a1 x1 ≤ completedLevels W r m3a x1 := completedLevels_mono (r := r) W (le_max_left _ _) x1
      have hEq := completedLevels_eq_of_reachable W (hReachX1.mono (completed_join_graph_mono W (hm1m3.trans hm3m3a)))
      omega
    exact hNonSearchingPersists x1 hm1m3 hm3a1 hC (hNoSearch3 x1 hReachX1)
  have hNS2a : (r.stateAt m3a2 (.inl x2)).phase ≠ .searching := by
    have hC : completedLevels W r m3a2 x2 = l := by
      have h1 := hCompGeL m3a2 x2 (hm1m3.trans hm3a2)
      have h2 : completedLevels W r m3a2 x2 ≤ completedLevels W r m3a x2 := completedLevels_mono (r := r) W (le_max_right _ _) x2
      have hEq := completedLevels_eq_of_reachable W (hReachX2.mono (completed_join_graph_mono W (hm1m3.trans hm3m3a)))
      omega
    exact hNonSearchingPersists x2 hm1m3 hm3a2 hC (hNoSearch3 x2 hReachX2)
  obtain ⟨s1, w1, t_r1, hj1LtS1, hs1Lt3a1, hSendR1, hw1Eq⟩ :=
    searching_epoch_settled_has_report_send run (hj1LtM3.trans_le hm3a1) rfl hEvJ1 hHdJ1 hNoI1a hOut3a1 hNS1a
  obtain ⟨s2, w2, t_r2, hj2LtS2, hs2Lt3a2, hSendR2, hw2Eq⟩ :=
    searching_epoch_settled_has_report_send run (hj2LtM3.trans_le hm3a2) (W.source_reverse core) hEvJ2 hHdJ2 hNoI2a hOut3a2 hNS2a
  have hs1Lt3a : s1 < m3a := lt_of_lt_of_le hs1Lt3a1 (le_max_left _ _)
  have hs2Lt3a : s2 < m3a := lt_of_lt_of_le hs2Lt3a2 (le_max_right _ _)
  have hSentRepHandled' : ∀ (e : Port) (s_r : Nat) (w : Option Nat) (t_r : Config Node Port),
      (W.source e = x1 ∧ W.target e = x2) ∨ (W.source e = x2 ∧ W.target e = x1) →
      s_r < m3a → r.events.get? s_r = some (.send e (.report w), t_r) →
      ∃ m' ≥ m3a, time m' ≤ time m3a + Δ ∧
        ((CompletedJoinGraph W r m').Preconnected ∨
          l + 1 ≤ completedLevels W r m' i ∨
          ∃ d_r h_r u_dr u_r tl_r ltl_r, d_r < h_r ∧ h_r < m' ∧
            ((s_r < d_r ∧ WireOccurrenceMatch r e s_r d_r) ∨ m3a ≤ h_r) ∧
            r.events.get? d_r = some (.receive e (.report w), u_dr) ∧
            r.events.get? h_r = some (.internal (W.target e) (), u_r) ∧
            inboxOccurrences W.toLinks r (W.target e) h_r = (d_r, W.reverse e, .report w) :: ltl_r ∧
            (r.stateAt h_r (.inl (W.target e))).inbox = (W.reverse e, .report w) :: tl_r ∧
            ¬ DeferredAt (W.incident (W.target e)) W.weight (r.stateAt h_r (.inl (W.target e))) (W.reverse e) (.report w)) := by
    intro e s_r w t_r hSide hsrLt hSendR
    have hTgtReach : (CompletedJoinGraph W r m1).Reachable i (W.target e) := by
      rcases hSide with ⟨_, hT⟩ | ⟨_, hT⟩ <;> rw [hT] <;> assumption
    rcases sent_packet_nondeferred_serviced_or_pending run hSendR hsrLt with
      ⟨d_r, h_r, u_dr, u_r, tl_r, ltl_r, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ | hPendR
    · exact ⟨m3a, le_rfl, le_add_of_nonneg_right hHop0,
        Or.inr (Or.inr ⟨d_r, h_r, u_dr, u_r, tl_r, ltl_r, h2, h3, Or.inl ⟨h1, h5⟩, h4, h6, h7, h8, h9⟩)⟩
    · rcases ghs_timed_pending_packet_hop_turn_deadline run clock minimum distinct onePort
          sendCaps handleCaps wireCaps live hPendR (fun k hk => hAwakeFrom (W.target e) k ((hm1m3.trans hm3m3a).trans hk)) with
        ⟨h, hm3ah, hTimeH, hHalt⟩ | ⟨h_r, hm3ahr, u_r, tl_r, hEvR, hHdR, hTimeR⟩
      · exact ⟨h, hm3ah, hTimeH, Or.inl (haltImpliesConnected_global run networkConnected minimum distinct onePort h (W.target e) hHalt)⟩
      · by_cases hUpR : l + 1 ≤ completedLevels W r (h_r + 1) i
        · exact ⟨h_r + 1, hm3ahr.trans (Nat.le_succ h_r), hTimeR, Or.inr (Or.inl hUpR)⟩
        · have hNDR : ¬ DeferredAt (W.incident (W.target e)) W.weight (r.stateAt h_r (.inl (W.target e))) (W.reverse e) (.report w) := by
            intro hDef; simp only [DeferredAt] at hDef
            have hCompHr : completedLevels W r h_r (W.target e) = l := by
              have h1 := hCompGeL h_r (W.target e) ((hm1m3.trans hm3m3a).trans hm3ahr)
              have h2 : completedLevels W r h_r i ≤ completedLevels W r (h_r + 1) i :=
                completedLevels_mono (r := r) W (Nat.le_succ h_r) i
              have hEq := completedLevels_eq_of_reachable W (hTgtReach.mono (completed_join_graph_mono W ((hm1m3.trans hm3m3a).trans hm3ahr)))
              omega
            exact hNonSearchingPersists (W.target e) hm1m3 (hm3m3a.trans hm3ahr) hCompHr (hNoSearch3 _ hTgtReach) hDef.2
          obtain ⟨d_r, hdrLt, ltl_r, u_dr, hOccR, hRecvR⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHdR
          rw [W.reverse_reverse] at hRecvR
          exact ⟨h_r + 1, hm3ahr.trans (Nat.le_succ h_r), hTimeR,
            Or.inr (Or.inr ⟨d_r, h_r, u_dr, u_r, tl_r, ltl_r, hdrLt, Nat.lt_succ_self h_r, Or.inr hm3ahr,
              hRecvR, hEvR, hOccR, hHdR, hNDR⟩)⟩
  obtain ⟨m3_1, hm3_1, hTime3_1, hRes3_1⟩ := hSentRepHandled' core s1 w1 t_r1 (Or.inl ⟨rfl, rfl⟩) hs1Lt3a hSendR1
  obtain ⟨m3_2, hm3_2, hTime3_2, hRes3_2⟩ := hSentRepHandled' (W.reverse core) s2 w2 t_r2
    (Or.inr ⟨W.source_reverse core, W.target_reverse core⟩) hs2Lt3a hSendR2
  let m3' := max m3_1 m3_2
  have hm3am3' : m3a ≤ m3' := hm3_1.trans (le_max_left _ _)
  have hm3m3' : m3 ≤ m3' := hm3m3a.trans hm3am3'
  have hTime3' : time m3' ≤ time m3a + Δ := by
    dsimp only [m3']; rcases le_total m3_1 m3_2 with h | h
    · rw [max_eq_right h]; exact hTime3_2
    · rw [max_eq_left h]; exact hTime3_1
  rcases hRes3_1 with hPre | hUp | ⟨d1, h2, _, u_h2, tl_h2, _, _, hh2Lt1, hMatchOr1, _, hEvH2, hOccH2, hHdH2, hNDH2⟩
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inl (fun u v => (hPre u v).mono (completed_join_graph_mono W (le_max_left _ _)))⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inr (Or.inl (hUp.trans (completedLevels_mono (r := r) W (le_max_left _ _) i)))⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  rcases hRes3_2 with hPre | hUp | ⟨d2, h1, _, u_h1, tl_h1, _, _, hh1Lt2, hMatchOr2, _, hEvH1, hOccH1, hHdH1, hNDH1⟩
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inl (fun u v => (hPre u v).mono (completed_join_graph_mono W (le_max_right _ _)))⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inr (Or.inl (hUp.trans (completedLevels_mono (r := r) W (le_max_right _ _) i)))⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  rw [W.target_reverse] at hEvH1 hOccH1 hHdH1 hNDH1
  rw [W.reverse_reverse] at hOccH1 hHdH1 hNDH1
  have hh1LtM3' : h1 < m3' := lt_of_lt_of_le hh1Lt2 (le_max_right _ _)
  have hh2LtM3' : h2 < m3' := lt_of_lt_of_le hh2Lt1 (le_max_left _ _)
  by_cases hPre3' : (CompletedJoinGraph W r m3').Preconnected
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inl hPre3'⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  by_cases hUp3' : l + 1 ≤ completedLevels W r m3' i
  · refine ⟨m3', hm1m3.trans hm3m3', ?_, Or.inr (Or.inl hUp3')⟩
    calc time m3' ≤ time m3a + Δ := hTime3'
      _ ≤ (time m3 + Δ) + Δ := add_le_add hTime3a le_rfl
      _ ≤ ((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ := add_le_add (add_le_add hTime3 le_rfl) le_rfl
      _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
        rw [add_assoc, add_assoc, ← two_nsmul, ← add_nsmul]; exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))
  have hComp3'I : completedLevels W r m3' i = l := by
    have h1' := hCompGeL m3' i (hm1m3.trans hm3m3'); omega
  have hNoHalt3' : ∀ k ≤ m3', ∀ z, (r.stateAt k (.inl z)).phase ≠ .halted := by
    intro k hk z hH
    have hP := haltImpliesConnected_global run networkConnected minimum distinct onePort k z hH
    exact hPre3' (fun u v => (hP u v).mono (completed_join_graph_mono W hk))
  have hNoI1' : NoInstallation r x1 (j1 + 1) m3' := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x1 qz lz fz mz tlz uz hez hhz
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x1)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x1 hz1
    have hM2 := hNoDropMono x1 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2
    have hUp := (hCert m3').ext.boundary.upper x1
    have hEq := completedLevels_eq_of_reachable W (hReachX1.mono (completed_join_graph_mono W (hm1m3.trans hm3m3')))
    omega
  have hNoI2' : NoInstallation r x2 (j2 + 1) m3' := by
    intro z hz1 hz2 uz qz lz fz mz tlz hez hhz
    have hSt := wave_boundary_strict_install_global run minimum distinct onePort z x2 qz lz fz mz tlz uz hez hhz
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
    have hPZ : r.stateAt (z + 1) = uz := by simp only [Path.stateAt, hez]
    have hLZ : (r.stateAt (z + 1) (.inl x2)).level = lz := by
      rw [hPZ, service_head_effect run.2 hez hhz]; exact dispatch_initiate_sets_level ..
    have hM1 := hNoDropMono x2 hz1
    have hM2 := hNoDropMono x2 (Nat.succ_le_of_lt hz2)
    rw [Nat.succ_eq_add_one] at hM2
    have hUp := (hCert m3').ext.boundary.upper x2
    have hEq := completedLevels_eq_of_reachable W (hReachX2.mono (completed_join_graph_mono W (hm1m3.trans hm3m3')))
    omega
  -- Prove `j1 < h1` and `j2 < h2`!
  have hj1LtH1 : j1 < h1 := by
    rcases hMatchOr2 with ⟨_, hMatchR2⟩ | hm3aH1
    · by_contra hLe
      have hNe : h1 ≠ j1 := fun hE => by subst hE; rw [hHdJ1] at hHdH1; cases (Prod.mk.inj (List.cons.inj hHdH1).1).2
      have hh1LtJ1 : h1 < j1 := lt_of_le_of_ne (Nat.le_of_not_gt hLe) hNe
      have hNotPar : (r.stateAt h1 (.inl x1)).parent ≠ some core := by
        intro hPar
        obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ := parent_port_has_earlier_initiate run h1 hPar
        obtain ⟨d0, hd0Lt, ltl0, u_d0, hOcc0, hRecv0⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHd0
        obtain ⟨a0, ha0LtD0, t0, hSend0, hMatch0⟩ := receive_has_wire_occurrence run hRecv0
        have hAdj0 : (CompletedJoinGraph W r a0).Adj x2 x1 := by
          have h := (hCert a0).ext.boundary.completedInitiate (W.reverse core) l0 f0 m0 t0 hSend0
          rwa [W.source_reverse, W.target_reverse] at h
        have hbLtA0 : birth < a0 := by
          by_contra hLe'
          exact hCore1.origin.fresh (completed_join_graph_mono W (Nat.le_of_not_gt hLe') hAdj0).symm
        have hL0Ge : l ≤ l0 := by
          have hTag0 := sent_initiate_advertises_current_tag_or_successor run hSend0
          rw [W.source_reverse] at hTag0
          rcases hTag0 with ⟨_, _⟩ | ⟨_, _, _⟩
          · obtain ⟨j_s0, hjs0Lt, u_s0, hEvS0, hWinS0, hCasesS0⟩ := sent_initiate_handler_cases_with_branch run hSend0
            rw [W.source_reverse] at hEvS0 hWinS0 hCasesS0
            rcases hCasesS0 with ⟨_, _, ⟨q_in0, tl_in0, _, hHdIn0⟩⟩ | ⟨k_t0, tl_s0, hHdS0, _, ⟨hLt0, _⟩ | ⟨_, _, _, _⟩⟩
            · have hStS0 := wave_boundary_strict_install_global run minimum distinct onePort
                j_s0 x2 q_in0 l0 f0 m0 tl_in0 u_s0 hEvS0 hHdIn0
              have hPostS0 : r.stateAt (j_s0 + 1) = u_s0 := by simp only [Path.stateAt, hEvS0]
              have hLevS0 : (r.stateAt (j_s0 + 1) (.inl x2)).level = l0 := by
                rw [hPostS0, service_head_effect run.2 hEvS0 hHdIn0]; exact dispatch_initiate_sets_level ..
              have hbLeJs0 : birth ≤ j_s0 := by
                by_contra hLt; have hMemB := hWinS0 birth (by omega) hbLtA0.le; rw [hEmptyB] at hMemB; cases hMemB
              have hM := hNoDropMono x2 hbLeJs0; omega
            · exfalso
              have hbLeJs0 : birth ≤ j_s0 := by
                by_contra hLt; have hMemB := hWinS0 birth (by omega) hbLtA0.le; rw [hEmptyB] at hMemB; cases hMemB
              have hsi2LtJs0 : s_i2 < j_s0 := by
                by_contra hLe''
                have hOutEmptyJs0 : (r.stateAt j_s0 (.inl x2)).outbox = [] := by
                  have hP := (run.2 j_s0 _ _ hEvS0).2 (.inl x2)
                  unfold Participates at hP; split at hP
                  · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, x2]
                  · exact hP.2.2.2.2.1
                rcases eq_or_lt_of_le hbLeJs0 with rfl | hLtB
                · rw [hHdB] at hHdS0
                  have hKt : k_t0 = tag := (Packet.connect.inj (Prod.mk.inj (List.cons.inj hHdS0).1).2).symm
                  have hWkB : (wake (W.incident x2) W.weight {r.stateAt birth (.inl x2) with inbox := tl_s0}).level =
                      (r.stateAt birth (.inl x2)).level :=
                    wake_keeps_level_of_sleep_zero (fun hAs => coreless_level_invariant.stateAt run birth x2
                      (sleeping_core_invariant.stateAt run birth x2 hAs))
                  have hUpB := (hCert birth).ext.boundary.upper x2
                  have hEqB := hCore1.origin.equalBelow
                  dsimp only [x1, x2] at hEqB hSucc hUpB hWkB
                  rw [hWkB, hKt] at hLt0; omega
                · have hSentOrOut : ∀ k, birth + 1 ≤ k → k ≤ j_s0 →
                      (∃ a' t', birth + 1 ≤ a' ∧ a' < k ∧ r.events.get? a' = some (.send (W.reverse core) (.initiate l (W.weight core) .searching), t')) ∨
                      (W.reverse core, Packet.initiate l (W.weight core) .searching) ∈ (r.stateAt k (.inl x2)).outbox := by
                    intro k hk1 hk2
                    induction k, hk1 using Nat.le_induction with
                    | base =>
                      right; have hOB := hOutB; rw [W.source_reverse] at hOB; exact hOB
                    | succ m' hm' ih =>
                      rcases ih (by omega) with ⟨a', t', h1, h2, h3⟩ | hInM
                      · exact Or.inl ⟨a', t', h1, h2.trans (Nat.lt_succ_self m'), h3⟩
                      · cases hEvM : r.events.get? m' with
                        | none => exact Or.inr (by simp [Path.stateAt, hEvM, hInM])
                        | some ap =>
                          rcases ap with ⟨actM, uM⟩
                          have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
                          have hPart := (run.2 m' actM uM hEvM).2 (.inl x2)
                          unfold Participates at hPart; split at hPart
                          · exact Or.inr (by rw [hPM, hPart]; exact hInM)
                          · cases actM with
                            | send e' m'p =>
                              rcases hPart with ⟨_, _, _, hHdO, hEqO⟩
                              rw [hHdO, List.mem_cons] at hInM
                              rcases hInM with hE | hTl
                              · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hE; exact Or.inl ⟨m', uM, hm', Nat.lt_succ_self m', hEvM⟩
                              · exact Or.inr (by rw [hPM, hEqO]; exact hTl)
                            | receive _ _ | stop _ => rcases hPart with ⟨_, hE⟩; exact Or.inr (by rw [hPM, hE]; exact hInM)
                            | respond _ x' => exact x'.elim
                            | invoke _ x' =>
                              cases x'; rcases hPart with ⟨_, hE⟩
                              have hAw : (r.stateAt m' (.inl x2)).phase ≠ .asleep := fun hAs => by rw [(sleeping_quiet_at run m' x2 hAs).1] at hInM; cases hInM
                              right; rw [hPM, hE]; unfold wakeInput wake
                              by_cases hS : (r.stateAt m' (.inl x2)).stopped = true
                              · simp [hS, hInM]
                              · simp [hS, hAw, hInM]
                            | internal _ _ => rw [hPart.2.2.2.2.1] at hInM; cases hInM
                  rcases hSentOrOut j_s0 hLtB le_rfl with ⟨a', t', _, ha'Lt, hSendA'⟩ | hInJs0
                  · obtain ⟨d', ha'd', hd'd0, u', hRecv'⟩ :=
                      wire_occurrence_earlier_sends_delivered run ha0LtD0 hMatch0 (ha'Lt.trans hjs0Lt) hSendA'
                    rcases sent_packet_nondeferred_serviced_or_pending run hSendA' (ha'Lt.trans (hjs0Lt.trans (ha0LtD0.trans (hd0Lt.trans (hj0Lt.trans hh1LtJ1))))) with
                      ⟨_, j', _, u_j', tl_j', _, _, _, hj'LtJ1, _, _, hEvJ', _, hHdJ', _⟩ | _
                    · have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
                        j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
                      have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
                      have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
                        rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
                      rw [W.target_reverse] at hEvJ' hHdJ'; rw [W.reverse_reverse] at hHdJ'
                      have hP' : r.stateAt (j' + 1) = u_j' := by simp only [Path.stateAt, hEvJ']
                      have hL' : (r.stateAt (j' + 1) (.inl x1)).level = l := by
                        rw [hP', service_head_effect run.2 hEvJ' hHdJ']; exact dispatch_initiate_sets_level ..
                      have hM := hNoDropMono x1 (Nat.succ_le_of_lt hj'LtJ1); rw [Nat.succ_eq_add_one] at hM; omega
                    · -- `d' < d0 < j0 < j1` and `a'` wasn't serviced before `j1`, so `(d', core, .initiate l ...)` is in `inboxOccurrences` at `j0`:
                      -- Wait: by `sent_packet_nondeferred_serviced_or_pending` at `j0`, it's not serviced before `j0` either;
                      -- wait — `init_fifo_service_order` works directly if we know `j' < j0`!
                      -- Even simpler: `d'` was delivered at `d' < d0 < j0` and NEVER serviced before `j1` (so still in `inboxOccurrences` at `j1`!),
                      -- wait: `(d', core, .initiate l ...)` is in `inboxOccurrences` at `d' + 1` and STILL at `j1 > j0`,
                      -- so it MUST be in `inboxOccurrences` at `j0` (in fact at `d0`) — same contradiction as `init_fifo_service_order`!
                      -- Just notice: `sent_packet_nondeferred_serviced_or_pending` on `hSendA'` at `j1` returned `Or.inr`!
                      -- Since `d' < d0 < j0 < j1`, `d'` could NOT have been popped at or before `j0`, so `d'` was ahead of `d0` at `d0 + 1`
                      -- and stayed ahead of `d0` until `j0`, contradicting `hOcc0`!
                      have hInD' : (d', core, Packet.initiate l (W.weight core) .searching) ∈ inboxOccurrences W.toLinks r x1 (d' + 1) := by
                        simp [inboxOccurrences, hRecv', W.target_reverse, W.reverse_reverse, x1]
                      have hTrack' : ∀ k, d' + 1 ≤ k → k ≤ j0 →
                          (∃ j' u_j' tl_j', d' < j' ∧ j' < k ∧ r.events.get? j' = some (.internal x1 (), u_j') ∧
                            (r.stateAt j' (.inl x1)).inbox = (core, .initiate l (W.weight core) .searching) :: tl_j') ∨
                          (d', core, Packet.initiate l (W.weight core) .searching) ∈ inboxOccurrences W.toLinks r x1 k := by
                        intro k hk1 hk2
                        induction k, hk1 using Nat.le_induction with
                        | base => exact Or.inr hInD'
                        | succ m' hm' ih =>
                          rcases ih (by omega) with ⟨j', u_j', tl_j', h1, h2, h3, h4⟩ | hM
                          · exact Or.inl ⟨j', u_j', tl_j', h1, h2.trans (Nat.lt_succ_self m'), h3, h4⟩
                          · cases hEvM : r.events.get? m' with
                            | none => exact Or.inr (by simp [inboxOccurrences, hEvM, hM])
                            | some ap =>
                              rcases ap with ⟨actM, uM⟩
                              cases actM with
                              | receive e m => by_cases hT : W.target e = x1 <;> exact Or.inr (by simp [inboxOccurrences, hEvM, hT, hM])
                              | send _ _ | invoke _ _ | stop _ | respond _ _ => exact Or.inr (by simp [inboxOccurrences, hEvM, hM])
                              | internal y' x' =>
                                cases x'; by_cases hY : y' = x1
                                · subst y'; cases hC : inboxOccurrences W.toLinks r x1 m' with
                                  | nil => rw [hC] at hM; cases hM
                                  | cons hd tl =>
                                    rw [hC] at hM; rcases List.mem_cons.mp hM with rfl | hTl
                                    · left; have hEr := (inbox_occurrences_erase W.toLinks run x1 m').symm
                                      rw [hC, List.map_cons] at hEr; exact ⟨m', uM, tl.map Prod.snd, by omega, Nat.lt_succ_self m', hEvM, hEr⟩
                                    · right; simp only [inboxOccurrences, hEvM, ↓reduceIte, hC]; split_ifs
                                      · exact List.mem_append_left _ hTl
                                      · exact hTl
                                · exact Or.inr (by simp [inboxOccurrences, hEvM, hY, hM])
                      have hInD0 : (d', core, Packet.initiate l (W.weight core) .searching) ∈ inboxOccurrences W.toLinks r x1 d0 := by
                        rcases hTrack' d0 hd'd0 hd0Lt.le with ⟨j', u_j', tl_j', _, hj'd0, hEvJ', hHdJ'⟩ | hM
                        · exfalso
                          have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
                            j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
                          have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
                          have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
                            rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
                          have hP' : r.stateAt (j' + 1) = u_j' := by simp only [Path.stateAt, hEvJ']
                          have hL' : (r.stateAt (j' + 1) (.inl x1)).level = l := by
                            rw [hP', service_head_effect run.2 hEvJ' hHdJ']; exact dispatch_initiate_sets_level ..
                          have hM := hNoDropMono x1 (by omega : j' + 1 ≤ j1); omega
                        · exact hM
                      have hOrder' : ∀ k, d0 + 1 ≤ k → k ≤ j0 →
                          ∃ l1 l2 l3, inboxOccurrences W.toLinks r x1 k =
                            l1 ++ (d', core, Packet.initiate l (W.weight core) .searching) :: l2 ++ (d0, core, Packet.initiate l0 f0 m0) :: l3 := by
                        intro k hk1 hk2
                        induction k, hk1 using Nat.le_induction with
                        | base =>
                          obtain ⟨l1, l2, hSp⟩ := List.append_of_mem hInD0
                          refine ⟨l1, l2, [], ?_⟩
                          simp only [inboxOccurrences, hRecv0, W.target_reverse, W.reverse_reverse, x1, ↓reduceIte, hSp, List.append_assoc, List.cons_append]
                        | succ m' hm' ih =>
                          obtain ⟨l1, l2, l3, hEq⟩ := ih (by omega)
                          cases hEvM : r.events.get? m' with
                          | none => exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hEq]⟩
                          | some ap =>
                            rcases ap with ⟨actM, uM⟩
                            cases actM with
                            | receive e m =>
                              by_cases hT : W.target e = x1
                              · exact ⟨l1, l2, l3 ++ [(m', W.reverse e, m)], by simp [inboxOccurrences, hEvM, hT, hEq, List.append_assoc]⟩
                              · exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hT, hEq]⟩
                            | send _ _ | invoke _ _ | stop _ | respond _ _ => exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hEq]⟩
                            | internal y' x' =>
                              cases x'; by_cases hY : y' = x1
                              · subst y'; cases l1 with
                                | nil =>
                                  exfalso
                                  have hHdM : (r.stateAt m' (.inl x1)).inbox = (core, .initiate l (W.weight core) .searching) :: (l2 ++ (d0, core, .initiate l0 f0 m0) :: l3).map Prod.snd := by
                                    have hEr := (inbox_occurrences_erase W.toLinks run x1 m').symm
                                    rw [hEq] at hEr; simpa using hEr
                                  have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
                                    j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
                                  have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
                                  have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
                                    rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
                                  have hPM : r.stateAt (m' + 1) = uM := by simp only [Path.stateAt, hEvM]
                                  have hLM : (r.stateAt (m' + 1) (.inl x1)).level = l := by
                                    rw [hPM, service_head_effect run.2 hEvM hHdM]; exact dispatch_initiate_sets_level ..
                                  have hM := hNoDropMono x1 (by omega : m' + 1 ≤ j1); omega
                                | cons hd tl1 =>
                                  simp only [inboxOccurrences, hEvM, ↓reduceIte, hEq, List.cons_append]
                                  split_ifs
                                  · exact ⟨tl1, l2, l3 ++ [hd], by simp [List.append_assoc]⟩
                                  · exact ⟨tl1, l2, l3, by simp [List.append_assoc]⟩
                              · exact ⟨l1, l2, l3, by simp [inboxOccurrences, hEvM, hY, hEq]⟩
                      obtain ⟨l1, l2, l3, hEq0⟩ := hOrder' j0 hd0Lt le_rfl
                      have hNodup := inbox_occurrences_nodup' (r := r) W.toLinks x1 j0
                      rw [hOcc0] at hEq0 hNodup
                      cases l1 with
                      | nil => have := (Prod.mk.inj (List.cons.inj hEq0).1).1; omega
                      | cons _ tl1 =>
                        have hEqTl := (List.cons.inj hEq0).2
                        exact (List.nodup_cons.mp hNodup).1 (by rw [hEqTl]; simp)
                  · rw [hOutEmptyJs0] at hInJs0; cases hInJs0
              have hDi2LtD0 : d_i2 < d0 :=
                wire_occurrence_receive_lt_of_send_lt (hsi2LtJs0.trans hjs0Lt) hSendI2 hMatchI2 hMatch0
              have hJ1LtJ0 := init_fifo_service_order run rfl hDi2LtD0 hd0Lt hdi2LtJ1 hRecvI2 hRecv0 hOccJ1 hOcc0
              omega
            · have hM := hNoDropMono x2 hbLtA0.le; dsimp only [x2] at hM hWakeLevB; omega
          · have hM := hNoDropMono x2 hbLtA0.le; dsimp only [x2] at hM hWakeLevB; omega
        have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
          j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
        have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
        have hLev0 : (r.stateAt (j0 + 1) (.inl x1)).level = l0 := by
          rw [hPost0, service_head_effect run.2 hEv0 hHd0]; exact dispatch_initiate_sets_level ..
        have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
        have hLev1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
          rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        have hM := hNoDropMono x1 (by omega : j0 + 1 ≤ j1); omega
      have hDeb1 : ChildReportDebit r x1 h1 := ⟨core, w2, u_h1, tl_h1, hEvH1, hHdH1, hNotPar⟩
      obtain ⟨orig⟩ := (hCert h1).ext.boundary.origins x1 hDeb1
      have hEqD : orig.debit.deliveredAt = d2 := by
        have h1' := orig.debit.head; rw [hOccH1] at h1'
        exact (Prod.mk.inj (List.cons.inj h1').1).1.symm
      have hPortEq : orig.debit.port = core := by
        have h1' := orig.debit.head; rw [hOccH1] at h1'
        exact (Prod.mk.inj (Prod.mk.inj (List.cons.inj h1').1).2).1.symm
      have hEqS2 : orig.debit.sentAt = s2 := by
        have hEvO := orig.debit.sendEvent; rw [hPortEq] at hEvO
        have hMO : WireOccurrenceMatch r (W.reverse core) orig.debit.sentAt d2 := by
          rw [← hPortEq, ← hEqD]; exact orig.debit.matchOrdinal
        exact wire_occurrence_send_unique hEvO hSendR2 hMO hMatchR2
      obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
      have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
      have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
      have hLsLt : orig.epoch.level < l := by
        have hReqLtJ1 : orig.epoch.requestSend < j1 :=
          (orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
            (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))).trans hh1LtJ1
        have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
          j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
        have hPost1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
        have hLev1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
          rw [hPost1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        have hM := hNoDropMono x1 hReqLtJ1.le
        rw [← hPktEq.1, hLevS]; omega
      have hLevS2 : (r.stateAt s2 (.inl x2)).level = l := by
        have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj2LtS2)
          (fun z hz1 hz2 => hNoI2' z hz1 (hz2.trans (hs2Lt3a.trans_le hm3am3')))
        have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
        have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
          rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
        exact hMeta.2.1.trans hL2
      have hLevS2' : (r.stateAt s2 (.inl x2)).level = orig.epoch.level := by
        have hStb := orig.epoch.stable; rw [hPortEq, hEqS2] at hStb
        have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt (hEqS2 ▸ orig.epoch.beforeReport)) hStb
        have hEvI := orig.epoch.installationEvent; rw [hPortEq] at hEvI
        have hHdI : (r.stateAt orig.epoch.installation (.inl x2)).inbox =
            (W.reverse core, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
              orig.epoch.installationLabels.map Prod.snd := by
          have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
          rw [orig.epoch.installationHead, List.map_cons, hPortEq] at hEr; exact hEr.symm
        have hPI : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvI]
        have hLI : (r.stateAt (orig.epoch.installation + 1) (.inl x2)).level = orig.epoch.level := by
          rw [hPI, service_head_effect run.2 hEvI hHdI]; exact dispatch_initiate_sets_level ..
        exact hMeta.2.1.trans hLI
      omega
    · exact hj1LtM3.trans_le (hm3m3a.trans hm3aH1)
  have hj2LtH2 : j2 < h2 := by
    rcases hMatchOr1 with ⟨_, hMatchR1⟩ | hm3aH2
    · by_contra hLe
      have hNe : h2 ≠ j2 := fun hE => by subst hE; rw [hHdJ2] at hHdH2; cases (Prod.mk.inj (List.cons.inj hHdH2).1).2
      have hh2LtJ2 : h2 < j2 := lt_of_le_of_ne (Nat.le_of_not_gt hLe) hNe
      have hNotPar : (r.stateAt h2 (.inl x2)).parent ≠ some (W.reverse core) := by
        intro hPar
        obtain ⟨j0, hj0Lt, u0, l0, f0, m0, tl0, hEv0, hHd0⟩ := parent_port_has_earlier_initiate run h2 hPar
        obtain ⟨d0, _, _, _, _, hRecv0⟩ := inbox_head_occurrence_has_delivery W.toLinks run hHd0
        obtain ⟨a0, _, t0, hSend0, _⟩ := receive_has_wire_occurrence run hRecv0
        rw [W.reverse_reverse] at hSend0
        have hAdj0 : (CompletedJoinGraph W r a0).Adj x1 x2 :=
          (hCert a0).ext.boundary.completedInitiate core l0 f0 m0 t0 hSend0
        have hbLtA0 : birth < a0 := by
          by_contra hLe'
          exact hCore1.origin.fresh (completed_join_graph_mono W (Nat.le_of_not_gt hLe') hAdj0)
        have hL0Ge : l ≤ l0 := by
          by_cases hj1LeA0 : j1 + 1 ≤ a0
          · have hTag0 := sent_initiate_advertises_current_tag_or_successor run hSend0
            have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
            have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
              rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
            have hM := hNoDropMono x1 hj1LeA0
            dsimp only [x1] at hM hL1
            rcases hTag0 with ⟨_, _⟩ | ⟨_, _, _⟩ <;> omega
          · push Not at hj1LeA0
            obtain ⟨j_s0, hjs0Lt, u_s0, hEvS0, hWinS0, hCasesS0⟩ := sent_initiate_handler_cases_with_branch run hSend0
            rcases hCasesS0 with ⟨_, _, ⟨q_in0, tl_in0, _, hHdIn0⟩⟩ | ⟨k_t0, tl_s0, hHdS0, _, ⟨hLt0, _⟩ | ⟨_, _, _, _⟩⟩
            · have hStS0 := wave_boundary_strict_install_global run minimum distinct onePort
                j_s0 x1 q_in0 l0 f0 m0 tl_in0 u_s0 hEvS0 hHdIn0
              have hPostS0 : r.stateAt (j_s0 + 1) = u_s0 := by simp only [Path.stateAt, hEvS0]
              have hLevS0 : (r.stateAt (j_s0 + 1) (.inl x1)).level = l0 := by
                rw [hPostS0, service_head_effect run.2 hEvS0 hHdIn0]; exact dispatch_initiate_sets_level ..
              have hLevQc : (r.stateAt q_c (.inl x1)).level = l - 1 := by
                rcases actual_connect_generation run evQc absQc hQueQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
                · have h0 := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
                  have hZ : l_c = 0 := hW.2.2; omega
                · cases hC with
                  | wakingConnect hW | wakingTest hW =>
                    have h0 := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
                    have hZ : l_c = 0 := hW.2.2; omega
                  | parentReport hR | changeRoot hR => have hEq := hR.2.2; dsimp only [x1] at hEq ⊢; omega
              have hBrJs0 : HasBranch (r.stateAt j_s0) x1 core := by
                have hMem1 := hWinS0 (j_s0 + 1) (Nat.lt_succ_self j_s0) hjs0Lt
                have hEmptyJs0 : (r.stateAt j_s0 (.inl x1)).outbox = [] := by
                  have hP := (run.2 j_s0 _ _ hEvS0).2 (.inl x1)
                  unfold Participates at hP; split at hP
                  · next hA => exfalso; revert hA; simp [PointToPoint.family, endpoints, process, PointToPoint.role, PointToPoint.control, x1]
                  · exact hP.2.2.2.2.1
                rw [hPostS0, service_head_effect run.2 hEvS0 hHdIn0] at hMem1
                unfold dispatch receiveInitiate at hMem1; dsimp only at hMem1
                have hIn : (core, Packet.initiate l0 f0 m0) ∈
                    (List.filter (fun e => e != q_in0 && (r.stateAt j_s0 (.inl x1)).status e == .branch) (W.incident x1)).map (fun e => (e, Packet.initiate l0 f0 m0)) := by
                  cases m0 with
                  | settled => dsimp only [x1] at hEmptyJs0 ⊢; simpa [hEmptyJs0] using hMem1
                  | searching =>
                    simp only [↓reduceIte] at hMem1
                    have hPr : ∀ st : State Port, (core, Packet.initiate l0 f0 .searching) ∈ (probe (W.incident x1) W.weight st).outbox →
                        (core, Packet.initiate l0 f0 .searching) ∈ st.outbox := by
                      intro st hM; unfold probe at hM
                      cases hL : least W.weight (List.filter (fun e => st.status e == Status.basic) (W.incident x1)) with
                      | none =>
                        rw [hL] at hM; unfold relayReport at hM; split_ifs at hM
                        · cases hP : st.parent with
                          | none => rw [hP] at hM; exact hM
                          | some _ =>
                            rw [hP] at hM; simp only [emit, List.mem_append, List.mem_singleton] at hM
                            rcases hM with hO | hEq
                            · exact hO
                            · cases (Prod.mk.inj hEq).2
                        · exact hM
                      | some _ =>
                        rw [hL] at hM; simp only [emit, List.mem_append, List.mem_singleton] at hM
                        rcases hM with hO | hEq
                        · exact hO
                        · cases (Prod.mk.inj hEq).2
                    have hM2 := hPr _ hMem1; rw [hEmptyJs0] at hM2; simpa using hM2
                simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hIn
                obtain ⟨e0, ⟨_, _, hBr0⟩, hEq0⟩ := hIn
                exact (Prod.mk.inj hEq0).1 ▸ hBr0
              have hQcLtJs0 : q_c < j_s0 := by
                by_contra hLe''
                have hBrQc : HasBranch (r.stateAt q_c) x1 core := branch_persists run.2 (Nat.le_of_not_gt hLe'') hBrJs0
                rcases actual_connect_generation run evQc absQc hQueQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
                · have hB := (sleeping_quiet_at run q_c x1 hW.1).2.2 core; dsimp only [HasBranch] at hBrQc; rw [hB] at hBrQc; cases hBrQc
                · cases hC with
                  | wakingConnect hW | wakingTest hW =>
                    have hB := (sleeping_quiet_at run q_c x1 hW.1).2.2 core; dsimp only [HasBranch] at hBrQc; rw [hB] at hBrQc; cases hBrQc
                  | parentReport hR | changeRoot hR => exact hR.2.1 hBrQc
              have hM := hNoDropMono x1 hQcLtJs0.le; omega
            · have hJoin0 : JoinCompletedAt W.toLinks r (W.reverse core) j_s0 := by
                refine ⟨k_t0, u_s0, tl_s0, ?_, ?_, ?_⟩
                · rwa [W.target_reverse]
                · rwa [W.target_reverse, W.reverse_reverse]
                · rw [W.target_reverse, W.reverse_reverse]; exact Or.inl hLt0
              obtain ⟨l_c0, a_c0, _, _, _, _, _, hac0, _, hSendC0, _, _, _, _, hHdC0⟩ := JoinCompletedAt.wire_origin run hJoin0
              rw [W.target_reverse, W.reverse_reverse, hHdS0] at hHdC0
              have hKtEq : k_t0 = l_c0 := Packet.connect.inj (Prod.mk.inj (List.cons.inj hHdC0).1).2
              obtain ⟨q_c0, hq0Lt, act_c0, u_c0, evQc0, absQc0, winQc0⟩ := sent_connect_has_staging_snapshot run hSendC0
              have hPostQc0 : r.stateAt (q_c0 + 1) = u_c0 := by simp only [Path.stateAt, evQc0]
              have hQueQc0 : (W.reverse core, Packet.connect l_c0) ∈ (u_c0 (.inl (W.source (W.reverse core)))).outbox :=
                hPostQc0 ▸ (winQc0 (q_c0 + 1) (Nat.lt_succ_self q_c0) hq0Lt).1
              have hFreshRev : ¬ (CompletedJoinGraph W r birth).Adj (W.source (W.reverse core)) (W.target (W.reverse core)) := by
                rw [W.source_reverse, W.target_reverse]; exact fun h => hCore1.origin.fresh h.symm
              have hSt1 := wave_boundary_strict_install_global run minimum distinct onePort
                j1 x1 core l (W.weight core) .searching tl1 u1 hEvJ1 hHdJ1
              have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
              have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
                rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
              have hM := hNoDropMono x1 (by omega : j_s0 ≤ j1)
              have hWkLev : (wake (W.incident x1) W.weight {r.stateAt j_s0 (.inl x1) with inbox := tl_s0}).level = (r.stateAt j_s0 (.inl x1)).level :=
                wake_keeps_level_of_sleep_zero (fun hAs => coreless_level_invariant.stateAt run j_s0 x1 (sleeping_core_invariant.stateAt run j_s0 x1 hAs))
              by_cases hq0LtB : q_c0 < birth
              · have hRank0 := wave_boundary_connect_pending_no_rank_increase run distinct onePort
                  (fun b _ => hCert b) (minimum.1.2.isAcyclic.anti (branch_graph_le_mst_global run minimum distinct onePort birth))
                  birth le_rfl q_c0 (W.reverse core) l_c0 act_c0 u_c0 hq0LtB evQc0 absQc0 hQueQc0 hFreshRev
                rw [W.source_reverse] at hRank0
                have hEqB := hCore1.origin.equalBelow; dsimp only [x1, x2] at hEqB hSucc hRank0 hM hWkLev hSt1 hL1
                rw [hWkLev] at hLt0; omega
              · push Not at hq0LtB
                have hLevQc0 : l - 1 ≤ (r.stateAt q_c0 (.inl x2)).level := by
                  have hM2 := hNoDropMono x2 hq0LtB; dsimp only [x2] at hM2 hWakeLevB ⊢; omega
                have hLc0Ge : l - 1 ≤ l_c0 := by
                  rcases actual_connect_generation run evQc0 absQc0 hQueQc0 with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
                  · have hAs' : (r.stateAt q_c0 (.inl x2)).phase = .asleep := by dsimp only [x2]; rw [← W.source_reverse core]; exact hW.1
                    have h0 := coreless_level_invariant.stateAt run q_c0 x2 (sleeping_core_invariant.stateAt run q_c0 x2 hAs')
                    have hZ : l_c0 = 0 := hW.2.2; dsimp only [x2] at h0 hLevQc0; omega
                  · cases hC with
                    | wakingConnect hW | wakingTest hW =>
                      have hAs' : (r.stateAt q_c0 (.inl x2)).phase = .asleep := by dsimp only [x2]; rw [← W.source_reverse core]; exact hW.1
                      have h0 := coreless_level_invariant.stateAt run q_c0 x2 (sleeping_core_invariant.stateAt run q_c0 x2 hAs')
                      have hZ : l_c0 = 0 := hW.2.2; dsimp only [x2] at h0 hLevQc0; omega
                    | parentReport hR | changeRoot hR => have hEq := hR.2.2; rw [W.source_reverse] at hEq; dsimp only at hEq; dsimp only [x2] at hLevQc0; omega
                dsimp only [x1] at hSt1 hL1 hM hWkLev; rw [hWkLev] at hLt0; omega
            · have hLevQc : (r.stateAt q_c (.inl x1)).level = l - 1 := by
                rcases actual_connect_generation run evQc absQc hQueQc with ⟨_, hW⟩ | ⟨_, _, _, _, _, hC⟩
                · have h0 := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
                  have hZ : l_c = 0 := hW.2.2; omega
                · cases hC with
                  | wakingConnect hW | wakingTest hW =>
                    have h0 := coreless_level_invariant.stateAt run q_c x1 (sleeping_core_invariant.stateAt run q_c x1 hW.1)
                    have hZ : l_c = 0 := hW.2.2; omega
                  | parentReport hR | changeRoot hR => have hEq := hR.2.2; dsimp only [x1] at hEq ⊢; omega
              have hM := hNoDropMono x1 (by omega : q_c ≤ a0); dsimp only [x1] at hM hLevQc; omega
        have hSt2 := wave_boundary_strict_install_global run minimum distinct onePort
          j2 x2 (W.reverse core) l (W.weight core) .searching tl2 u2 hEvJ2 hHdJ2
        have hPost0 : r.stateAt (j0 + 1) = u0 := by simp only [Path.stateAt, hEv0]
        have hLev0 : (r.stateAt (j0 + 1) (.inl x2)).level = l0 := by
          rw [hPost0, service_head_effect run.2 hEv0 hHd0]; exact dispatch_initiate_sets_level ..
        have hPost2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
        have hLev2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
          rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
        have hM := hNoDropMono x2 (by omega : j0 + 1 ≤ j2); omega
      have hDeb2 : ChildReportDebit r x2 h2 := ⟨W.reverse core, w1, u_h2, tl_h2, hEvH2, hHdH2, hNotPar⟩
      obtain ⟨orig⟩ := (hCert h2).ext.boundary.origins x2 hDeb2
      have hEqD : orig.debit.deliveredAt = d1 := by
        have h1' := orig.debit.head; rw [hOccH2] at h1'
        exact (Prod.mk.inj (List.cons.inj h1').1).1.symm
      have hPortEq : orig.debit.port = W.reverse core := by
        have h1' := orig.debit.head; rw [hOccH2] at h1'
        exact (Prod.mk.inj (Prod.mk.inj (List.cons.inj h1').1).2).1.symm
      have hEqS1 : orig.debit.sentAt = s1 := by
        have hEvO := orig.debit.sendEvent; rw [hPortEq, W.reverse_reverse] at hEvO
        have hMO : WireOccurrenceMatch r core orig.debit.sentAt d1 := by
          have := orig.debit.matchOrdinal; rwa [hPortEq, W.reverse_reverse, hEqD] at this
        exact wire_occurrence_send_unique hEvO hSendR1 hMO hMatchR1
      obtain ⟨q_s, l_s, f_s, t_s, hEvS, hSrcS, hLevS⟩ := orig.counted
      have hSendEq := orig.epoch.sendEvent; rw [hEvS] at hSendEq
      have hPktEq := Packet.initiate.inj (PointToPoint.Action.send.inj (Prod.mk.inj (Option.some.inj hSendEq)).1).2
      have hLsLt : orig.epoch.level < l := by
        have hReqLtJ2 : orig.epoch.requestSend < j2 :=
          (orig.epoch.beforeDelivery.trans (orig.epoch.beforeInstallation.trans
            (orig.epoch.beforeReport.trans (orig.debit.sendBeforeDelivery.trans orig.debit.deliveryBeforeService)))).trans hh2LtJ2
        have hSt2 := wave_boundary_strict_install_global run minimum distinct onePort
          j2 x2 (W.reverse core) l (W.weight core) .searching tl2 u2 hEvJ2 hHdJ2
        have hPost2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
        have hLev2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
          rw [hPost2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
        have hM := hNoDropMono x2 hReqLtJ2.le
        rw [← hPktEq.1, hLevS]; omega
      have hLevS1 : (r.stateAt s1 (.inl x1)).level = l := by
        have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt hj1LtS1)
          (fun z hz1 hz2 => hNoI1' z hz1 (hz2.trans (hs1Lt3a.trans_le hm3am3')))
        have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
        have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
          rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        exact hMeta.2.1.trans hL1
      have hLevS1' : (r.stateAt s1 (.inl x1)).level = orig.epoch.level := by
        have hStb := orig.epoch.stable; rw [hPortEq, W.target_reverse, hEqS1] at hStb
        have hMeta := metadata_preserved_without_installation run (Nat.succ_le_of_lt (hEqS1 ▸ orig.epoch.beforeReport)) hStb
        have hEvI := orig.epoch.installationEvent; rw [hPortEq, W.target_reverse] at hEvI
        have hHdI : (r.stateAt orig.epoch.installation (.inl x1)).inbox =
            (core, .initiate orig.epoch.level orig.epoch.core orig.epoch.mode) ::
              orig.epoch.installationLabels.map Prod.snd := by
          have hEr := inbox_occurrences_erase W.toLinks run (W.target orig.debit.port) orig.epoch.installation
          rw [orig.epoch.installationHead, List.map_cons, hPortEq, W.target_reverse, W.reverse_reverse] at hEr; exact hEr.symm
        have hPI : r.stateAt (orig.epoch.installation + 1) = orig.epoch.installedState := by simp only [Path.stateAt, hEvI]
        have hLI : (r.stateAt (orig.epoch.installation + 1) (.inl x1)).level = orig.epoch.level := by
          rw [hPI, service_head_effect run.2 hEvI hHdI]; exact dispatch_initiate_sets_level ..
        exact hMeta.2.1.trans hLI
      omega
    · exact hj2LtM3.trans_le (hm3m3a.trans hm3aH2)
  have hParH1 : (r.stateAt h1 (.inl x1)).parent = some core := by
    have hMeta := metadata_preserved_without_installation run hj1LtH1 (fun z hz1 hz2 => hNoI1' z hz1 (hz2.trans hh1LtM3'))
    have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
    have hStart : (r.stateAt (j1 + 1) (.inl x1)).parent = some core := by
      rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j1 (.inl x1)).status e == Status.basic) (W.incident x1)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hParH2 : (r.stateAt h2 (.inl x2)).parent = some (W.reverse core) := by
    have hMeta := metadata_preserved_without_installation run hj2LtH2 (fun z hz1 hz2 => hNoI2' z hz1 (hz2.trans hh2LtM3'))
    have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
    have hStart : (r.stateAt (j2 + 1) (.inl x2)).parent = some (W.reverse core) := by
      rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]
      simp only [dispatch, receiveInitiate, ↓reduceIte, probe, relayReport]
      cases least W.weight (List.filter (fun e => (r.stateAt j2 (.inl x2)).status e == Status.basic) (W.incident x2)) with
      | none => split_ifs <;> rfl
      | some _ => rfl
    exact hMeta.2.2.trans hStart
  have hNotSearchH1 : (r.stateAt h1 (.inl x1)).phase ≠ .searching := fun hS =>
    hNDH1 (by dsimp only [DeferredAt]; exact ⟨hParH1, hS⟩)
  have hNotSearchH2 : (r.stateAt h2 (.inl x2)).phase ≠ .searching := fun hS =>
    hNDH2 (by dsimp only [DeferredAt]; exact ⟨hParH2, hS⟩)
  have hNSS1 : (r.stateAt s1 (.inl x1)).phase ≠ .searching := by
    have hSet := (sent_report_has_ready_minimum run hSendR1).2.2.2.1
    rw [hSet]; decide
  have hNSS2 : (r.stateAt s2 (.inl x2)).phase ≠ .searching := by
    have hSet := (sent_report_has_ready_minimum run hSendR2).2.2.2.1
    rw [W.source_reverse] at hSet; rw [hSet]; decide
  have hBw1Eq : (r.stateAt h1 (.inl x1)).bestWeight = w1 := by
    rw [← hw1Eq]
    rcases le_total h1 s1 with hLe | hGe
    · exact (bestWeight_frozen_while_nonsearching run minimum distinct onePort hLe hNotSearchH1
        (fun k' hk1 hk2 => hNoI1' k' (by omega) (hk2.trans (hs1Lt3a.trans_le hm3am3')))).symm
    · exact bestWeight_frozen_while_nonsearching run minimum distinct onePort hGe hNSS1
        (fun k' hk1 hk2 => hNoI1' k' (by omega) (hk2.trans hh1LtM3'))
  have hBw2Eq : (r.stateAt h2 (.inl x2)).bestWeight = w2 := by
    rw [← hw2Eq]
    rcases le_total h2 s2 with hLe | hGe
    · exact (bestWeight_frozen_while_nonsearching run minimum distinct onePort hLe hNotSearchH2
        (fun k' hk1 hk2 => hNoI2' k' (by omega) (hk2.trans (hs2Lt3a.trans_le hm3am3')))).symm
    · exact bestWeight_frozen_while_nonsearching run minimum distinct onePort hGe hNSS2
        (fun k' hk1 hk2 => hNoI2' k' (by omega) (hk2.trans hh2LtM3'))
  -- Step 4: One of `x1, x2` strictly wins `followBest` with `bestWeight ≠ none`!
  have hFollowStart : ∃ k_0 z_0,
      k_0 < m3' ∧ (CompletedJoinGraph W r m1).Reachable i z_0 ∧
      (r.stateAt k_0 (.inl z_0)).level = l ∧
      (r.stateAt k_0 (.inl z_0)).bestWeight ≠ none ∧
      ∀ (q_f : Port), (r.stateAt k_0 (.inl z_0)).bestHop = some q_f →
        ((r.stateAt k_0 (.inl z_0)).status q_f = .branch →
          (q_f, Packet.changeRoot) ∈ (r.stateAt (k_0 + 1) (.inl z_0)).outbox) ∧
        ((r.stateAt k_0 (.inl z_0)).status q_f ≠ .branch →
          (q_f, Packet.connect l) ∈ (r.stateAt (k_0 + 1) (.inl z_0)).outbox ∧
          HasBranch (r.stateAt (k_0 + 1)) z_0 q_f) := by
    have hFollowAt : ∀ (z : Node) (h_r : Nat) (p_r : Port) (u_r : Config Node Port)
        (tl_r : List (Port × Packet)) (w : Option Nat),
        (r.stateAt h_r (.inl z)).level = l →
        (r.stateAt h_r (.inl z)).parent = some p_r →
        (r.stateAt h_r (.inl z)).phase ≠ .searching →
        r.events.get? h_r = some (.internal z (), u_r) →
        (r.stateAt h_r (.inl z)).inbox = (p_r, .report w) :: tl_r →
        improves (r.stateAt h_r (.inl z)).bestWeight w = true →
        (r.stateAt h_r (.inl z)).bestWeight ≠ none ∧
        ∀ (q_f : Port), (r.stateAt h_r (.inl z)).bestHop = some q_f →
          ((r.stateAt h_r (.inl z)).status q_f = .branch →
            (q_f, Packet.changeRoot) ∈ (r.stateAt (h_r + 1) (.inl z)).outbox) ∧
          ((r.stateAt h_r (.inl z)).status q_f ≠ .branch →
            (q_f, Packet.connect l) ∈ (r.stateAt (h_r + 1) (.inl z)).outbox ∧
            HasBranch (r.stateAt (h_r + 1)) z q_f) := by
      intro z h_r p_r u_r tl_r w hLevZ hParZ hNSZ hEvR hHdR hOpt
      refine ⟨?_, fun q_f hHop => ?_⟩
      · intro hNone; rw [hNone] at hOpt; cases w <;> simp [improves] at hOpt
      · have hPostR : r.stateAt (h_r + 1) = u_r := by simp only [Path.stateAt, hEvR]
        have hEffR := service_head_effect run.2 hEvR hHdR
        have hEqR : r.stateAt (h_r + 1) (.inl z) =
            followBest {r.stateAt h_r (.inl z) with inbox := tl_r} := by
          rw [hPostR, hEffR]
          change dispatch (W.incident z) W.weight {r.stateAt h_r (.inl z) with inbox := tl_r} p_r (.report w) = _
          unfold dispatch receiveReport; dsimp only; simp [hParZ, hNSZ, hOpt]
        constructor
        · intro hBr; rw [hEqR]; unfold followBest; simp [hHop, hBr, emit]
        · intro hNBr; dsimp only [HasBranch]; rw [hEqR]; unfold followBest; simp [hHop, hNBr, emit, select, hLevZ]
    by_cases hWin1 : improves (r.stateAt h1 (.inl x1)).bestWeight w2 = true
    · have hLevH1 : (r.stateAt h1 (.inl x1)).level = l := by
        have hMeta := metadata_preserved_without_installation run hj1LtH1 (fun z hz1 hz2 => hNoI1' z hz1 (hz2.trans hh1LtM3'))
        have hP1 : r.stateAt (j1 + 1) = u1 := by simp only [Path.stateAt, hEvJ1]
        have hL1 : (r.stateAt (j1 + 1) (.inl x1)).level = l := by
          rw [hP1, service_head_effect run.2 hEvJ1 hHdJ1]; exact dispatch_initiate_sets_level ..
        exact hMeta.2.1.trans hL1
      obtain ⟨hBw, hAct⟩ := hFollowAt x1 h1 core u_h1 tl_h1 w2 hLevH1 hParH1 hNotSearchH1 hEvH1 hHdH1 hWin1
      exact ⟨h1, x1, hh1LtM3', hReachX1, hLevH1, hBw, hAct⟩
    · by_cases hWin2 : improves (r.stateAt h2 (.inl x2)).bestWeight w1 = true
      · have hLevH2 : (r.stateAt h2 (.inl x2)).level = l := by
          have hMeta := metadata_preserved_without_installation run hj2LtH2 (fun z hz1 hz2 => hNoI2' z hz1 (hz2.trans hh2LtM3'))
          have hP2 : r.stateAt (j2 + 1) = u2 := by simp only [Path.stateAt, hEvJ2]
          have hL2 : (r.stateAt (j2 + 1) (.inl x2)).level = l := by
            rw [hP2, service_head_effect run.2 hEvJ2 hHdJ2]; exact dispatch_initiate_sets_level ..
          exact hMeta.2.1.trans hL2
        obtain ⟨hBw, hAct⟩ := hFollowAt x2 h2 (W.reverse core) u_h2 tl_h2 w1 hLevH2 hParH2 hNotSearchH2 hEvH2 hHdH2 hWin2
        exact ⟨h2, x2, hh2LtM3', hReachX2, hLevH2, hBw, hAct⟩
      · exfalso
        rw [hBw1Eq] at hWin1; rw [hBw2Eq] at hWin2
        cases hw1 : w1 with
        | none =>
          cases hw2 : w2 with
          | none =>
            have hHalt1 : (r.stateAt (h1 + 1) (.inl x1)).phase = .halted := by
              have hPost1 : r.stateAt (h1 + 1) = u_h1 := by simp only [Path.stateAt, hEvH1]
              rw [hPost1, service_head_effect run.2 hEvH1 hHdH1]
              change (dispatch (W.incident x1) W.weight {r.stateAt h1 (.inl x1) with inbox := tl_h1} core (.report w2)).phase = .halted
              unfold dispatch receiveReport; dsimp only
              simp [hParH1, hNotSearchH1, hBw1Eq, hw1, hw2, improves]
            exact hNoHalt3' (h1 + 1) hh1LtM3' x1 hHalt1
          | some v2 => simp [hw1, hw2, improves] at hWin2
        | some v1 =>
          cases hw2 : w2 with
          | none => simp [hw1, hw2, improves] at hWin1
          | some v2 =>
            simp only [hw1, hw2, improves, decide_eq_true_eq, not_lt] at hWin1 hWin2
            have hvEq : v1 = v2 := le_antisymm hWin2 hWin1
            subst hvEq
            exact equal_core_bestWeight_impossible run minimum distinct onePort hlPos hAllLe (hm1m3.trans hm3m3')
              hComp3'I (completed_join_graph_mono W (hm1m3.trans hm3m3') hCoreAdj1)
              (hReachX1.mono (completed_join_graph_mono W (hm1m3.trans hm3m3')))
              (hReachX2.mono (completed_join_graph_mono W (hm1m3.trans hm3m3')))
              (hj1LtM3.trans_le hm3m3') (hj2LtM3.trans_le hm3m3') hj1LtH1 hj2LtH2 hh1LtM3' hh2LtM3'
              hEvJ1 hHdJ1 hEvJ2 hHdJ2
              (fun z hz1 hz2 => hNoI1' z hz1 (hz2.trans hh1LtM3'))
              (fun z hz1 hz2 => hNoI2' z hz1 (hz2.trans hh2LtM3'))
              (hBw1Eq.trans hw1) (hBw2Eq.trans hw2)
  -- Step 5: Walk the `followBest` / `ChangeRoot` chain bounded by `oneChangeRootPerLevel_global`!
  obtain ⟨k_0, z_0, hk0Lt, hReach0, hLev0, hBw0, hAct0⟩ := hFollowStart
  obtain ⟨m4, hm3'm4, hTime4, hRes4⟩ := ghs_timed_changeroot_chain_to_connect run clock networkConnected
    minimum distinct onePort sendCaps handleCaps wireCaps live hlPos hAllLe hCompI
    (hm1m3.trans hm3m3') hk0Lt hReach0 hLev0 hBw0 hAct0
  refine ⟨m4, hm1m3.trans (hm3m3'.trans hm3'm4), ?_, hRes4⟩
  calc time m4 ≤ time m3' + (Fintype.card Node + 1 + 2) • Δ := hTime4
    _ ≤ (time m3a + Δ) + (Fintype.card Node + 1 + 2) • Δ := add_le_add hTime3' le_rfl
    _ ≤ ((time m3 + Δ) + Δ) + (Fintype.card Node + 1 + 2) • Δ := add_le_add (add_le_add hTime3a le_rfl) le_rfl
    _ ≤ (((time m1 + (4 * Fintype.card Port + 4 * Fintype.card Node + 4) • Δ) + Δ) + Δ) + (Fintype.card Node + 1 + 2) • Δ :=
      add_le_add (add_le_add (add_le_add hTime3 le_rfl) le_rfl) le_rfl
    _ ≤ time m1 + (4 * Fintype.card Port + 5 * Fintype.card Node + 10) • Δ := by
      rw [add_assoc, add_assoc, add_assoc, ← add_assoc Δ Δ, ← two_nsmul, ← add_nsmul, ← add_nsmul]
      exact add_le_add le_rfl (nsmul_le_nsmul_left hHop0 (by omega))

end TimedComponentConnect


end DistributedAlgorithms.GHS.Protocol

