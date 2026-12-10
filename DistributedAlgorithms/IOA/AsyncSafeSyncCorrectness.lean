import DistributedAlgorithms.IOA.AsyncSafeSyncModel
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# §16.3.4 Safe Synchronizer Correctness: Safety, `2 * messages` Bound, Liveness & Parallel Time

Proves for `SafeSync` (with an arbitrary Safe Controller interface):
1. **Unconditional Prefix Safety** (`safeSync_state_eq_synchronous`): holds on EVERY execution
   prefix satisfying `SafeControllerSound r`, with NO fairness and NO `NoStops` assumption.
2. **Exact `2 * Synchronous.messages` Bound**:
   - `safeSync_app_sends_le_messages` & `safeSync_app_sends_eq_messages`: `.app` sends across
     `R` completed rounds equal `Synchronous.messages p input R` (zero dummy messages!).
   - `safeSync_ack_sends_le_app_sends`: `ackSends r k ≤ appSends r k` at every step `k`.
   - `safeSync_total_sends_le_two_mul_messages`: `appSends r k + ackSends r k ≤ 2 * Synchronous.messages p input R`.
3. **Weak-Fairness Liveness & Simulation** (`safeSync_all_rounds_reached`,
   `safeSync_simulates_synchronous`): given `hSymm`, `SafeControllerSound`, `SafeControllerLive`,
   weak fairness, and `NoStops`, every node reaches every round `R`.
4. **Parallel Safe-Detection & Round Time Bounds** (`safeSync_safe_time_bound`,
   `safeSync_parallel_round_time_bound`): safe detection completes in `3 * ell + 2 * wireD` per
   round, and under `SafeControllerTimed r time T_ctrl`, every node reaches round `R` within
   `time 0 + R * (4 * ell + 2 * wireD + T_ctrl)`.
-/

namespace DistributedAlgorithms.Synchronizers.SafeSync

open IOA
open DistributedAlgorithms.Synchronous
open scoped BigOperators NNReal

section SafetyAndMessages

variable {n : Nat} {I S M : Type} {p : Protocol n I S M} {input : Fin n → I}
variable {r : Path (Config p.edge S M) (Act p.edge M)}

private lemma step_node_other {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) {v : Fin n}
    (hNot : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent) :
    node t v = node s v := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints p input) (.inl v)).role a = .absent := by
    rw [PointToPoint.family_role]; exact hNot
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_node_local {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) {v : Fin n}
    (hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a ≠ .absent) :
    localStep p v (node s v) a (node t v) := by
  have hPart := hStep.2 (.inl v)
  unfold Participates at hPart
  have hRole : (PointToPoint.family (endpoints p input) (.inl v)).role a ≠ .absent := by
    rw [PointToPoint.family_role]; exact hAct
  simp only [hRole, ↓reduceIte] at hPart
  exact hPart

private lemma step_transit_send_self {s t : Config p.edge S M}
    {e : SyncEdge p.edge} {pkt : SafePacket M}
    (hStep : (network p input).step s (.send e pkt) t) :
    transit t e = transit s e ++ [pkt] := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_receive_self {s t : Config p.edge S M}
    {e : SyncEdge p.edge} {pkt : SafePacket M}
    (hStep : (network p input).step s (.receive e pkt) t) :
    transit s e = pkt :: transit t e := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_other {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) {e : SyncEdge p.edge}
    (hNe : ∀ pkt, a ≠ .send e pkt ∧ a ≠ .receive e pkt) :
    transit t e = transit s e := by
  have hPart := hStep.2 (.inr e)
  have hNone : PointToPoint.port e a = none := by
    cases a with
    | invoke _ _ | respond _ _ | stop _ | internal _ _ => rfl
    | send e' pkt =>
      have hne : e' ≠ e := fun h => (hNe pkt).1 (by rw [h])
      simp [PointToPoint.port, hne]
    | receive e' pkt =>
      have hne : e' ≠ e := fun h => (hNe pkt).2 (by rw [h])
      simp [PointToPoint.port, hne]
  have hAbs : (PointToPoint.fifo e : Automaton (List (SafePacket M)) (Act p.edge M)).role a = .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, hNone]
  unfold Participates at hPart
  simp only [PointToPoint.family, hAbs, ↓reduceIte] at hPart
  exact hPart

/-- Full inductive safety invariant for `SafeSync` under any `SafeControllerSound` controller. -/
def SafetyInv (p : Protocol n I S M) (input : Fin n → I)
    (s : Config p.edge S M) : Prop :=
  (∀ v : Fin n, (node s v).state = Synchronous.run p input (node s v).round v) ∧
  (∀ (e : SyncEdge p.edge) (r' : Nat) (msg : M), SafePacket.app r' msg ∈ transit s e →
    p.send e.1.1 (Synchronous.run p input r' e.1.1) e.1.2 = some msg ∧
    (r' < (node s e.1.1).round ∨
      (r' = (node s e.1.1).round ∧ (node s e.1.1).sentApp e.1.2 = true))) ∧
  (∀ (v : Fin n) (r' : Nat) (u : Fin n) (msg : M), (node s v).inbox r' u = some msg →
    p.edge u v = true ∧
    p.send u (Synchronous.run p input r' u) v = some msg) ∧
  (∀ (v : Fin n) (r' : Nat) (u : Fin n), (node s v).pendingAck r' u = true →
    ((node s v).inbox r' u).isSome = true) ∧
  (∀ (e : SyncEdge p.edge) (r' : Nat), SafePacket.ack r' ∈ transit s e →
    ((node s e.1.1).inbox r' e.1.2).isSome = true) ∧
  (∀ (v : Fin n) (r' : Nat) (w : Fin n), (node s v).acked r' w = true →
    ((node s w).inbox r' v).isSome = true) ∧
  (∀ (u : Fin n) (r' : Nat), (node s u).safeEmitted r' = true →
    ∀ w : Fin n, p.edge u w = true → ∀ msg : M,
      p.send u (Synchronous.run p input r' u) w = some msg →
      (node s w).inbox r' u = some msg) ∧
  (∀ (v : Fin n) (r' : Nat), (node s v).goReceived r' = true →
    ∀ u : Fin n, p.edge u v = true → (node s u).safeEmitted r' = true)

private lemma sentApp_preserved {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (u w : Fin n) (r' : Nat)
    (h : r' < (node s u).round ∨ (r' = (node s u).round ∧ (node s u).sentApp w = true)) :
    r' < (node t u).round ∨ (r' = (node t u).round ∧ (node t u).sentApp w = true) := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact h
    | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | receive e pkt =>
      cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h)
    | send e pkt =>
      cases pkt with
      | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact h
      | app _ _ =>
        rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
        rcases h with hLt | ⟨hR, hS⟩
        · exact Or.inl hLt
        · refine Or.inr ⟨hR, ?_⟩
          by_cases hw : w = e.1.2
          · subst hw; simp
          · simp [Function.update_of_ne hw, hS]
    | internal _ d =>
      cases d
      rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; unfold advanceState; dsimp only
      rcases h with hLt | ⟨hR, _⟩
      · exact Or.inl (Nat.lt_succ_of_lt hLt)
      · exact Or.inl (by omega)

private lemma inbox_preserved_step {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (v u : Fin n) (r' : Nat) {msg : M}
    (hBox : (node s v).inbox r' u = some msg)
    (hInSound : ∀ (v : Fin n) (r' : Nat) (u : Fin n) (m : M), (node s v).inbox r' u = some m →
      p.send u (Synchronous.run p input r' u) v = some m)
    (hAppTr : ∀ (e : SyncEdge p.edge) (r' : Nat) (m : M), SafePacket.app r' m ∈ transit s e →
      p.send e.1.1 (Synchronous.run p input r' e.1.1) e.1.2 = some m) :
    (node t v).inbox r' u = some msg := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact hBox
  · have hLoc := step_node_local hStep hAct
    cases a with
    | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
    | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hBox
    | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
    | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hBox
    | send e pkt =>
      cases pkt with
      | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hBox
      | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hBox
    | receive e pkt =>
      cases pkt with
      | ack _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
      | app r0 m0 =>
        rcases hLoc with ⟨hVT, hEq⟩; rw [hEq]; dsimp only
        split_ifs with hM
        · rcases hM with ⟨rfl, rfl⟩
          have hPop := step_transit_receive_self hStep
          have hInTr : SafePacket.app r' m0 ∈ transit s e := by rw [hPop]; exact List.mem_cons_self ..
          have hS1 := hAppTr e r' m0 hInTr
          have hS2 := hInSound v r' e.1.1 msg hBox
          rw [hVT] at hS1; rw [hS1] at hS2; exact hS2
        · exact hBox

private lemma inbox_isSome_preserved_step {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (v u : Fin n) (r' : Nat)
    (hBox : ((node s v).inbox r' u).isSome = true) :
    ((node t v).inbox r' u).isSome = true := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact hBox
  · have hLoc := step_node_local hStep hAct
    cases a with
    | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
    | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hBox
    | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
    | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hBox
    | send e pkt =>
      cases pkt with
      | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hBox
      | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hBox
    | receive e pkt =>
      cases pkt with
      | ack _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hBox
      | app r0 m0 =>
        rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only
        split_ifs
        · rfl
        · exact hBox

private lemma safeEmitted_preserved_step {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (u : Fin n) (r' : Nat)
    (h : (node s u).safeEmitted r' = true) :
    (node t u).safeEmitted r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact h
    | send e pkt =>
      cases pkt with
      | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact h
      | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact h
    | receive e pkt =>
      cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h)
    | respond j r0 =>
      rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

private lemma goReceived_preserved_step {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (v : Fin n) (r' : Nat)
    (h : (node s v).goReceived r' = true) :
    (node t v).goReceived r' = true := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact h
    | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact h
    | send e pkt =>
      cases pkt with
      | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact h
      | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact h
    | receive e pkt =>
      cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h)
    | invoke j r0 =>
      rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only
      by_cases hr : r' = r0
      · subst hr; simp
      · simp [Function.update_of_ne hr, h]

/-- Global inductive safety invariant for `SafeSync` under any `SafeControllerSound` controller
(NO fairness, NO `NoStops`). -/
theorem safeSync_safety_invariant (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k : Nat) :
    SafetyInv p input (r.stateAt k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro v; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
    · intro e r' m hMem; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hMem; cases hMem
    · intro v r' u m hB; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0] at hB; cases hB
    · intro v r' u hP; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0] at hP; cases hP
    · intro e r' hMem; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hMem; cases hMem
    · intro v r' w hA; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0] at hA; cases hA
    · intro u r' hS; have h0 := run.1 (.inl u); change node (r.stateAt 0) u = _ at h0; rw [h0] at hS; cases hS
    · intro v r' hG; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0] at hG; cases hG
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      rcases ih with ⟨hSt, hAppTr, hIn, hPend, hAckTr, hAcked, hSafe, hGo⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- 1. stateSound
        intro v
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct]; exact hSt v
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hSt v
          | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hSt v
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hSt v
          | send e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact hSt v
            | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact hSt v
          | receive e pkt =>
            cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hSt v)
          | internal j d =>
            cases d
            rcases hLoc with ⟨_, _, _, hGoV, hEq⟩
            rw [hEq]; unfold advanceState; dsimp only
            simp only [Synchronous.run_succ, Synchronous.round, Synchronous.step]
            rw [hSt v]
            congr 1
            funext w
            unfold roundInbox Synchronous.delivery
            by_cases hE : p.edge w v = true
            · simp only [hE, ↓reduceIte]
              have hSafeW := hGo v (node (r.stateAt k) v).round hGoV w hE
              cases hSnd : p.send w (Synchronous.run p input (node (r.stateAt k) v).round w) v with
              | some msg => exact hSafe w _ hSafeW v hE msg hSnd
              | none =>
                cases hBox : (node (r.stateAt k) v).inbox (node (r.stateAt k) v).round w with
                | none => rfl
                | some msg =>
                  have hContr := (hIn v _ w msg hBox).2
                  rw [hSnd] at hContr; cases hContr
            · simp only [hE, Bool.false_eq_true, ↓reduceIte]
      · -- 2. appTransitSound
        intro e r' msg hMem
        cases a with
        | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hMem
          exact ⟨(hAppTr e r' msg hMem).1, sentApp_preserved hStep e.1.1 e.1.2 r' (hAppTr e r' msg hMem).2⟩
        | receive e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE
            have hPop := step_transit_receive_self hStep
            have hMem' : SafePacket.app r' msg ∈ transit (r.stateAt k) e := by
              rw [hPop]; exact List.mem_cons_of_mem _ hMem
            exact ⟨(hAppTr e r' msg hMem').1, sentApp_preserved hStep e.1.1 e.1.2 r' (hAppTr e r' msg hMem').2⟩
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hMem
            exact ⟨(hAppTr e r' msg hMem).1, sentApp_preserved hStep e.1.1 e.1.2 r' (hAppTr e r' msg hMem).2⟩
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE
            rw [step_transit_send_self hStep] at hMem
            rcases List.mem_append.mp hMem with hOld | hNew
            · exact ⟨(hAppTr e r' msg hOld).1, sentApp_preserved hStep e.1.1 e.1.2 r' (hAppTr e r' msg hOld).2⟩
            · simp only [List.mem_singleton] at hNew; subst hNew
              have hLoc := step_node_local hStep (v := e.1.1)
                (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, hREq, _, hSendEq, hEq⟩
              rw [hREq]
              refine ⟨by rw [← hSt e.1.1]; exact hSendEq, Or.inr ⟨by rw [hEq], by rw [hEq]; simp⟩⟩
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hMem
            exact ⟨(hAppTr e r' msg hMem).1, sentApp_preserved hStep e.1.1 e.1.2 r' (hAppTr e r' msg hMem).2⟩
      · -- 3. inboxSound
        intro v r' w msg hBox
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hBox; exact hIn v r' w msg hBox
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
          | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
          | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
          | send e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
            | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
          | receive e pkt =>
            cases pkt with
            | ack _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hBox; exact hIn v r' w msg hBox
            | app r0 m0 =>
              rcases hLoc with ⟨hVT, hEq⟩; rw [hEq] at hBox; dsimp only at hBox
              split_ifs at hBox with hM
              · rcases hM with ⟨rfl, rfl⟩
                cases Option.some.inj hBox
                have hPop := step_transit_receive_self hStep
                have hInTr : SafePacket.app r' msg ∈ transit (r.stateAt k) e := by
                  rw [hPop]; exact List.mem_cons_self ..
                rw [← hVT]
                exact ⟨e.2, (hAppTr e r' msg hInTr).1⟩
              · exact hIn v r' w msg hBox
      · -- 4. pendingAckSound
        intro v r' w hP
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hP
          exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ _ =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hP
            exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
          | respond _ _ =>
            rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hP
            exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
          | stop _ =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hP
            exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
          | internal _ d =>
            cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hP
            exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
          | send e pkt =>
            cases pkt with
            | app _ _ =>
              rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hP
              exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
            | ack r0 =>
              rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hP; dsimp only at hP
              split_ifs at hP
              exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
          | receive e pkt =>
            cases pkt with
            | ack _ =>
              rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hP
              exact inbox_isSome_preserved_step hStep v w r' (hPend v r' w hP)
            | app r0 m0 =>
              rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hP ⊢; dsimp only at hP ⊢
              split_ifs at hP ⊢
              · rfl
              · exact hPend v r' w hP
      · -- 5. ackTransitSound
        intro e r' hMem
        cases a with
        | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
          rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hMem
          exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hMem)
        | receive e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE
            have hPop := step_transit_receive_self hStep
            have hMem' : SafePacket.ack r' ∈ transit (r.stateAt k) e := by
              rw [hPop]; exact List.mem_cons_of_mem _ hMem
            exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hMem')
          · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hMem
            exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hMem)
        | send e' pkt' =>
          by_cases hEE : e' = e
          · cases hEE
            rw [step_transit_send_self hStep] at hMem
            rcases List.mem_append.mp hMem with hOld | hNew
            · exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hOld)
            · simp only [List.mem_singleton] at hNew; subst hNew
              have hLoc := step_node_local hStep (v := e.1.1)
                (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
              rcases hLoc with ⟨_, _, hPendE, _⟩
              exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hPend e.1.1 r' e.1.2 hPendE)
          · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hMem
            exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hMem)
      · -- 6. ackedSound
        intro v r' w hA
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hA
          exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
          | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
          | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
          | send e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
            | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
          | receive e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hA; exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
            | ack r0 =>
              rcases hLoc with ⟨hVT, hEq⟩; rw [hEq] at hA; dsimp only at hA
              split_ifs at hA with hM
              · rcases hM with ⟨rfl, rfl⟩
                have hPop := step_transit_receive_self hStep
                have hInTr : SafePacket.ack r' ∈ transit (r.stateAt k) e := by
                  rw [hPop]; exact List.mem_cons_self ..
                rw [← hVT]
                exact inbox_isSome_preserved_step hStep e.1.1 e.1.2 r' (hAckTr e r' hInTr)
              · exact inbox_isSome_preserved_step hStep w v r' (hAcked v r' w hA)
      · -- 7. safeEmittedSound
        intro v r' hS w hE msg hSend
        have hPres : (node (r.stateAt k) v).safeEmitted r' = true → (node u w).inbox r' v = some msg := by
          intro hOld
          exact inbox_preserved_step hStep w v r' (hSafe v r' hOld w hE msg hSend)
            (fun a b c m hm => (hIn a b c m hm).2) (fun e a m hm => (hAppTr e a m hm).1)
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hS; exact hPres hS
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hS; exact hPres hS
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hS; exact hPres hS
          | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hS; exact hPres hS
          | send e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hS; exact hPres hS
            | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hS; exact hPres hS
          | receive e pkt =>
            cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hS; exact hPres hS)
          | respond j r0 =>
            rcases hLoc with ⟨_, hREq, hLocSafe, hEq⟩; rw [hEq] at hS; dsimp only at hS
            by_cases hr : r' = r0
            · subst hr
              have hAckW : (node (r.stateAt k) v).acked (node (r.stateAt k) v).round w = true := by
                have hSome : (p.send v (node (r.stateAt k) v).state w).isSome = true := by
                  rw [hSt v, ← hREq, hSend]; rfl
                exact (hLocSafe.2.2 w hE hSome).2
              rw [← hREq] at hAckW
              have hIsSome := hAcked v r' w hAckW
              cases hBox : (node (r.stateAt k) w).inbox r' v with
              | none => simp [hBox] at hIsSome
              | some m' =>
                have hEqM : m' = msg := by
                  have h1 := (hIn w r' v m' hBox).2
                  rw [hSend] at h1; exact (Option.some.inj h1).symm
                subst hEqM
                exact inbox_preserved_step hStep w v r' hBox
                  (fun a b c m hm => (hIn a b c m hm).2) (fun e a m hm => (hAppTr e a m hm).1)
            · simp [Function.update_of_ne hr] at hS; exact hPres hS
      · -- 8. goReceivedSound
        intro v r' hG w hE
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
        · rw [step_node_other hStep hAct] at hG
          exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
        · have hLoc := step_node_local hStep hAct
          cases a with
          | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
          | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
          | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
          | send e pkt =>
            cases pkt with
            | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
            | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)
          | receive e pkt =>
            cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hG; exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE))
          | invoke j r0 =>
            rcases hLoc with ⟨hJV, hEq⟩; rw [hEq] at hG; dsimp only at hG
            by_cases hr : r' = r0
            · subst hr; subst hJV
              exact safeEmitted_preserved_step hStep w r' (ctrlSound k j r' u hEv w hE)
            · simp [Function.update_of_ne hr] at hG
              exact safeEmitted_preserved_step hStep w r' (hGo v r' hG w hE)

/-- **Standalone Prefix State Agreement (§16.3.4 Safety)**:
holds on EVERY execution prefix satisfying `SafeControllerSound r`, with NO fairness and NO `NoStops`. -/
theorem safeSync_state_eq_synchronous (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k : Nat) (v : Fin n) :
    (node (r.stateAt k) v).state = Synchronous.run p input (node (r.stateAt k) v).round v :=
  (safeSync_safety_invariant run ctrlSound k).1 v

lemma safeSync_round_step (run : r.IsExecution (network p input)) (k : Nat) (v : Fin n) :
    (node (r.stateAt k) v).round ≤ (node (r.stateAt (k + 1)) v).round ∧
    (node (r.stateAt (k + 1)) v).round ≤ (node (r.stateAt k) v).round + 1 := by
  cases hEv : r.events.get? k with
  | none =>
    have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
    rw [hEq]; omega
  | some ev =>
    rcases ev with ⟨a, u⟩
    have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
    rw [hPost]
    have hStep := run.2 k a u hEv
    by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
    · rw [step_node_other hStep hAct]; omega
    · have hLoc := step_node_local hStep hAct
      cases a with
      | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
      | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; dsimp only; omega
      | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
      | send e pkt =>
        cases pkt with
        | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; dsimp only; omega
        | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; dsimp only; omega
      | receive e pkt =>
        cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega)
      | internal _ d =>
        cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; unfold advanceState; dsimp only; omega

lemma safeSync_round_mono (run : r.IsExecution (network p input)) (v : Fin n) :
    Monotone (fun k => (node (r.stateAt k) v).round) := by
  intro k1 k2 h12
  induction k2, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (safeSync_round_step run k v).1

lemma safeSync_running (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) : (node (r.stateAt k) v).stopped = false := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k a u hEv
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | stop j => exact (noStops k j u hEv).elim
        | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
        | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact ih
        | send e pkt =>
          cases pkt with
          | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact ih
          | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact ih
        | receive e pkt =>
          cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih)
        | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact ih

/-- Indicator for whether `p.send u (run p input r' u) v` is `some _`. -/
def appBit (p : Protocol n I S M) (input : Fin n → I) (e : SyncEdge p.edge) (r' : Nat) : Nat :=
  if (p.send e.1.1 (Synchronous.run p input r' e.1.1) e.1.2).isSome then 1 else 0

/-- Per-edge application-send potential: cumulative non-`none` messages up to `round(u)` plus
`1` if `sentApp v = true` in the current round. -/
def edgeAppPot (p : Protocol n I S M) (input : Fin n → I)
    (s : Config p.edge S M) (e : SyncEdge p.edge) : Nat :=
  (∑ r' ∈ Finset.range (node s e.1.1).round, appBit p input e r') +
  (if (node s e.1.1).sentApp e.1.2 then 1 else 0)

/-- Auxiliary invariant: if `sentApp w = true`, then `p.send v (run p input (round v) v) w` is `some _`;
and if `safeEmitted (round v) = true`, then every outgoing `some` edge has `sentApp w = true`. -/
private lemma sentApp_iff_some_inv (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k : Nat) (v w : Fin n) :
    ((node (r.stateAt k) v).sentApp w = true →
      p.edge v w = true ∧ (p.send v (Synchronous.run p input (node (r.stateAt k) v).round v) w).isSome = true) ∧
    ((node (r.stateAt k) v).safeEmitted (node (r.stateAt k) v).round = true →
      p.edge v w = true →
      (p.send v (Synchronous.run p input (node (r.stateAt k) v).round v) w).isSome = true →
      (node (r.stateAt k) v).sentApp w = true) ∧
    (∀ r', (node (r.stateAt k) v).round < r' → (node (r.stateAt k) v).safeEmitted r' = false) := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0
    simp [h0, initialLocal]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      rcases ih with ⟨hSOnly, hSafeSent, hFutureSafe⟩
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ⟨hSOnly, hSafeSent, hFutureSafe⟩
      · have hLoc := step_node_local hStep hAct
        have hStV := safeSync_state_eq_synchronous run ctrlSound k v
        cases a with
        | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ⟨hSOnly, hSafeSent, hFutureSafe⟩
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ⟨hSOnly, hSafeSent, hFutureSafe⟩
        | receive e pkt =>
          cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ⟨hSOnly, hSafeSent, hFutureSafe⟩)
        | send e pkt =>
          cases pkt with
          | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact ⟨hSOnly, hSafeSent, hFutureSafe⟩
          | app r0 m0 =>
            rcases hLoc with ⟨hSrc, _, _, _, hSendEq, hEq⟩; rw [hEq]; dsimp only
            refine ⟨?_, ?_, hFutureSafe⟩
            · intro hT
              by_cases hw : w = e.1.2
              · subst hw; rw [← hSrc]; exact ⟨e.2, by rw [hSrc, ← hStV, hSendEq]; rfl⟩
              · simp [Function.update_of_ne hw] at hT; exact hSOnly hT
            · intro hSafe hE hSome
              by_cases hw : w = e.1.2
              · subst hw; simp
              · simp [Function.update_of_ne hw, hSafeSent hSafe hE hSome]
        | respond j r0 =>
          rcases hLoc with ⟨_, hREq, hLocSafe, hEq⟩; rw [hEq]; dsimp only
          refine ⟨hSOnly, ?_, ?_⟩
          · intro _ hE hSome
            have hSome' : (p.send v (node (r.stateAt k) v).state w).isSome = true := by
              rw [hStV]; exact hSome
            exact (hLocSafe.2.2 w hE hSome').1
          · intro r' hLt
            have hNe : r' ≠ r0 := by omega
            simp [Function.update_of_ne hNe, hFutureSafe r' hLt]
        | internal j d =>
          cases d
          rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; unfold advanceState; dsimp only
          refine ⟨?_, ?_, ?_⟩
          · intro h; cases h
          · intro hSafe
            have hF := hFutureSafe ((node (r.stateAt k) v).round + 1) (Nat.lt_succ_self _)
            rw [hF] at hSafe; cases hSafe
          · intro r' hLt
            exact hFutureSafe r' (Nat.lt_of_succ_lt hLt)

/-- Exact `.app` send accounting: `appSends r k = ∑ e, edgeAppPot p input (r.stateAt k) e`. -/
theorem safeSync_app_sends_eq_sum (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k : Nat) :
    appSends r k = ∑ e : SyncEdge p.edge, edgeAppPot p input (r.stateAt k) e := by
  induction k with
  | zero =>
    simp only [appSends]; symm; apply Finset.sum_eq_zero; intro e _
    have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
    simp [edgeAppPot, h0, initialLocal]
  | succ k ih =>
    simp only [appSends]
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq]; simp [ih]
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      cases a with
      | invoke j r0 =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.invoke j r0 : Act p.edge M) = .absent
          · simp [edgeAppPot, step_node_other hStep hAct]
          · rcases step_node_local hStep hAct with ⟨_, hEq⟩; simp [edgeAppPot, hEq]
        simp [ih, hEqSum]
      | respond j r0 =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.respond j r0 : Act p.edge M) = .absent
          · simp [edgeAppPot, step_node_other hStep hAct]
          · rcases step_node_local hStep hAct with ⟨_, _, _, hEq⟩; simp [edgeAppPot, hEq]
        simp [ih, hEqSum]
      | stop j =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.stop j : Act p.edge M) = .absent
          · simp [edgeAppPot, step_node_other hStep hAct]
          · rcases step_node_local hStep hAct with ⟨_, hEq⟩; simp [edgeAppPot, hEq]
        simp [ih, hEqSum]
      | receive e' pkt' =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.receive e' pkt' : Act p.edge M) = .absent
          · simp [edgeAppPot, step_node_other hStep hAct]
          · cases pkt' <;> (rcases step_node_local hStep hAct with ⟨_, hEq⟩; simp [edgeAppPot, hEq])
        simp [ih, hEqSum]
      | internal j d =>
        cases d
        have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.internal j () : Act p.edge M) = .absent
          · simp [edgeAppPot, step_node_other hStep hAct]
          · rcases step_node_local hStep hAct with ⟨_, _, hSafe, _, hEq⟩
            have hInv := sentApp_iff_some_inv run ctrlSound k e.1.1 e.1.2
            unfold edgeAppPot; rw [hEq]; unfold advanceState; dsimp only
            rw [Finset.sum_range_succ]; simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
            unfold appBit
            cases hS : (p.send e.1.1 (Synchronous.run p input (node (r.stateAt k) e.1.1).round e.1.1) e.1.2).isSome with
            | true =>
              have hST := hInv.2.1 hSafe e.2 hS
              simp [hST]
            | false =>
              have hSF : (node (r.stateAt k) e.1.1).sentApp e.1.2 = false := by
                cases hA : (node (r.stateAt k) e.1.1).sentApp e.1.2 with
                | false => rfl
                | true => have hT := (hInv.1 hA).2; rw [hS] at hT; cases hT
              simp [hSF]
        simp [ih, hEqSum]
      | send e0 pkt =>
        cases pkt with
        | ack r0 =>
          have hEqSum : ∀ e : SyncEdge p.edge, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
            intro e
            by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.send e0 (.ack r0) : Act p.edge M) = .absent
            · simp [edgeAppPot, step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, _, _, hEq⟩; simp [edgeAppPot, hEq]
          simp [ih, hEqSum]
        | app r0 m0 =>
          have hLoc0 := step_node_local hStep (v := e0.1.1)
            (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          rcases hLoc0 with ⟨_, _, _, hSF, _, hEq0⟩
          have hEqSum : ∑ e : SyncEdge p.edge, edgeAppPot p input u e =
              (∑ e : SyncEdge p.edge, edgeAppPot p input (r.stateAt k) e) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
            have hAt0 : edgeAppPot p input u e0 = edgeAppPot p input (r.stateAt k) e0 + 1 := by
              simp [edgeAppPot, hEq0, hSF]
            have hRest : ∀ e ∈ Finset.univ.erase e0, edgeAppPot p input u e = edgeAppPot p input (r.stateAt k) e := by
              intro e he
              have hNe : e ≠ e0 := (Finset.mem_erase.mp he).1
              by_cases hSrc : e.1.1 = e0.1.1
              · have hTgtNe : e.1.2 ≠ e0.1.2 := by
                  intro hT; apply hNe; apply Subtype.ext; exact Prod.ext hSrc hT
                unfold edgeAppPot; rw [hSrc, hEq0]; simp [Function.update_of_ne hTgtNe]
              · have hAbs : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.send e0 (.app r0 m0) : Act p.edge M) = .absent := by
                  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hSrc]
                simp [edgeAppPot, step_node_other hStep hAbs]
            rw [hAt0, Finset.sum_congr rfl hRest]; ring
          rw [ih, hEqSum]

/-- Connects `∑ e : SyncEdge p.edge, appBit p input e r'` to `Synchronous.roundMessages`. -/
lemma sum_appBit_eq_roundMessages (p : Protocol n I S M) (input : Fin n → I) (r' : Nat) :
    ∑ e : SyncEdge p.edge, appBit p input e r' =
    Synchronous.roundMessages p (Synchronous.run p input r') := by
  have hCard : ∀ (f : Fin n × Fin n → Bool),
      ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))) |>.filter f).length =
      ∑ uv : Fin n × Fin n, if f uv then 1 else 0 := by
    intro f
    have hNodup : ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun u _ => (List.nodup_finRange n).map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
      apply (List.nodup_finRange n).imp
      intro u1 u2 hne x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, hEq⟩
      exact hne (Prod.mk.inj hEq).1.symm
    have hAll : ∀ uv : Fin n × Fin n,
        uv ∈ (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))) := by
      intro ⟨u, v⟩
      simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
    have hToFinset : ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).toFinset = Finset.univ := by
      ext uv; simp [hAll uv]
    rw [← List.toFinset_card_of_nodup (hNodup.filter f)]
    have hFilt : (((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))).filter f).toFinset =
        Finset.univ.filter (fun uv => f uv = true) := by
      ext uv; simp [hAll uv]
    rw [hFilt, Finset.card_eq_sum_ones, ← Finset.sum_filter]
  unfold Synchronous.roundMessages Synchronous.occupied
  rw [hCard]
  have hSplit : ∑ uv : Fin n × Fin n, (if (Synchronous.delivery p (Synchronous.run p input r') uv.1 uv.2).isSome then 1 else 0) =
      ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n => p.edge uv.1 uv.2 = true),
        if (p.send uv.1 (Synchronous.run p input r' uv.1) uv.2).isSome then 1 else 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun uv : Fin n × Fin n => p.edge uv.1 uv.2 = true)]
    have hZero : ∑ uv ∈ Finset.univ.filter (fun uv : Fin n × Fin n => ¬p.edge uv.1 uv.2 = true),
        (if (Synchronous.delivery p (Synchronous.run p input r') uv.1 uv.2).isSome then 1 else 0) = 0 := by
      apply Finset.sum_eq_zero; intro uv huv
      have hF : p.edge uv.1 uv.2 = false := Bool.eq_false_iff.mpr (Finset.mem_filter.mp huv).2
      simp [Synchronous.delivery, hF]
    rw [hZero, add_zero]
    apply Finset.sum_congr rfl; intro uv huv
    have hT : p.edge uv.1 uv.2 = true := (Finset.mem_filter.mp huv).2
    simp [Synchronous.delivery, hT]
  rw [hSplit]
  symm
  refine Finset.sum_bij (fun uv huv => ⟨uv, (Finset.mem_filter.mp huv).2⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro _ _ _ _ h; exact congrArg Subtype.val h
  · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
  · intro _ _; rfl

/-- Connects cumulative `appBit` sum over `Finset.range R` to `Synchronous.messages p input R`. -/
lemma sum_range_appBit_eq_messages (p : Protocol n I S M) (input : Fin n → I) (R : Nat) :
    ∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range R, appBit p input e r' =
    Synchronous.messages p input R := by
  induction R with
  | zero => simp [Synchronous.messages]
  | succ R ih =>
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, ih, Synchronous.messages,
      sum_appBit_eq_roundMessages]

/-- **Exact `.app` Message Upper Bound**: if every node is at round `≤ R` (with no round-`R` sends yet),
`appSends r k ≤ Synchronous.messages p input R`. -/
theorem safeSync_app_sends_le_messages (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round ≤ R ∧
      ((node (r.stateAt k) v).round = R → ∀ w, (node (r.stateAt k) v).sentApp w = false)) :
    appSends r k ≤ Synchronous.messages p input R := by
  rw [safeSync_app_sends_eq_sum run ctrlSound k, ← sum_range_appBit_eq_messages p input R]
  apply Finset.sum_le_sum
  intro e _
  unfold edgeAppPot
  have ⟨hLe, hEq⟩ := hR e.1.1
  by_cases hE : (node (r.stateAt k) e.1.1).round = R
  · rw [hE, hEq hE e.1.2]; simp
  · have hLt : (node (r.stateAt k) e.1.1).round + 1 ≤ R := by omega
    have hSub := Finset.sum_le_sum_of_subset (f := appBit p input e) (Finset.range_mono hLt)
    rw [Finset.sum_range_succ] at hSub
    have hInv := (sentApp_iff_some_inv run ctrlSound k e.1.1 e.1.2).1
    have hBit : (if (node (r.stateAt k) e.1.1).sentApp e.1.2 then 1 else 0) ≤
        appBit p input e (node (r.stateAt k) e.1.1).round := by
      cases hS : (node (r.stateAt k) e.1.1).sentApp e.1.2 with
      | false => simp
      | true => simp [appBit, (hInv hS).2]
    omega

/-- **Exact `.app` Message Equality at Global Round `R`**: zero dummy messages! -/
theorem safeSync_app_sends_eq_messages (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round = R ∧ ∀ w, (node (r.stateAt k) v).sentApp w = false) :
    appSends r k = Synchronous.messages p input R := by
  rw [safeSync_app_sends_eq_sum run ctrlSound k, ← sum_range_appBit_eq_messages p input R]
  apply Finset.sum_congr rfl
  intro e _
  simp [edgeAppPot, (hR e.1.1).1, (hR e.1.1).2]

/-- Predicate selecting `.app` packets in transit. -/
def isAppPacket {M : Type} : SafePacket M → Bool
  | .app _ _ => true
  | .ack _ => false

/-- Conservation of `.app` and `.ack` tokens: every `.ack` sent was triggered by a distinct
previously-sent `.app` packet, so `ackSends r k ≤ appSends r k` at EVERY step `k`! -/
theorem safeSync_ack_sends_le_app_sends (run : r.IsExecution (network p input))
    (hSymm : ∀ u v, p.edge u v = p.edge v u) (k : Nat) :
    ackSends r k ≤ appSends r k := by
  -- Stronger invariant: `ackSends r k + appInTransit(k) + pendingAckCount(k) ≤ appSends r k`
  -- where we sum `pendingAck r' u` over `r' ∈ Finset.range (k + 1)` (since every `pendingAck r' u = true` has `r' < k`!).
  have hBound : ∀ t,
      (∀ v, (node (r.stateAt t) v).round ≤ t) ∧
      (∀ (e : SyncEdge p.edge) (r' : Nat) (m : M), SafePacket.app r' m ∈ transit (r.stateAt t) e → r' < t) ∧
      (∀ v r' u, (node (r.stateAt t) v).pendingAck r' u = true → p.edge u v = true ∧ r' < t) ∧
      ackSends r t +
        (∑ e : SyncEdge p.edge, ((transit (r.stateAt t) e).filter isAppPacket).length) +
        (∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range t, if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) ≤
        appSends r t := by
    intro t
    induction t with
    | zero =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro v; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal]
      · intro e r' m hm; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hm; cases hm
      · intro v r' u hp; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal] at hp
      · have hTr0 : ∀ e : SyncEdge p.edge, transit (r.stateAt 0) e = [] := fun e => run.1 (.inr e)
        simp [ackSends, appSends, hTr0]
    | succ t ih =>
      rcases ih with ⟨hRnd, hAppLt, hPendLt, hCons⟩
      -- Extending `Finset.range t` to `Finset.range (t + 1)` at state `t` adds `0` because `pendingAck t _ = false`:
      have hExt : ∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range (t + 1),
            (if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) =
          ∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range t,
            (if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) := by
        apply Finset.sum_congr rfl; intro e _
        rw [Finset.sum_range_succ]
        have hF : (node (r.stateAt t) e.1.2).pendingAck t e.1.1 = false := by
          cases hP : (node (r.stateAt t) e.1.2).pendingAck t e.1.1 with
          | false => rfl
          | true => have := (hPendLt _ _ _ hP).2; omega
        simp [hF]
      cases hEv : r.events.get? t with
      | none =>
        have hEq : r.stateAt (t + 1) = r.stateAt t := by simp [Path.stateAt, hEv]
        rw [hEq]
        refine ⟨fun v => Nat.le_succ_of_le (hRnd v),
          fun e r' m hm => Nat.lt_succ_of_lt (hAppLt e r' m hm),
          fun v r' u hp => ⟨(hPendLt v r' u hp).1, Nat.lt_succ_of_lt (hPendLt v r' u hp).2⟩, ?_⟩
        simp only [ackSends, appSends, hEv, add_zero, hExt]; exact hCons
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t a u hEv
        rw [hPost]
        have hRndNext : ∀ v, (node u v).round ≤ t + 1 := by
          intro v; have hS := (safeSync_round_step run t v).2; rw [hPost] at hS; have := hRnd v; omega
        cases a with
        | invoke j r0 =>
          have hTrEq : ∀ e, transit u e = transit (r.stateAt t) e :=
            fun e => step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)
          have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
            intro v r' w
            by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.invoke j r0 : Act p.edge M) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hEq⟩; rw [hEq]
          refine ⟨hRndNext,
            fun e r' m hm => by rw [hTrEq] at hm; exact Nat.lt_succ_of_lt (hAppLt e r' m hm),
            fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
          simp only [ackSends, appSends, hEv, add_zero, hTrEq, hPendEq, hExt]; exact hCons
        | respond j r0 =>
          have hTrEq : ∀ e, transit u e = transit (r.stateAt t) e :=
            fun e => step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)
          have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
            intro v r' w
            by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.respond j r0 : Act p.edge M) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, _, _, hEq⟩; rw [hEq]
          refine ⟨hRndNext,
            fun e r' m hm => by rw [hTrEq] at hm; exact Nat.lt_succ_of_lt (hAppLt e r' m hm),
            fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
          simp only [ackSends, appSends, hEv, add_zero, hTrEq, hPendEq, hExt]; exact hCons
        | stop j =>
          have hTrEq : ∀ e, transit u e = transit (r.stateAt t) e :=
            fun e => step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)
          have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
            intro v r' w
            by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.stop j : Act p.edge M) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hEq⟩; rw [hEq]
          refine ⟨hRndNext,
            fun e r' m hm => by rw [hTrEq] at hm; exact Nat.lt_succ_of_lt (hAppLt e r' m hm),
            fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
          simp only [ackSends, appSends, hEv, add_zero, hTrEq, hPendEq, hExt]; exact hCons
        | internal j d =>
          cases d
          have hTrEq : ∀ e, transit u e = transit (r.stateAt t) e :=
            fun e => step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)
          have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
            intro v r' w
            by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.internal j () : Act p.edge M) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, _, _, _, hEq⟩; rw [hEq]; rfl
          refine ⟨hRndNext,
            fun e r' m hm => by rw [hTrEq] at hm; exact Nat.lt_succ_of_lt (hAppLt e r' m hm),
            fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
          simp only [ackSends, appSends, hEv, add_zero, hTrEq, hPendEq, hExt]; exact hCons
        | send e0 pkt =>
          cases pkt with
          | app r0 m0 =>
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, _, hREq, _, _, _⟩
            have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
              intro v r' w
              by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.send e0 (.app r0 m0) : Act p.edge M) = .absent
              · rw [step_node_other hStep hAct]
              · rcases step_node_local hStep hAct with ⟨_, _, _, _, _, hEq⟩; rw [hEq]
            refine ⟨hRndNext, ?_, fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
            · intro e r' m hm
              by_cases hEE : e = e0
              · subst hEE; rw [step_transit_send_self hStep] at hm
                rcases List.mem_append.mp hm with hO | hN
                · exact Nat.lt_succ_of_lt (hAppLt e r' m hO)
                · simp only [List.mem_singleton] at hN; cases hN; have := hRnd e.1.1; omega
              · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
                exact Nat.lt_succ_of_lt (hAppLt e r' m hm)
            · have hTrSum : ∑ e : SyncEdge p.edge, ((transit u e).filter isAppPacket).length =
                  (∑ e : SyncEdge p.edge, ((transit (r.stateAt t) e).filter isAppPacket).length) + 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
                have hAt0 : ((transit u e0).filter isAppPacket).length =
                    ((transit (r.stateAt t) e0).filter isAppPacket).length + 1 := by
                  rw [step_transit_send_self hStep, List.filter_append, List.length_append]
                  rfl
                have hRest : ∀ e ∈ Finset.univ.erase e0,
                    ((transit u e).filter isAppPacket).length =
                    ((transit (r.stateAt t) e).filter isAppPacket).length := by
                  intro e he
                  have hne := (Finset.mem_erase.mp he).1
                  rw [step_transit_other hStep (fun _ => ⟨fun h => hne (by cases h; rfl), by simp⟩)]
                rw [hAt0, Finset.sum_congr rfl hRest]; ring
              simp only [ackSends, appSends, hEv, add_zero, hTrSum, hPendEq, hExt]; omega
          | ack r0 =>
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, _, hPendTrue, hEq0⟩
            have hTrLen : ∀ e : SyncEdge p.edge,
                ((transit u e).filter isAppPacket).length =
                ((transit (r.stateAt t) e).filter isAppPacket).length := by
              intro e
              by_cases hEE : e = e0
              · subst hEE; rw [step_transit_send_self hStep, List.filter_append]; simp [isAppPacket]
              · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)]
            let eRev : SyncEdge p.edge := ⟨(e0.1.2, e0.1.1), by rw [hSymm]; exact e0.2⟩
            have hR0Lt : r0 < t := (hPendLt e0.1.1 r0 e0.1.2 hPendTrue).2
            refine ⟨hRndNext, ?_, ?_, ?_⟩
            · intro e r' m hm
              by_cases hEE : e = e0
              · subst hEE; rw [step_transit_send_self hStep] at hm
                rcases List.mem_append.mp hm with hO | hN
                · exact Nat.lt_succ_of_lt (hAppLt e r' m hO)
                · simp only [List.mem_singleton] at hN; cases hN
              · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by cases h; rfl), by simp⟩)] at hm
                exact Nat.lt_succ_of_lt (hAppLt e r' m hm)
            · intro v r' w hp
              by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.send e0 (.ack r0) : Act p.edge M) = .absent
              · rw [step_node_other hStep hAct] at hp
                exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩
              · rcases step_node_local hStep hAct with ⟨_, _, _, hEqV⟩
                rw [hEqV] at hp; dsimp only at hp
                split_ifs at hp
                exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩
            · have hPendDrop :
                  (∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range (t + 1),
                    if (node u e.1.2).pendingAck r' e.1.1 then 1 else 0) + 1 =
                  ∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range (t + 1),
                    if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ eRev),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ eRev)]
                have hAtRev :
                    (∑ r' ∈ Finset.range (t + 1), if (node u eRev.1.2).pendingAck r' eRev.1.1 then 1 else 0) + 1 =
                    ∑ r' ∈ Finset.range (t + 1), if (node (r.stateAt t) eRev.1.2).pendingAck r' eRev.1.1 then 1 else 0 := by
                  have hMem : r0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
                  rw [← Finset.add_sum_erase _ _ hMem, ← Finset.add_sum_erase _ _ hMem]
                  have hAtR0 : (if (node u eRev.1.2).pendingAck r0 eRev.1.1 then 1 else 0) + 1 =
                      (if (node (r.stateAt t) eRev.1.2).pendingAck r0 eRev.1.1 then 1 else 0) := by
                    change (if (node u e0.1.1).pendingAck r0 e0.1.2 then 1 else 0) + 1 =
                      (if (node (r.stateAt t) e0.1.1).pendingAck r0 e0.1.2 then 1 else 0)
                    rw [hEq0]; simp [hPendTrue]
                  have hRestR : ∀ r' ∈ (Finset.range (t + 1)).erase r0,
                      (if (node u eRev.1.2).pendingAck r' eRev.1.1 then 1 else 0) =
                      (if (node (r.stateAt t) eRev.1.2).pendingAck r' eRev.1.1 then 1 else 0) := by
                    intro r' hr'
                    have hne : r' ≠ r0 := (Finset.mem_erase.mp hr').1
                    change (if (node u e0.1.1).pendingAck r' e0.1.2 then 1 else 0) =
                      (if (node (r.stateAt t) e0.1.1).pendingAck r' e0.1.2 then 1 else 0)
                    rw [hEq0]; simp [hne]
                  rw [Finset.sum_congr rfl hRestR]; omega
                have hRestE : ∀ e ∈ Finset.univ.erase eRev,
                    (∑ r' ∈ Finset.range (t + 1), if (node u e.1.2).pendingAck r' e.1.1 then 1 else 0) =
                    (∑ r' ∈ Finset.range (t + 1), if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) := by
                  intro e he
                  have hne := (Finset.mem_erase.mp he).1
                  apply Finset.sum_congr rfl; intro r' _
                  by_cases hTgt : e.1.2 = e0.1.1
                  · have hSrcNe : e.1.1 ≠ e0.1.2 := by
                      intro hS; apply hne; apply Subtype.ext; exact Prod.ext hS hTgt
                    rw [hTgt, hEq0]; simp [hSrcNe]
                  · have hAbs : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.send e0 (.ack r0) : Act p.edge M) = .absent := by
                      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hTgt]
                    rw [step_node_other hStep hAbs]
                rw [Finset.sum_congr rfl hRestE]; omega
              simp only [ackSends, appSends, hEv, add_zero, hTrLen]
              omega
        | receive e0 pkt =>
          cases pkt with
          | ack r0 =>
            have hTrLen : ∀ e : SyncEdge p.edge,
                ((transit u e).filter isAppPacket).length =
                ((transit (r.stateAt t) e).filter isAppPacket).length := by
              intro e
              by_cases hEE : e = e0
              · subst hEE; have hPop := step_transit_receive_self hStep; rw [hPop]; simp [isAppPacket]
              · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)]
            have hPendEq : ∀ v r' w, (node u v).pendingAck r' w = (node (r.stateAt t) v).pendingAck r' w := by
              intro v r' w
              by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.receive e0 (.ack r0) : Act p.edge M) = .absent
              · rw [step_node_other hStep hAct]
              · rcases step_node_local hStep hAct with ⟨_, hEq⟩; rw [hEq]
            refine ⟨hRndNext, ?_, fun v r' w hp => by rw [hPendEq] at hp; exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩, ?_⟩
            · intro e r' m hm
              by_cases hEE : e = e0
              · subst hEE; have hPop := step_transit_receive_self hStep
                exact Nat.lt_succ_of_lt (hAppLt e r' m (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
              · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
                exact Nat.lt_succ_of_lt (hAppLt e r' m hm)
            · simp only [ackSends, appSends, hEv, add_zero, hTrLen, hPendEq, hExt]; exact hCons
          | app r0 m0 =>
            have hPop := step_transit_receive_self hStep
            have hInTr : SafePacket.app r0 m0 ∈ transit (r.stateAt t) e0 := by rw [hPop]; exact List.mem_cons_self ..
            have hR0Lt : r0 < t := hAppLt e0 r0 m0 hInTr
            have hLoc0 := step_node_local hStep (v := e0.1.2)
              (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
            rcases hLoc0 with ⟨_, hEq0⟩
            refine ⟨hRndNext, ?_, ?_, ?_⟩
            · intro e r' m hm
              by_cases hEE : e = e0
              · subst hEE
                exact Nat.lt_succ_of_lt (hAppLt e r' m (by rw [hPop]; exact List.mem_cons_of_mem _ hm))
              · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by cases h; rfl)⟩)] at hm
                exact Nat.lt_succ_of_lt (hAppLt e r' m hm)
            · intro v r' w hp
              by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) (.receive e0 (.app r0 m0) : Act p.edge M) = .absent
              · rw [step_node_other hStep hAct] at hp
                exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩
              · rcases step_node_local hStep hAct with ⟨hVT, hEqV⟩
                rw [hEqV] at hp; dsimp only at hp
                split_ifs at hp with hM
                · rcases hM with ⟨rfl, rfl⟩; rw [← hVT]; exact ⟨e0.2, Nat.lt_succ_of_lt hR0Lt⟩
                · exact ⟨(hPendLt v r' w hp).1, Nat.lt_succ_of_lt (hPendLt v r' w hp).2⟩
            · have hTrDrop :
                  (∑ e : SyncEdge p.edge, ((transit u e).filter isAppPacket).length) + 1 =
                  ∑ e : SyncEdge p.edge, ((transit (r.stateAt t) e).filter isAppPacket).length := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
                have hAt0 : ((transit u e0).filter isAppPacket).length + 1 =
                    ((transit (r.stateAt t) e0).filter isAppPacket).length := by
                  rw [hPop, List.filter_cons_of_pos (by rfl), List.length_cons]
                have hRest : ∀ e ∈ Finset.univ.erase e0,
                    ((transit u e).filter isAppPacket).length =
                    ((transit (r.stateAt t) e).filter isAppPacket).length := by
                  intro e he
                  have hne := (Finset.mem_erase.mp he).1
                  rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hne (by cases h; rfl)⟩)]
                rw [Finset.sum_congr rfl hRest]; omega
              have hPendRise :
                  ∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range (t + 1),
                    (if (node u e.1.2).pendingAck r' e.1.1 then 1 else 0) ≤
                  (∑ e : SyncEdge p.edge, ∑ r' ∈ Finset.range (t + 1),
                    if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                    ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
                have hAt0 :
                    ∑ r' ∈ Finset.range (t + 1), (if (node u e0.1.2).pendingAck r' e0.1.1 then 1 else 0) ≤
                    (∑ r' ∈ Finset.range (t + 1), if (node (r.stateAt t) e0.1.2).pendingAck r' e0.1.1 then 1 else 0) + 1 := by
                  have hMem : r0 ∈ Finset.range (t + 1) := Finset.mem_range.mpr (by omega)
                  rw [← Finset.add_sum_erase _ _ hMem, ← Finset.add_sum_erase _ _ hMem]
                  have hAtR0 : (if (node u e0.1.2).pendingAck r0 e0.1.1 then 1 else 0) ≤
                      (if (node (r.stateAt t) e0.1.2).pendingAck r0 e0.1.1 then 1 else 0) + 1 := by
                    rw [hEq0]; simp
                  have hRestR : ∀ r' ∈ (Finset.range (t + 1)).erase r0,
                      (if (node u e0.1.2).pendingAck r' e0.1.1 then 1 else 0) =
                      (if (node (r.stateAt t) e0.1.2).pendingAck r' e0.1.1 then 1 else 0) := by
                    intro r' hr'
                    have hne := (Finset.mem_erase.mp hr').1
                    rw [hEq0]; simp [hne]
                  rw [Finset.sum_congr rfl hRestR]; omega
                have hRestE : ∀ e ∈ Finset.univ.erase e0,
                    (∑ r' ∈ Finset.range (t + 1), if (node u e.1.2).pendingAck r' e.1.1 then 1 else 0) =
                    (∑ r' ∈ Finset.range (t + 1), if (node (r.stateAt t) e.1.2).pendingAck r' e.1.1 then 1 else 0) := by
                  intro e he
                  have hne := (Finset.mem_erase.mp he).1
                  apply Finset.sum_congr rfl; intro r' _
                  by_cases hTgt : e.1.2 = e0.1.2
                  · have hSrcNe : e.1.1 ≠ e0.1.1 := by
                      intro hS; apply hne; apply Subtype.ext; exact Prod.ext hS hTgt
                    rw [hTgt, hEq0]; simp [hSrcNe]
                  · have hAbs : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.receive e0 (.app r0 m0) : Act p.edge M) = .absent := by
                      simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hTgt]
                    rw [step_node_other hStep hAbs]
                rw [Finset.sum_congr rfl hRestE]; omega
              simp only [ackSends, appSends, hEv, add_zero]
              omega
  have hFinal := (hBound k).2.2.2
  omega

/-- **§16.3.4 Total Application + Ack Message Bound (`≤ 2 * Synchronous.messages`)**:
across `R` completed rounds, `SafeSync` sends at most `2 * Synchronous.messages p input R`
application + acknowledgement messages (zero dummy messages!). -/
theorem safeSync_total_sends_le_two_mul_messages (run : r.IsExecution (network p input))
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (ctrlSound : SafeControllerSound r) (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round ≤ R ∧
      ((node (r.stateAt k) v).round = R → ∀ w, (node (r.stateAt k) v).sentApp w = false)) :
    appSends r k + ackSends r k ≤ 2 * Synchronous.messages p input R := by
  have hApp := safeSync_app_sends_le_messages run ctrlSound k R hR
  have hAck := safeSync_ack_sends_le_app_sends run hSymm k
  omega

end SafetyAndMessages

section LivenessAndTime

variable {n : Nat} {I S M : Type} {p : Protocol n I S M} {input : Fin n → I}
variable {r : Path (Config p.edge S M) (Act p.edge M)}

private lemma safeEmitted_mono (run : r.IsExecution (network p input))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v : Fin n) (r' : Nat)
    (h : (node (r.stateAt k1) v).safeEmitted r' = true) :
    (node (r.stateAt k2) v).safeEmitted r' = true := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]; exact safeEmitted_preserved_step (run.2 k a u hEv) v r' ih

private lemma goReceived_mono (run : r.IsExecution (network p input))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v : Fin n) (r' : Nat)
    (h : (node (r.stateAt k1) v).goReceived r' = true) :
    (node (r.stateAt k2) v).goReceived r' = true := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]; exact goReceived_preserved_step (run.2 k a u hEv) v r' ih

private lemma acked_mono (run : r.IsExecution (network p input))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v w : Fin n) (r' : Nat)
    (h : (node (r.stateAt k1) v).acked r' w = true) :
    (node (r.stateAt k2) v).acked r' w = true := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k a u hEv
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
        | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact ih
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
        | internal _ d => cases d; rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact ih
        | send e pkt =>
          cases pkt with
          | app _ _ => rcases hLoc with ⟨_, _, _, _, _, hEq⟩; rw [hEq]; exact ih
          | ack _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq]; exact ih
        | receive e pkt =>
          cases pkt with
          | app _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
          | ack r0 =>
            rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only
            split_ifs
            · rfl
            · exact ih

private lemma appSend_task_enabled [Nonempty M] (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (e : SyncEdge p.edge) (msg : M)
    (hNotSent : (node (r.stateAt k) e.1.1).sentApp e.1.2 = false)
    (hSend : p.send e.1.1 (node (r.stateAt k) e.1.1).state e.1.2 = some msg) :
    (tasks p input).Enabled ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl e.1.1) (.inl ⟨e, rfl⟩)).mpr ?_
  exact ⟨.send e (.app (node s e.1.1).round msg),
    { node s e.1.1 with sentApp := Function.update (node s e.1.1).sentApp e.1.2 true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, safeSync_running run noStops k e.1.1, rfl, hNotSent, hSend, rfl⟩⟩

private lemma ackSend_task_enabled [Nonempty M] (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (e : SyncEdge p.edge) (r' : Nat)
    (hPend : (node (r.stateAt k) e.1.1).pendingAck r' e.1.2 = true) :
    (tasks p input).Enabled ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl e.1.1) (.inr (.inl (⟨e, rfl⟩, r')))).mpr ?_
  exact ⟨.send e (.ack r'),
    { node s e.1.1 with
      pendingAck := fun r0 u => if r0 = r' ∧ u = e.1.2 then false else (node s e.1.1).pendingAck r0 u },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, safeSync_running run noStops k e.1.1, hPend, rfl⟩⟩

private lemma emitSafe_task_enabled [Nonempty M] (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (v : Fin n)
    (hNotSafe : (node (r.stateAt k) v).safeEmitted (node (r.stateAt k) v).round = false)
    (hAll : ∀ w, p.edge v w = true → (p.send v (node (r.stateAt k) v).state w).isSome = true →
      (node (r.stateAt k) v).sentApp w = true ∧ (node (r.stateAt k) v).acked (node (r.stateAt k) v).round w = true) :
    (tasks p input).Enabled ⟨.inl v, .inr (.inr (.inl ()))⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl v) (.inr (.inr (.inl ())))).mpr ?_
  exact ⟨.respond v (node s v).round,
    { node s v with safeEmitted := Function.update (node s v).safeEmitted (node s v).round true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, rfl, ⟨safeSync_running run noStops k v, hNotSafe, hAll⟩, rfl⟩⟩

private lemma advance_task_enabled [Nonempty M] (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (v : Fin n)
    (hSafe : (node (r.stateAt k) v).safeEmitted (node (r.stateAt k) v).round = true)
    (hGo : (node (r.stateAt k) v).goReceived (node (r.stateAt k) v).round = true) :
    (tasks p input).Enabled ⟨.inl v, .inr (.inr (.inr ()))⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl v) (.inr (.inr (.inr ())))).mpr ?_
  exact ⟨.internal v (), advanceState p v (node s v),
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, safeSync_running run noStops k v, hSafe, hGo, rfl⟩⟩

private lemma app_sent_witness (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k R : Nat) (e : SyncEdge p.edge) (msg : M)
    (hSend : p.send e.1.1 (Synchronous.run p input R e.1.1) e.1.2 = some msg)
    (hSent : R < (node (r.stateAt k) e.1.1).round ∨
      (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sentApp e.1.2 = true)) :
    ∃ j < k, ∃ u, r.events.get? j = some (.send e (.app R msg), u) := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
    rw [h0] at hSent; simp [initialLocal] at hSent
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hSent; obtain ⟨j, hj, u, hJ⟩ := ih hSent
      exact ⟨j, Nat.lt_succ_of_lt hj, u, hJ⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost] at hSent
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) a = .absent
      · rw [step_node_other hStep hAct] at hSent
        obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | invoke _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hSent; obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
        | respond _ _ => rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hSent; obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hSent; obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
        | receive _ pkt =>
          cases pkt <;> (rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hSent; obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩)
        | internal _ d =>
          cases d; rcases hLoc with ⟨_, _, hSafe, _, hEq⟩; rw [hEq] at hSent
          unfold advanceState at hSent; dsimp only at hSent
          have hPrev : R < (node (r.stateAt k) e.1.1).round ∨
              (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sentApp e.1.2 = true) := by
            rcases hSent with hLt | ⟨_, hF⟩
            · by_cases hEqR : R = (node (r.stateAt k) e.1.1).round
              · refine Or.inr ⟨hEqR, ?_⟩
                have hInv := (sentApp_iff_some_inv run ctrlSound k e.1.1 e.1.2).2.1
                exact hInv hSafe e.2 (by rw [← hEqR, hSend]; rfl)
              · exact Or.inl (by omega)
            · cases hF
          obtain ⟨j, hj, v, hJ⟩ := ih hPrev; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
        | send e' pkt =>
          cases pkt with
          | ack _ =>
            rcases hLoc with ⟨_, _, _, hEq⟩; rw [hEq] at hSent
            obtain ⟨j, hj, v, hJ⟩ := ih hSent; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩
          | app r0 m0 =>
            rcases hLoc with ⟨hSrc, _, hREq, _, hSendEq, hEq⟩; rw [hEq] at hSent; dsimp only at hSent
            by_cases hNew : e' = e ∧ R = (node (r.stateAt k) e.1.1).round
            · rcases hNew with ⟨rfl, rfl⟩
              have hSt := safeSync_state_eq_synchronous run ctrlSound k e'.1.1
              rw [hSt] at hSendEq; rw [hSend] at hSendEq
              have hEqM : m0 = msg := (Option.some.inj hSendEq).symm
              subst hEqM; rw [hREq] at hEv
              exact ⟨k, Nat.lt_succ_self k, u, hEv⟩
            · have hPrev : R < (node (r.stateAt k) e.1.1).round ∨
                  (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sentApp e.1.2 = true) := by
                rcases hSent with hLt | ⟨hEqR, hT⟩
                · exact Or.inl hLt
                · refine Or.inr ⟨hEqR, ?_⟩
                  have hTgtNe : e.1.2 ≠ e'.1.2 := by
                    intro hTgt; apply hNew
                    exact ⟨Subtype.ext (Prod.ext hSrc hTgt.symm), hEqR⟩
                  simpa [Function.update_of_ne hTgtNe] using hT
              obtain ⟨j, hj, v, hJ⟩ := ih hPrev; exact ⟨j, Nat.lt_succ_of_lt hj, v, hJ⟩

/-- **§16.3.4 Weak-Fairness Liveness**: every node reaches every round `R` under any
`SafeControllerSound` + `SafeControllerLive` controller in a stop-free weakly fair execution. -/
theorem safeSync_all_rounds_reached [Nonempty M] (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (fair : r.IsFairExecution (tasks p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r) (ctrlLive : SafeControllerLive r)
    (R : Nat) (v : Fin n) :
    ∃ k, (node (r.stateAt k) v).round = R := by
  have hGe : ∀ R' : Nat, ∀ w : Fin n, ∃ k, R' ≤ (node (r.stateAt k) w).round := by
    intro R'
    induction R' with
    | zero => intro w; exact ⟨0, Nat.zero_le _⟩
    | succ R' ih =>
      -- Step 1: every node `v` eventually emits `safe(v, R')`!
      have hAllSafe : ∀ v : Fin n, ∃ k, (node (r.stateAt k) v).safeEmitted R' = true := by
        intro v
        obtain ⟨k0, hk0⟩ := ih v
        -- For every outgoing edge `e = (v, w)` with `p.send v (run R' v) w = some msg`,
        -- `v` eventually has `acked R' w = true` and `sentApp w = true` (or `round v > R'`).
        have hEdgeAcked : ∀ e : { e : SyncEdge p.edge // e.1.1 = v },
            (p.send v (Synchronous.run p input R' v) e.1.1.2).isSome = true →
            ∃ k, (node (r.stateAt k) v).acked R' e.1.1.2 = true ∧
              (R' < (node (r.stateAt k) v).round ∨
                (R' = (node (r.stateAt k) v).round ∧ (node (r.stateAt k) v).sentApp e.1.1.2 = true)) := by
          intro ⟨e, hSrc⟩ hSome
          cases hSM : p.send v (Synchronous.run p input R' v) e.1.2 with
          | none => simp [hSM] at hSome
          | some msg =>
            -- First ensure `.app R' msg` is sent on `e`:
            have hSentBy : ∃ k1 ≥ k0,
                R' < (node (r.stateAt k1) v).round ∨
                (R' = (node (r.stateAt k1) v).round ∧ (node (r.stateAt k1) v).sentApp e.1.2 = true) := by
              by_cases hAlr : R' < (node (r.stateAt k0) v).round ∨
                  (R' = (node (r.stateAt k0) v).round ∧ (node (r.stateAt k0) v).sentApp e.1.2 = true)
              · exact ⟨k0, le_rfl, hAlr⟩
              · rcases fair.2 ⟨.inl v, .inl ⟨e, hSrc⟩⟩ with hOcc | hDis
                · obtain ⟨j, hge, a, u, hEvJ, hMem⟩ := hOcc k0
                  have hMono : (node (r.stateAt k0) v).round ≤ (node (r.stateAt j) v).round :=
                    safeSync_round_mono fair.1 v hge
                  change taskOf v a = some (.inl ⟨e, hSrc⟩) at hMem
                  cases a with
                  | send e' pkt =>
                    cases pkt with
                    | app r0 m0 =>
                      simp only [taskOf] at hMem; split_ifs at hMem with hS'
                      have hEqE : e' = e := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hMem))
                      subst hEqE
                      have hLoc := step_node_local (fair.1.2 j (.send e' (.app r0 m0)) u hEvJ)
                        (v := v) (by simp [PointToPoint.role, PointToPoint.control, syncTopology, hSrc])
                      rcases hLoc with ⟨_, _, _, _, _, hEqU⟩
                      have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
                      refine ⟨j + 1, by omega, ?_⟩
                      rw [hPost, hEqU]; dsimp only
                      by_cases hGt : R' < (node (r.stateAt j) v).round
                      · exact Or.inl hGt
                      · exact Or.inr ⟨by omega, by simp⟩
                    | ack _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
                  | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
                  | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
                  | internal _ d => cases d; simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
                · obtain ⟨j, hge, hNotEn⟩ := hDis k0
                  have hMono : (node (r.stateAt k0) v).round ≤ (node (r.stateAt j) v).round :=
                    safeSync_round_mono fair.1 v hge
                  refine ⟨j, hge, ?_⟩
                  by_cases hGt : R' < (node (r.stateAt j) v).round
                  · exact Or.inl hGt
                  · refine Or.inr ⟨by omega, ?_⟩
                    cases hS : (node (r.stateAt j) v).sentApp e.1.2 with
                    | true => rfl
                    | false =>
                      have hEqR : (node (r.stateAt j) v).round = R' := by omega
                      have hSendJ : p.send e.1.1 (node (r.stateAt j) e.1.1).state e.1.2 = some msg := by
                        rw [hSrc, safeSync_state_eq_synchronous fair.1 ctrlSound j v, hEqR]; exact hSM
                      have hEn := appSend_task_enabled fair.1 noStops j e msg (by rw [hSrc]; exact hS) hSendJ
                      exact (hNotEn (by subst hSrc; exact hEn)).elim
            obtain ⟨k1, _, hSent1⟩ := hSentBy
            have hSent1' : R' < (node (r.stateAt k1) e.1.1).round ∨
                (R' = (node (r.stateAt k1) e.1.1).round ∧ (node (r.stateAt k1) e.1.1).sentApp e.1.2 = true) := by
              rw [hSrc]; exact hSent1
            obtain ⟨jS, _, uS, hEvS⟩ := app_sent_witness fair.1 ctrlSound k1 R' e msg (by rw [hSrc]; exact hSM) hSent1'
            obtain ⟨jR, _, uR, hEvR, _⟩ :=
              PointToPoint.network_send_eventually_received (endpoints p input) (processTasks p input) r e fair hEvS
            have hLocR := step_node_local (fair.1.2 jR (.receive e (.app R' msg)) uR hEvR)
              (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
            rcases hLocR with ⟨_, hEqR⟩
            have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
            have hPendR : (node (r.stateAt (jR + 1)) e.1.2).pendingAck R' v = true := by
              rw [hPostR, hEqR, hSrc]; simp
            -- Now `e.1.2` sends `.ack R'` on reverse edge `eRev = (e.1.2, v)`!
            let eRev : SyncEdge p.edge := ⟨(e.1.2, v), by rw [hSymm, ← hSrc]; exact e.2⟩
            have hAckSent : ∃ jA ≥ jR + 1, ∃ uA, r.events.get? jA = some (.send eRev (.ack R'), uA) := by
              rcases fair.2 ⟨.inl e.1.2, .inr (.inl (⟨eRev, rfl⟩, R'))⟩ with hOcc | hDis
              · obtain ⟨jA, hgeA, aA, uA, hEvA, hMemA⟩ := hOcc (jR + 1)
                change taskOf e.1.2 aA = some (.inr (.inl (⟨eRev, rfl⟩, R'))) at hMemA
                cases aA with
                | send eA pktA =>
                  cases pktA with
                  | ack rA =>
                    simp only [taskOf] at hMemA; split_ifs at hMemA with hSA
                    have hEqP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMemA))
                    have hEqE : eA = eRev := congrArg Subtype.val (Prod.mk.inj hEqP).1
                    have hEqR : rA = R' := (Prod.mk.inj hEqP).2
                    subst hEqE; subst hEqR; exact ⟨jA, hgeA, uA, hEvA⟩
                  | app _ _ => simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
                | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemA
                | respond _ _ => simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
                | internal _ d => cases d; simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
              · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis (jR + 1)
                -- `pendingAck R' v` became `false` at some step `jA ∈ [jR+1, jD)`, which MUST be `.send eRev (.ack R')`!
                have hFalseD : (node (r.stateAt jD) e.1.2).pendingAck R' v = false := by
                  cases hP : (node (r.stateAt jD) e.1.2).pendingAck R' v with
                  | false => rfl
                  | true => exact (hNotEnD (ackSend_task_enabled fair.1 noStops jD eRev R' hP)).elim
                have hFind : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) e.1.2).pendingAck R' v = false →
                    ∃ jA ≥ jR + 1, ∃ uA, r.events.get? jA = some (.send eRev (.ack R'), uA) := by
                  intro t ht hF
                  induction t, ht using Nat.le_induction with
                  | base => rw [hPendR] at hF; cases hF
                  | succ t' ht' iht =>
                    by_cases hPrev : (node (r.stateAt t') e.1.2).pendingAck R' v = false
                    · exact iht hPrev
                    · cases hEvT : r.events.get? t' with
                      | none =>
                        have hEq : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEvT]
                        rw [hEq] at hF; exact (hPrev hF).elim
                      | some evT =>
                        rcases evT with ⟨aT, uT⟩
                        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                        rw [hPT] at hF
                        have hStepT := fair.1.2 t' aT uT hEvT
                        by_cases hActT : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) aT = .absent
                        · rw [step_node_other hStepT hActT] at hF; exact (hPrev hF).elim
                        · have hLocT := step_node_local hStepT hActT
                          cases aT with
                          | invoke _ _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                          | respond _ _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                          | stop _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                          | internal _ d => cases d; rcases hLocT with ⟨_, _, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                          | receive _ pktT =>
                            cases pktT with
                            | ack _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                            | app _ _ =>
                              rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; dsimp only at hF
                              split_ifs at hF
                              exact (hPrev hF).elim
                          | send eT pktT =>
                            cases pktT with
                            | app _ _ => rcases hLocT with ⟨_, _, _, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                            | ack rT =>
                              rcases hLocT with ⟨hST, _, _, hE⟩; rw [hE] at hF; dsimp only at hF
                              split_ifs at hF with hM
                              · rcases hM with ⟨rfl, rfl⟩
                                have hEqE : eT = eRev := Subtype.ext (Prod.ext hST rfl)
                                rw [hEqE] at hEvT; exact ⟨t', ht', uT, hEvT⟩
                              · exact (hPrev hF).elim
                exact hFind jD hgeD hFalseD
            obtain ⟨jA, _, uA, hEvA⟩ := hAckSent
            obtain ⟨jRA, _, uRA, hEvRA, _⟩ :=
              PointToPoint.network_send_eventually_received (endpoints p input) (processTasks p input) r eRev fair hEvA
            have hLocRA := step_node_local (fair.1.2 jRA (.receive eRev (.ack R')) uRA hEvRA)
              (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, eRev])
            rcases hLocRA with ⟨_, hEqRA⟩
            have hPostRA : r.stateAt (jRA + 1) = uRA := by simp [Path.stateAt, hEvRA]
            have hAckedRA : (node (r.stateAt (jRA + 1)) v).acked R' e.1.2 = true := by
              rw [hPostRA, hEqRA]; simp [eRev]
            let k2 := max k1 (jRA + 1)
            refine ⟨k2, acked_mono fair.1 (le_max_right _ _) v e.1.2 R' hAckedRA, ?_⟩
            have hM : ∀ t, k1 ≤ t →
                R' < (node (r.stateAt t) v).round ∨
                (R' = (node (r.stateAt t) v).round ∧ (node (r.stateAt t) v).sentApp e.1.2 = true) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => exact hSent1
              | succ t' _ iht' =>
                cases hEvT : r.events.get? t' with
                | none => simpa [Path.stateAt, hEvT] using iht'
                | some evT =>
                  rcases evT with ⟨aT, uT⟩
                  have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                  rw [hPT]; exact sentApp_preserved (fair.1.2 t' aT uT hEvT) v e.1.2 R' iht'
            exact hM k2 (le_max_left _ _)
        -- Combine across all outgoing edges of `v`:
        classical
        let outEdge := { e : SyncEdge p.edge // e.1.1 = v }
        have hOut : ∀ e : outEdge, ∃ k,
            ((p.send v (Synchronous.run p input R' v) e.1.1.2).isSome = true →
              (node (r.stateAt k) v).acked R' e.1.1.2 = true ∧
              (R' < (node (r.stateAt k) v).round ∨
                (R' = (node (r.stateAt k) v).round ∧ (node (r.stateAt k) v).sentApp e.1.1.2 = true))) := by
          intro e
          by_cases hS : (p.send v (Synchronous.run p input R' v) e.1.1.2).isSome = true
          · obtain ⟨k, hk⟩ := hEdgeAcked e hS; exact ⟨k, fun _ => hk⟩
          · exact ⟨0, fun h => (hS h).elim⟩
        choose kE hkE using hOut
        let kAll := max k0 (Finset.univ.sup kE)
        by_cases hAlready : (node (r.stateAt kAll) v).safeEmitted R' = true
        · exact ⟨kAll, hAlready⟩
        · -- Note: if `round v > R'` at `kAll`, then `v` ALREADY emitted `safeEmitted R'` before advancing!
          have hPastSafe : ∀ t, R' < (node (r.stateAt t) v).round → (node (r.stateAt t) v).safeEmitted R' = true := by
            intro t hGt
            induction t with
            | zero =>
              have h0 := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at h0
              rw [h0] at hGt; simp [initialLocal] at hGt
            | succ t' iht =>
              cases hEvT : r.events.get? t' with
              | none => simpa [Path.stateAt, hEvT] using iht (by simpa [Path.stateAt, hEvT] using hGt)
              | some evT =>
                rcases evT with ⟨aT, uT⟩
                have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                rw [hPT] at hGt ⊢
                by_cases hPrev : R' < (node (r.stateAt t') v).round
                · exact safeEmitted_preserved_step (fair.1.2 t' aT uT hEvT) v R' (iht hPrev)
                · have hStepT := fair.1.2 t' aT uT hEvT
                  have hActT : PointToPoint.role (syncTopology p.edge) (.inl v) aT ≠ .absent := by
                    intro hA; rw [step_node_other hStepT hA] at hGt; omega
                  have hLocT := step_node_local hStepT hActT
                  cases aT with
                  | invoke _ _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
                  | respond _ _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
                  | stop _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
                  | send _ pkt =>
                    cases pkt with
                    | app _ _ => rcases hLocT with ⟨_, _, _, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
                    | ack _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
                  | receive _ pkt =>
                    cases pkt <;> (rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega)
                  | internal _ d =>
                    cases d; rcases hLocT with ⟨_, _, hSF, _, hE⟩; rw [hE] at hGt ⊢
                    unfold advanceState at hGt ⊢; dsimp only at hGt ⊢
                    have hEqR : (node (r.stateAt t') v).round = R' := by omega
                    rw [← hEqR]; exact hSF
          have hMonoK : R' ≤ (node (r.stateAt kAll) v).round :=
            hk0.trans (safeSync_round_mono fair.1 v (le_max_left _ _))
          by_cases hGt : R' < (node (r.stateAt kAll) v).round
          · exact ⟨kAll, hPastSafe kAll hGt⟩
          · -- `round v = R'` and `safeEmitted R' = false` at `kAll`; `emitSafe` is enabled until `safeEmitted R' = true`!
            have hEnAt : ∀ j, kAll ≤ j → (node (r.stateAt j) v).safeEmitted R' = false →
                (tasks p input).Enabled ⟨.inl v, .inr (.inr (.inl ()))⟩ (r.stateAt j) := by
              intro j hj hSFJ
              have hNotGt : ¬ R' < (node (r.stateAt j) v).round := fun h => by
                have := hPastSafe j h; rw [hSFJ] at this; cases this
              have hMonoJ : R' ≤ (node (r.stateAt j) v).round :=
                hMonoK.trans (safeSync_round_mono fair.1 v hj)
              have hEqRJ : (node (r.stateAt j) v).round = R' := by omega
              apply emitSafe_task_enabled fair.1 noStops j v (by rw [hEqRJ]; exact hSFJ)
              intro w hE hSome
              have hSome' : (p.send v (Synchronous.run p input R' v) w).isSome = true := by
                rw [safeSync_state_eq_synchronous fair.1 ctrlSound j v, hEqRJ] at hSome; exact hSome
              let e : outEdge := ⟨⟨(v, w), hE⟩, rfl⟩
              have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
              obtain ⟨hAckE, hSentE⟩ := hkE e hSome'
              have hAckJ := acked_mono fair.1 hLeJ v w R' hAckE
              have hM : ∀ t, kE e ≤ t →
                  R' < (node (r.stateAt t) v).round ∨
                  (R' = (node (r.stateAt t) v).round ∧ (node (r.stateAt t) v).sentApp w = true) := by
                intro t ht
                induction t, ht using Nat.le_induction with
                | base => exact hSentE
                | succ t' _ iht' =>
                  cases hEvT : r.events.get? t' with
                  | none => simpa [Path.stateAt, hEvT] using iht'
                  | some evT =>
                    rcases evT with ⟨aT, uT⟩
                    have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                    rw [hPT]; exact sentApp_preserved (fair.1.2 t' aT uT hEvT) v w R' iht'
              rcases hM j hLeJ with hLt | ⟨_, hST⟩
              · omega
              · exact ⟨hST, by rw [hEqRJ]; exact hAckJ⟩
            rcases fair.2 ⟨.inl v, .inr (.inr (.inl ()))⟩ with hOcc | hDis
            · obtain ⟨j, hge, a, u, hEvJ, hMem⟩ := hOcc kAll
              by_cases hSFJ : (node (r.stateAt j) v).safeEmitted R' = true
              · exact ⟨j, hSFJ⟩
              · have hNotGt : ¬ R' < (node (r.stateAt j) v).round := fun h => hSFJ (hPastSafe j h)
                have hMonoJ : R' ≤ (node (r.stateAt j) v).round :=
                  hMonoK.trans (safeSync_round_mono fair.1 v hge)
                have hEqRJ : (node (r.stateAt j) v).round = R' := by omega
                change taskOf v a = some (.inr (.inr (.inl ()))) at hMem
                cases a with
                | respond j' r0 =>
                  simp only [taskOf] at hMem; split_ifs at hMem with hj'
                  cases hj'
                  have hLoc := step_node_local (fair.1.2 j (.respond v r0) u hEvJ)
                    (v := v) (by simp [PointToPoint.role, PointToPoint.control])
                  rcases hLoc with ⟨_, hREq, _, hEqU⟩
                  have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
                  exact ⟨j + 1, by rw [hPost, hEqU, hREq, hEqRJ]; simp⟩
                | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
                | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
                | internal _ d => cases d; simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            · obtain ⟨j, hge, hNotEn⟩ := hDis kAll
              cases hSFJ : (node (r.stateAt j) v).safeEmitted R' with
              | true => exact ⟨j, hSFJ⟩
              | false => exact (hNotEn (hEnAt j hge hSFJ)).elim
      -- Step 2: once all nodes have `safeEmitted R' = true`, `ctrlLive` delivers `go(w, R')`,
      -- and then `advance` fires at `w`!
      intro w
      classical
      choose kS hkS using hAllSafe
      let kSafeAll := Finset.univ.sup kS
      have hAllAt : ∀ u : Fin n, (node (r.stateAt kSafeAll) u).safeEmitted R' = true :=
        fun u => safeEmitted_mono fair.1 (Finset.le_sup (Finset.mem_univ u)) u R' (hkS u)
      obtain ⟨jGo, uGo, hEvGo⟩ := ctrlLive kSafeAll w R' (fun u _ => hAllAt u)
      have hLocGo := step_node_local (fair.1.2 jGo (.invoke w R') uGo hEvGo)
        (v := w) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener])
      rcases hLocGo with ⟨_, hEqGo⟩
      have hPostGo : r.stateAt (jGo + 1) = uGo := by simp [Path.stateAt, hEvGo]
      have hGoAt : (node (r.stateAt (jGo + 1)) w).goReceived R' = true := by
        rw [hPostGo, hEqGo]; simp
      obtain ⟨kw0, hkw0⟩ := ih w
      let kReady := max (max kw0 kSafeAll) (jGo + 1)
      have hMonoW : R' ≤ (node (r.stateAt kReady) w).round :=
        hkw0.trans (safeSync_round_mono fair.1 w ((le_max_left _ _).trans (le_max_left _ _)))
      have hSafeW : (node (r.stateAt kReady) w).safeEmitted R' = true :=
        safeEmitted_mono fair.1 ((le_max_right _ _).trans (le_max_left _ _)) w R' (hAllAt w)
      have hGoW : (node (r.stateAt kReady) w).goReceived R' = true :=
        goReceived_mono fair.1 (le_max_right _ _) w R' hGoAt
      by_cases hAlr : R' + 1 ≤ (node (r.stateAt kReady) w).round
      · exact ⟨kReady, hAlr⟩
      · rcases fair.2 ⟨.inl w, .inr (.inr (.inr ()))⟩ with hOcc | hDis
        · obtain ⟨j, hge, a, u, hEvJ, hMem⟩ := hOcc kReady
          have hMonoJ : (node (r.stateAt kReady) w).round ≤ (node (r.stateAt j) w).round :=
            safeSync_round_mono fair.1 w hge
          change taskOf w a = some (.inr (.inr (.inr ()))) at hMem
          cases a with
          | internal j' d =>
            cases d; simp only [taskOf] at hMem; split_ifs at hMem with hj'
            cases hj'
            have hLoc := step_node_local (fair.1.2 j (.internal w ()) u hEvJ)
              (v := w) (by simp [PointToPoint.role, PointToPoint.control])
            rcases hLoc with ⟨_, _, _, _, hEqU⟩
            have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
            exact ⟨j + 1, by rw [hPost, hEqU]; unfold advanceState; dsimp only; omega⟩
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
          | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
          | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
        · obtain ⟨j, hge, hNotEn⟩ := hDis kReady
          have hMonoJ : (node (r.stateAt kReady) w).round ≤ (node (r.stateAt j) w).round :=
            safeSync_round_mono fair.1 w hge
          by_cases hGt : R' + 1 ≤ (node (r.stateAt j) w).round
          · exact ⟨j, hGt⟩
          · have hEqRJ : (node (r.stateAt j) w).round = R' := by omega
            have hEn := advance_task_enabled fair.1 noStops j w
              (by rw [hEqRJ]; exact safeEmitted_mono fair.1 hge w R' hSafeW)
              (by rw [hEqRJ]; exact goReceived_mono fair.1 hge w R' hGoW)
            exact (hNotEn hEn).elim
  obtain ⟨k, hk⟩ := hGe R v
  have hHit : ∀ t, R ≤ (node (r.stateAt t) v).round → ∃ j ≤ t, (node (r.stateAt j) v).round = R := by
    intro t
    induction t with
    | zero =>
      have h0 : (node (r.stateAt 0) v).round = 0 := by
        have hI := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at hI; rw [hI]; rfl
      rw [h0]; intro h; exact ⟨0, le_rfl, by omega⟩
    | succ t' iht =>
      intro hGe'
      by_cases hPrev : R ≤ (node (r.stateAt t') v).round
      · obtain ⟨j, hj, hEq⟩ := iht hPrev; exact ⟨j, Nat.le_succ_of_le hj, hEq⟩
      · have hStep := safeSync_round_step fair.1 t' v
        exact ⟨t' + 1, le_rfl, by omega⟩
  obtain ⟨j, _, hEq⟩ := hHit k hk
  exact ⟨j, hEq⟩

/-- **Main §16.3.4 Simulation Theorem**: under any `SafeControllerSound` + `SafeControllerLive`
controller, every stop-free weakly fair `SafeSync` execution simulates `Synchronous.Protocol p`. -/
theorem safeSync_simulates_synchronous [Nonempty M] (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (fair : r.IsFairExecution (tasks p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r) (ctrlLive : SafeControllerLive r) :
    SimulatesSynchronous p input r
      (fun s v => (node s v).round) (fun s v => (node s v).state) where
  startZero v := by
    have h0 := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  roundMono v := safeSync_round_mono fair.1 v
  stateSound k v := safeSync_state_eq_synchronous fair.1 ctrlSound k v
  allRoundsReached R v := safeSync_all_rounds_reached hSymm fair noStops ctrlSound ctrlLive R v

/-- Wire delivery cap for `SafeSync`: every sent packet on `e` at step `j` is received
at some step `j' > j` with `time (j' + 1) ≤ time (j + 1) + wireD`. -/
def WireDeliveryCap (r : Path (Config p.edge S M) (Act p.edge M))
    (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ (e : SyncEdge p.edge) (j : Nat) (pkt : SafePacket M) (u : Config p.edge S M),
    r.events.get? j = some (.send e pkt, u) →
    ∃ j' > j, ∃ v, r.events.get? j' = some (.receive e pkt, v) ∧
      time (j' + 1) ≤ time (j + 1) + wireD

/-- **§16.3.4 Parallel Safe-Detection Time Bound**: once node `v` reaches round `R` by time `T`,
`v` emits `safe(v, R)` within `T + 3 * ell + 2 * wireD`. -/
theorem safeSync_safe_time_bound [Nonempty M] {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T : ℝ≥0}
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r)
    (clock : r.Admissible (tasks p input) bound time)
    (wire : WireDeliveryCap r time wireD)
    (appSendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge p.edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (R : Nat) (v : Fin n) (k0 : Nat)
    (hk0R : R ≤ (node (r.stateAt k0) v).round) (hk0T : time k0 ≤ T) :
    ∃ k, (node (r.stateAt k) v).safeEmitted R = true ∧
      time k ≤ T + 3 * ell + 2 * wireD := by
  have hPastSafe : ∀ t, R < (node (r.stateAt t) v).round → (node (r.stateAt t) v).safeEmitted R = true := by
    intro t hGt
    induction t with
    | zero =>
      have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0
      rw [h0] at hGt; simp [initialLocal] at hGt
    | succ t' iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht (by simpa [Path.stateAt, hEvT] using hGt)
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT] at hGt ⊢
        by_cases hPrev : R < (node (r.stateAt t') v).round
        · exact safeEmitted_preserved_step (run.2 t' aT uT hEvT) v R (iht hPrev)
        · have hStepT := run.2 t' aT uT hEvT
          have hActT : PointToPoint.role (syncTopology p.edge) (.inl v) aT ≠ .absent := by
            intro hA; rw [step_node_other hStepT hA] at hGt; omega
          have hLocT := step_node_local hStepT hActT
          cases aT with
          | invoke _ _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
          | respond _ _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
          | stop _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
          | send _ pkt =>
            cases pkt with
            | app _ _ => rcases hLocT with ⟨_, _, _, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
            | ack _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega
          | receive _ pkt =>
            cases pkt <;> (rcases hLocT with ⟨_, hE⟩; rw [hE] at hGt; dsimp only at hGt; omega)
          | internal _ d =>
            cases d; rcases hLocT with ⟨_, _, hSF, _, hE⟩; rw [hE] at hGt ⊢
            unfold advanceState at hGt ⊢; dsimp only at hGt ⊢
            have hEqR : (node (r.stateAt t') v).round = R := by omega
            rw [← hEqR]; exact hSF
  -- Step 1: every outgoing `some` edge `e` is sent by `T + ell`, delivered by `T + ell + wireD`,
  -- acked by `T + 2*ell + wireD`, and ack delivered by `T + 2*ell + 2*wireD`!
  let outEdge := { e : SyncEdge p.edge // e.1.1 = v }
  have hEdgeBy : ∀ e : outEdge, ∃ k, time k ≤ T + 2 * ell + 2 * wireD ∧
      ((p.send v (Synchronous.run p input R v) e.1.1.2).isSome = true →
        (node (r.stateAt k) v).acked R e.1.1.2 = true ∧
        (R < (node (r.stateAt k) v).round ∨
          (R = (node (r.stateAt k) v).round ∧ (node (r.stateAt k) v).sentApp e.1.1.2 = true))) := by
    intro ⟨e, hSrc⟩
    cases hSM : p.send v (Synchronous.run p input R v) e.1.2 with
    | none =>
      refine ⟨0, ?_, fun h => by simp at h⟩
      calc time 0 ≤ time k0 := clock.mono (Nat.zero_le k0)
        _ ≤ T := hk0T
        _ ≤ T + 2 * ell + 2 * wireD := by
            exact (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
    | some msg =>
      have hSentBy : ∃ k1, time k1 ≤ T + ell ∧
          (R < (node (r.stateAt k1) v).round ∨
            (R = (node (r.stateAt k1) v).round ∧ (node (r.stateAt k1) v).sentApp e.1.2 = true)) := by
        by_cases hAlr : R < (node (r.stateAt k0) v).round ∨
            (R = (node (r.stateAt k0) v).round ∧ (node (r.stateAt k0) v).sentApp e.1.2 = true)
        · exact ⟨k0, hk0T.trans (le_add_of_nonneg_right zero_le), hAlr⟩
        · have hSF : (node (r.stateAt k0) v).sentApp e.1.2 = false := by
            cases hS : (node (r.stateAt k0) v).sentApp e.1.2 with
            | false => rfl
            | true => exact (hAlr (Or.inr ⟨by omega, hS⟩)).elim
          have hEqR0 : (node (r.stateAt k0) v).round = R := by omega
          have hSend0 : p.send e.1.1 (node (r.stateAt k0) e.1.1).state e.1.2 = some msg := by
            rw [hSrc, safeSync_state_eq_synchronous run ctrlSound k0 v, hEqR0]; exact hSM
          obtain ⟨bDur, hbEq, hbLe⟩ := appSendCap e
          have hEn0 : (tasks p input).Enabled ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ (r.stateAt k0) :=
            appSend_task_enabled run noStops k0 e msg (by rw [hSrc]; exact hSF) hSend0
          obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ := clock.wait ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ k0 bDur hbEq hEn0
          have hTimeEll : time (j + 1) ≤ T + ell :=
            (hTimeJ.trans (add_le_add le_rfl hbLe)).trans (add_le_add hk0T le_rfl)
          have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
          rcases hOr with hMem | hDis
          · change taskOf e.1.1 a = some (.inl ⟨e, rfl⟩) at hMem
            cases a with
            | send e' pkt =>
              cases pkt with
              | app r0 m0 =>
                simp only [taskOf] at hMem; split_ifs at hMem with hS'
                have hEqE : e' = e := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hMem))
                subst hEqE
                have hLoc := step_node_local (run.2 j (.send e' (.app r0 m0)) u hEvJ)
                  (v := v) (by simp [PointToPoint.role, PointToPoint.control, syncTopology, hSrc])
                rcases hLoc with ⟨_, _, _, _, _, hEqU⟩
                have hMonoJ : (node (r.stateAt k0) v).round ≤ (node (r.stateAt j) v).round :=
                  safeSync_round_mono run v hge
                refine ⟨j + 1, hTimeEll, ?_⟩
                rw [hPost, hEqU]; dsimp only
                by_cases hGt : R < (node (r.stateAt j) v).round
                · exact Or.inl hGt
                · exact Or.inr ⟨by omega, by simp⟩
              | ack _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
            | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | internal _ d => cases d; simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
          · have hMono1 : (node (r.stateAt k0) v).round ≤ (node (r.stateAt (j + 1)) v).round :=
              safeSync_round_mono run v (Nat.le_succ_of_le hge)
            refine ⟨j + 1, hTimeEll, ?_⟩
            by_cases hGt : R < (node (r.stateAt (j + 1)) v).round
            · exact Or.inl hGt
            · refine Or.inr ⟨by omega, ?_⟩
              cases hS : (node (r.stateAt (j + 1)) v).sentApp e.1.2 with
              | true => rfl
              | false =>
                have hEqR1 : (node (r.stateAt (j + 1)) v).round = R := by omega
                have hSend1 : p.send e.1.1 (node (r.stateAt (j + 1)) e.1.1).state e.1.2 = some msg := by
                  rw [hSrc, safeSync_state_eq_synchronous run ctrlSound (j + 1) v, hEqR1]; exact hSM
                have hEn1 := appSend_task_enabled run noStops (j + 1) e msg (by rw [hSrc]; exact hS) hSend1
                exact (hDis (hPost ▸ hEn1)).elim
      obtain ⟨k1, hk1T, hSent1⟩ := hSentBy
      have hSent1' : R < (node (r.stateAt k1) e.1.1).round ∨
          (R = (node (r.stateAt k1) e.1.1).round ∧ (node (r.stateAt k1) e.1.1).sentApp e.1.2 = true) := by
        rw [hSrc]; exact hSent1
      obtain ⟨jS, hjSLt, uS, hEvS⟩ := app_sent_witness run ctrlSound k1 R e msg (by rw [hSrc]; exact hSM) hSent1'
      obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS (.app R msg) uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.app R msg)) uR hEvR)
        (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      have hPendR : (node (r.stateAt (jR + 1)) e.1.2).pendingAck R v = true := by
        rw [hPostR, hEqR, hSrc]; simp
      have hTimeR' : time (jR + 1) ≤ T + ell + wireD := by
        calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
          _ ≤ time k1 + wireD := add_le_add (clock.mono hjSLt) le_rfl
          _ ≤ T + ell + wireD := add_le_add hk1T le_rfl
      -- Now wait for `ackSend` on `eRev = (e.1.2, v)` within `+ ell`:
      let eRev : SyncEdge p.edge := ⟨(e.1.2, v), by rw [hSymm, ← hSrc]; exact e.2⟩
      obtain ⟨bAck, hbAckEq, hbAckLe⟩ := ackSendCap eRev R
      have hEnAck := ackSend_task_enabled run noStops (jR + 1) eRev R hPendR
      obtain ⟨jA0, hgeA0, ⟨aA0, uA0, hEvA0, hOrA0⟩, hTimeA0⟩ :=
        clock.wait ⟨.inl e.1.2, .inr (.inl (⟨eRev, rfl⟩, R))⟩ (jR + 1) bAck hbAckEq hEnAck
      have hTimeA0' : time (jA0 + 1) ≤ T + 2 * ell + wireD := by
        calc time (jA0 + 1) ≤ time (jR + 1) + bAck.val := hTimeA0
          _ ≤ (T + ell + wireD) + ell := add_le_add hTimeR' hbAckLe
          _ = T + 2 * ell + wireD := by ring
      have hAckSentBy : ∃ jA ≤ jA0, ∃ uA, r.events.get? jA = some (.send eRev (.ack R), uA) := by
        rcases hOrA0 with hMemA | hDisA
        · change taskOf e.1.2 aA0 = some (.inr (.inl (⟨eRev, rfl⟩, R))) at hMemA
          cases aA0 with
          | send eA pktA =>
            cases pktA with
            | ack rA =>
              simp only [taskOf] at hMemA; split_ifs at hMemA with hSA
              have hEqP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMemA))
              have hEqE : eA = eRev := congrArg Subtype.val (Prod.mk.inj hEqP).1
              have hEqR : rA = R := (Prod.mk.inj hEqP).2
              subst hEqE; subst hEqR; exact ⟨jA0, le_rfl, uA0, hEvA0⟩
            | app _ _ => simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemA
          | respond _ _ => simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
          | internal _ d => cases d; simp only [taskOf] at hMemA; split_ifs at hMemA; cases hMemA
        · have hPostA0 : r.stateAt (jA0 + 1) = uA0 := by simp [Path.stateAt, hEvA0]
          have hFalseA0 : (node (r.stateAt (jA0 + 1)) e.1.2).pendingAck R v = false := by
            cases hP : (node (r.stateAt (jA0 + 1)) e.1.2).pendingAck R v with
            | false => rfl
            | true => exact (hDisA (hPostA0 ▸ ackSend_task_enabled run noStops (jA0 + 1) eRev R hP)).elim
          have hFind : ∀ t, jR + 1 ≤ t → t ≤ jA0 + 1 → (node (r.stateAt t) e.1.2).pendingAck R v = false →
              ∃ jA ≤ jA0, ∃ uA, r.events.get? jA = some (.send eRev (.ack R), uA) := by
            intro t ht1 ht2 hF
            induction t, ht1 using Nat.le_induction with
            | base => rw [hPendR] at hF; cases hF
            | succ t' ht' iht =>
              by_cases hPrev : (node (r.stateAt t') e.1.2).pendingAck R v = false
              · exact iht (Nat.le_of_succ_le ht2) hPrev
              · cases hEvT : r.events.get? t' with
                | none =>
                  have hEq : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEvT]
                  rw [hEq] at hF; exact (hPrev hF).elim
                | some evT =>
                  rcases evT with ⟨aT, uT⟩
                  have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                  rw [hPT] at hF
                  have hStepT := run.2 t' aT uT hEvT
                  by_cases hActT : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) aT = .absent
                  · rw [step_node_other hStepT hActT] at hF; exact (hPrev hF).elim
                  · have hLocT := step_node_local hStepT hActT
                    cases aT with
                    | invoke _ _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                    | respond _ _ => rcases hLocT with ⟨_, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                    | stop _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                    | internal _ d => cases d; rcases hLocT with ⟨_, _, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                    | receive _ pktT =>
                      cases pktT with
                      | ack _ => rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                      | app _ _ =>
                        rcases hLocT with ⟨_, hE⟩; rw [hE] at hF; dsimp only at hF
                        split_ifs at hF
                        exact (hPrev hF).elim
                    | send eT pktT =>
                      cases pktT with
                      | app _ _ => rcases hLocT with ⟨_, _, _, _, _, hE⟩; rw [hE] at hF; exact (hPrev hF).elim
                      | ack rT =>
                        rcases hLocT with ⟨hST, _, _, hE⟩; rw [hE] at hF; dsimp only at hF
                        split_ifs at hF with hM
                        · rcases hM with ⟨rfl, rfl⟩
                          have hEqE : eT = eRev := Subtype.ext (Prod.ext hST rfl)
                          rw [hEqE] at hEvT; exact ⟨t', by omega, uT, hEvT⟩
                        · exact (hPrev hF).elim
          exact hFind (jA0 + 1) (by omega) le_rfl hFalseA0
      obtain ⟨jA, hjALe, uA, hEvA⟩ := hAckSentBy
      obtain ⟨jRA, _, uRA, hEvRA, hTimeRA⟩ := wire eRev jA (.ack R) uA hEvA
      have hLocRA := step_node_local (run.2 jRA (.receive eRev (.ack R)) uRA hEvRA)
        (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, eRev])
      rcases hLocRA with ⟨_, hEqRA⟩
      have hPostRA : r.stateAt (jRA + 1) = uRA := by simp [Path.stateAt, hEvRA]
      have hAckedRA : (node (r.stateAt (jRA + 1)) v).acked R e.1.2 = true := by
        rw [hPostRA, hEqRA]; simp [eRev]
      have hTimeRA' : time (jRA + 1) ≤ T + 2 * ell + 2 * wireD := by
        calc time (jRA + 1) ≤ time (jA + 1) + wireD := hTimeRA
          _ ≤ time (jA0 + 1) + wireD := add_le_add (clock.mono (Nat.succ_le_succ hjALe)) le_rfl
          _ ≤ (T + 2 * ell + wireD) + wireD := add_le_add hTimeA0' le_rfl
          _ = T + 2 * ell + 2 * wireD := by ring
      let k2 := max k1 (jRA + 1)
      have hk2T : time k2 ≤ T + 2 * ell + 2 * wireD := by
        rcases le_total k1 (jRA + 1) with h | h
        · rw [show k2 = jRA + 1 from max_eq_right h]; exact hTimeRA'
        · rw [show k2 = k1 from max_eq_left h]
          calc time k1 ≤ T + ell := hk1T
            _ ≤ T + 2 * ell + 2 * wireD := by
                have : T + ell ≤ T + ell + (ell + 2 * wireD) := le_add_of_nonneg_right zero_le
                convert this using 1; ring
      refine ⟨k2, hk2T, fun _ => ⟨acked_mono run (le_max_right _ _) v e.1.2 R hAckedRA, ?_⟩⟩
      have hM : ∀ t, k1 ≤ t →
          R < (node (r.stateAt t) v).round ∨
          (R = (node (r.stateAt t) v).round ∧ (node (r.stateAt t) v).sentApp e.1.2 = true) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hSent1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact sentApp_preserved (run.2 t' aT uT hEvT) v e.1.2 R iht'
      exact hM k2 (le_max_left _ _)
  -- Step 2: combine all outgoing edges of `v` at `kAll`, then `emitSafe` fires within `+ ell`!
  classical
  choose kE hkE using hEdgeBy
  let kAll := max k0 (Finset.univ.sup kE)
  have hkAllT : time kAll ≤ T + 2 * ell + 2 * wireD := by
    rcases le_total k0 (Finset.univ.sup kE) with h | h
    · rw [show kAll = Finset.univ.sup kE from max_eq_right h]
      by_cases hEmp : (Finset.univ : Finset outEdge) = ∅
      · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
        calc time 0 ≤ time k0 := clock.mono (Nat.zero_le k0)
          _ ≤ T := hk0T
          _ ≤ T + 2 * ell + 2 * wireD :=
              (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
      · obtain ⟨eMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kE
        rw [hMaxEq]; exact (hkE eMax).1
    · rw [show kAll = k0 from max_eq_left h]
      exact hk0T.trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
  by_cases hAlr : (node (r.stateAt kAll) v).safeEmitted R = true
  · refine ⟨kAll, hAlr, hkAllT.trans ?_⟩
    have : T + 2 * ell + 2 * wireD ≤ (T + 2 * ell + 2 * wireD) + ell := le_add_of_nonneg_right zero_le
    convert this using 1; ring
  · have hMonoK : R ≤ (node (r.stateAt kAll) v).round :=
      hk0R.trans (safeSync_round_mono run v (le_max_left _ _))
    have hEnAt : ∀ j, kAll ≤ j → (node (r.stateAt j) v).safeEmitted R = false →
        (tasks p input).Enabled ⟨.inl v, .inr (.inr (.inl ()))⟩ (r.stateAt j) := by
      intro j hj hSFJ
      have hNotGt : ¬ R < (node (r.stateAt j) v).round := fun h => by
        have := hPastSafe j h; rw [hSFJ] at this; cases this
      have hMonoJ : R ≤ (node (r.stateAt j) v).round :=
        hMonoK.trans (safeSync_round_mono run v hj)
      have hEqRJ : (node (r.stateAt j) v).round = R := by omega
      apply emitSafe_task_enabled run noStops j v (by rw [hEqRJ]; exact hSFJ)
      intro w hE hSome
      have hSome' : (p.send v (Synchronous.run p input R v) w).isSome = true := by
        rw [safeSync_state_eq_synchronous run ctrlSound j v, hEqRJ] at hSome; exact hSome
      let e : outEdge := ⟨⟨(v, w), hE⟩, rfl⟩
      have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
      obtain ⟨hAckE, hSentE⟩ := (hkE e).2 hSome'
      have hAckJ := acked_mono run hLeJ v w R hAckE
      have hM : ∀ t, kE e ≤ t →
          R < (node (r.stateAt t) v).round ∨
          (R = (node (r.stateAt t) v).round ∧ (node (r.stateAt t) v).sentApp w = true) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hSentE
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact sentApp_preserved (run.2 t' aT uT hEvT) v w R iht'
      rcases hM j hLeJ with hLt | ⟨_, hST⟩
      · omega
      · exact ⟨hST, by rw [hEqRJ]; exact hAckJ⟩
    have hSFK : (node (r.stateAt kAll) v).safeEmitted R = false := Bool.eq_false_iff.mpr hAlr
    obtain ⟨bSafe, hbSafeEq, hbSafeLe⟩ := safeCap v
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl v, .inr (.inr (.inl ()))⟩ kAll bSafe hbSafeEq (hEnAt kAll le_rfl hSFK)
    have hTimeGoal : time (j + 1) ≤ T + 3 * ell + 2 * wireD := by
      calc time (j + 1) ≤ time kAll + bSafe.val := hTimeJ
        _ ≤ (T + 2 * ell + 2 * wireD) + ell := add_le_add hkAllT hbSafeLe
        _ = T + 3 * ell + 2 * wireD := by ring
    have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
    rcases hOr with hMem | hDis
    · by_cases hSFJ : (node (r.stateAt j) v).safeEmitted R = true
      · exact ⟨j + 1, safeEmitted_mono run (Nat.le_succ j) v R hSFJ, hTimeGoal⟩
      · have hNotGt : ¬ R < (node (r.stateAt j) v).round := fun h => hSFJ (hPastSafe j h)
        have hMonoJ : R ≤ (node (r.stateAt j) v).round :=
          hMonoK.trans (safeSync_round_mono run v hge)
        have hEqRJ : (node (r.stateAt j) v).round = R := by omega
        change taskOf v a = some (.inr (.inr (.inl ()))) at hMem
        cases a with
        | respond j' r0 =>
          simp only [taskOf] at hMem; split_ifs at hMem with hj'
          cases hj'
          have hLoc := step_node_local (run.2 j (.respond v r0) u hEvJ)
            (v := v) (by simp [PointToPoint.role, PointToPoint.control])
          rcases hLoc with ⟨_, hREq, _, hEqU⟩
          exact ⟨j + 1, by rw [hPost, hEqU, hREq, hEqRJ]; simp, hTimeGoal⟩
        | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
        | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
        | internal _ d => cases d; simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
    · cases hSF1 : (node (r.stateAt (j + 1)) v).safeEmitted R with
      | true => exact ⟨j + 1, hSF1, hTimeGoal⟩
      | false => exact (hDis (hPost ▸ hEnAt (j + 1) (Nat.le_succ_of_le hge) hSF1)).elim

/-- **§16.3.4 Parallel Round Time Bound for `SafeSync`**:
under any `SafeControllerTimed r time T_ctrl`, every node reaches round `R` within
`time 0 + R * (4 * ell + 2 * wireD + T_ctrl)`. -/
theorem safeSync_parallel_round_time_bound [Nonempty M] {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r)
    (ctrlTimed : SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (tasks p input) bound time)
    (wire : WireDeliveryCap r time wireD)
    (appSendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge p.edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (R : Nat) (v : Fin n) :
    ∃ k, R ≤ (node (r.stateAt k) v).round ∧
      time k ≤ time 0 + (R : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
  induction R generalizing v with
  | zero => exact ⟨0, Nat.zero_le _, by simp⟩
  | succ R' ih =>
    classical
    choose kR hkR using ih
    let T_R : ℝ≥0 := time 0 + (R' : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl)
    have hSafeBy : ∀ u : Fin n, ∃ k, (node (r.stateAt k) u).safeEmitted R' = true ∧
        time k ≤ T_R + 3 * ell + 2 * wireD :=
      fun u => safeSync_safe_time_bound hSymm run noStops ctrlSound clock wire
        appSendCap ackSendCap safeCap R' u (kR u) (hkR u).1 (hkR u).2
    choose kS hkS using hSafeBy
    let kSafeAll := Finset.univ.sup kS
    have hkSafeAllT : time kSafeAll ≤ T_R + 3 * ell + 2 * wireD := by
      have hNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ v⟩
      obtain ⟨uMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ hNe kS
      rw [show kSafeAll = kS uMax from hMaxEq]; exact (hkS uMax).2
    have hAllSafeAt : ∀ u : Fin n, (node (r.stateAt kSafeAll) u).safeEmitted R' = true :=
      fun u => safeEmitted_mono run (Finset.le_sup (Finset.mem_univ u)) u R' (hkS u).1
    obtain ⟨jGo, uGo, hEvGo, hTimeGo⟩ := ctrlTimed kSafeAll v R' (fun u _ => hAllSafeAt u)
    have hLocGo := step_node_local (run.2 jGo (.invoke v R') uGo hEvGo)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener])
    rcases hLocGo with ⟨_, hEqGo⟩
    have hPostGo : r.stateAt (jGo + 1) = uGo := by simp [Path.stateAt, hEvGo]
    have hGoAt : (node (r.stateAt (jGo + 1)) v).goReceived R' = true := by
      rw [hPostGo, hEqGo]; simp
    have hTimeGo' : time (jGo + 1) ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
      hTimeGo.trans (add_le_add hkSafeAllT le_rfl)
    let kReady := max (max (kR v) kSafeAll) (jGo + 1)
    have hkReadyT : time kReady ≤ T_R + 3 * ell + 2 * wireD + T_ctrl := by
      have h1 : time (kR v) ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
        (hkR v).2.trans (((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)).trans (le_add_of_nonneg_right zero_le))
      have h2 : time kSafeAll ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
        hkSafeAllT.trans (le_add_of_nonneg_right zero_le)
      rcases le_total (max (kR v) kSafeAll) (jGo + 1) with hA | hA
      · rw [show kReady = jGo + 1 from max_eq_right hA]; exact hTimeGo'
      · rw [show kReady = max (kR v) kSafeAll from max_eq_left hA]
        rcases le_total (kR v) kSafeAll with hB | hB
        · rw [max_eq_right hB]; exact h2
        · rw [max_eq_left hB]; exact h1
    have hTargetEq : T_R + 3 * ell + 2 * wireD + T_ctrl + ell =
        time 0 + ((R' + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
      dsimp only [T_R]; push_cast; ring
    have hMonoV : R' ≤ (node (r.stateAt kReady) v).round :=
      (hkR v).1.trans (safeSync_round_mono run v ((le_max_left _ _).trans (le_max_left _ _)))
    have hSafeV : (node (r.stateAt kReady) v).safeEmitted R' = true :=
      safeEmitted_mono run ((le_max_right _ _).trans (le_max_left _ _)) v R' (hAllSafeAt v)
    have hGoV : (node (r.stateAt kReady) v).goReceived R' = true :=
      goReceived_mono run (le_max_right _ _) v R' hGoAt
    by_cases hAlr : R' + 1 ≤ (node (r.stateAt kReady) v).round
    · exact ⟨kReady, hAlr, hkReadyT.trans (by rw [← hTargetEq]; exact le_add_of_nonneg_right zero_le)⟩
    · have hEqR : (node (r.stateAt kReady) v).round = R' := by omega
      obtain ⟨bAdv, hbAdvEq, hbAdvLe⟩ := advCap v
      have hEnAdv := advance_task_enabled run noStops kReady v
        (by rw [hEqR]; exact hSafeV) (by rw [hEqR]; exact hGoV)
      obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
        clock.wait ⟨.inl v, .inr (.inr (.inr ()))⟩ kReady bAdv hbAdvEq hEnAdv
      have hTimeGoal : time (j + 1) ≤ time 0 + ((R' + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
        rw [← hTargetEq]
        exact (hTimeJ.trans (add_le_add le_rfl hbAdvLe)).trans (add_le_add hkReadyT le_rfl)
      have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      have hMonoJ : (node (r.stateAt kReady) v).round ≤ (node (r.stateAt j) v).round :=
        safeSync_round_mono run v hge
      rcases hOr with hMem | hDis
      · change taskOf v a = some (.inr (.inr (.inr ()))) at hMem
        cases a with
        | internal j' d =>
          cases d; simp only [taskOf] at hMem; split_ifs at hMem with hj'
          cases hj'
          have hLoc := step_node_local (run.2 j (.internal v ()) u hEvJ)
            (v := v) (by simp [PointToPoint.role, PointToPoint.control])
          rcases hLoc with ⟨_, _, _, _, hEqU⟩
          exact ⟨j + 1, by rw [hPost, hEqU]; unfold advanceState; dsimp only; omega, hTimeGoal⟩
        | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
        | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
        | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
      · have hMono1 : (node (r.stateAt kReady) v).round ≤ (node (r.stateAt (j + 1)) v).round :=
          safeSync_round_mono run v (Nat.le_succ_of_le hge)
        by_cases hGt : R' + 1 ≤ (node (r.stateAt (j + 1)) v).round
        · exact ⟨j + 1, hGt, hTimeGoal⟩
        · have hEqR1 : (node (r.stateAt (j + 1)) v).round = R' := by omega
          have hEn1 := advance_task_enabled run noStops (j + 1) v
            (by rw [hEqR1]; exact safeEmitted_mono run (Nat.le_succ_of_le hge) v R' hSafeV)
            (by rw [hEqR1]; exact goReceived_mono run (Nat.le_succ_of_le hge) v R' hGoV)
          exact (hDis (hPost ▸ hEn1)).elim

end LivenessAndTime

end DistributedAlgorithms.Synchronizers.SafeSync
