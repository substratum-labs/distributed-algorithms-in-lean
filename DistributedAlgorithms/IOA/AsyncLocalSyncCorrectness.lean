import DistributedAlgorithms.IOA.AsyncSyncSpec
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# §16.2 Local Synchronizer: Safety, Liveness, Message Bound, and Parallel Time

Proves for `LocalSync`:
1. **Exact Round Simulation Safety** (`localSync_safety_invariant`): every node's
   state at round `r` equals `Synchronous.run p input r v`.
2. **Exact Message Bound** (`localSync_prefix_sends_eq_sum`,
   `localSync_sends_le_rounds_mul_edges`): every directed edge sends at most one
   packet per round (`|E|` messages per round).
3. **Weak-Fairness Liveness & Full Simulation** (`localSync_simulates_synchronous`):
   every stop-free weakly fair execution simulates `Synchronous.Protocol p` through
   all rounds `R : Nat`.
4. **Parallel Elapsed-Time Bound** (`localSync_parallel_round_time_bound` and
   symmetric-graph concrete FIFO-cap corollary `localSync_parallel_round_time_of_fifo_cap`):
   every node reaches round `R` within `time 0 + R * (2 * ell + wireD)` (and
   `time 0 + R * (2 * ell + 2 * d_wire)` from concrete FIFO head-delivery caps `d_wire`
   on symmetric graphs), completely independent of `n` and `|E|`.
-/

namespace DistributedAlgorithms.Synchronizers.LocalSync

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
    {e : SyncEdge p.edge} {pkt : Packet M}
    (hStep : (network p input).step s (.send e pkt) t) :
    transit t e = transit s e ++ [pkt] := by
  have hPart := hStep.2 (.inr e)
  simpa [Participates, transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel,
    PointToPoint.port, SerialFIFO.single, SerialFIFO.channel] using hPart

private lemma step_transit_receive_self {s t : Config p.edge S M}
    {e : SyncEdge p.edge} {pkt : Packet M}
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
    | invoke _ x => exact x.elim
    | respond _ y => exact y.elim
    | stop _ | internal _ _ => rfl
    | send e' pkt =>
      have hne : e' ≠ e := fun h => (hNe pkt).1 (by rw [h])
      simp [PointToPoint.port, hne]
    | receive e' pkt =>
      have hne : e' ≠ e := fun h => (hNe pkt).2 (by rw [h])
      simp [PointToPoint.port, hne]
  have hAbs : (PointToPoint.fifo e : Automaton (List (Packet M)) (Act p.edge M)).role a = .absent := by
    simp [PointToPoint.fifo, LabeledFIFO.channel, hNone]
  unfold Participates at hPart
  simp only [PointToPoint.family, hAbs, ↓reduceIte] at hPart
  exact hPart

/-- Inductive safety invariant for `LocalSync` at step `k`:
1. Every node's simulated state matches `Synchronous.run p input` at its current round.
2. Every packet in transit on `e = (u, v)` has exact payload `p.send u (run p input pkt.round u) v`
   and was already sent (`pkt.round < round u`, or `pkt.round = round u ∧ sent v = true`).
3. Every buffered inbox entry `(r', u) ↦ some pay` at `v` has `p.edge u v = true`, exact payload,
   and `u` has already sent round `r'` to `v`. -/
def SafetyInv (p : Protocol n I S M) (input : Fin n → I)
    (s : Config p.edge S M) : Prop :=
  (∀ v : Fin n, (node s v).state = Synchronous.run p input (node s v).round v) ∧
  (∀ (e : SyncEdge p.edge) (pkt : Packet M), pkt ∈ transit s e →
    pkt.payload = p.send e.1.1 (Synchronous.run p input pkt.round e.1.1) e.1.2 ∧
    (pkt.round < (node s e.1.1).round ∨
      (pkt.round = (node s e.1.1).round ∧ (node s e.1.1).sent e.1.2 = true))) ∧
  (∀ (v : Fin n) (r' : Nat) (u : Fin n) (pay : Option M),
    (node s v).inbox r' u = some pay →
    p.edge u v = true ∧
    pay = p.send u (Synchronous.run p input r' u) v ∧
    (r' < (node s u).round ∨ (r' = (node s u).round ∧ (node s u).sent v = true)))

private lemma sentFlag_preserved {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (u w : Fin n) (r' : Nat)
    (h : r' < (node s u).round ∨ (r' = (node s u).round ∧ (node s u).sent w = true)) :
    r' < (node t u).round ∨ (r' = (node t u).round ∧ (node t u).sent w = true) := by
  by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl u) a = .absent
  · rw [step_node_other hStep hAct]; exact h
  · have hLoc := step_node_local hStep hAct
    cases a with
    | invoke _ x => exact x.elim
    | respond _ y => exact y.elim
    | stop j => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | receive e pkt => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact h
    | send e pkt =>
      rcases hLoc with ⟨rfl, _, _, _, hEq⟩; rw [hEq]
      rcases h with hLt | ⟨hR, hS⟩
      · exact Or.inl hLt
      · refine Or.inr ⟨hR, ?_⟩
        by_cases hw : w = e.1.2
        · subst hw; simp
        · simp [Function.update_of_ne hw, hS]
    | internal j _ =>
      rcases hLoc with ⟨_, _, hEq⟩; rw [hEq]; unfold advanceState; dsimp only
      rcases h with hLt | ⟨hR, _⟩
      · exact Or.inl (Nat.lt_succ_of_lt hLt)
      · exact Or.inl (by omega)

/-- Single-step preservation of `SafetyInv`. -/
lemma localSync_safety_step {s t : Config p.edge S M} {a : Act p.edge M}
    (hStep : (network p input).step s a t) (hInv : SafetyInv p input s) :
    SafetyInv p input t := by
  rcases hInv with ⟨hSt, hTr, hIn⟩
  refine ⟨?_, ?_, ?_⟩
  · -- stateSound
    intro v
    by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
    · rw [step_node_other hStep hAct]; exact hSt v
    · have hLoc := step_node_local hStep hAct
      cases a with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hSt v
      | send _ _ => rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hSt v
      | receive _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact hSt v
      | internal j _ =>
        rcases hLoc with ⟨hVJ, hReady, hEq⟩
        rw [hEq]; unfold advanceState; dsimp only
        simp only [Synchronous.run_succ, Synchronous.round, Synchronous.step]
        rw [hSt v]
        congr 1
        funext u
        unfold roundInbox Synchronous.delivery
        by_cases hE : p.edge u v = true
        · simp only [hE, ↓reduceIte]
          have hSome := hReady.2.2 u hE
          cases hB : (node s v).inbox (node s v).round u with
          | none => simp [hB] at hSome
          | some pay =>
            simp only [Option.join_some]
            exact (hIn v (node s v).round u pay hB).2.1
        · simp only [hE, Bool.false_eq_true, ↓reduceIte]
  · -- transitSound
    intro e pkt hMem
    cases a with
    | invoke _ x => exact x.elim
    | respond _ y => exact y.elim
    | stop _ | internal _ _ =>
      rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)] at hMem
      exact ⟨(hTr e pkt hMem).1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round (hTr e pkt hMem).2⟩
    | receive e' pkt' =>
      by_cases hEE : e' = e
      · cases hEE
        have hPop := step_transit_receive_self hStep
        have hMem' : pkt ∈ transit s e := by rw [hPop]; exact List.mem_cons_of_mem _ hMem
        exact ⟨(hTr e pkt hMem').1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round (hTr e pkt hMem').2⟩
      · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)] at hMem
        exact ⟨(hTr e pkt hMem).1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round (hTr e pkt hMem).2⟩
    | send e' pkt' =>
      by_cases hEE : e' = e
      · cases hEE
        rw [step_transit_send_self hStep] at hMem
        rcases List.mem_append.mp hMem with hOld | hNew
        · exact ⟨(hTr e pkt hOld).1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round (hTr e pkt hOld).2⟩
        · simp only [List.mem_singleton] at hNew; subst hNew
          have hLoc := step_node_local hStep (v := e.1.1)
            (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          rcases hLoc with ⟨_, _, _, hPktEq, hEq⟩
          subst hPktEq
          refine ⟨by simp [hSt e.1.1], Or.inr ⟨by rw [hEq], by rw [hEq]; simp⟩⟩
      · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)] at hMem
        exact ⟨(hTr e pkt hMem).1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round (hTr e pkt hMem).2⟩
  · -- inboxSound
    intro v r' u pay hBox
    by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
    · rw [step_node_other hStep hAct] at hBox
      have hOld := hIn v r' u pay hBox
      exact ⟨hOld.1, hOld.2.1, sentFlag_preserved hStep u v r' hOld.2.2⟩
    · have hLoc := step_node_local hStep hAct
      cases a with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ =>
        rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hBox
        have hOld := hIn v r' u pay hBox
        exact ⟨hOld.1, hOld.2.1, sentFlag_preserved hStep u v r' hOld.2.2⟩
      | send _ _ =>
        rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq] at hBox
        have hOld := hIn v r' u pay hBox
        exact ⟨hOld.1, hOld.2.1, sentFlag_preserved hStep u v r' hOld.2.2⟩
      | internal _ _ =>
        rcases hLoc with ⟨_, _, hEq⟩; rw [hEq] at hBox
        have hOld := hIn v r' u pay hBox
        exact ⟨hOld.1, hOld.2.1, sentFlag_preserved hStep u v r' hOld.2.2⟩
      | receive e pkt =>
        rcases hLoc with ⟨hVT, hEq⟩; rw [hEq] at hBox
        dsimp only at hBox
        split_ifs at hBox with hMatch
        · rcases hMatch with ⟨rfl, rfl⟩
          cases Option.some.inj hBox
          have hPop := step_transit_receive_self hStep
          have hInTr : pkt ∈ transit s e := by rw [hPop]; exact List.mem_cons_self ..
          have hT := hTr e pkt hInTr
          rw [← hVT]
          exact ⟨e.2, hT.1, sentFlag_preserved hStep e.1.1 e.1.2 pkt.round hT.2⟩
        · have hOld := hIn v r' u pay hBox
          exact ⟨hOld.1, hOld.2.1, sentFlag_preserved hStep u v r' hOld.2.2⟩

/-- Global safety invariant holds at every boundary `k` of any `LocalSync` execution. -/
theorem localSync_safety_invariant (run : r.IsExecution (network p input)) (k : Nat) :
    SafetyInv p input (r.stateAt k) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro v; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
    · intro e pkt hMem; have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e); rw [h0] at hMem; cases hMem
    · intro v r' u pay hB; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0] at hB; cases hB
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      rw [hPost]
      exact localSync_safety_step (run.2 k a u hEv) ih

/-- Round monotonicity and unit-step round increments. -/
lemma localSync_round_step (run : r.IsExecution (network p input)) (k : Nat) (v : Fin n) :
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
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
      | send _ _ => rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; dsimp only; omega
      | receive _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
      | internal _ _ => rcases hLoc with ⟨_, _, hEq⟩; rw [hEq]; unfold advanceState; dsimp only; omega

lemma localSync_round_mono (run : r.IsExecution (network p input)) (v : Fin n) :
    Monotone (fun k => (node (r.stateAt k) v).round) := by
  intro k1 k2 h12
  induction k2, h12 using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (localSync_round_step run k v).1

/-- No node ever stops in a `NoStops` execution. -/
lemma localSync_running (run : r.IsExecution (network p input)) (noStops : NoStops r)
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
        | invoke _ x => exact x.elim
        | respond _ y => exact y.elim
        | stop j => exact (noStops k j u hEv).elim
        | send _ _ => rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact ih
        | receive _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
        | internal _ _ => rcases hLoc with ⟨_, _, hEq⟩; rw [hEq]; exact ih

/-- Inbox entries are permanent once received. -/
lemma localSync_inbox_mono (run : r.IsExecution (network p input))
    {k1 k2 : Nat} (h12 : k1 ≤ k2) (v u : Fin n) (r' : Nat)
    (h : ((node (r.stateAt k1) v).inbox r' u).isSome = true) :
    ((node (r.stateAt k2) v).inbox r' u).isSome = true := by
  induction k2, h12 using Nat.le_induction with
  | base => exact h
  | succ k _ ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, w⟩
      have hPost : r.stateAt (k + 1) = w := by simp [Path.stateAt, hEv]
      rw [hPost]
      have hStep := run.2 k a w hEv
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; exact ih
      · have hLoc := step_node_local hStep hAct
        cases a with
        | invoke _ x => exact x.elim
        | respond _ y => exact y.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; exact ih
        | send _ _ => rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact ih
        | internal _ _ => rcases hLoc with ⟨_, _, hEq⟩; rw [hEq]; exact ih
        | receive e pkt =>
          rcases hLoc with ⟨_, hEq⟩; rw [hEq]
          dsimp only
          split_ifs
          · rfl
          · exact ih

/-- Round-gap bound on any directed edge `(u, v)`: `v` can be at most `1` round ahead of `u`. -/
theorem localSync_round_gap_le_one (run : r.IsExecution (network p input))
    (k : Nat) {u v : Fin n} (hEdge : p.edge u v = true) :
    (node (r.stateAt k) v).round ≤ (node (r.stateAt k) u).round + 1 := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; simp [initialLocal]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some ev =>
      rcases ev with ⟨a, w⟩
      have hPost : r.stateAt (k + 1) = w := by simp [Path.stateAt, hEv]
      have hMonoU := (localSync_round_step run k u).1
      rw [hPost] at hMonoU ⊢
      have hStep := run.2 k a w hEv
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl v) a = .absent
      · rw [step_node_other hStep hAct]; omega
      · have hLoc := step_node_local hStep hAct
        cases a with
        | invoke _ x => exact x.elim
        | respond _ y => exact y.elim
        | stop _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
        | send _ _ => rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; dsimp only; omega
        | receive _ _ => rcases hLoc with ⟨_, hEq⟩; rw [hEq]; dsimp only; omega
        | internal j _ =>
          rcases hLoc with ⟨_, hReady, hEq⟩
          rw [hEq]; unfold advanceState; dsimp only
          have hSome := hReady.2.2 u hEdge
          cases hB : (node (r.stateAt k) v).inbox (node (r.stateAt k) v).round u with
          | none => simp [hB] at hSome
          | some pay =>
            have hSnd := (localSync_safety_invariant run k).2.2 v (node (r.stateAt k) v).round u pay hB
            rcases hSnd.2.2 with hLt | ⟨hEqR, _⟩ <;> omega

/-- Per-edge send count potential: `round(u) + (if sent v then 1 else 0)`. -/
def edgeSendPot (s : Config p.edge S M) (e : SyncEdge p.edge) : Nat :=
  (node s e.1.1).round + if (node s e.1.1).sent e.1.2 then 1 else 0

/-- Exact per-edge send accounting: `prefixSends r k = ∑ e, edgeSendPot (r.stateAt k) e`. -/
theorem localSync_prefix_sends_eq_sum (run : r.IsExecution (network p input)) (k : Nat) :
    prefixSends r k = ∑ e : SyncEdge p.edge, edgeSendPot (r.stateAt k) e := by
  induction k with
  | zero =>
    simp only [prefixSends]
    symm
    apply Finset.sum_eq_zero
    intro e _
    have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
    simp [edgeSendPot, h0, initialLocal]
  | succ k ih =>
    simp only [prefixSends]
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
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop j =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeSendPot u e = edgeSendPot (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.stop j : Act p.edge M) = .absent
          · simp [edgeSendPot, step_node_other hStep hAct]
          · have hLoc := step_node_local hStep hAct
            rcases hLoc with ⟨_, hEq⟩; simp [edgeSendPot, hEq]
        simp [ih, hEqSum]
      | receive e' pkt' =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeSendPot u e = edgeSendPot (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.receive e' pkt' : Act p.edge M) = .absent
          · simp [edgeSendPot, step_node_other hStep hAct]
          · have hLoc := step_node_local hStep hAct
            rcases hLoc with ⟨_, hEq⟩; simp [edgeSendPot, hEq]
        simp [ih, hEqSum]
      | internal j _ =>
        have hEqSum : ∀ e : SyncEdge p.edge, edgeSendPot u e = edgeSendPot (r.stateAt k) e := by
          intro e
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.internal j () : Act p.edge M) = .absent
          · simp [edgeSendPot, step_node_other hStep hAct]
          · have hLoc := step_node_local hStep hAct
            rcases hLoc with ⟨rfl, hReady, hEq⟩
            have hSentT := hReady.2.1 e.1.2 e.2
            simp [edgeSendPot, hEq, advanceState, hSentT]
        simp [ih, hEqSum]
      | send e0 pkt =>
        have hLoc0 := step_node_local hStep (v := e0.1.1)
          (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
        rcases hLoc0 with ⟨_, _, hSentF, _, hEq0⟩
        have hEqSum : ∑ e : SyncEdge p.edge, edgeSendPot u e =
            (∑ e : SyncEdge p.edge, edgeSendPot (r.stateAt k) e) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
          have hAt0 : edgeSendPot u e0 = edgeSendPot (r.stateAt k) e0 + 1 := by
            simp [edgeSendPot, hEq0, hSentF]
          have hRest : ∀ e ∈ Finset.univ.erase e0, edgeSendPot u e = edgeSendPot (r.stateAt k) e := by
            intro e he
            have hNe : e ≠ e0 := (Finset.mem_erase.mp he).1
            by_cases hSrc : e.1.1 = e0.1.1
            · have hTgtNe : e.1.2 ≠ e0.1.2 := by
                intro hT; apply hNe; apply Subtype.ext; exact Prod.ext hSrc hT
              unfold edgeSendPot
              rw [hSrc, hEq0]
              simp [Function.update_of_ne hTgtNe]
            · have hAbs : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) (.send e0 pkt : Act p.edge M) = .absent := by
                simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hSrc]
              simp [edgeSendPot, step_node_other hStep hAbs]
          rw [hAt0, Finset.sum_congr rfl hRest]; ring
        rw [ih, hEqSum]

/-- Exact message complexity of `LocalSync`: if every node's round is `< R` (or `≤ R` with
no round-`R` sends yet), total sends in `[0, k)` are at most `R * |E|`. -/
theorem localSync_sends_le_rounds_mul_edges (run : r.IsExecution (network p input))
    (k R : Nat) (hBnd : ∀ e : SyncEdge p.edge, edgeSendPot (r.stateAt k) e ≤ R) :
    prefixSends r k ≤ R * Fintype.card (SyncEdge p.edge) := by
  rw [localSync_prefix_sends_eq_sum run k]
  calc ∑ e : SyncEdge p.edge, edgeSendPot (r.stateAt k) e
      ≤ ∑ _e : SyncEdge p.edge, R := Finset.sum_le_sum (fun e _ => hBnd e)
    _ = Fintype.card (SyncEdge p.edge) * R := by simp
    _ = R * Fintype.card (SyncEdge p.edge) := Nat.mul_comm _ _

/-- **Standalone Prefix State Agreement (§16.1 Safety)**: holds on EVERY execution prefix
with NO fairness and NO `NoStops` assumption. -/
theorem localSync_state_eq_synchronous (run : r.IsExecution (network p input))
    (k : Nat) (v : Fin n) :
    (node (r.stateAt k) v).state = Synchronous.run p input (node (r.stateAt k) v).round v :=
  (localSync_safety_invariant run k).1 v

/-- **Symmetric Round-Gap Bound**: on a symmetric graph, adjacent nodes differ by at most `1` round. -/
theorem localSync_round_gap_symm (run : r.IsExecution (network p input))
    (hSymm : ∀ a b, p.edge a b = p.edge b a) (k : Nat) {u v : Fin n} (hEdge : p.edge u v = true) :
    (node (r.stateAt k) v).round ≤ (node (r.stateAt k) u).round + 1 ∧
    (node (r.stateAt k) u).round ≤ (node (r.stateAt k) v).round + 1 :=
  ⟨localSync_round_gap_le_one run k hEdge,
   localSync_round_gap_le_one run k (by rw [hSymm]; exact hEdge)⟩

/-- **Exact Upper Bound from Node Rounds (no `edgeSendPot` in statement)**:
if every node is at round `≤ R` (and hasn't started sending round `R`), `prefixSends r k ≤ R * |E|`. -/
theorem localSync_sends_le_of_rounds_le (run : r.IsExecution (network p input))
    (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round ≤ R ∧
      ((node (r.stateAt k) v).round = R → ∀ w, (node (r.stateAt k) v).sent w = false)) :
    prefixSends r k ≤ R * Fintype.card (SyncEdge p.edge) := by
  apply localSync_sends_le_rounds_mul_edges run k R
  intro e
  unfold edgeSendPot
  have ⟨hLe, hEq⟩ := hR e.1.1
  by_cases hE : (node (r.stateAt k) e.1.1).round = R
  · rw [hE, hEq hE e.1.2]; simp
  · split_ifs <;> omega

/-- **Unconditional Upper Bound from Node Rounds**:
if every node is at round `≤ R`, `prefixSends r k ≤ (R + 1) * |E|`. -/
theorem localSync_sends_le_succ_of_rounds_le (run : r.IsExecution (network p input))
    (k R : Nat) (hR : ∀ v : Fin n, (node (r.stateAt k) v).round ≤ R) :
    prefixSends r k ≤ (R + 1) * Fintype.card (SyncEdge p.edge) := by
  apply localSync_sends_le_rounds_mul_edges run k (R + 1)
  intro e
  unfold edgeSendPot
  have hLe := hR e.1.1
  split_ifs <;> omega

/-- **Matching Lower Bound from Node Rounds**:
if every node has reached round `≥ R`, then at least `R * |E|` packets have been sent. -/
theorem localSync_sends_ge_of_rounds_ge (run : r.IsExecution (network p input))
    (k R : Nat) (hR : ∀ v : Fin n, R ≤ (node (r.stateAt k) v).round) :
    R * Fintype.card (SyncEdge p.edge) ≤ prefixSends r k := by
  rw [localSync_prefix_sends_eq_sum run k]
  calc R * Fintype.card (SyncEdge p.edge)
      = Fintype.card (SyncEdge p.edge) * R := Nat.mul_comm _ _
    _ = ∑ _e : SyncEdge p.edge, R := by simp
    _ ≤ ∑ e : SyncEdge p.edge, edgeSendPot (r.stateAt k) e := by
        apply Finset.sum_le_sum
        intro e _
        unfold edgeSendPot
        have hGe := hR e.1.1
        split_ifs <;> omega

/-- **Exact `|E|` Messages per Completed Global Round**:
at any global boundary where every node is at round `R` with no round-`R` sends yet,
`prefixSends r k = R * |E|` exactly. -/
theorem localSync_sends_eq_at_global_round (run : r.IsExecution (network p input))
    (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round = R ∧ ∀ w, (node (r.stateAt k) v).sent w = false) :
    prefixSends r k = R * Fintype.card (SyncEdge p.edge) :=
  Nat.le_antisymm
    (localSync_sends_le_of_rounds_le run k R (fun v => ⟨(hR v).1.le, fun _ => (hR v).2⟩))
    (localSync_sends_ge_of_rounds_ge run k R (fun v => (hR v).1.ge))

/-- Per-edge FIFO queue length bound: on any edge `e = (u, v)`, `transit.length` is at most
`edgeSendPot s e - (if round v > 0 then ...)` — specifically, on any symmetric graph
(`∀ a b, p.edge a b = p.edge b a`), `transit s e` has strictly increasing rounds in
`[round v, round u]`? Even simpler: every packet in `transit s e` has round `≥ (node s e.1.2).round`
or was already received? Wait: track `recvCount e`! Actually `transit s e` only holds packets
whose rounds are strictly increasing (every send on `e` increases `edgeSendPot` by 1 and has
`pkt.round = edgeSendPot_before`), and on symmetric graphs every packet with `pkt.round < round v`
was ALREADY popped before `v` advanced past `pkt.round`! Let's prove the exact strictly-increasing
round-list invariant on `transit s e`! -/
private lemma localSync_transit_rounds_strict (run : r.IsExecution (network p input)) (k : Nat)
    (e : SyncEdge p.edge) :
    (transit (r.stateAt k) e).Pairwise (fun a b => a.round < b.round) ∧
    (∀ pkt ∈ transit (r.stateAt k) e, pkt.round < edgeSendPot (r.stateAt k) e) ∧
    (∀ pkt ∈ transit (r.stateAt k) e, (node (r.stateAt k) e.1.2).inbox pkt.round e.1.1 = none) := by
  induction k with
  | zero =>
    have h0 : transit (r.stateAt 0) e = [] := run.1 (.inr e)
    simp [h0]
  | succ k ih =>
    rcases ih with ⟨hPair, hLtPot, hNotRecv⟩
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq]; exact ⟨hPair, hLtPot, hNotRecv⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost]
      have hPotMono : edgeSendPot (r.stateAt k) e ≤ edgeSendPot u e := by
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) a = .absent
        · rw [edgeSendPot, edgeSendPot, step_node_other hStep hAct]
        · have hLoc := step_node_local hStep hAct
          cases a with
          | invoke _ x => exact x.elim
          | respond _ y => exact y.elim
          | stop _ => rcases hLoc with ⟨_, hEq⟩; simp [edgeSendPot, hEq]
          | receive _ _ => rcases hLoc with ⟨_, hEq⟩; simp [edgeSendPot, hEq]
          | internal _ _ =>
            rcases hLoc with ⟨rfl, hReady, hEq⟩
            simp [edgeSendPot, hEq, advanceState, hReady.2.1 e.1.2 e.2]
          | send e' pkt' =>
            rcases hLoc with ⟨hSrc, _, hSF, _, hEq⟩
            by_cases hw : e.1.2 = e'.1.2
            · simp [edgeSendPot, hEq, hw, hSF]
            · simp [edgeSendPot, hEq, Function.update_of_ne hw]
      cases a with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop j =>
        rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)]
        refine ⟨hPair, fun pkt hp => lt_of_lt_of_le (hLtPot pkt hp) hPotMono, fun pkt hp => ?_⟩
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.stop j : Act p.edge M) = .absent
        · rw [step_node_other hStep hAct]; exact hNotRecv pkt hp
        · have hLoc := step_node_local hStep hAct
          rcases hLoc with ⟨_, hEq⟩; simp [hEq, hNotRecv pkt hp]
      | internal j _ =>
        rw [step_transit_other hStep (fun _ => ⟨by simp, by simp⟩)]
        refine ⟨hPair, fun pkt hp => lt_of_lt_of_le (hLtPot pkt hp) hPotMono, fun pkt hp => ?_⟩
        by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.internal j () : Act p.edge M) = .absent
        · rw [step_node_other hStep hAct]; exact hNotRecv pkt hp
        · have hLoc := step_node_local hStep hAct
          rcases hLoc with ⟨_, _, hEq⟩; simp [hEq, advanceState, hNotRecv pkt hp]
      | send e' pkt' =>
        by_cases hEE : e' = e
        · cases hEE
          rw [step_transit_send_self hStep]
          have hLoc0 := step_node_local hStep (v := e.1.1)
            (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          rcases hLoc0 with ⟨_, _, hSF, hPktEq, hEq0⟩
          have hPotEq : edgeSendPot (r.stateAt k) e = pkt'.round := by
            rw [hPktEq]; simp [edgeSendPot, hSF]
          have hPotPost : edgeSendPot u e = pkt'.round + 1 := by
            rw [hPktEq]; simp [edgeSendPot, hEq0]
          refine ⟨List.pairwise_append.mpr ⟨hPair, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩, ?_, ?_⟩
          · simp only [List.mem_singleton] at hb; subst hb
            rw [← hPotEq]; exact hLtPot a ha
          · intro pkt hp
            rcases List.mem_append.mp hp with hO | hN
            · exact lt_of_lt_of_le (hLtPot pkt hO) hPotMono
            · simp only [List.mem_singleton] at hN; subst hN; omega
          · intro pkt hp
            have hInEq : (node u e.1.2).inbox = (node (r.stateAt k) e.1.2).inbox := by
              by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.send e pkt' : Act p.edge M) = .absent
              · rw [step_node_other hStep hAct]
              · have hLoc := step_node_local hStep hAct
                rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]
            rw [hInEq]
            rcases List.mem_append.mp hp with hO | hN
            · exact hNotRecv pkt hO
            · simp only [List.mem_singleton] at hN; subst hN
              cases hB : (node (r.stateAt k) e.1.2).inbox pkt.round e.1.1 with
              | none => rfl
              | some pay =>
                have hSnd := (localSync_safety_invariant run k).2.2 e.1.2 pkt.round e.1.1 pay hB
                rw [hPktEq] at hSnd
                rcases hSnd.2.2 with hLt | ⟨_, hT⟩
                · dsimp only at hLt; omega
                · rw [hSF] at hT; cases hT
        · rw [step_transit_other hStep (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]
          refine ⟨hPair, fun pkt hp => lt_of_lt_of_le (hLtPot pkt hp) hPotMono, fun pkt hp => ?_⟩
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.send e' pkt' : Act p.edge M) = .absent
          · rw [step_node_other hStep hAct]; exact hNotRecv pkt hp
          · have hLoc := step_node_local hStep hAct
            rcases hLoc with ⟨_, _, _, _, hEq⟩; rw [hEq]; exact hNotRecv pkt hp
      | receive e' pkt' =>
        by_cases hEE : e' = e
        · cases hEE
          have hPop := step_transit_receive_self hStep
          rw [hPop] at hPair
          rcases List.pairwise_cons.mp hPair with ⟨hHeadLt, hPairTail⟩
          have hLocR := step_node_local hStep (v := e.1.2)
            (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
          rcases hLocR with ⟨_, hEqR⟩
          refine ⟨hPairTail,
            fun pkt hp => lt_of_lt_of_le (hLtPot pkt (by rw [hPop]; exact List.mem_cons_of_mem _ hp)) hPotMono,
            fun pkt hp => ?_⟩
          rw [hEqR]; dsimp only
          have hNeR : pkt.round ≠ pkt'.round := Nat.ne_of_gt (hHeadLt pkt hp)
          simp only [hNeR, false_and, ↓reduceIte]
          exact hNotRecv pkt (by rw [hPop]; exact List.mem_cons_of_mem _ hp)
        · rw [step_transit_other hStep (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]
          refine ⟨hPair, fun pkt hp => lt_of_lt_of_le (hLtPot pkt hp) hPotMono, fun pkt hp => ?_⟩
          by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) (.receive e' pkt' : Act p.edge M) = .absent
          · rw [step_node_other hStep hAct]; exact hNotRecv pkt hp
          · have hLoc := step_node_local hStep hAct
            rcases hLoc with ⟨hTgt, hEq⟩
            have hSrcNe : e.1.1 ≠ e'.1.1 := by
              intro hS; apply hEE; apply Subtype.ext; exact Prod.ext hS.symm hTgt
            rw [hEq]; dsimp only
            simp only [hSrcNe, and_false, ↓reduceIte]
            exact hNotRecv pkt hp

/-- On any symmetric graph (`∀ u v, p.edge u v = p.edge v u`), every FIFO channel holds
at most `2` packets at every step `k`! -/
theorem localSync_transit_length_le_two (run : r.IsExecution (network p input))
    (hSymm : ∀ u v, p.edge u v = p.edge v u) (e : SyncEdge p.edge) (k : Nat) :
    (transit (r.stateAt k) e).length ≤ 2 := by
  obtain ⟨hPair, hLtPot, hNotRecv⟩ := localSync_transit_rounds_strict run k e
  have hRevEdge : p.edge e.1.2 e.1.1 = true := by rw [hSymm]; exact e.2
  have hGap := localSync_round_gap_le_one run k hRevEdge
  -- Every `pkt ∈ transit` has `round(target) ≤ pkt.round` (otherwise `target` already advanced
  -- past `pkt.round`, so `inbox pkt.round source` would be `some _`, contradicting `hNotRecv`!).
  have hGeTgt : ∀ pkt ∈ transit (r.stateAt k) e, (node (r.stateAt k) e.1.2).round ≤ pkt.round := by
    intro pkt hp
    by_contra hLt
    push Not at hLt
    -- Since `pkt.round < round(e.1.2)` at `k` and `round = 0` at `0`, there was a step `j < k`
    -- where `e.1.2` advanced from `pkt.round` to `pkt.round + 1`, so `inbox pkt.round e.1.1` became `some`!
    have hEx : ∃ j < k, (node (r.stateAt j) e.1.2).round = pkt.round ∧
        (node (r.stateAt (j + 1)) e.1.2).round = pkt.round + 1 := by
      have h0 : (node (r.stateAt 0) e.1.2).round = 0 := by
        have hI := run.1 (.inl e.1.2); change node (r.stateAt 0) e.1.2 = _ at hI; rw [hI]; rfl
      have hFind : ∀ t, pkt.round < (node (r.stateAt t) e.1.2).round →
          ∃ j < t, (node (r.stateAt j) e.1.2).round = pkt.round ∧
            (node (r.stateAt (j + 1)) e.1.2).round = pkt.round + 1 := by
        intro t
        induction t with
        | zero => rw [h0]; omega
        | succ t' iht =>
          intro hLt'
          by_cases hPrev : pkt.round < (node (r.stateAt t') e.1.2).round
          · obtain ⟨j, hj, h1, h2⟩ := iht hPrev
            exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
          · have hStepR := localSync_round_step run t' e.1.2
            exact ⟨t', Nat.lt_succ_self t', by omega, by omega⟩
      exact hFind k hLt
    obtain ⟨j, hjLt, hRJ, hRJ1⟩ := hEx
    cases hEvJ : r.events.get? j with
    | none =>
      have hEq : r.stateAt (j + 1) = r.stateAt j := by simp [Path.stateAt, hEvJ]
      rw [hEq] at hRJ1; omega
    | some evJ =>
      rcases evJ with ⟨aJ, uJ⟩
      have hPostJ : r.stateAt (j + 1) = uJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j aJ uJ hEvJ
      rw [hPostJ] at hRJ1
      have hActJ : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) aJ ≠ .absent := by
        intro hAbs; rw [step_node_other hStepJ hAbs] at hRJ1; omega
      have hLocJ := step_node_local hStepJ hActJ
      cases aJ with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ => rcases hLocJ with ⟨_, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | send _ _ => rcases hLocJ with ⟨_, _, _, _, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | receive _ _ => rcases hLocJ with ⟨_, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | internal _ _ =>
        rcases hLocJ with ⟨_, hReadyJ, _⟩
        have hSomeJ := hReadyJ.2.2 e.1.1 e.2
        rw [hRJ] at hSomeJ
        have hSomeK := localSync_inbox_mono run (Nat.le_of_lt hjLt) e.1.2 e.1.1 pkt.round hSomeJ
        rw [hNotRecv pkt hp] at hSomeK; cases hSomeK
  -- Now `transit` is a list with strictly increasing `.round` in `[round(target), edgeSendPot(e) - 1]`,
  -- and `edgeSendPot(e) ≤ round(source) + 1 ≤ round(target) + 2`, so at most 2 distinct values!
  have hPotLe : edgeSendPot (r.stateAt k) e ≤ (node (r.stateAt k) e.1.2).round + 2 := by
    unfold edgeSendPot; split_ifs <;> omega
  cases hL : transit (r.stateAt k) e with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      cases tl2 with
      | nil => simp
      | cons c tl3 =>
        exfalso
        rw [hL] at hPair hLtPot hGeTgt
        have haGe := hGeTgt a (by simp)
        have hcLt := hLtPot c (by simp)
        have hab : a.round < b.round := (List.pairwise_cons.mp hPair).1 b (by simp)
        have hbc : b.round < c.round := (List.pairwise_cons.mp (List.pairwise_cons.mp hPair).2).1 c (by simp)
        omega

end SafetyAndMessages

section LivenessAndTime

variable {n : Nat} {I S M : Type} {p : Protocol n I S M} {input : Fin n → I}
variable {r : Path (Config p.edge S M) (Act p.edge M)}

private lemma send_task_enabled (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (e : SyncEdge p.edge) (hNotSent : (node (r.stateAt k) e.1.1).sent e.1.2 = false) :
    (tasks p input).Enabled ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  let pkt : Packet M := ⟨(node s e.1.1).round, p.send e.1.1 (node s e.1.1).state e.1.2⟩
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl e.1.1) (.inl ⟨e, rfl⟩)).mpr ?_
  exact ⟨.send e pkt, { node s e.1.1 with sent := Function.update (node s e.1.1).sent e.1.2 true },
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, localSync_running run noStops k e.1.1, hNotSent, rfl, rfl⟩⟩

private lemma advance_task_enabled (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (k : Nat) (v : Fin n)
    (hSentAll : ∀ w, p.edge v w = true → (node (r.stateAt k) v).sent w = true)
    (hRecvAll : ∀ u, p.edge u v = true → ((node (r.stateAt k) v).inbox (node (r.stateAt k) v).round u).isSome = true) :
    (tasks p input).Enabled ⟨.inl v, .inr ()⟩ (r.stateAt k) := by
  let s := r.stateAt k
  let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
  refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
    s (.inl v) (.inr ())).mpr ?_
  exact ⟨.internal v (), advanceState p v (node s v),
    by simp [family, PointToPoint.localTasks, processTasks, taskOf],
    ⟨rfl, ⟨localSync_running run noStops k v, hSentAll, hRecvAll⟩, rfl⟩⟩

/-- Every sent packet on edge `e` with round `R` is eventually received into `target`'s inbox. -/
private lemma round_packet_sent_or_in_inbox (run : r.IsExecution (network p input))
    (k R : Nat) (e : SyncEdge p.edge)
    (hSent : R < (node (r.stateAt k) e.1.1).round ∨
      (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sent e.1.2 = true)) :
    ∃ j < k, ∃ pkt u, r.events.get? j = some (.send e pkt, u) ∧ pkt.round = R := by
  induction k with
  | zero =>
    have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
    rw [h0] at hSent; simp [initialLocal] at hSent
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none =>
      have hEq : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hEq] at hSent
      obtain ⟨j, hj, pkt, u, hJ, hR⟩ := ih hSent
      exact ⟨j, Nat.lt_succ_of_lt hj, pkt, u, hJ, hR⟩
    | some ev =>
      rcases ev with ⟨a, u⟩
      have hPost : r.stateAt (k + 1) = u := by simp [Path.stateAt, hEv]
      have hStep := run.2 k a u hEv
      rw [hPost] at hSent
      by_cases hAct : PointToPoint.role (syncTopology p.edge) (.inl e.1.1) a = .absent
      · rw [step_node_other hStep hAct] at hSent
        obtain ⟨j, hj, pkt, v, hJ, hR⟩ := ih hSent
        exact ⟨j, Nat.lt_succ_of_lt hj, pkt, v, hJ, hR⟩
      · have hLoc := step_node_local hStep hAct
        cases a with
        | invoke _ x => exact x.elim
        | respond _ y => exact y.elim
        | stop _ =>
          rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hSent
          obtain ⟨j, hj, pkt, v, hJ, hR⟩ := ih hSent
          exact ⟨j, Nat.lt_succ_of_lt hj, pkt, v, hJ, hR⟩
        | receive _ _ =>
          rcases hLoc with ⟨_, hEq⟩; rw [hEq] at hSent
          obtain ⟨j, hj, pkt, v, hJ, hR⟩ := ih hSent
          exact ⟨j, Nat.lt_succ_of_lt hj, pkt, v, hJ, hR⟩
        | internal _ _ =>
          rcases hLoc with ⟨_, hReady, hEq⟩; rw [hEq] at hSent
          unfold advanceState at hSent; dsimp only at hSent
          have hPrev : R < (node (r.stateAt k) e.1.1).round ∨
              (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sent e.1.2 = true) := by
            rcases hSent with hLt | ⟨_, hF⟩
            · by_cases hEqR : R = (node (r.stateAt k) e.1.1).round
              · exact Or.inr ⟨hEqR, hReady.2.1 e.1.2 e.2⟩
              · exact Or.inl (by omega)
            · cases hF
          obtain ⟨j, hj, pkt, v, hJ, hR⟩ := ih hPrev
          exact ⟨j, Nat.lt_succ_of_lt hj, pkt, v, hJ, hR⟩
        | send e' pkt' =>
          rcases hLoc with ⟨hSrcEq, _, _, hPktEq, hEq⟩; rw [hEq] at hSent; dsimp only at hSent
          by_cases hNew : e' = e ∧ R = (node (r.stateAt k) e.1.1).round
          · rcases hNew with ⟨rfl, rfl⟩
            exact ⟨k, Nat.lt_succ_self k, pkt', u, hEv, by rw [hPktEq]⟩
          · have hPrev : R < (node (r.stateAt k) e.1.1).round ∨
                (R = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sent e.1.2 = true) := by
              rcases hSent with hLt | ⟨hEqR, hT⟩
              · exact Or.inl hLt
              · refine Or.inr ⟨hEqR, ?_⟩
                have hTgtNe : e.1.2 ≠ e'.1.2 := by
                  intro hTgt; apply hNew
                  exact ⟨Subtype.ext (Prod.ext hSrcEq hTgt.symm), hEqR⟩
                simpa [Function.update_of_ne hTgtNe] using hT
            obtain ⟨j, hj, pkt, v, hJ, hR⟩ := ih hPrev
            exact ⟨j, Nat.lt_succ_of_lt hj, pkt, v, hJ, hR⟩

/-- Weak-fairness liveness: every node reaches every round `R` in any stop-free weakly fair
`LocalSync` execution. -/
theorem localSync_all_rounds_reached (fair : r.IsFairExecution (tasks p input))
    (noStops : NoStops r) (R : Nat) (v : Fin n) :
    ∃ k, (node (r.stateAt k) v).round = R := by
  have hGe : ∀ R' : Nat, ∀ w : Fin n, ∃ k, R' ≤ (node (r.stateAt k) w).round := by
    intro R'
    induction R' with
    | zero => intro w; exact ⟨0, Nat.zero_le _⟩
    | succ R' ih =>
      -- Step 1: every edge `e` eventually sends and delivers its round-`R'` packet!
      have hEdgeDone : ∀ e : SyncEdge p.edge,
          ∃ k, ((node (r.stateAt k) e.1.2).inbox R' e.1.1).isSome = true ∧
            (R' < (node (r.stateAt k) e.1.1).round ∨
              (R' = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sent e.1.2 = true)) := by
        intro e
        obtain ⟨k0, hk0⟩ := ih e.1.1
        -- First ensure round-`R'` packet has been sent on `e` by some `k1 ≥ k0`:
        have hSentBy : ∃ k1 ≥ k0,
            R' < (node (r.stateAt k1) e.1.1).round ∨
              (R' = (node (r.stateAt k1) e.1.1).round ∧ (node (r.stateAt k1) e.1.1).sent e.1.2 = true) := by
          by_cases hAlready : R' < (node (r.stateAt k0) e.1.1).round ∨
              (R' = (node (r.stateAt k0) e.1.1).round ∧ (node (r.stateAt k0) e.1.1).sent e.1.2 = true)
          · exact ⟨k0, le_rfl, hAlready⟩
          · have hEqR : (node (r.stateAt k0) e.1.1).round = R' := by omega
            have hSF : (node (r.stateAt k0) e.1.1).sent e.1.2 = false := by
              cases hS : (node (r.stateAt k0) e.1.1).sent e.1.2 with
              | false => rfl
              | true => exact (hAlready (Or.inr ⟨hEqR.symm, hS⟩)).elim
            -- Weak fairness on send task `⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩`:
            rcases fair.2 ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ with hOcc | hDis
            · obtain ⟨j, hge, a, u, hEvJ, hMem⟩ := hOcc k0
              have hMono : (node (r.stateAt k0) e.1.1).round ≤ (node (r.stateAt j) e.1.1).round :=
                localSync_round_mono fair.1 e.1.1 hge
              change taskOf e.1.1 a = some (.inl ⟨e, rfl⟩) at hMem
              cases a with
              | send e' pkt =>
                simp only [taskOf] at hMem
                split_ifs at hMem with hSrc
                · have hEqE : e' = e := by
                    have hIn := Sum.inl.inj (Option.some.inj hMem)
                    exact congrArg Subtype.val hIn
                  subst hEqE
                  have hLoc := step_node_local (fair.1.2 j (.send e' pkt) u hEvJ)
                    (v := e'.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
                  rcases hLoc with ⟨_, _, _, _, hEqU⟩
                  have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
                  refine ⟨j + 1, by omega, ?_⟩
                  rw [hPost, hEqU]; dsimp only
                  by_cases hGt : R' < (node (r.stateAt j) e'.1.1).round
                  · exact Or.inl hGt
                  · exact Or.inr ⟨by omega, by simp⟩
              | invoke _ x => exact x.elim
              | respond _ y => exact y.elim
              | stop _ | receive _ _ => simp [taskOf] at hMem
              | internal _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            · obtain ⟨j, hge, hNotEn⟩ := hDis k0
              have hMono : (node (r.stateAt k0) e.1.1).round ≤ (node (r.stateAt j) e.1.1).round :=
                localSync_round_mono fair.1 e.1.1 hge
              refine ⟨j, hge, ?_⟩
              by_cases hGt : R' < (node (r.stateAt j) e.1.1).round
              · exact Or.inl hGt
              · refine Or.inr ⟨by omega, ?_⟩
                cases hS : (node (r.stateAt j) e.1.1).sent e.1.2 with
                | true => rfl
                | false => exact (hNotEn (send_task_enabled fair.1 noStops j e hS)).elim
        obtain ⟨k1, _, hSent1⟩ := hSentBy
        obtain ⟨jS, hjSLt, pkt, uS, hEvS, hPktR⟩ := round_packet_sent_or_in_inbox fair.1 k1 R' e hSent1
        obtain ⟨jR, hjRLt, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints p input) (processTasks p input) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e pkt) uR hEvR)
          (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
        rcases hLocR with ⟨_, hEqR⟩
        have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
        have hBoxR : ((node (r.stateAt (jR + 1)) e.1.2).inbox R' e.1.1).isSome = true := by
          rw [hPostR, hEqR]; simp [hPktR]
        let k2 := max k1 (jR + 1)
        exact ⟨k2, localSync_inbox_mono fair.1 (le_max_right _ _) e.1.2 e.1.1 R' hBoxR,
          by
            have hM : ∀ t, k1 ≤ t →
                R' < (node (r.stateAt t) e.1.1).round ∨
                  (R' = (node (r.stateAt t) e.1.1).round ∧ (node (r.stateAt t) e.1.1).sent e.1.2 = true) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => exact hSent1
              | succ t' _ iht' =>
                cases hEvT : r.events.get? t' with
                | none => simpa [Path.stateAt, hEvT] using iht'
                | some evT =>
                  rcases evT with ⟨aT, uT⟩
                  have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                  rw [hPT]; exact sentFlag_preserved (fair.1.2 t' aT uT hEvT) e.1.1 e.1.2 R' iht'
            exact hM k2 (le_max_left _ _)⟩
      -- Step 2: take `kAll` after `ih w` and all `hEdgeDone e`, then `advance` at `w` fires!
      intro w
      classical
      choose kE hkE using hEdgeDone
      obtain ⟨kw0, hkw0⟩ := ih w
      let kAll := max kw0 (Finset.univ.sup kE)
      have hMonoW : R' ≤ (node (r.stateAt kAll) w).round :=
        hkw0.trans (localSync_round_mono fair.1 w (le_max_left _ _))
      by_cases hAlready : R' + 1 ≤ (node (r.stateAt kAll) w).round
      · exact ⟨kAll, hAlready⟩
      · have hEqR : (node (r.stateAt kAll) w).round = R' := by omega
        -- Every outgoing edge of `w` is sent and every incoming edge of `w` is in `inbox R'` at all `j ≥ kAll`
        -- as long as `round w = R'`!
        have hReadyAt : ∀ j, kAll ≤ j → (node (r.stateAt j) w).round = R' →
            (tasks p input).Enabled ⟨.inl w, .inr ()⟩ (r.stateAt j) := by
          intro j hj hRJ
          apply advance_task_enabled fair.1 noStops j w
          · intro u hu
            let e : SyncEdge p.edge := ⟨(w, u), hu⟩
            have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
            have hS := (hkE e).2
            have hM : ∀ t, kE e ≤ t →
                R' < (node (r.stateAt t) w).round ∨
                  (R' = (node (r.stateAt t) w).round ∧ (node (r.stateAt t) w).sent u = true) := by
              intro t ht
              induction t, ht using Nat.le_induction with
              | base => exact hS
              | succ t' _ iht' =>
                cases hEvT : r.events.get? t' with
                | none => simpa [Path.stateAt, hEvT] using iht'
                | some evT =>
                  rcases evT with ⟨aT, uT⟩
                  have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                  rw [hPT]; exact sentFlag_preserved (fair.1.2 t' aT uT hEvT) w u R' iht'
            rcases hM j hLeJ with hLt | ⟨_, hT⟩
            · omega
            · exact hT
          · intro u hu
            rw [hRJ]
            let e : SyncEdge p.edge := ⟨(u, w), hu⟩
            have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
            exact localSync_inbox_mono fair.1 hLeJ w u R' (hkE e).1
        rcases fair.2 ⟨.inl w, .inr ()⟩ with hOcc | hDis
        · obtain ⟨j, hge, a, u, hEvJ, hMem⟩ := hOcc kAll
          have hMonoJ : (node (r.stateAt kAll) w).round ≤ (node (r.stateAt j) w).round :=
            localSync_round_mono fair.1 w hge
          change taskOf w a = some (.inr ()) at hMem
          cases a with
          | internal j' _ =>
            simp only [taskOf] at hMem
            split_ifs at hMem with hj'
            · cases hj'
              have hLoc := step_node_local (fair.1.2 j (.internal w ()) u hEvJ)
                (v := w) (by simp [PointToPoint.role, PointToPoint.control])
              rcases hLoc with ⟨_, _, hEqU⟩
              have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
              exact ⟨j + 1, by rw [hPost, hEqU]; unfold advanceState; dsimp only; omega⟩
          | invoke _ x => exact x.elim
          | respond _ y => exact y.elim
          | stop _ | receive _ _ => simp [taskOf] at hMem
          | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
        · obtain ⟨j, hge, hNotEn⟩ := hDis kAll
          have hMonoJ : (node (r.stateAt kAll) w).round ≤ (node (r.stateAt j) w).round :=
            localSync_round_mono fair.1 w hge
          by_cases hGt : R' + 1 ≤ (node (r.stateAt j) w).round
          · exact ⟨j, hGt⟩
          · exact (hNotEn (hReadyAt j hge (by omega))).elim
  -- Since `round` starts at `0`, increments by at most `1`, and reaches `≥ R`, it hits `= R`!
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
      · obtain ⟨j, hj, hEq⟩ := iht hPrev
        exact ⟨j, Nat.le_succ_of_le hj, hEq⟩
      · have hStep := localSync_round_step fair.1 t' v
        exact ⟨t' + 1, le_rfl, by omega⟩
  obtain ⟨j, _, hEq⟩ := hHit k hk
  exact ⟨j, hEq⟩

/-- **Main §16.2 Simulation Theorem**: every stop-free weakly fair `LocalSync` execution
faithfully simulates `Synchronous.Protocol p` on `input`. -/
theorem localSync_simulates_synchronous (fair : r.IsFairExecution (tasks p input))
    (noStops : NoStops r) :
    SimulatesSynchronous p input r
      (fun s v => (node s v).round) (fun s v => (node s v).state) where
  startZero v := by
    have h0 := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  roundMono v := localSync_round_mono fair.1 v
  stateSound k v := (localSync_safety_invariant fair.1 k).1 v
  allRoundsReached R v := localSync_all_rounds_reached fair noStops R v

/-- Wire delivery cap for `LocalSync`: every sent packet on `e` at step `j` is received
at some step `j' > j` with `time (j' + 1) ≤ time (j + 1) + wireD`. -/
def WireDeliveryCap (r : Path (Config p.edge S M) (Act p.edge M))
    (time : Nat → ℝ≥0) (wireD : ℝ≥0) : Prop :=
  ∀ (e : SyncEdge p.edge) (j : Nat) (pkt : Packet M) (u : Config p.edge S M),
    r.events.get? j = some (.send e pkt, u) →
    ∃ j' > j, ∃ v, r.events.get? j' = some (.receive e pkt, v) ∧
      time (j' + 1) ≤ time (j + 1) + wireD

/-- Derives `WireDeliveryCap r time (Q * d_wire)` from concrete FIFO head-delivery caps
`d_wire` and global transit occupancy `≤ Q`. -/
theorem wire_delivery_cap_of_fifo_cap {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {Q : Nat} {d_wire : ℝ≥0}
    (run : r.IsExecution (network p input))
    (clock : r.Admissible (tasks p input) bound time)
    (lenBound : ∀ e k, (transit (r.stateAt k) e).length ≤ Q)
    (fifoCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire) :
    WireDeliveryCap r time ((Q : ℝ≥0) * d_wire) := by
  intro e j pkt u hEvJ
  obtain ⟨bDur, hbEq, hbLe⟩ := fifoCap e
  have hPostJ : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
  have hApp : transit u e = transit (r.stateAt j) e ++ [pkt] := step_transit_send_self (run.2 j (.send e pkt) u hEvJ)
  have hInTr : ∃ pre suf, transit (r.stateAt (j + 1)) e = pre ++ pkt :: suf := by
    rw [hPostJ, hApp]; exact ⟨transit (r.stateAt j) e, [], by simp⟩
  have hPreLe : ∀ k pre suf, transit (r.stateAt k) e = pre ++ pkt :: suf → pre.length + 1 ≤ Q := by
    intro k pre suf hEq
    have hL := lenBound e k; rw [hEq, List.length_append, List.length_cons] at hL; omega
  have hPeel : ∀ m, ∀ k, ∀ pre suf,
      transit (r.stateAt k) e = pre ++ pkt :: suf → pre.length = m →
      ∃ j' ≥ k, ∃ v, r.events.get? j' = some (.receive e pkt, v) ∧
        time (j' + 1) ≤ time k + ((m + 1 : Nat) : ℝ≥0) * d_wire := by
    intro m
    induction m with
    | zero =>
      intro k pre suf hEq hLen
      have hPreNil : pre = [] := List.eq_nil_of_length_eq_zero hLen
      subst hPreNil; simp only [List.nil_append] at hEq
      have hEn : (tasks p input).Enabled ⟨.inr e, ()⟩ (r.stateAt k) := by
        let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
        refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
          (r.stateAt k) (.inr e) ()).mpr ?_
        exact ⟨.receive e pkt, suf, ⟨pkt, by simp [PointToPoint.port]⟩,
          by simpa [transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
            SerialFIFO.single, SerialFIFO.channel] using hEq⟩
      obtain ⟨j', hge, ⟨a', v', hEv', hMem | hDis⟩, hTime'⟩ := clock.wait ⟨.inr e, ()⟩ k bDur hbEq hEn
      · have hExRecv : ∃ j1, k ≤ j1 ∧ j1 ≤ j' ∧ ∃ pkt1 v1, r.events.get? j1 = some (.receive e pkt1, v1) := by
          change ∃ m : Packet M, PointToPoint.port e a' = some (.receive, m) at hMem
          cases a' with
          | receive e' pkt' =>
            rcases hMem with ⟨m, hm⟩
            have hEqE : e' = e := by by_contra hne; simp [PointToPoint.port, hne] at hm
            subst hEqE; exact ⟨j', hge, le_rfl, pkt', v', hEv'⟩
          | invoke _ x => exact x.elim
          | respond _ y => exact y.elim
          | stop _ | internal _ _ | send _ _ =>
            rcases hMem with ⟨_, hm⟩; simp [PointToPoint.port] at hm
        classical
        let P := fun d => ∃ pkt1 v1, r.events.get? (k + d) = some (.receive e pkt1, v1)
        have hExD : ∃ d, P d := by
          obtain ⟨j1, h1, _, pkt1, v1, hEv1⟩ := hExRecv
          exact ⟨j1 - k, pkt1, v1, by rw [show k + (j1 - k) = j1 by omega]; exact hEv1⟩
        let d0 := Nat.find hExD
        obtain ⟨pkt1, v1, hEv1⟩ := Nat.find_spec hExD
        have hNoEarlier : ∀ d < d0, ∀ pkt' v', r.events.get? (k + d) ≠ some (.receive e pkt', v') :=
          fun d hd pkt' v' h => Nat.find_min hExD hd ⟨pkt', v', h⟩
        have hHeadPres : ∀ d ≤ d0, ∃ suf', transit (r.stateAt (k + d)) e = pkt :: suf' := by
          intro d hd
          induction d with
          | zero => exact ⟨suf, by simpa using hEq⟩
          | succ d' ihd =>
            obtain ⟨suf', hTr'⟩ := ihd (Nat.le_of_succ_le hd)
            cases hEvD : r.events.get? (k + d') with
            | none => exact ⟨suf', by rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD, hTr']⟩
            | some evD =>
              rcases evD with ⟨aD, uD⟩
              have hPD : r.stateAt (k + (d' + 1)) = uD := by
                rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD]
              rw [hPD]
              have hStepD := run.2 _ aD uD hEvD
              cases aD with
              | invoke _ x => exact x.elim
              | respond _ y => exact y.elim
              | stop _ | internal _ _ =>
                rw [step_transit_other hStepD (fun _ => ⟨by simp, by simp⟩)]; exact ⟨suf', hTr'⟩
              | send e' p' =>
                by_cases hEE : e' = e
                · subst hEE; rw [step_transit_send_self hStepD, hTr']; exact ⟨suf' ++ [p'], rfl⟩
                · rw [step_transit_other hStepD (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]; exact ⟨suf', hTr'⟩
              | receive e' p' =>
                by_cases hEE : e' = e
                · subst hEE; exact (hNoEarlier d' (Nat.lt_of_succ_le hd) p' uD hEvD).elim
                · rw [step_transit_other hStepD (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]; exact ⟨suf', hTr'⟩
        obtain ⟨suf', hTrD0⟩ := hHeadPres d0 le_rfl
        have hPop1 := step_transit_receive_self (run.2 _ (.receive e pkt1) v1 hEv1)
        rw [hTrD0] at hPop1
        cases List.cons.inj hPop1 |>.1
        have hd0Le : k + d0 ≤ j' := by
          obtain ⟨j1, h1, h2, pkt', v', hEv'⟩ := hExRecv
          have hLe : d0 ≤ j1 - k := Nat.find_min' hExD ⟨pkt', v', by rw [show k + (j1 - k) = j1 by omega]; exact hEv'⟩
          omega
        refine ⟨k + d0, Nat.le_add_right _ _, v1, hEv1, ?_⟩
        calc time (k + d0 + 1) ≤ time (j' + 1) := clock.mono (Nat.succ_le_succ hd0Le)
          _ ≤ time k + bDur.val := hTime'
          _ ≤ time k + d_wire := add_le_add le_rfl hbLe
          _ = time k + ((0 + 1 : Nat) : ℝ≥0) * d_wire := by simp
      · -- Disabled at `v' = r.stateAt (j' + 1)` means `transit` became `[]`, so a `.receive e _` occurred in `[k, j']`!
        have hExRecv : ∃ j1, k ≤ j1 ∧ j1 ≤ j' ∧ ∃ pkt1 v1, r.events.get? j1 = some (.receive e pkt1, v1) := by
          by_contra hNo
          push Not at hNo
          have hHeadPres : ∀ t, k ≤ t → t ≤ j' + 1 → ∃ suf', transit (r.stateAt t) e = pkt :: suf' := by
            intro t ht1 ht2
            induction t, ht1 using Nat.le_induction with
            | base => exact ⟨suf, hEq⟩
            | succ t' ht' iht =>
              obtain ⟨suf', hTr'⟩ := iht (Nat.le_of_succ_le ht2)
              cases hEvT : r.events.get? t' with
              | none => exact ⟨suf', by simp [Path.stateAt, hEvT, hTr']⟩
              | some evT =>
                rcases evT with ⟨aT, uT⟩
                have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                rw [hPT]
                have hStepT := run.2 t' aT uT hEvT
                cases aT with
                | invoke _ x => exact x.elim
                | respond _ y => exact y.elim
                | stop _ | internal _ _ =>
                  rw [step_transit_other hStepT (fun _ => ⟨by simp, by simp⟩)]; exact ⟨suf', hTr'⟩
                | send e' p' =>
                  by_cases hEE : e' = e
                  · subst hEE; rw [step_transit_send_self hStepT, hTr']; exact ⟨suf' ++ [p'], rfl⟩
                  · rw [step_transit_other hStepT (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]; exact ⟨suf', hTr'⟩
                | receive e' p' =>
                  by_cases hEE : e' = e
                  · subst hEE; exact (hNo t' ht' (by omega) p' uT hEvT).elim
                  · rw [step_transit_other hStepT (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]; exact ⟨suf', hTr'⟩
          obtain ⟨suf', hTrEnd⟩ := hHeadPres (j' + 1) (by omega) le_rfl
          rw [Path.poststate hEv'] at hTrEnd
          apply hDis
          let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
            v' (.inr e) ()).mpr ?_
          exact ⟨.receive e pkt, suf', ⟨pkt, by simp [PointToPoint.port]⟩,
            by simpa [transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
              SerialFIFO.single, SerialFIFO.channel] using hTrEnd⟩
        classical
        let P := fun d => ∃ pkt1 v1, r.events.get? (k + d) = some (.receive e pkt1, v1)
        have hExD : ∃ d, P d := by
          obtain ⟨j1, h1, _, pkt1, v1, hEv1⟩ := hExRecv
          exact ⟨j1 - k, pkt1, v1, by rw [show k + (j1 - k) = j1 by omega]; exact hEv1⟩
        let d0 := Nat.find hExD
        obtain ⟨pkt1, v1, hEv1⟩ := Nat.find_spec hExD
        have hNoEarlier : ∀ d < d0, ∀ pkt' v', r.events.get? (k + d) ≠ some (.receive e pkt', v') :=
          fun d hd pkt' v' h => Nat.find_min hExD hd ⟨pkt', v', h⟩
        have hHeadPres : ∀ d ≤ d0, ∃ suf', transit (r.stateAt (k + d)) e = pkt :: suf' := by
          intro d hd
          induction d with
          | zero => exact ⟨suf, by simpa using hEq⟩
          | succ d' ihd =>
            obtain ⟨suf', hTr'⟩ := ihd (Nat.le_of_succ_le hd)
            cases hEvD : r.events.get? (k + d') with
            | none => exact ⟨suf', by rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD, hTr']⟩
            | some evD =>
              rcases evD with ⟨aD, uD⟩
              have hPD : r.stateAt (k + (d' + 1)) = uD := by
                rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD]
              rw [hPD]
              have hStepD := run.2 _ aD uD hEvD
              cases aD with
              | invoke _ x => exact x.elim
              | respond _ y => exact y.elim
              | stop _ | internal _ _ =>
                rw [step_transit_other hStepD (fun _ => ⟨by simp, by simp⟩)]; exact ⟨suf', hTr'⟩
              | send e' p' =>
                by_cases hEE : e' = e
                · subst hEE; rw [step_transit_send_self hStepD, hTr']; exact ⟨suf' ++ [p'], rfl⟩
                · rw [step_transit_other hStepD (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]; exact ⟨suf', hTr'⟩
              | receive e' p' =>
                by_cases hEE : e' = e
                · subst hEE; exact (hNoEarlier d' (Nat.lt_of_succ_le hd) p' uD hEvD).elim
                · rw [step_transit_other hStepD (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]; exact ⟨suf', hTr'⟩
        obtain ⟨suf', hTrD0⟩ := hHeadPres d0 le_rfl
        have hPop1 := step_transit_receive_self (run.2 _ (.receive e pkt1) v1 hEv1)
        rw [hTrD0] at hPop1
        cases List.cons.inj hPop1 |>.1
        have hd0Le : k + d0 ≤ j' := by
          obtain ⟨j1, h1, h2, pkt', v', hEv'⟩ := hExRecv
          have hLe : d0 ≤ j1 - k := Nat.find_min' hExD ⟨pkt', v', by rw [show k + (j1 - k) = j1 by omega]; exact hEv'⟩
          omega
        refine ⟨k + d0, Nat.le_add_right _ _, v1, hEv1, ?_⟩
        calc time (k + d0 + 1) ≤ time (j' + 1) := clock.mono (Nat.succ_le_succ hd0Le)
          _ ≤ time k + bDur.val := hTime'
          _ ≤ time k + d_wire := add_le_add le_rfl hbLe
          _ = time k + ((0 + 1 : Nat) : ℝ≥0) * d_wire := by simp
    | succ m' ihm =>
      intro k pre suf hEq hLen
      cases pre with
      | nil => simp at hLen
      | cons hd pre' =>
        simp only [List.cons_append] at hEq
        have hEn : (tasks p input).Enabled ⟨.inr e, ()⟩ (r.stateAt k) := by
          let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
            (r.stateAt k) (.inr e) ()).mpr ?_
          exact ⟨.receive e hd, pre' ++ pkt :: suf, ⟨hd, by simp [PointToPoint.port]⟩,
            by simpa [transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
              SerialFIFO.single, SerialFIFO.channel] using hEq⟩
        obtain ⟨j', hge, ⟨a', v', hEv', hOr⟩, hTime'⟩ := clock.wait ⟨.inr e, ()⟩ k bDur hbEq hEn
        have hExRecv : ∃ j1, k ≤ j1 ∧ j1 ≤ j' ∧ ∃ pkt1 v1, r.events.get? j1 = some (.receive e pkt1, v1) := by
          rcases hOr with hMem | hDis
          · change ∃ m : Packet M, PointToPoint.port e a' = some (.receive, m) at hMem
            cases a' with
            | receive e' pkt' =>
              rcases hMem with ⟨m, hm⟩
              have hEqE : e' = e := by by_contra hne; simp [PointToPoint.port, hne] at hm
              subst hEqE; exact ⟨j', hge, le_rfl, pkt', v', hEv'⟩
            | invoke _ x => exact x.elim
            | respond _ y => exact y.elim
            | stop _ | internal _ _ | send _ _ =>
              rcases hMem with ⟨_, hm⟩; simp [PointToPoint.port] at hm
          · by_contra hNo; push Not at hNo
            have hPres : ∀ t, k ≤ t → t ≤ j' + 1 → ∃ suf', transit (r.stateAt t) e = hd :: pre' ++ pkt :: suf' := by
              intro t ht1 ht2
              induction t, ht1 using Nat.le_induction with
              | base => exact ⟨suf, hEq⟩
              | succ t' ht' iht =>
                obtain ⟨suf', hTr'⟩ := iht (Nat.le_of_succ_le ht2)
                cases hEvT : r.events.get? t' with
                | none => exact ⟨suf', by simp [Path.stateAt, hEvT, hTr']⟩
                | some evT =>
                  rcases evT with ⟨aT, uT⟩
                  have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                  rw [hPT]; have hStepT := run.2 t' aT uT hEvT
                  cases aT with
                  | invoke _ x => exact x.elim
                  | respond _ y => exact y.elim
                  | stop _ | internal _ _ =>
                    rw [step_transit_other hStepT (fun _ => ⟨by simp, by simp⟩)]; exact ⟨suf', hTr'⟩
                  | send e' p' =>
                    by_cases hEE : e' = e
                    · subst hEE; rw [step_transit_send_self hStepT, hTr']
                      exact ⟨suf' ++ [p'], by simp [List.append_assoc]⟩
                    · rw [step_transit_other hStepT (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]; exact ⟨suf', hTr'⟩
                  | receive e' p' =>
                    by_cases hEE : e' = e
                    · subst hEE; exact (hNo t' ht' (by omega) p' uT hEvT).elim
                    · rw [step_transit_other hStepT (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]; exact ⟨suf', hTr'⟩
            obtain ⟨suf', hTrEnd⟩ := hPres (j' + 1) (by omega) le_rfl
            rw [Path.poststate hEv'] at hTrEnd
            apply hDis
            let family := PointToPoint.localTasks (endpoints p input) (processTasks p input)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints p input)) family
              v' (.inr e) ()).mpr ?_
            exact ⟨.receive e hd, pre' ++ pkt :: suf', ⟨hd, by simp [PointToPoint.port]⟩,
              by simpa [transit, PointToPoint.family, PointToPoint.fifo, LabeledFIFO.channel, PointToPoint.port,
                SerialFIFO.single, SerialFIFO.channel] using hTrEnd⟩
        classical
        let P := fun d => ∃ pkt1 v1, r.events.get? (k + d) = some (.receive e pkt1, v1)
        have hExD : ∃ d, P d := by
          obtain ⟨j1, h1, _, pkt1, v1, hEv1⟩ := hExRecv
          exact ⟨j1 - k, pkt1, v1, by rw [show k + (j1 - k) = j1 by omega]; exact hEv1⟩
        let d0 := Nat.find hExD
        obtain ⟨pkt1, v1, hEv1⟩ := Nat.find_spec hExD
        have hNoEarlier : ∀ d < d0, ∀ pkt' v', r.events.get? (k + d) ≠ some (.receive e pkt', v') :=
          fun d hd pkt' v' h => Nat.find_min hExD hd ⟨pkt', v', h⟩
        have hPres : ∀ d ≤ d0, ∃ suf', transit (r.stateAt (k + d)) e = hd :: pre' ++ pkt :: suf' := by
          intro d hd0
          induction d with
          | zero => exact ⟨suf, by simpa using hEq⟩
          | succ d' ihd =>
            obtain ⟨suf', hTr'⟩ := ihd (Nat.le_of_succ_le hd0)
            cases hEvD : r.events.get? (k + d') with
            | none => exact ⟨suf', by rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD, hTr']⟩
            | some evD =>
              rcases evD with ⟨aD, uD⟩
              have hPD : r.stateAt (k + (d' + 1)) = uD := by
                rw [show k + (d' + 1) = k + d' + 1 by omega]; simp [Path.stateAt, hEvD]
              rw [hPD]; have hStepD := run.2 _ aD uD hEvD
              cases aD with
              | invoke _ x => exact x.elim
              | respond _ y => exact y.elim
              | stop _ | internal _ _ =>
                rw [step_transit_other hStepD (fun _ => ⟨by simp, by simp⟩)]; exact ⟨suf', hTr'⟩
              | send e' p' =>
                by_cases hEE : e' = e
                · subst hEE; rw [step_transit_send_self hStepD, hTr']
                  exact ⟨suf' ++ [p'], by simp [List.append_assoc]⟩
                · rw [step_transit_other hStepD (fun _ => ⟨fun h => hEE (by injection h), by simp⟩)]; exact ⟨suf', hTr'⟩
              | receive e' p' =>
                by_cases hEE : e' = e
                · subst hEE; exact (hNoEarlier d' (Nat.lt_of_succ_le hd0) p' uD hEvD).elim
                · rw [step_transit_other hStepD (fun _ => ⟨by simp, fun h => hEE (by injection h)⟩)]; exact ⟨suf', hTr'⟩
        obtain ⟨suf', hTrD0⟩ := hPres d0 le_rfl
        have hPop1 := step_transit_receive_self (run.2 _ (.receive e pkt1) v1 hEv1)
        rw [hTrD0] at hPop1
        have hPost1 : transit (r.stateAt (k + d0 + 1)) e = pre' ++ pkt :: suf' := by
          rw [Path.poststate hEv1]; exact (List.cons.inj hPop1).2.symm
        obtain ⟨jFinal, hjFGe, vF, hEvF, hTimeF⟩ := ihm (k + d0 + 1) pre' suf' hPost1 (by simp at hLen; omega)
        have hd0Le : k + d0 ≤ j' := by
          obtain ⟨j1, h1, h2, pkt', v', hEv'⟩ := hExRecv
          have hLe : d0 ≤ j1 - k := Nat.find_min' hExD ⟨pkt', v', by rw [show k + (j1 - k) = j1 by omega]; exact hEv'⟩
          omega
        refine ⟨jFinal, by omega, vF, hEvF, ?_⟩
        calc time (jFinal + 1)
            ≤ time (k + d0 + 1) + ((m' + 1 : Nat) : ℝ≥0) * d_wire := hTimeF
          _ ≤ time (j' + 1) + ((m' + 1 : Nat) : ℝ≥0) * d_wire := add_le_add (clock.mono (Nat.succ_le_succ hd0Le)) le_rfl
          _ ≤ (time k + bDur.val) + ((m' + 1 : Nat) : ℝ≥0) * d_wire := add_le_add hTime' le_rfl
          _ ≤ (time k + d_wire) + ((m' + 1 : Nat) : ℝ≥0) * d_wire := add_le_add (add_le_add le_rfl hbLe) le_rfl
          _ = time k + ((m' + 1 + 1 : Nat) : ℝ≥0) * d_wire := by push_cast; ring
  obtain ⟨pre, suf, hEq⟩ := hInTr
  obtain ⟨j', hj'Ge, v', hEv', hTime'⟩ := hPeel pre.length (j + 1) pre suf hEq rfl
  have hPLe : ((pre.length + 1 : Nat) : ℝ≥0) ≤ (Q : ℝ≥0) := by
    exact_mod_cast hPreLe (j + 1) pre suf hEq
  refine ⟨j', by omega, v', hEv', ?_⟩
  calc time (j' + 1) ≤ time (j + 1) + ((pre.length + 1 : Nat) : ℝ≥0) * d_wire := hTime'
    _ ≤ time (j + 1) + (Q : ℝ≥0) * d_wire := add_le_add le_rfl (mul_le_mul_of_nonneg_right hPLe zero_le)

/-- **§16.2 Parallel Elapsed-Time Bound**: under local task caps `≤ ell` and `WireDeliveryCap wireD`,
every node reaches round `R` within `time 0 + R * (2 * ell + wireD)` (independent of `n` and `|E|`). -/
theorem localSync_parallel_round_time_bound {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (clock : r.Admissible (tasks p input) bound time)
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (R : Nat) (v : Fin n) :
    ∃ k, R ≤ (node (r.stateAt k) v).round ∧
      time k ≤ time 0 + (R : ℝ≥0) * (2 * ell + wireD) := by
  induction R generalizing v with
  | zero => exact ⟨0, Nat.zero_le _, by simp⟩
  | succ R' ih =>
    classical
    choose kR hkR using ih
    let T_R : ℝ≥0 := time 0 + (R' : ℝ≥0) * (2 * ell + wireD)
    -- Step 1: every edge `e` sends and delivers its round-`R'` packet by `T_R + ell + wireD`!
    have hEdgeBy : ∀ e : SyncEdge p.edge,
        ∃ k, time k ≤ T_R + ell + wireD ∧
          ((node (r.stateAt k) e.1.2).inbox R' e.1.1).isSome = true ∧
          (R' < (node (r.stateAt k) e.1.1).round ∨
            (R' = (node (r.stateAt k) e.1.1).round ∧ (node (r.stateAt k) e.1.1).sent e.1.2 = true)) := by
      intro e
      let k0 := kR e.1.1
      have hk0R : R' ≤ (node (r.stateAt k0) e.1.1).round := (hkR e.1.1).1
      have hk0T : time k0 ≤ T_R := (hkR e.1.1).2
      have hSentBy : ∃ k1, time k1 ≤ T_R + ell ∧
          (R' < (node (r.stateAt k1) e.1.1).round ∨
            (R' = (node (r.stateAt k1) e.1.1).round ∧ (node (r.stateAt k1) e.1.1).sent e.1.2 = true)) := by
        by_cases hAlr : R' < (node (r.stateAt k0) e.1.1).round ∨
            (R' = (node (r.stateAt k0) e.1.1).round ∧ (node (r.stateAt k0) e.1.1).sent e.1.2 = true)
        · exact ⟨k0, hk0T.trans (le_add_of_nonneg_right zero_le), hAlr⟩
        · have hSF : (node (r.stateAt k0) e.1.1).sent e.1.2 = false := by
            cases hS : (node (r.stateAt k0) e.1.1).sent e.1.2 with
            | false => rfl
            | true => exact (hAlr (Or.inr ⟨by omega, hS⟩)).elim
          obtain ⟨bDur, hbEq, hbLe⟩ := sendCap e
          obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
            clock.wait ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ k0 bDur hbEq (send_task_enabled run noStops k0 e hSF)
          have hTimeEll : time (j + 1) ≤ T_R + ell :=
            (hTimeJ.trans (add_le_add le_rfl hbLe)).trans (add_le_add hk0T le_rfl)
          have hMono : (node (r.stateAt k0) e.1.1).round ≤ (node (r.stateAt j) e.1.1).round :=
            localSync_round_mono run e.1.1 hge
          have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
          rcases hOr with hMem | hDis
          · change taskOf e.1.1 a = some (.inl ⟨e, rfl⟩) at hMem
            cases a with
            | send e' pkt =>
              simp only [taskOf] at hMem; split_ifs at hMem with hSrc
              · have hEqE : e' = e := congrArg Subtype.val (Sum.inl.inj (Option.some.inj hMem))
                subst hEqE
                have hLoc := step_node_local (run.2 j (.send e' pkt) u hEvJ)
                  (v := e'.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
                rcases hLoc with ⟨_, _, _, _, hEqU⟩
                refine ⟨j + 1, hTimeEll, ?_⟩
                rw [hPost, hEqU]; dsimp only
                by_cases hGt : R' < (node (r.stateAt j) e'.1.1).round
                · exact Or.inl hGt
                · exact Or.inr ⟨by omega, by simp⟩
            | invoke _ x => exact x.elim
            | respond _ y => exact y.elim
            | stop _ | receive _ _ => simp [taskOf] at hMem
            | internal _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
          · refine ⟨j + 1, hTimeEll, ?_⟩
            have hMono1 : (node (r.stateAt k0) e.1.1).round ≤ (node (r.stateAt (j + 1)) e.1.1).round :=
              localSync_round_mono run e.1.1 (Nat.le_succ_of_le hge)
            by_cases hGt : R' < (node (r.stateAt (j + 1)) e.1.1).round
            · exact Or.inl hGt
            · refine Or.inr ⟨by omega, ?_⟩
              cases hS : (node (r.stateAt (j + 1)) e.1.1).sent e.1.2 with
              | true => rfl
              | false => exact (hDis (hPost ▸ send_task_enabled run noStops (j + 1) e hS)).elim
      obtain ⟨k1, hk1T, hSent1⟩ := hSentBy
      obtain ⟨jS, hjSLt, pkt, uS, hEvS, hPktR⟩ := round_packet_sent_or_in_inbox run k1 R' e hSent1
      obtain ⟨jR, hjRLt, uR, hEvR, hTimeR⟩ := wire e jS pkt uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e pkt) uR hEvR)
        (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      have hBoxR : ((node (r.stateAt (jR + 1)) e.1.2).inbox R' e.1.1).isSome = true := by
        rw [hPostR, hEqR]; simp [hPktR]
      have hTimeR' : time (jR + 1) ≤ T_R + ell + wireD := by
        calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
          _ ≤ time k1 + wireD := add_le_add (clock.mono hjSLt) le_rfl
          _ ≤ T_R + ell + wireD := add_le_add hk1T le_rfl
      let k2 := max k1 (jR + 1)
      have hk2T : time k2 ≤ T_R + ell + wireD := by
        rcases le_total k1 (jR + 1) with h | h
        · rw [show k2 = jR + 1 from max_eq_right h]; exact hTimeR'
        · rw [show k2 = k1 from max_eq_left h]; exact hk1T.trans (le_add_of_nonneg_right zero_le)
      refine ⟨k2, hk2T, localSync_inbox_mono run (le_max_right _ _) e.1.2 e.1.1 R' hBoxR, ?_⟩
      have hM : ∀ t, k1 ≤ t →
          R' < (node (r.stateAt t) e.1.1).round ∨
            (R' = (node (r.stateAt t) e.1.1).round ∧ (node (r.stateAt t) e.1.1).sent e.1.2 = true) := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact hSent1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact sentFlag_preserved (run.2 t' aT uT hEvT) e.1.1 e.1.2 R' iht'
      exact hM k2 (le_max_left _ _)
    -- Step 2: take `kAll = max (kR v) (Finset.univ.sup kE)` (with `time kAll ≤ T_R + ell + wireD`),
    -- then `advance` at `v` fires within `+ ell`!
    choose kE hkE using hEdgeBy
    let kAll := max (kR v) (Finset.univ.sup kE)
    have hkAllT : time kAll ≤ T_R + ell + wireD := by
      rcases le_total (kR v) (Finset.univ.sup kE) with h | h
      · rw [show kAll = Finset.univ.sup kE from max_eq_right h]
        by_cases hEmp : (Finset.univ : Finset (SyncEdge p.edge)) = ∅
        · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
          calc time 0 ≤ T_R := le_add_of_nonneg_right zero_le
            _ ≤ T_R + ell + wireD := (le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)
        · obtain ⟨eMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kE
          rw [hMaxEq]; exact (hkE eMax).1
      · rw [show kAll = kR v from max_eq_left h]
        exact (hkR v).2.trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
    have hTargetEq : T_R + ell + wireD + ell = time 0 + ((R' + 1 : Nat) : ℝ≥0) * (2 * ell + wireD) := by
      dsimp only [T_R]; push_cast; ring
    have hMonoV : R' ≤ (node (r.stateAt kAll) v).round :=
      (hkR v).1.trans (localSync_round_mono run v (le_max_left _ _))
    by_cases hAlr : R' + 1 ≤ (node (r.stateAt kAll) v).round
    · exact ⟨kAll, hAlr, hkAllT.trans (by rw [← hTargetEq]; exact le_add_of_nonneg_right zero_le)⟩
    · have hReadyAt : ∀ j, kAll ≤ j → (node (r.stateAt j) v).round = R' →
          (tasks p input).Enabled ⟨.inl v, .inr ()⟩ (r.stateAt j) := by
        intro j hj hRJ
        apply advance_task_enabled run noStops j v
        · intro u hu
          let e : SyncEdge p.edge := ⟨(v, u), hu⟩
          have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
          have hM : ∀ t, kE e ≤ t →
              R' < (node (r.stateAt t) v).round ∨
                (R' = (node (r.stateAt t) v).round ∧ (node (r.stateAt t) v).sent u = true) := by
            intro t ht
            induction t, ht using Nat.le_induction with
            | base => exact (hkE e).2.2
            | succ t' _ iht' =>
              cases hEvT : r.events.get? t' with
              | none => simpa [Path.stateAt, hEvT] using iht'
              | some evT =>
                rcases evT with ⟨aT, uT⟩
                have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
                rw [hPT]; exact sentFlag_preserved (run.2 t' aT uT hEvT) v u R' iht'
          rcases hM j hLeJ with hLt | ⟨_, hT⟩
          · omega
          · exact hT
        · intro u hu
          rw [hRJ]
          let e : SyncEdge p.edge := ⟨(u, v), hu⟩
          have hLeJ : kE e ≤ j := (Finset.le_sup (Finset.mem_univ e)).trans ((le_max_right _ _).trans hj)
          exact localSync_inbox_mono run hLeJ v u R' (hkE e).2.1
      obtain ⟨bDur, hbEq, hbLe⟩ := advCap v
      obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
        clock.wait ⟨.inl v, .inr ()⟩ kAll bDur hbEq (hReadyAt kAll le_rfl (by omega))
      have hTimeGoal : time (j + 1) ≤ time 0 + ((R' + 1 : Nat) : ℝ≥0) * (2 * ell + wireD) := by
        rw [← hTargetEq]
        exact (hTimeJ.trans (add_le_add le_rfl hbLe)).trans (add_le_add hkAllT le_rfl)
      have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      have hMonoJ : (node (r.stateAt kAll) v).round ≤ (node (r.stateAt j) v).round :=
        localSync_round_mono run v hge
      rcases hOr with hMem | hDis
      · change taskOf v a = some (.inr ()) at hMem
        cases a with
        | internal j' _ =>
          simp only [taskOf] at hMem; split_ifs at hMem with hj'
          · cases hj'
            have hLoc := step_node_local (run.2 j (.internal v ()) u hEvJ)
              (v := v) (by simp [PointToPoint.role, PointToPoint.control])
            rcases hLoc with ⟨_, _, hEqU⟩
            exact ⟨j + 1, by rw [hPost, hEqU]; unfold advanceState; dsimp only; omega, hTimeGoal⟩
        | invoke _ x => exact x.elim
        | respond _ y => exact y.elim
        | stop _ | receive _ _ => simp [taskOf] at hMem
        | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      · have hMono1 : (node (r.stateAt kAll) v).round ≤ (node (r.stateAt (j + 1)) v).round :=
          localSync_round_mono run v (Nat.le_succ_of_le hge)
        by_cases hGt : R' + 1 ≤ (node (r.stateAt (j + 1)) v).round
        · exact ⟨j + 1, hGt, hTimeGoal⟩
        · exact (hDis (hPost ▸ hReadyAt (j + 1) (Nat.le_succ_of_le hge) (by omega))).elim

/-- **Concrete FIFO-Cap Corollary for §16.2 `LocalSync`** on symmetric graphs:
derives `wireD = 2 * d_wire` directly from `localSync_transit_length_le_two` and concrete
FIFO head-delivery caps `d_wire`, giving `time k ≤ time 0 + R * (2 * ell + 2 * d_wire)`
with zero abstract wire-cap premises! -/
theorem localSync_parallel_round_time_of_fifo_cap {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (clock : r.Admissible (tasks p input) bound time)
    (sendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (R : Nat) (v : Fin n) :
    ∃ k, R ≤ (node (r.stateAt k) v).round ∧
      time k ≤ time 0 + (R : ℝ≥0) * (2 * ell + 2 * d_wire) := by
  have hWire := wire_delivery_cap_of_fifo_cap run clock
    (fun e k => localSync_transit_length_le_two run hSymm e k) fifoCap
  simpa using localSync_parallel_round_time_bound run noStops clock hWire sendCap advCap R v

end LivenessAndTime

end DistributedAlgorithms.Synchronizers.LocalSync
