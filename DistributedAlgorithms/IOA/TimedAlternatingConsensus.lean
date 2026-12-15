import Mathlib
import DistributedAlgorithms.IOA.TimedRoundBarrier

/-!
# Timed Alternating-Value Consensus (Safety and Validity)

This module formalizes the alternating-value consensus algorithm on a finite complete
directed network with binary inputs and crash-stop failures, corresponding to the
safety and validity theorem group of Lynch §25.4.1–25.4.2 and
Attiya–Dwork–Lynch–Stockmeyer (JACM 1994, §5.1–5.2).

Protocol payloads share the heartbeat channel slots of `TimedHeartbeatDetector.Execution`
and the receive-or-timeout barrier `TimedRoundBarrier.Ready`. Each process tracks its
local phase and irrevocable terminal decision; local ticks execute a deterministic
executable transition core `localMove` driven by current-phase tag receipts (`HeardAny`)
and the predecessor barrier (`Ready`). Interrupted ticks deliver an arbitrary crash-masked
subset of their attempted tag without committing a local transition and are tied to a
same-timestamp stop event. Completed decisions broadcast to all distinct peers before a
same-timestamp graceful stop event modeling quiescence, distinguished from physical
crash-stop faults.

Main results:
- `attemptedDecision_never_sends_own_phase`: a process attempting a decision at phase `r`
  never sends tag `r` before, at, or after that tick.
- `no_decision_attempt_at_succ_of_completed_decision`: under `P.SafeTimeout`, a completed
  decision at phase `r` excludes any decision attempt at phase `r + 1`.
- `tag_pos_originates_from_decision_attempt`: every sent tag `t > 0` (even from an
  interrupted broadcast) originates from a decision attempt at phase `t - 1`.
- `no_tag_add_two_of_completed_decision`, `no_relay_at_phase_add_two`,
  `phase_le_add_two_of_completed_decision`, `no_decision_above_add_two`:
  after/before a completed decision at `r`, no tag `r + 2` is ever sent, no process
  advances past phase `r + 2`, and no decision occurs above phase `r + 2`.
- `uniform_agreement`, `uniform_agreement_decision`, `uniform_agreement_completed`:
  all completed decisions agree on the same Boolean value.
- `validity_all_true`, `validity_all_false`, `binary_validity`:
  binary input validity (all-true excludes tag `1` and decisions above phase `1`;
  all-false restricts all decisions to phase `0`).
-/

namespace DistributedAlgorithms.IOA.TimedAlternatingConsensus

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundBarrier

/-! ### Phase Parity, Local Configuration, and Executable Local Core -/

/-- Binary decision value associated with phase `r`: `false` at even phases, `true` at odd phases. -/
def phaseVal (r : ℕ) : Bool :=
  decide (r % 2 = 1)

@[simp] theorem phaseVal_zero : phaseVal 0 = false := rfl

@[simp] theorem phaseVal_one : phaseVal 1 = true := rfl

theorem phaseVal_add_two (r : ℕ) : phaseVal (r + 2) = phaseVal r := by
  unfold phaseVal
  rw [Nat.add_mod_right]

theorem phaseVal_eq_of_eq_or_add_two {r r' : ℕ} (h : r' = r ∨ r' = r + 2) :
    phaseVal r' = phaseVal r := by
  rcases h with rfl | rfl
  · rfl
  · exact phaseVal_add_two r

/-- Essential local configuration of a process: either running in `phase` or terminally
    decided at `phase` (with decision value `phaseVal phase`). -/
inductive LocalState where
  | running (phase : ℕ)
  | decided (phase : ℕ)
  deriving DecidableEq, Repr

/-- Current phase of a local state. -/
def LocalState.phase : LocalState → ℕ
  | .running r => r
  | .decided r => r

/-- Committed binary decision of a local state, if any. -/
def LocalState.decision : LocalState → Option Bool
  | .running _ => none
  | .decided r => some (phaseVal r)

/-- Whether the local state holds a committed decision. -/
def LocalState.isDecided : LocalState → Bool
  | .running _ => false
  | .decided _ => true

theorem LocalState.decision_eq_some_iff {st : LocalState} {v : Bool} :
    st.decision = some v ↔ ∃ r, st = .decided r ∧ phaseVal r = v := by
  cases st with
  | running r =>
    constructor
    · intro h; cases h
    · rintro ⟨_, h, _⟩; cases h
  | decided r =>
    constructor
    · intro h; cases h; exact ⟨r, rfl, rfl⟩
    · rintro ⟨r', h, hv⟩
      cases h
      exact congrArg some hv

/-- Deterministic local protocol action computed at a process tick. -/
inductive Move where
  /-- Plain heartbeat tick with no protocol tag and no local state change. -/
  | noop
  /-- Phase-`0` action on input `true`: broadcast tag `0` and advance to phase `1`. -/
  | initAdvance
  /-- Phase-`r` (`r > 0`) relay action: broadcast tag `r` and advance to phase `r + 1`. -/
  | relay (phase : ℕ)
  /-- Phase-`r` decision action: broadcast tag `r + 1` and decide `phaseVal r`. -/
  | decide (phase : ℕ)
  deriving DecidableEq, Repr

/-- Protocol round tag attempted by a move (`none` for a plain heartbeat no-op). -/
def Move.sentTag : Move → Option ℕ
  | .noop => none
  | .initAdvance => some 0
  | .relay r => some r
  | .decide r => some (r + 1)

/-- Post-state committed when a move completes without interruption. -/
def Move.apply (st : LocalState) : Move → LocalState
  | .noop => st
  | .initAdvance => .running 1
  | .relay r => .running (r + 1)
  | .decide r => .decided r

/-- Classification of transport stop events (`Event.crash p`) into graceful post-decision
    quiescence versus physical crash-stop faults. -/
inductive StopKind where
  | gracefulDecision (phase : ℕ)
  | physicalCrash
  deriving DecidableEq, Repr

/-- Executable local transition core taking the binary input, current local state,
    and Boolean `heardCurr` and `predReady` guard evaluations. -/
def localMove (input : Bool) (st : LocalState) (heardCurr predReady : Bool) : Move :=
  match st with
  | .decided _ => .noop
  | .running 0 =>
    match input with
    | true => .initAdvance
    | false => .decide 0
  | .running (r + 1) =>
    match heardCurr, predReady with
    | true, _ => .relay (r + 1)
    | false, true => .decide (r + 1)
    | false, false => .noop

/-! ### Channel Payload Induction, Step Relation, and Propositional Guards -/

section
variable {n : ℕ} {P : TimingParams}

/-- Induced round payload tag on directed slot `(p, q)` at a cut with event `ev`, computed
    move `m`, interruption flag `interrupted`, and directed crash mask `mask`.
    Masked-away slots and non-tick / self slots carry no algorithm tag (`none`). -/
def tagOf (ev : Event n) (m : Move) (interrupted : Bool)
    (mask : Fin n → Fin n → Bool) (p q : Fin n) : Option ℕ :=
  if ev = Event.tick p ∧ q ≠ p then
    match interrupted, mask p q with
    | false, _ => m.sentTag
    | true, true => m.sentTag
    | true, false => none
  else
    none

theorem tagOf_completed {ev : Event n} {m : Move}
    {mask : Fin n → Fin n → Bool} {p q : Fin n}
    (htick : ev = Event.tick p) (hqp : q ≠ p) :
    tagOf ev m false mask p q = m.sentTag := by
  unfold tagOf
  rw [ite_eq_left ⟨htick, hqp⟩]

theorem tagOf_eq_some {ev : Event n} {m : Move} {interrupted : Bool}
    {mask : Fin n → Fin n → Bool} {p q : Fin n} {t : ℕ}
    (h : tagOf ev m interrupted mask p q = some t) :
    ev = Event.tick p ∧ q ≠ p ∧ m.sentTag = some t := by
  unfold tagOf at h
  by_cases h1 : ev = Event.tick p ∧ q ≠ p
  · rw [ite_eq_left h1] at h
    cases interrupted
    · exact ⟨h1.1, h1.2, h⟩
    · cases hmask : mask p q
      · rw [hmask] at h; cases h
      · rw [hmask] at h; exact ⟨h1.1, h1.2, h⟩
  · rw [ite_eq_right h1] at h
    cases h

/-- Exact per-cut local state transition for process `p`: only an uninterrupted local tick
    commits the computed move's post-state; interrupted ticks and all other events preserve
    the pre-state. -/
def stepLocal (ev : Event n) (st : LocalState) (m : Move) (interrupted : Bool)
    (p : Fin n) : LocalState :=
  if ev = Event.tick p ∧ interrupted = false then
    m.apply st
  else
    st

/-- Process `i` has heard round tag `rnd` from some distinct peer by cut `k`. -/
def HeardAny (E : Execution n P) (tag : RoundTagMap n) (rnd : ℕ) (k : ℕ) (i : Fin n) : Prop :=
  ∃ p : Fin n, p ≠ i ∧ Heard E tag rnd k i p

/-- Every `Heard` witness is a real receipt strictly after its send cut and at or before
    the observation cut `k`, from a distinct sender `p ≠ q`. -/
theorem heard_witness_order {E : Execution n P} {tag : RoundTagMap n}
    {rnd k : ℕ} {q p : Fin n} (h : Heard E tag rnd k q p) :
    ∃ rc s, s < rc ∧ rc ≤ k ∧ p ≠ q ∧
      E.event rc = Event.recv q p s ∧ E.event s = Event.tick p ∧ tag s p q = some rnd := by
  rcases h with ⟨rc, hrck, s, hrecv, htick, htag⟩
  rcases E.recv_valid hrecv with ⟨hqp, _, hsrc, _⟩
  exact ⟨rc, s, hsrc, hrck, Ne.symm hqp, hrecv, htick, htag⟩

/-- No process can hear a round tag from itself. -/
theorem heard_not_self {E : Execution n P} {tag : RoundTagMap n}
    {rnd k : ℕ} {p : Fin n} :
    ¬ Heard E tag rnd k p p := by
  intro h
  rcases heard_witness_order h with ⟨_, _, _, _, hne, _, _, _⟩
  exact hne rfl

/-- Classical Boolean evaluation of a propositional guard. -/
noncomputable def guardBool (Q : Prop) : Bool :=
  @ite Bool Q (Classical.propDecidable Q) true false

@[simp] theorem guardBool_eq_true (Q : Prop) : guardBool Q = true ↔ Q := by
  by_cases h : Q <;> simp [guardBool, h]

@[simp] theorem guardBool_eq_false (Q : Prop) : guardBool Q = false ↔ ¬ Q := by
  by_cases h : Q <;> simp [guardBool, h]

/-- Protocol move computed by feeding the propositional receipt and timeout-barrier guards
    into the executable core `localMove`. -/
noncomputable def computedMove (E : Execution n P) (tag : RoundTagMap n)
    (input : Fin n → Bool) (st : LocalState) (k : ℕ) (i : Fin n) : Move :=
  localMove (input i) st
    (guardBool (HeardAny E tag st.phase k i))
    (guardBool (Ready E tag (st.phase - 1) k i))

theorem computedMove_decided {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {r k : ℕ} {i : Fin n} :
    computedMove E tag input (.decided r) k i = .noop := rfl

theorem computedMove_running_zero_true {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {k : ℕ} {i : Fin n} (hi : input i = true) :
    computedMove E tag input (.running 0) k i = .initAdvance := by
  unfold computedMove
  rw [hi]
  rfl

theorem computedMove_running_zero_false {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {k : ℕ} {i : Fin n} (hi : input i = false) :
    computedMove E tag input (.running 0) k i = .decide 0 := by
  unfold computedMove
  rw [hi]
  rfl

theorem computedMove_running_succ_relay {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {r k : ℕ} {i : Fin n}
    (hh : HeardAny E tag (r + 1) k i) :
    computedMove E tag input (.running (r + 1)) k i = .relay (r + 1) := by
  unfold computedMove
  have h1 : guardBool (HeardAny E tag (LocalState.running (r + 1)).phase k i) = true :=
    (guardBool_eq_true _).mpr hh
  rw [h1]
  rfl

theorem computedMove_running_succ_decide {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {r k : ℕ} {i : Fin n}
    (hnh : ¬ HeardAny E tag (r + 1) k i) (hr : Ready E tag r k i) :
    computedMove E tag input (.running (r + 1)) k i = .decide (r + 1) := by
  unfold computedMove
  have h1 : guardBool (HeardAny E tag (LocalState.running (r + 1)).phase k i) = false :=
    (guardBool_eq_false _).mpr hnh
  have h2 : guardBool (Ready E tag ((LocalState.running (r + 1)).phase - 1) k i) = true :=
    (guardBool_eq_true _).mpr hr
  rw [h1, h2]
  rfl

theorem computedMove_running_succ_noop {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {r k : ℕ} {i : Fin n}
    (hnh : ¬ HeardAny E tag (r + 1) k i) (hnr : ¬ Ready E tag r k i) :
    computedMove E tag input (.running (r + 1)) k i = .noop := by
  unfold computedMove
  have h1 : guardBool (HeardAny E tag (LocalState.running (r + 1)).phase k i) = false :=
    (guardBool_eq_false _).mpr hnh
  have h2 : guardBool (Ready E tag ((LocalState.running (r + 1)).phase - 1) k i) = false :=
    (guardBool_eq_false _).mpr hnr
  rw [h1, h2]
  rfl

theorem eq_initAdvance_of_computedMove {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {st : LocalState} {k : ℕ} {i : Fin n}
    (h : computedMove E tag input st k i = .initAdvance) :
    st = .running 0 ∧ input i = true := by
  cases st with
  | decided _ => cases h
  | running ph =>
    cases ph with
    | zero =>
      cases hi : input i
      · rw [computedMove_running_zero_false hi] at h; cases h
      · exact ⟨rfl, rfl⟩
    | succ r =>
      by_cases hh : HeardAny E tag (r + 1) k i
      · rw [computedMove_running_succ_relay hh] at h; cases h
      · by_cases hr : Ready E tag r k i
        · rw [computedMove_running_succ_decide hh hr] at h; cases h
        · rw [computedMove_running_succ_noop hh hr] at h; cases h

theorem eq_relay_of_computedMove {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {st : LocalState} {k r : ℕ} {i : Fin n}
    (h : computedMove E tag input st k i = .relay r) :
    0 < r ∧ st = .running r ∧ HeardAny E tag r k i := by
  cases st with
  | decided _ => cases h
  | running ph =>
    cases ph with
    | zero =>
      cases hi : input i
      · rw [computedMove_running_zero_false hi] at h; cases h
      · rw [computedMove_running_zero_true hi] at h; cases h
    | succ r' =>
      by_cases hh : HeardAny E tag (r' + 1) k i
      · rw [computedMove_running_succ_relay hh] at h
        cases h
        exact ⟨Nat.succ_pos r', rfl, hh⟩
      · by_cases hr : Ready E tag r' k i
        · rw [computedMove_running_succ_decide hh hr] at h; cases h
        · rw [computedMove_running_succ_noop hh hr] at h; cases h

theorem eq_decide_of_computedMove {E : Execution n P} {tag : RoundTagMap n}
    {input : Fin n → Bool} {st : LocalState} {k r : ℕ} {i : Fin n}
    (h : computedMove E tag input st k i = .decide r) :
    st = .running r ∧
      ((r = 0 ∧ input i = false) ∨
        (0 < r ∧ ¬ HeardAny E tag r k i ∧ Ready E tag (r - 1) k i)) := by
  cases st with
  | decided _ => cases h
  | running ph =>
    cases ph with
    | zero =>
      cases hi : input i
      · rw [computedMove_running_zero_false hi] at h
        cases h
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [computedMove_running_zero_true hi] at h; cases h
    | succ r' =>
      by_cases hh : HeardAny E tag (r' + 1) k i
      · rw [computedMove_running_succ_relay hh] at h; cases h
      · by_cases hr : Ready E tag r' k i
        · rw [computedMove_running_succ_decide hh hr] at h
          cases h
          exact ⟨rfl, Or.inr ⟨Nat.succ_pos r', hh, hr⟩⟩
        · rw [computedMove_running_succ_noop hh hr] at h; cases h

/-! ### Protocol Execution Trace -/

/-- A protocol trace of the alternating-value consensus algorithm layered over a timed
    heartbeat execution `E`.

    - `state k p` is the local configuration of `p` immediately before processing event `k`,
      and `state (k + 1) p` is its post-state after event `k`.
    - `tag` is uniquely fixed at every directed slot `(k, p, q)` by `tagOf` applied to the
      actual computed move, interruption bit, and directed crash mask.
    - Every interrupted tick is tied to a same-timestamp stop event of the ticking process.
    - Every completed decision is tied to a same-timestamp graceful stop event (quiescence). -/
structure Trace (E : Execution n P) where
  /-- Initial binary input of each process at cut `0`. -/
  input : Fin n → Bool
  /-- Global sequence of local configurations (`state k p` is before event `k`). -/
  state : ℕ → Fin n → LocalState
  /-- Directed round tags carried on the heartbeat slots of `E`. -/
  tag : RoundTagMap n
  /-- Whether cut `k` is an interrupted tick (partial crash-masked send, no local commit). -/
  interrupted : ℕ → Bool
  /-- Directed delivery mask applied when a tick at cut `k` is interrupted. -/
  crashMask : ℕ → Fin n → Fin n → Bool
  /-- All processes start running in phase `0` at cut `0`. -/
  init : ∀ p : Fin n, state 0 p = LocalState.running 0
  /-- Exact per-cut state transition determined by `computedMove` and `interrupted`. -/
  step : ∀ k (p : Fin n),
    state (k + 1) p =
      stepLocal (E.event k) (state k p)
        (computedMove E tag input (state k p) k p) (interrupted k) p
  /-- Exact directed channel tag induced by the actual computed move and crash mask. -/
  tag_eq : ∀ k (p q : Fin n),
    tag k p q =
      tagOf (E.event k) (computedMove E tag input (state k p) k p)
        (interrupted k) (crashMask k) p q
  /-- An interrupted tick must be tied to a real tick followed by a same-timestamp stop. -/
  interrupted_stop : ∀ {k : ℕ},
    interrupted k = true →
      ∃ p c, E.event k = Event.tick p ∧ k < c ∧
        E.event c = Event.crash p ∧ E.time c = E.time k
  /-- A completed decision is followed by a same-timestamp graceful stop (quiescence). -/
  decide_quiescent : ∀ {k r : ℕ} {p : Fin n},
    E.event k = Event.tick p →
    interrupted k = false →
    computedMove E tag input (state k p) k p = Move.decide r →
    ∃ c, k < c ∧ E.event c = Event.crash p ∧ E.time c = E.time k

variable {E : Execution n P}

/-- The protocol move computed for process `p` at cut `k` in trace `tr`. -/
noncomputable def Trace.move (tr : Trace E) (k : ℕ) (p : Fin n) : Move :=
  computedMove E tr.tag tr.input (tr.state k p) k p

/-- Process `p` attempts a decision at phase `r` at cut `k` (whether completed or interrupted). -/
def Trace.AttemptedDecision (tr : Trace E) (k : ℕ) (p : Fin n) (r : ℕ) : Prop :=
  E.event k = Event.tick p ∧ tr.move k p = Move.decide r

/-- Process `p` completes a decision at phase `r` at cut `k` (uninterrupted decision tick). -/
def Trace.CompletedDecision (tr : Trace E) (k : ℕ) (p : Fin n) (r : ℕ) : Prop :=
  E.event k = Event.tick p ∧ tr.interrupted k = false ∧ tr.move k p = Move.decide r

/-- Process `p` holds a committed decision at phase `r` at cut `k`. -/
def Trace.Decided (tr : Trace E) (k : ℕ) (p : Fin n) (r : ℕ) : Prop :=
  tr.state k p = LocalState.decided r

/-- Process `p` holds a committed binary decision `v` at cut `k`. -/
def Trace.DecidedVal (tr : Trace E) (k : ℕ) (p : Fin n) (v : Bool) : Prop :=
  (tr.state k p).decision = some v

/-- A graceful post-decision quiescence stop of `p` at cut `c`. -/
def Trace.GracefulStop (tr : Trace E) (c : ℕ) (p : Fin n) : Prop :=
  E.event c = Event.crash p ∧ (tr.state c p).isDecided = true

/-- A physical crash-stop fault of `p` at cut `c` (excluding graceful post-decision stops). -/
def Trace.PhysicalFault (tr : Trace E) (c : ℕ) (p : Fin n) : Prop :=
  E.event c = Event.crash p ∧ (tr.state c p).isDecided = false

/-- Distinct stop-marker classification at cut `c` for process `p`. -/
def Trace.stopKind (tr : Trace E) (c : ℕ) (p : Fin n) : Option StopKind :=
  if E.event c = Event.crash p then
    match tr.state c p with
    | .decided r => some (.gracefulDecision r)
    | .running _ => some .physicalCrash
  else
    none

theorem step_eq (tr : Trace E) (k : ℕ) (p : Fin n) :
    tr.state (k + 1) p =
      stepLocal (E.event k) (tr.state k p) (tr.move k p) (tr.interrupted k) p :=
  tr.step k p

theorem tag_eq_move (tr : Trace E) (k : ℕ) (p q : Fin n) :
    tr.tag k p q =
      tagOf (E.event k) (tr.move k p) (tr.interrupted k) (tr.crashMask k) p q :=
  tr.tag_eq k p q

/-- Agreement between the executable core `localMove` and the trace's computed move whenever
    Boolean guard inputs match the propositional `HeardAny` and `Ready` guards. -/
theorem localMove_agrees_with_trace (tr : Trace E) (k : ℕ) (p : Fin n) (hc pr : Bool)
    (hhc : hc = true ↔ HeardAny E tr.tag (tr.state k p).phase k p)
    (hpr : pr = true ↔ Ready E tr.tag ((tr.state k p).phase - 1) k p) :
    localMove (tr.input p) (tr.state k p) hc pr = tr.move k p := by
  have h1 : hc = guardBool (HeardAny E tr.tag (tr.state k p).phase k p) := by
    cases hc
    · symm
      exact (guardBool_eq_false _).mpr (fun h => by cases hhc.mpr h)
    · symm
      exact (guardBool_eq_true _).mpr (hhc.mp rfl)
  have h2 : pr = guardBool (Ready E tr.tag ((tr.state k p).phase - 1) k p) := by
    cases pr
    · symm
      exact (guardBool_eq_false _).mpr (fun h => by cases hpr.mpr h)
    · symm
      exact (guardBool_eq_true _).mpr (hpr.mp rfl)
  unfold Trace.move computedMove
  rw [h1, h2]

theorem tag_some_implies (tr : Trace E) {s t : ℕ} {p q : Fin n}
    (htag : tr.tag s p q = some t) :
    E.event s = Event.tick p ∧ q ≠ p ∧ (tr.move s p).sentTag = some t := by
  rw [tag_eq_move tr s p q] at htag
  exact tagOf_eq_some htag

/-! ### Local Progression, Terminality, Same-Time Stops, and Fault Classification -/

/-- Positive tick spacing plus a same-timestamp stop ensures `k` is the final tick of `p`. -/
theorem no_tick_after_same_time_stop (E : Execution n P) {k c k' : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p)
    (hcrash : E.event c = Event.crash p)
    (htime : E.time c = E.time k)
    (htick' : E.event k' = Event.tick p) :
    k' ≤ k := by
  by_contra hlt
  have hkk' : k < k' := by omega
  have hk'c : k' < c := E.tick_lt_crash htick' hcrash
  have hle : E.time k' ≤ E.time c := E.time_mono (le_of_lt hk'c)
  have hsp : E.time k + P.a ≤ E.time k' := E.tick_spacing hkk' htick htick'
  have ha : 0 < P.a := P.ha_pos
  linarith

/-- Decisions persist across each step (irrevocability). -/
theorem decided_step (tr : Trace E) {k r : ℕ} {p : Fin n}
    (hdec : tr.state k p = .decided r) :
    tr.state (k + 1) p = .decided r := by
  rw [step_eq tr k p]
  unfold stepLocal
  by_cases hact : E.event k = Event.tick p ∧ tr.interrupted k = false
  · rw [ite_eq_left hact]
    have hmove : tr.move k p = .noop := by
      unfold Trace.move
      rw [hdec]
      rfl
    rw [hmove]
    exact hdec
  · rw [ite_eq_right hact]
    exact hdec

/-- Once decided at phase `r`, a process preserves that decision forever (even after stopping). -/
theorem decided_mono (tr : Trace E) {s t r : ℕ} {p : Fin n}
    (hst : s ≤ t) (hs : tr.state s p = .decided r) :
    tr.state t p = .decided r := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact decided_step tr ih

/-- Each process decides at most one phase throughout an execution. -/
theorem decided_phase_unique (tr : Trace E) {k₁ k₂ r₁ r₂ : ℕ} {p : Fin n}
    (h₁ : tr.state k₁ p = .decided r₁) (h₂ : tr.state k₂ p = .decided r₂) :
    r₁ = r₂ := by
  rcases le_total k₁ k₂ with hle | hle
  · have h := decided_mono tr hle h₁
    rw [h₂] at h
    cases h
    rfl
  · have h := decided_mono tr hle h₂
    rw [h₁] at h
    cases h
    rfl

/-- Each cut advances a process's phase by `0` or `1`. -/
theorem phase_step_bounds (tr : Trace E) (k : ℕ) (p : Fin n) :
    (tr.state k p).phase ≤ (tr.state (k + 1) p).phase ∧
    (tr.state (k + 1) p).phase ≤ (tr.state k p).phase + 1 := by
  rw [step_eq tr k p]
  unfold stepLocal
  by_cases hact : E.event k = Event.tick p ∧ tr.interrupted k = false
  · rw [ite_eq_left hact]
    cases hm : tr.move k p with
    | noop =>
      dsimp [Move.apply]
      exact ⟨le_rfl, Nat.le_succ _⟩
    | initAdvance =>
      rcases eq_initAdvance_of_computedMove hm with ⟨hst, _⟩
      rw [hst]
      dsimp [LocalState.phase, Move.apply]
      exact ⟨by omega, by omega⟩
    | relay r =>
      rcases eq_relay_of_computedMove hm with ⟨_, hst, _⟩
      rw [hst]
      dsimp [LocalState.phase, Move.apply]
      exact ⟨by omega, by omega⟩
    | decide r =>
      rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
      rw [hst]
      dsimp [LocalState.phase, Move.apply]
      exact ⟨by omega, by omega⟩
  · rw [ite_eq_right hact]
    exact ⟨le_rfl, Nat.le_succ _⟩

/-- Local phase is monotone in the cut index. -/
theorem phase_mono (tr : Trace E) {s t : ℕ} {p : Fin n}
    (hst : s ≤ t) :
    (tr.state s p).phase ≤ (tr.state t p).phase := by
  induction hst with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (phase_step_bounds tr _ p).1

/-- A completed decision commits `.decided r` at the immediate post-cut `k + 1`. -/
theorem completedDecision_state_succ (tr : Trace E) {k r : ℕ} {p : Fin n}
    (hc : tr.CompletedDecision k p r) :
    tr.state (k + 1) p = .decided r := by
  rcases hc with ⟨htick, hni, hmove⟩
  rw [step_eq tr k p]
  unfold stepLocal
  rw [ite_eq_left ⟨htick, hni⟩, hmove]
  rfl

/-- A completed decision at cut `k` persists at every cut `t > k`. -/
theorem completedDecision_persists (tr : Trace E) {k t r : ℕ} {p : Fin n}
    (hc : tr.CompletedDecision k p r) (hkt : k < t) :
    tr.state t p = .decided r :=
  decided_mono tr hkt (completedDecision_state_succ tr hc)

/-- A completed decision at phase `r` broadcasts tag `r + 1` to every distinct peer. -/
theorem completedDecision_broadcasts_all_peers (tr : Trace E) {k r : ℕ} {p q : Fin n}
    (hc : tr.CompletedDecision k p r) (hqp : q ≠ p) :
    tr.tag k p q = some (r + 1) := by
  rw [tag_eq_move tr k p q, hc.2.1, tagOf_completed hc.1 hqp, hc.2.2]
  rfl

/-- Every distinct peer receives the tag `r + 1` broadcast by a completed decision at `r`. -/
theorem completedDecision_delivers_all_peers (tr : Trace E) {k r : ℕ} {p q : Fin n}
    (hc : tr.CompletedDecision k p r) (hqp : q ≠ p) :
    ∃ rc, k < rc ∧ E.event rc = Event.recv q p k ∧ tr.tag k p q = some (r + 1) := by
  rcases E.recv_deliver hc.1 hqp with ⟨rc, hrc⟩
  rcases E.recv_valid hrc with ⟨_, _, hkrc, _⟩
  exact ⟨rc, hkrc, hrc, completedDecision_broadcasts_all_peers tr hc hqp⟩

/-- Every committed decision state at cut `k` originates from a completed decision tick `s < k`. -/
theorem exists_completed_decision_of_decided (tr : Trace E) {k r : ℕ} {p : Fin n}
    (hdec : tr.state k p = .decided r) :
    ∃ s < k, tr.CompletedDecision s p r := by
  induction k with
  | zero =>
    rw [tr.init p] at hdec
    cases hdec
  | succ k ih =>
    cases hprev : tr.state k p with
    | decided r' =>
      have hnext : tr.state (k + 1) p = .decided r' := decided_step tr hprev
      rw [hnext] at hdec
      cases hdec
      rcases ih hprev with ⟨s, hsk, hsdec⟩
      exact ⟨s, Nat.lt_succ_of_lt hsk, hsdec⟩
    | running ph =>
      have hst := step_eq tr k p
      rw [hdec, hprev] at hst
      unfold stepLocal at hst
      by_cases hact : E.event k = Event.tick p ∧ tr.interrupted k = false
      · rw [ite_eq_left hact] at hst
        cases hm : tr.move k p with
        | noop =>
          rw [hm] at hst; dsimp [Move.apply] at hst; cases hst
        | initAdvance =>
          rw [hm] at hst; dsimp [Move.apply] at hst; cases hst
        | relay u =>
          rw [hm] at hst; dsimp [Move.apply] at hst; cases hst
        | decide u =>
          rw [hm] at hst; dsimp [Move.apply] at hst; cases hst
          exact ⟨k, Nat.lt_succ_self k, hact.1, hact.2, hm⟩
      · rw [ite_eq_right hact] at hst
        cases hst

/-- No process ticks strictly after completing a decision. -/
theorem no_tick_after_completed_decision (tr : Trace E) {k k' r : ℕ} {p : Fin n}
    (hc : tr.CompletedDecision k p r) (htick' : E.event k' = Event.tick p) :
    k' ≤ k := by
  rcases tr.decide_quiescent hc.1 hc.2.1 hc.2.2 with ⟨c, _, hcrash, htime⟩
  exact no_tick_after_same_time_stop E hc.1 hcrash htime htick'

/-- No process ticks strictly after an interrupted tick. -/
theorem no_tick_after_interrupted (tr : Trace E) {k k' : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p) (hint : tr.interrupted k = true)
    (htick' : E.event k' = Event.tick p) :
    k' ≤ k := by
  rcases tr.interrupted_stop hint with ⟨p', c, htick_p', _, hcrash, htime⟩
  have hp_eq : p' = p := by
    rw [htick] at htick_p'
    cases htick_p'
    rfl
  subst hp_eq
  exact no_tick_after_same_time_stop E htick hcrash htime htick'

/-- Any tick strictly preceding another tick of the same process cannot be interrupted. -/
theorem not_interrupted_of_lt_tick (tr : Trace E) {s k : ℕ} {p : Fin n}
    (hstick : E.event s = Event.tick p) (hktick : E.event k = Event.tick p) (hsk : s < k) :
    tr.interrupted s = false := by
  cases hi : tr.interrupted s
  · rfl
  · have hle : k ≤ s := no_tick_after_interrupted tr hstick hi hktick
    omega

/-- Any decision attempt (completed or interrupted) is the final tick of that process. -/
theorem no_tick_after_decision_attempt (tr : Trace E) {k k' r : ℕ} {p : Fin n}
    (hdec : tr.AttemptedDecision k p r) (htick' : E.event k' = Event.tick p) :
    k' ≤ k := by
  cases hi : tr.interrupted k
  · exact no_tick_after_completed_decision tr ⟨hdec.1, hi, hdec.2⟩ htick'
  · exact no_tick_after_interrupted tr hdec.1 hi htick'

/-- At every tick of `p`, `p` is still in a `.running` state. -/
theorem running_of_tick (tr : Trace E) {k : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p) :
    ∃ r, tr.state k p = .running r := by
  cases hst : tr.state k p with
  | running r => exact ⟨r, rfl⟩
  | decided r =>
    exfalso
    rcases exists_completed_decision_of_decided tr hst with ⟨s, hsk, hcomp⟩
    have hle : k ≤ s := no_tick_after_completed_decision tr hcomp htick
    omega

/-- Graceful stops and physical faults are disjoint. -/
theorem gracefulStop_not_physicalFault (tr : Trace E) {c : ℕ} {p : Fin n}
    (hg : tr.GracefulStop c p) : ¬ tr.PhysicalFault c p := by
  intro hf
  have h1 := hg.2
  rw [hf.2] at h1
  cases h1

/-- Every transport `Event.crash p` is either a graceful post-decision stop or a physical fault. -/
theorem crash_is_graceful_or_fault (tr : Trace E) {c : ℕ} {p : Fin n}
    (hcrash : E.event c = Event.crash p) :
    tr.GracefulStop c p ∨ tr.PhysicalFault c p := by
  cases hd : (tr.state c p).isDecided
  · exact Or.inr ⟨hcrash, hd⟩
  · exact Or.inl ⟨hcrash, hd⟩

/-- A stop cut is graceful iff it immediately follows a completed decision at the same timestamp. -/
theorem gracefulStop_iff_completedDecision (tr : Trace E) {c : ℕ} {p : Fin n} :
    tr.GracefulStop c p ↔
      ∃ k < c, ∃ r, tr.CompletedDecision k p r ∧
        E.event c = Event.crash p ∧ E.time c = E.time k := by
  constructor
  · rintro ⟨hcrash, hdec_bool⟩
    cases hst : tr.state c p with
    | running r =>
      rw [hst] at hdec_bool; cases hdec_bool
    | decided r =>
      rcases exists_completed_decision_of_decided tr hst with ⟨k, hkc, hcomp⟩
      rcases tr.decide_quiescent hcomp.1 hcomp.2.1 hcomp.2.2 with ⟨c', _, hc'crash, hc'time⟩
      have hc_eq : c' = c := E.crash_unique hc'crash hcrash
      subst hc_eq
      exact ⟨k, hkc, r, hcomp, hcrash, hc'time⟩
  · rintro ⟨k, hkc, r, hcomp, hcrash, _⟩
    refine ⟨hcrash, ?_⟩
    rw [completedDecision_persists tr hcomp hkc]
    rfl

/-- Every interrupted tick results in a physical crash-stop fault (never a graceful stop)
    at the same timestamp. -/
theorem interrupted_implies_physicalFault (tr : Trace E) {k : ℕ} {p : Fin n}
    (htick : E.event k = Event.tick p) (hint : tr.interrupted k = true) :
    ∃ c, k < c ∧ tr.PhysicalFault c p ∧ E.time c = E.time k := by
  rcases tr.interrupted_stop hint with ⟨p', c, htick', hkc, hcrash, htime⟩
  have hp_eq : p' = p := by
    rw [htick] at htick'
    cases htick'
    rfl
  subst p'
  refine ⟨c, hkc, ⟨hcrash, ?_⟩, htime⟩
  cases hst : tr.state c p with
  | running _ => rfl
  | decided r =>
    exfalso
    rcases exists_completed_decision_of_decided tr hst with ⟨k₀, _, hcomp⟩
    rcases tr.decide_quiescent hcomp.1 hcomp.2.1 hcomp.2.2 with ⟨c', _, hc'crash, hc'time⟩
    have hc_eq : c' = c := E.crash_unique hc'crash hcrash
    subst hc_eq
    have hle1 : k ≤ k₀ := no_tick_after_same_time_stop E hcomp.1 hcrash hc'time htick
    have hle2 : k₀ ≤ k := no_tick_after_same_time_stop E htick hcrash htime hcomp.1
    have hk_eq : k₀ = k := le_antisymm hle2 hle1
    subst hk_eq
    rw [hcomp.2.1] at hint
    cases hint

/-- A relay move at phase `r` requires a delivered tag `r` from a distinct peer `q ≠ p`
    whose send cut strictly precedes receipt, which in turn occurs at or before `k`. -/
theorem relay_requires_distinct_earlier_send (tr : Trace E) {k r : ℕ} {p : Fin n}
    (hrel : tr.move k p = .relay r) :
    0 < r ∧ ∃ q : Fin n, q ≠ p ∧ ∃ rc s,
      s < rc ∧ rc ≤ k ∧
      E.event rc = Event.recv p q s ∧ E.event s = Event.tick q ∧ tr.tag s q p = some r := by
  rcases eq_relay_of_computedMove hrel with ⟨hrpos, _, q, hqp, hheard⟩
  rcases heard_witness_order hheard with ⟨rc, s, hsrc, hrck, _, hrecv, htick, htag⟩
  exact ⟨hrpos, q, hqp, rc, s, hsrc, hrck, hrecv, htick, htag⟩

/-! ### Tag Exclusivity, Next-Phase Exclusion, and Provenance Induction -/

/-- Any tag `t` sent by `p` at a tick `s` strictly preceding a later tick `k` of `p`
    is strictly smaller than `p`'s phase at cut `k`. -/
theorem tag_lt_phase_of_lt_tick (tr : Trace E) {s k t : ℕ} {p q : Fin n}
    (htag : tr.tag s p q = some t)
    (hktick : E.event k = Event.tick p)
    (hsk : s < k) :
    t < (tr.state k p).phase := by
  rcases tag_some_implies tr htag with ⟨hstick, _, hsent⟩
  have hni : tr.interrupted s = false := not_interrupted_of_lt_tick tr hstick hktick hsk
  have hst_succ := step_eq tr s p
  unfold stepLocal at hst_succ
  rw [ite_eq_left ⟨hstick, hni⟩] at hst_succ
  have hmono : (tr.state (s + 1) p).phase ≤ (tr.state k p).phase := phase_mono tr hsk
  cases hm : tr.move s p with
  | noop =>
    simp only [hm, Move.sentTag] at hsent; cases hsent
  | initAdvance =>
    simp only [hm, Move.sentTag] at hsent
    have ht0 : 0 = t := Option.some.inj hsent
    rw [hm] at hst_succ
    dsimp [Move.apply] at hst_succ
    rw [hst_succ] at hmono
    change 1 ≤ (tr.state k p).phase at hmono
    omega
  | relay u =>
    simp only [hm, Move.sentTag] at hsent
    have htu : u = t := Option.some.inj hsent
    rw [hm] at hst_succ
    dsimp [Move.apply] at hst_succ
    rw [hst_succ] at hmono
    change u + 1 ≤ (tr.state k p).phase at hmono
    omega
  | decide u =>
    have hle : k ≤ s := no_tick_after_decision_attempt tr ⟨hstick, hm⟩ hktick
    omega

/-- A process trying a decision at phase `r` never sends tag `r` at any cut (before, at, or after). -/
theorem attemptedDecision_never_sends_own_phase (tr : Trace E) {k r : ℕ} {p : Fin n}
    (hdec : tr.AttemptedDecision k p r) :
    ∀ s (q : Fin n), tr.tag s p q ≠ some r := by
  intro s q htag
  rcases tag_some_implies tr htag with ⟨hstick, _, hsent⟩
  have hsk : s ≤ k := no_tick_after_decision_attempt tr hdec hstick
  rcases lt_or_eq_of_le hsk with hlt | rfl
  · have hph : r < (tr.state k p).phase := tag_lt_phase_of_lt_tick tr htag hdec.1 hlt
    rcases eq_decide_of_computedMove hdec.2 with ⟨hst, _⟩
    rw [hst] at hph
    dsimp [LocalState.phase] at hph
    omega
  · rw [hdec.2] at hsent
    dsimp [Move.sentTag] at hsent
    have hEq : r + 1 = r := Option.some.inj hsent
    omega

/-- Under `P.SafeTimeout`, if `p` completes a decision at phase `r`, no process `q`
    (including `p` itself) may even attempt a decision at phase `r + 1`. -/
theorem no_decision_attempt_at_succ_of_completed_decision (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p k_q r : ℕ} {p q : Fin n}
    (hp : tr.CompletedDecision k_p p r)
    (hq : tr.AttemptedDecision k_q q (r + 1)) :
    False := by
  have hqp : q ≠ p := by
    intro hEq
    subst hEq
    have hle1 : k_q ≤ k_p := no_tick_after_completed_decision tr hp hq.1
    have hle2 : k_p ≤ k_q := no_tick_after_decision_attempt tr hq hp.1
    have hk : k_q = k_p := le_antisymm hle1 hle2
    subst hk
    have hmove : Move.decide (r + 1) = Move.decide r := hq.2.symm.trans hp.2.2
    injection hmove with hr
    omega
  rcases eq_decide_of_computedMove hq.2 with ⟨_, ⟨hzero, _⟩ | ⟨_, hnot_heard, hready⟩⟩
  · omega
  · rcases hready p (Ne.symm hqp) with hheard_r | hrep
    · rcases heard_witness_order hheard_r with ⟨_, s, _, _, _, _, _, htag_r⟩
      exact attemptedDecision_never_sends_own_phase tr ⟨hp.1, hp.2.2⟩ s q htag_r
    · rcases reported_drains E hsafe hrep hp.1 with ⟨rc, hrc_lt, hrc_ev⟩
      have htag_succ : tr.tag k_p p q = some (r + 1) :=
        completedDecision_broadcasts_all_peers tr hp hqp
      have hheard_succ : Heard E tr.tag (r + 1) k_q q p :=
        ⟨rc, le_of_lt hrc_lt, k_p, hrc_ev, hp.1, htag_succ⟩
      exact hnot_heard ⟨p, Ne.symm hqp, hheard_succ⟩

/-- Auxiliary bounded induction for tag provenance. -/
private theorem tag_pos_originates_aux (tr : Trace E) {t : ℕ} (ht : 0 < t) :
    ∀ N s, s ≤ N → ∀ p q : Fin n, tr.tag s p q = some t →
      ∃ k ≤ s, ∃ p₀ : Fin n, tr.AttemptedDecision k p₀ (t - 1) := by
  intro N
  induction N with
  | zero =>
    intro s hs p q htag
    have hs0 : s = 0 := by omega
    subst hs0
    rcases tag_some_implies tr htag with ⟨hs_tick, _, _⟩
    rw [E.event_zero] at hs_tick
    cases hs_tick
  | succ N ih =>
    intro s hs p q htag
    rcases tag_some_implies tr htag with ⟨hs_tick, _, hsent⟩
    cases hm : tr.move s p with
    | noop =>
      simp only [hm, Move.sentTag] at hsent; cases hsent
    | initAdvance =>
      simp only [hm, Move.sentTag] at hsent
      have h0 : 0 = t := Option.some.inj hsent
      omega
    | decide u =>
      simp only [hm, Move.sentTag] at hsent
      cases hsent
      exact ⟨s, le_rfl, p, hs_tick, hm⟩
    | relay u =>
      simp only [hm, Move.sentTag] at hsent
      cases hsent
      rcases eq_relay_of_computedMove hm with ⟨_, _, p', _, hheard⟩
      rcases heard_witness_order hheard with ⟨rc, s', hs'rc, hrcs, _, _, _, hs'tag⟩
      have hs'N : s' ≤ N := by omega
      rcases ih s' hs'N p' p hs'tag with ⟨k, hks', p₀, hdec⟩
      exact ⟨k, by omega, p₀, hdec⟩

/-- Any sent tag `t > 0` (even from an interrupted broadcast) originates from some
    decision attempt at phase `t - 1` at or before the send cut `s`. -/
theorem tag_pos_originates_from_decision_attempt (tr : Trace E) {s t : ℕ} {p q : Fin n}
    (ht : 0 < t) (htag : tr.tag s p q = some t) :
    ∃ k ≤ s, ∃ p₀ : Fin n, tr.AttemptedDecision k p₀ (t - 1) :=
  tag_pos_originates_aux tr ht s s le_rfl p q htag

/-! ### Phase Upper Bounds and Exclusion of Tag `r + 2` -/

/-- Under `P.SafeTimeout`, if `p` completes a decision at phase `r`, no tag `r + 2`
    is ever sent at any cut (before or after `p`'s decision). -/
theorem no_tag_add_two_of_completed_decision (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p r : ℕ} {p : Fin n}
    (hp : tr.CompletedDecision k_p p r) :
    ∀ s (src dst : Fin n), tr.tag s src dst ≠ some (r + 2) := by
  intro s src dst htag
  rcases tag_pos_originates_from_decision_attempt tr (by omega : 0 < r + 2) htag with
    ⟨k_q, _, q, hq⟩
  exact no_decision_attempt_at_succ_of_completed_decision tr hsafe hp hq

/-- If no tag `B` (`B > 0`) is ever sent anywhere in the trace, then no process ever
    advances past phase `B`. -/
theorem phase_le_of_no_tag (tr : Trace E) {B : ℕ} (hB : 0 < B)
    (hno : ∀ s (src dst : Fin n), tr.tag s src dst ≠ some B) :
    ∀ k (q : Fin n), (tr.state k q).phase ≤ B := by
  intro k
  induction k with
  | zero =>
    intro q
    rw [tr.init q]
    exact Nat.zero_le B
  | succ k ih =>
    intro q
    have hle : (tr.state k q).phase ≤ B := ih q
    by_cases hlt : (tr.state k q).phase < B
    · have hstep := (phase_step_bounds tr k q).2
      omega
    · have heq : (tr.state k q).phase = B := by omega
      rw [step_eq tr k q]
      unfold stepLocal
      by_cases hact : E.event k = Event.tick q ∧ tr.interrupted k = false
      · rw [ite_eq_left hact]
        cases hm : tr.move k q with
        | noop =>
          dsimp [Move.apply]
          exact hle
        | initAdvance =>
          rcases eq_initAdvance_of_computedMove hm with ⟨hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          omega
        | decide u =>
          rcases eq_decide_of_computedMove hm with ⟨hst, _⟩
          rw [hst] at heq
          dsimp [LocalState.phase, Move.apply] at heq ⊢
          omega
        | relay u =>
          rcases eq_relay_of_computedMove hm with ⟨_, hst, p', _, hheard⟩
          rw [hst] at heq
          dsimp [LocalState.phase] at heq
          subst heq
          rcases heard_witness_order hheard with ⟨_, s, _, _, _, _, _, htag⟩
          exact (hno s p' q htag).elim
      · rw [ite_eq_right hact]
        exact hle

/-- Under `P.SafeTimeout`, if `p` completes a decision at phase `r`, no process can ever
    relay at phase `r + 2` (so there is no advance out of phase `r + 2`). -/
theorem no_relay_at_phase_add_two (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p r : ℕ} {p : Fin n}
    (hp : tr.CompletedDecision k_p p r) :
    ∀ k (q : Fin n), tr.move k q ≠ Move.relay (r + 2) := by
  intro k q hrel
  rcases eq_relay_of_computedMove hrel with ⟨_, _, src, _, hheard⟩
  rcases heard_witness_order hheard with ⟨_, s, _, _, _, _, _, htag⟩
  exact no_tag_add_two_of_completed_decision tr hsafe hp s src q htag

/-- Under `P.SafeTimeout`, if `p` completes a decision at phase `r`, every process remains
    at or below phase `r + 2` at every cut (irrespective of later stops). -/
theorem phase_le_add_two_of_completed_decision (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p r : ℕ} {p : Fin n}
    (hp : tr.CompletedDecision k_p p r) :
    ∀ k (q : Fin n), (tr.state k q).phase ≤ r + 2 :=
  phase_le_of_no_tag tr (by omega : 0 < r + 2) (no_tag_add_two_of_completed_decision tr hsafe hp)

/-- Under `P.SafeTimeout`, if `p` completes a decision at phase `r`, no process attempts
    any decision at a phase above `r + 2`. -/
theorem no_decision_attempt_above_add_two (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p k_q r r' : ℕ} {p q : Fin n}
    (hp : tr.CompletedDecision k_p p r)
    (hq : tr.AttemptedDecision k_q q r') :
    r' ≤ r + 2 := by
  have hph := phase_le_add_two_of_completed_decision tr hsafe hp k_q q
  rcases eq_decide_of_computedMove hq.2 with ⟨hst, _⟩
  rw [hst] at hph
  exact hph

/-- Under `P.SafeTimeout`, if `p` holds a committed decision at phase `r`, no process
    decides at phase `r + 1`. -/
theorem no_decision_at_succ (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p k_q r : ℕ} {p q : Fin n}
    (hp : tr.state k_p p = .decided r)
    (hq : tr.state k_q q = .decided (r + 1)) :
    False := by
  rcases exists_completed_decision_of_decided tr hp with ⟨s_p, _, hcp⟩
  rcases exists_completed_decision_of_decided tr hq with ⟨s_q, _, hcq⟩
  exact no_decision_attempt_at_succ_of_completed_decision tr hsafe hcp ⟨hcq.1, hcq.2.2⟩

/-- Under `P.SafeTimeout`, if `p` holds a committed decision at phase `r`, no process
    decides at any phase above `r + 2` (at any cut, irrespective of later stops). -/
theorem no_decision_above_add_two (tr : Trace E)
    (hsafe : P.SafeTimeout) {k_p k_q r r' : ℕ} {p q : Fin n}
    (hp : tr.state k_p p = .decided r)
    (hq : tr.state k_q q = .decided r') :
    r' ≤ r + 2 := by
  rcases exists_completed_decision_of_decided tr hp with ⟨s_p, _, hcp⟩
  have hph := phase_le_add_two_of_completed_decision tr hsafe hcp k_q q
  rw [hq] at hph
  exact hph

/-! ### Uniform Agreement -/

/-- Under `P.SafeTimeout`, any two committed decisions at ordered phases `r₁ ≤ r₂`
    either occur in the same phase or differ by exactly `2`. -/
theorem decision_phases_eq_or_diff_two (tr : Trace E)
    (hsafe : P.SafeTimeout) {k₁ k₂ r₁ r₂ : ℕ} {p₁ p₂ : Fin n}
    (h₁ : tr.state k₁ p₁ = .decided r₁)
    (h₂ : tr.state k₂ p₂ = .decided r₂)
    (hle : r₁ ≤ r₂) :
    r₂ = r₁ ∨ r₂ = r₁ + 2 := by
  have hle2 : r₂ ≤ r₁ + 2 := no_decision_above_add_two tr hsafe h₁ h₂
  have hne : r₂ ≠ r₁ + 1 := by
    intro hEq
    subst hEq
    exact no_decision_at_succ tr hsafe h₁ h₂
  omega

/-- Uniform Agreement (state form): under `P.SafeTimeout`, any two committed decisions
    at any cuts agree on their Boolean decision value (irrespective of later stops or
    number of failures). -/
theorem uniform_agreement (tr : Trace E)
    (hsafe : P.SafeTimeout) {k₁ k₂ r₁ r₂ : ℕ} {p₁ p₂ : Fin n}
    (h₁ : tr.state k₁ p₁ = .decided r₁)
    (h₂ : tr.state k₂ p₂ = .decided r₂) :
    phaseVal r₁ = phaseVal r₂ := by
  rcases le_total r₁ r₂ with hle | hle
  · exact (phaseVal_eq_of_eq_or_add_two (decision_phases_eq_or_diff_two tr hsafe h₁ h₂ hle)).symm
  · exact phaseVal_eq_of_eq_or_add_two (decision_phases_eq_or_diff_two tr hsafe h₂ h₁ hle)

/-- Uniform Agreement (`LocalState.decision` form): under `P.SafeTimeout`, any two
    committed output values observed at any cuts are equal. -/
theorem uniform_agreement_decision (tr : Trace E)
    (hsafe : P.SafeTimeout) {k₁ k₂ : ℕ} {p₁ p₂ : Fin n} {v₁ v₂ : Bool}
    (h₁ : (tr.state k₁ p₁).decision = some v₁)
    (h₂ : (tr.state k₂ p₂).decision = some v₂) :
    v₁ = v₂ := by
  rcases LocalState.decision_eq_some_iff.mp h₁ with ⟨r₁, hs₁, hv₁⟩
  rcases LocalState.decision_eq_some_iff.mp h₂ with ⟨r₂, hs₂, hv₂⟩
  rw [← hv₁, ← hv₂]
  exact uniform_agreement tr hsafe hs₁ hs₂

/-- Uniform Agreement (`CompletedDecision` form): under `P.SafeTimeout`, any two
    completed decision ticks produce the same Boolean decision value. -/
theorem uniform_agreement_completed (tr : Trace E)
    (hsafe : P.SafeTimeout) {k₁ k₂ r₁ r₂ : ℕ} {p₁ p₂ : Fin n}
    (h₁ : tr.CompletedDecision k₁ p₁ r₁)
    (h₂ : tr.CompletedDecision k₂ p₂ r₂) :
    phaseVal r₁ = phaseVal r₂ :=
  uniform_agreement tr hsafe (completedDecision_state_succ tr h₁) (completedDecision_state_succ tr h₂)

/-! ### Binary Input Validity -/

/-- If all inputs are `true`, no process ever attempts a decision at phase `0`. -/
theorem no_decision_attempt_zero_of_all_true (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) (k : ℕ) (p : Fin n) :
    ¬ tr.AttemptedDecision k p 0 := by
  rintro ⟨_, hmove⟩
  rcases eq_decide_of_computedMove hmove with ⟨_, ⟨_, hfalse⟩ | ⟨hpos, _, _⟩⟩
  · rw [hall p] at hfalse; cases hfalse
  · omega

/-- If all inputs are `true`, tag `1` is never sent anywhere in the execution. -/
theorem no_tag_one_of_all_true (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) (s : ℕ) (src dst : Fin n) :
    tr.tag s src dst ≠ some 1 := by
  intro htag
  rcases tag_pos_originates_from_decision_attempt tr (by omega : 0 < 1) htag with
    ⟨k, _, p₀, hdec⟩
  exact no_decision_attempt_zero_of_all_true tr hall k p₀ hdec

/-- If all inputs are `true`, no process ever exceeds phase `1` (excluding all decisions above `1`). -/
theorem phase_le_one_of_all_true (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) (k : ℕ) (p : Fin n) :
    (tr.state k p).phase ≤ 1 :=
  phase_le_of_no_tag tr (by omega : 0 < 1) (no_tag_one_of_all_true tr hall) k p

/-- If all inputs are `true`, every committed decision occurs at phase `1`. -/
theorem decision_phase_eq_one_of_all_true (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) {k r : ℕ} {p : Fin n}
    (hdec : tr.state k p = .decided r) :
    r = 1 := by
  have hle : r ≤ 1 := by
    have h := phase_le_one_of_all_true tr hall k p
    rw [hdec] at h
    exact h
  rcases exists_completed_decision_of_decided tr hdec with ⟨s, _, hcomp⟩
  have hne0 : r ≠ 0 := by
    intro hr0
    subst hr0
    exact no_decision_attempt_zero_of_all_true tr hall s p ⟨hcomp.1, hcomp.2.2⟩
  omega

/-- All-true validity: if every process has input `true`, every committed decision is `true`. -/
theorem validity_all_true (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) {k : ℕ} {p : Fin n} {v : Bool}
    (hdec : (tr.state k p).decision = some v) :
    v = true := by
  rcases LocalState.decision_eq_some_iff.mp hdec with ⟨r, hst, hv⟩
  have hr1 : r = 1 := decision_phase_eq_one_of_all_true tr hall hst
  rw [← hv, hr1]
  rfl

/-- All-true validity on completed decision ticks: every completed decision occurs at phase `1`
    with value `true`. -/
theorem validity_all_true_completed (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = true) {k r : ℕ} {p : Fin n}
    (hc : tr.CompletedDecision k p r) :
    r = 1 ∧ phaseVal r = true := by
  have hr1 : r = 1 :=
    decision_phase_eq_one_of_all_true tr hall (completedDecision_state_succ tr hc)
  exact ⟨hr1, by rw [hr1]; rfl⟩

/-- If all inputs are `false`, no process ever performs `Move.initAdvance`. -/
theorem no_initAdvance_of_all_false (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = false) (k : ℕ) (p : Fin n) :
    tr.move k p ≠ Move.initAdvance := by
  intro hm
  rcases eq_initAdvance_of_computedMove hm with ⟨_, htrue⟩
  rw [hall p] at htrue
  cases htrue

/-- If all inputs are `false`, every process remains in phase `0` at every cut. -/
theorem phase_eq_zero_of_all_false (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = false) :
    ∀ k (p : Fin n), (tr.state k p).phase = 0 := by
  intro k
  induction k with
  | zero =>
    intro p
    rw [tr.init p]
    rfl
  | succ k ih =>
    intro p
    have hph : (tr.state k p).phase = 0 := ih p
    cases hst : tr.state k p with
    | decided r =>
      rw [hst] at hph
      dsimp [LocalState.phase] at hph
      have hnext := decided_step tr hst
      rw [hnext]
      exact hph
    | running r =>
      rw [hst] at hph
      dsimp [LocalState.phase] at hph
      subst hph
      have hmove : tr.move k p = .decide 0 := by
        unfold Trace.move
        rw [hst]
        exact computedMove_running_zero_false (hall p)
      rw [step_eq tr k p]
      unfold stepLocal
      by_cases hact : E.event k = Event.tick p ∧ tr.interrupted k = false
      · rw [ite_eq_left hact, hmove]
        rfl
      · rw [ite_eq_right hact, hst]
        rfl

/-- If all inputs are `false`, every committed decision occurs at phase `0`. -/
theorem decision_phase_eq_zero_of_all_false (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = false) {k r : ℕ} {p : Fin n}
    (hdec : tr.state k p = .decided r) :
    r = 0 := by
  have h := phase_eq_zero_of_all_false tr hall k p
  rw [hdec] at h
  exact h

/-- All-false validity: if every process has input `false`, every committed decision is `false`. -/
theorem validity_all_false (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = false) {k : ℕ} {p : Fin n} {v : Bool}
    (hdec : (tr.state k p).decision = some v) :
    v = false := by
  rcases LocalState.decision_eq_some_iff.mp hdec with ⟨r, hst, hv⟩
  have hr0 : r = 0 := decision_phase_eq_zero_of_all_false tr hall hst
  rw [← hv, hr0]
  rfl

/-- All-false validity on completed decision ticks: every completed decision occurs at phase `0`
    with value `false`. -/
theorem validity_all_false_completed (tr : Trace E)
    (hall : ∀ p : Fin n, tr.input p = false) {k r : ℕ} {p : Fin n}
    (hc : tr.CompletedDecision k p r) :
    r = 0 ∧ phaseVal r = false := by
  have hr0 : r = 0 :=
    decision_phase_eq_zero_of_all_false tr hall (completedDecision_state_succ tr hc)
  exact ⟨hr0, by rw [hr0]; rfl⟩

/-- Binary Input Validity: every committed decision value equals some process's initial input
    (holds unconditionally without requiring `P.SafeTimeout` or any failure bound). -/
theorem binary_validity (tr : Trace E) {k : ℕ} {p : Fin n} {v : Bool}
    (hdec : (tr.state k p).decision = some v) :
    ∃ q : Fin n, tr.input q = v := by
  by_cases hex : ∃ q : Fin n, tr.input q = v
  · exact hex
  · exfalso
    cases hv : v with
    | false =>
      subst hv
      have hall : ∀ q : Fin n, tr.input q = true := by
        intro q
        cases hi : tr.input q with
        | false => exact (hex ⟨q, hi⟩).elim
        | true => rfl
      have hcontra := validity_all_true tr hall hdec
      cases hcontra
    | true =>
      subst hv
      have hall : ∀ q : Fin n, tr.input q = false := by
        intro q
        cases hi : tr.input q with
        | false => rfl
        | true => exact (hex ⟨q, hi⟩).elim
      have hcontra := validity_all_false tr hall hdec
      cases hcontra

end

end DistributedAlgorithms.IOA.TimedAlternatingConsensus
