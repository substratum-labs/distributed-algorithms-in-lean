import DistributedAlgorithms.IOA.MMTHeartbeat
import DistributedAlgorithms.IOA.MMTHiding

/-! Timed trace safety and liveness of the composed sender/FIFO/receiver
heartbeat/timeout MMT automaton after hiding the `send` and `receive` outputs. -/

namespace DistributedAlgorithms.IOA.MMTHeartbeat

/-- Boolean predicate identifying the `timeout` action. -/
def isTimeoutBool {M : Type} : Action M → Bool
  | .timeout => true
  | _ => false

/-- Heartbeat communication actions (`send` and `receive`) hidden from external
observation. -/
def hideHeartbeat {M : Type} : Action M → Prop
  | .send _ => True
  | .receive _ => True
  | .decrement => False
  | .timeout => False

instance instDecidablePredHideHeartbeat {M : Type} :
    DecidablePred (hideHeartbeat (M := M))
  | .send _ => isTrue trivial
  | .receive _ => isTrue trivial
  | .decrement => isFalse (fun h => h)
  | .timeout => isFalse (fun h => h)

/-! ### Action roles in `system` and `observedSystem` -/

private theorem system_role_send (M : Type) (p : Params) (m : M) :
    (system M p).base.role (.send m) = .output := by
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole,
    sender, senderBase, senderRole, receiver, receiverBase, toTimeoutAction]

private theorem system_role_receive (M : Type) (p : Params) (m : M) :
    (system M p).base.role (.receive m) = .output := by
  have hf : (fifo M p).base.role (.receive m) = .output := fifo_role_receive M m
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole,
    sender, senderBase, senderRole, receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role, hf]

private theorem system_role_decrement (M : Type) (p : Params) :
    (system M p).base.role .decrement = .internal := by
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole,
    sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
    receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role]

private theorem system_role_timeout (M : Type) (p : Params) :
    (system M p).base.role .timeout = .output := by
  simp [system, senderFifo, MMT.product, IOA.product, IOA.combinedRole,
    sender, senderBase, senderRole, fifo, fifoBase, toFifoAction,
    receiver, receiverBase, toTimeoutAction,
    MMT.Timeout.baseAutomaton, MMT.Timeout.role]

theorem hideHeartbeat_outputs (M : Type) (p : Params) :
    ∀ a : Action M, hideHeartbeat a → (system M p).base.role a = .output := by
  intro a ha
  cases a with
  | send m => exact system_role_send M p m
  | receive m => exact system_role_receive M p m
  | decrement => exact False.elim ha
  | timeout => exact False.elim ha

/-- The composed heartbeat/timeout system with `send` and `receive` hidden so
that `timeout` is the sole external action. -/
def observedSystem (M : Type) (p : Params) :
    MMT.Automaton (SystemState M) (Action M) ((1 + 1) + 2) :=
  MMT.hideOutputs (system M p) hideHeartbeat (hideHeartbeat_outputs M p)

private theorem observedSystem_role_send (M : Type) (p : Params) (m : M) :
    (observedSystem M p).base.role (.send m) = .internal := by
  change (IOA.hideOutputs (system M p).base hideHeartbeat
    (hideHeartbeat_outputs M p)).role (.send m) = .internal
  rw [IOA.hideOutputs_role]
  simp [hideHeartbeat]

private theorem observedSystem_role_receive (M : Type) (p : Params) (m : M) :
    (observedSystem M p).base.role (.receive m) = .internal := by
  change (IOA.hideOutputs (system M p).base hideHeartbeat
    (hideHeartbeat_outputs M p)).role (.receive m) = .internal
  rw [IOA.hideOutputs_role]
  simp [hideHeartbeat]

private theorem observedSystem_role_decrement (M : Type) (p : Params) :
    (observedSystem M p).base.role .decrement = .internal := by
  change (IOA.hideOutputs (system M p).base hideHeartbeat
    (hideHeartbeat_outputs M p)).role .decrement = .internal
  rw [IOA.hideOutputs_role]
  simp [hideHeartbeat, system_role_decrement]

private theorem observedSystem_role_timeout (M : Type) (p : Params) :
    (observedSystem M p).base.role .timeout = .output := by
  change (IOA.hideOutputs (system M p).base hideHeartbeat
    (hideHeartbeat_outputs M p)).role .timeout = .output
  rw [IOA.hideOutputs_role]
  simp [hideHeartbeat, system_role_timeout]

private theorem observedSystem_external (M : Type) (p : Params) (a : Action M) :
    IOA.external (observedSystem M p).base a = isTimeoutBool a := by
  unfold IOA.external
  cases a with
  | send m =>
    rw [observedSystem_role_send]
    simp [isTimeoutBool]
  | receive m =>
    rw [observedSystem_role_receive]
    simp [isTimeoutBool]
  | decrement =>
    rw [observedSystem_role_decrement]
    simp [isTimeoutBool]
  | timeout =>
    rw [observedSystem_role_timeout]
    simp [isTimeoutBool]

/-- The timed trace of `observedSystem M p` retains exactly the `timeout`
events, with their occurrence times unchanged. -/
theorem timedTrace_observedSystem {M : Type} (p : Params)
    (es : List (MMT.TimedAction (Action M))) :
    MMT.timedTrace (observedSystem M p) es =
      es.filter (fun e => isTimeoutBool e.action) := by
  unfold MMT.timedTrace
  apply List.filter_congr
  intro e _
  exact observedSystem_external M p e.action

/-! ### Relating `countTimeout` to filtered timeout traces -/

private theorem length_filter_isTimeoutBool {M : Type}
    (es : List (MMT.TimedAction (Action M))) :
    (es.filter (fun e => isTimeoutBool e.action)).length = countTimeout es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.filter_cons]
    cases ha : e.action <;> simp [ha, isTimeoutBool, countTimeout] <;> exact ih

theorem length_timedTrace_observedSystem {M : Type} (p : Params)
    (es : List (MMT.TimedAction (Action M))) :
    (MMT.timedTrace (observedSystem M p) es).length = countTimeout es := by
  rw [timedTrace_observedSystem, length_filter_isTimeoutBool]

private theorem filter_isTimeoutBool_eq_nil_of_countTimeout_zero {M : Type}
    {es : List (MMT.TimedAction (Action M))}
    (h0 : countTimeout es = 0) :
    es.filter (fun e => isTimeoutBool e.action) = [] := by
  apply List.length_eq_zero_iff.mp
  rw [length_filter_isTimeoutBool, h0]

private theorem filter_isTimeoutBool_eq_singleton_of_countTimeout_one {M : Type}
    {es : List (MMT.TimedAction (Action M))}
    (h1 : countTimeout es = 1) :
    ∃ e, es.filter (fun e => isTimeoutBool e.action) = [e] ∧
      e ∈ es ∧ e.action = .timeout := by
  have hlen := (length_filter_isTimeoutBool es).trans h1
  obtain ⟨e, he⟩ := List.length_eq_one_iff.mp hlen
  have hm : e ∈ es.filter (fun x => isTimeoutBool x.action) := by simp [he]
  obtain ⟨hmem, htimeout⟩ := List.mem_filter.mp hm
  refine ⟨e, he, hmem, ?_⟩
  cases ha : e.action <;> simp [ha, isTimeoutBool] at htimeout ⊢

/-! ### Run transfer helpers and `AliveNoReceiveInv` consequences -/

theorem finiteRun_observedSystem_iff {M : Type} {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))} :
    MMT.FiniteRun (observedSystem M p) cfg es cfg' ↔
      MMT.FiniteRun (system M p) cfg es cfg' := by
  constructor
  · intro h
    exact ⟨h.1, (MMT.execution_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg cfg' es).mp h.2⟩
  · intro h
    exact ⟨h.1, (MMT.execution_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg cfg' es).mpr h.2⟩

private theorem prefixFrom_eq_of_event_eq {S A : Type} {n : Nat}
    {M₁ M₂ : MMT.Automaton S A n}
    (r₁ : MMT.InfiniteRun M₁) (r₂ : MMT.InfiniteRun M₂)
    (heq : r₁.event = r₂.event) :
    ∀ (len k : Nat), r₁.prefixFrom k len = r₂.prefixFrom k len
  | 0, _ => rfl
  | len + 1, k => by
    dsimp only [MMT.InfiniteRun.prefixFrom]
    rw [heq, prefixFrom_eq_of_event_eq r₁ r₂ heq len (k + 1)]

private theorem prefixEvents_eq_of_event_eq {S A : Type} {n : Nat}
    {M₁ M₂ : MMT.Automaton S A n}
    (r₁ : MMT.InfiniteRun M₁) (r₂ : MMT.InfiniteRun M₂)
    (heq : r₁.event = r₂.event) (m : Nat) :
    r₁.prefixEvents m = r₂.prefixEvents m :=
  prefixFrom_eq_of_event_eq r₁ r₂ heq m 0

/-- On any initially alive run of `observedSystem M p` before the first
`receive`, `AliveNoReceiveInv` holds, the next step occurs at time at most
`u + d`, and under the strict policy `u + d < k * lo` that step occurs strictly
before `k * lo` and cannot be `timeout`. -/
theorem observed_alive_before_receive_no_timeout {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg₁ cfg₂ : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {pre : List (MMT.TimedAction (Action M))}
    {e : MMT.TimedAction (Action M)}
    (hrun : MMT.FiniteRun (observedSystem M p) cfg pre cfg₁)
    (halive : aliveOf cfg.state = true)
    (hno : ∀ x ∈ pre, ¬ isReceive x.action)
    (hstep : MMT.Step (observedSystem M p) cfg₁ e cfg₂) :
    AliveNoReceiveInv p cfg₁ ∧
    e.time ≤ p.u + p.d ∧
    e.time < (↑p.k : Real) * p.lo ∧
    e.action ≠ .timeout := by
  have hrun' : MMT.FiniteRun (system M p) cfg pre cfg₁ :=
    finiteRun_observedSystem_iff.mp hrun
  have hstep' : MMT.Step (system M p) cfg₁ e cfg₂ :=
    (MMT.step_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg₁ cfg₂ e).mp hstep
  have hinv : AliveNoReceiveInv p cfg₁ :=
    aliveNoReceiveInv_of_finiteRun hrun' halive hno
  have hle := aliveNoReceiveInv_step_time_le hinv hstep'
  have hrun_ext : MMT.FiniteRun (system M p) cfg (pre ++ [e]) cfg₂ :=
    ⟨hrun'.1, hrun'.2.append (MMT.TimedExecution.single hstep')⟩
  have hne : e.action ≠ .timeout :=
    finiteRun_alive_no_timeout hpol hrun_ext halive e (by simp)
  exact ⟨hinv, hle, lt_of_le_of_lt hle hpol, hne⟩

/-! ### Timed trace safety and liveness for `observedSystem` -/

/-- Safety on all finite runs of `observedSystem M p`: under `u + d < k * lo`,
an initially alive run produces an empty observed timed trace. -/
theorem finiteRun_observedTrace_alive {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hrun : MMT.FiniteRun (observedSystem M p) cfg es cfg')
    (halive : aliveOf cfg.state = true) :
    MMT.timedTrace (observedSystem M p) es = [] := by
  have hrun' : MMT.FiniteRun (system M p) cfg es cfg' :=
    finiteRun_observedSystem_iff.mp hrun
  rw [timedTrace_observedSystem]
  exact filter_isTimeoutBool_eq_nil_of_countTimeout_zero
    (finiteRun_alive_countTimeout_zero hpol hrun' halive)

/-- Finite admissible executions of the observed system start with a dead sender:
a live sender keeps a task with a finite upper bound enabled. -/
theorem finiteAdmissible_observed_initially_dead {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (observedSystem M p) cfg es cfg') :
    aliveOf cfg.state = false :=
  finiteAdmissible_initially_dead
    ((MMT.finiteAdmissible_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg cfg' es).mp hadm)

/-- On every finite admissible run of `observedSystem M p` starting initially
dead, the observed timed trace is a singleton actual `timeout` event occurring
in `[k * lo, k * hi + u]`. -/
theorem finiteAdmissible_observedTrace_dead {M : Type} [Nonempty M] {p : Params}
    {cfg cfg' : MMT.Config (SystemState M) ((1 + 1) + 2)}
    {es : List (MMT.TimedAction (Action M))}
    (hadm : MMT.FiniteAdmissible (observedSystem M p) cfg es cfg')
    (hdead : aliveOf cfg.state = false) :
    ∃ e : MMT.TimedAction (Action M),
      MMT.timedTrace (observedSystem M p) es = [e] ∧
      e ∈ es ∧
      e.action = .timeout ∧
      (↑p.k : Real) * p.lo ≤ e.time ∧
      e.time ≤ (↑p.k : Real) * p.hi + p.u := by
  have hadm' : MMT.FiniteAdmissible (system M p) cfg es cfg' :=
    (MMT.finiteAdmissible_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) cfg cfg' es).mp hadm
  rcases finiteAdmissible_timeout_iff_dead hadm' with ⟨hiff, hbounds, honce⟩
  have hcnt : countTimeout es = 1 := honce (hiff.mpr hdead)
  rcases filter_isTimeoutBool_eq_singleton_of_countTimeout_one hcnt with
    ⟨e, hfilt, hmem, hto⟩
  rcases hbounds e hmem hto with ⟨hlb, hub⟩
  refine ⟨e, ?_, hmem, hto, hlb, hub⟩
  rw [timedTrace_observedSystem, hfilt]

/-- Every infinite admissible run of `observedSystem M p` starts initially
alive. -/
theorem infiniteAdmissible_observed_initially_alive {M : Type} {p : Params}
    (r : MMT.InfiniteRun (observedSystem M p))
    (hadm : r.Admissible) :
    aliveOf (r.cfg 0).state = true := by
  rcases (MMT.infiniteRun_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) r.cfg r.event).mp ⟨r, rfl, rfl, hadm⟩ with
    ⟨r', hcfg, _, _⟩
  rw [← hcfg]
  exact infiniteRun_initially_alive r'

/-- On every infinite admissible run of `observedSystem M p` under policy
`u + d < k * lo`, every finite prefix has an empty observed timed trace (no
`timeout` occurs). -/
theorem infiniteAdmissible_observedTrace_empty {M : Type} [Nonempty M] {p : Params}
    (hpol : Policy p)
    (r : MMT.InfiniteRun (observedSystem M p))
    (hadm : r.Admissible)
    (m : Nat) :
    MMT.timedTrace (observedSystem M p) (r.prefixEvents m) = [] := by
  rcases (MMT.infiniteRun_hideOutputs_iff (system M p) hideHeartbeat
      (hideHeartbeat_outputs M p) r.cfg r.event).mp ⟨r, rfl, rfl, hadm⟩ with
    ⟨r', _, hevent, _⟩
  have halive : aliveOf (r'.cfg 0).state = true := infiniteRun_initially_alive r'
  have hcnt : countTimeout (r'.prefixEvents m) = 0 :=
    finiteRun_alive_countTimeout_zero hpol (r'.prefix_finiteRun m) halive
  have hpre : r.prefixEvents m = r'.prefixEvents m :=
    prefixEvents_eq_of_event_eq r r' hevent.symm m
  rw [hpre, timedTrace_observedSystem]
  exact filter_isTimeoutBool_eq_nil_of_countTimeout_zero hcnt

end DistributedAlgorithms.IOA.MMTHeartbeat
