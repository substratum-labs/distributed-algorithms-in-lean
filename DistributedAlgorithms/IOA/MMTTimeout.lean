import DistributedAlgorithms.IOA.MMT

/-! One-shot timeout receiver formalized as an MMT timed I/O automaton,
following the first part of the timing example in Lynch, *Distributed Algorithms*, §23.1.

The receiver maintains a natural counter `count` and a three-valued status
(`active`, `done`, `disabled`), starting in `⟨k, .active⟩`.
- Input `receive m` is input-enabled: from `active` it transitions to `disabled`
  (preserving `count`); from `done` or `disabled` it stutters.
- Internal `decrement` (task `0`, bounds `[lo, hi]`) fires when `active` with
  `count > 0`, decrementing `count` and staying `active`.
- Output `timeout` (task `1`, bounds `[0, u]`) fires when `active` with
  `count = 0`, transitioning to `done`.

We prove the active-configuration timing and episode-clock invariant, exact
prefix characterization and timing window `[k * lo, k * hi + u]` for every
timeout (on finite and infinite runs), timer cancellation by receipt, and progress for admissible runs
when no receipt interrupts the countdown. -/
namespace DistributedAlgorithms.IOA.MMT.Timeout

private theorem nat_sub_eq_sub_succ_add_one {k n : Nat} (h : n + 1 ≤ k) :
    k - n = (k - (n + 1)) + 1 := by
  have h1 : k - (n + 1) + (n + 1) = k := Nat.sub_add_cancel h
  have h2 : (k - (n + 1) + 1) + n = k := by
    rw [Nat.add_assoc, Nat.add_comm 1 n]
    exact h1
  have h3 := congrArg (fun x => x - n) h2
  rw [Nat.add_sub_cancel] at h3
  exact h3.symm

private theorem nat_sub_sub_self {k n : Nat} (h : n ≤ k) : k - (k - n) = n := by
  have h1 : n + (k - n) = k := by
    rw [Nat.add_comm]
    exact Nat.sub_add_cancel h
  have h2 := congrArg (fun x => x - (k - n)) h1
  rw [Nat.add_sub_cancel] at h2
  exact h2.symm

private theorem list_split_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ pre suf, xs = pre ++ x :: suf := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases List.mem_cons.mp h with
    | inl heq =>
      rw [heq]
      exact ⟨[], ys, rfl⟩
    | inr hmem =>
      cases ih hmem with
      | intro pre hpre =>
        cases hpre with
        | intro suf hsuf =>
          exact ⟨y :: pre, suf, by rw [hsuf]; rfl⟩

/-! ### Protocol Specification -/

/-- Parameters for the one-shot timeout receiver: initial counter `k`,
decrement interval `[lo, hi]` with `0 < lo ≤ hi`, and timeout upper bound `0 < u`. -/
structure Params where
  k : Nat
  lo : Real
  hi : Real
  u : Real
  lo_pos : 0 < lo
  lo_le_hi : lo ≤ hi
  u_pos : 0 < u

/-- Three-valued status of the one-shot timeout receiver. -/
inductive Status where
  | active
  | done
  | disabled
  deriving DecidableEq, Repr

/-- Automaton state: remaining decrement count and current status. -/
structure State where
  count : Nat
  status : Status
  deriving DecidableEq, Repr

/-- Canonical initial state: `active` with counter `p.k`. -/
def initState (p : Params) : State :=
  { count := p.k, status := .active }

/-- Actions of the timeout receiver, polymorphic in the received message payload `Msg`. -/
inductive Action (Msg : Type) where
  | receive (m : Msg)
  | decrement
  | timeout

/-- Predicate identifying receipt actions. -/
def isReceive {Msg : Type} : Action Msg → Prop
  | .receive _ => True
  | .decrement => False
  | .timeout => False

/-- Predicate identifying the timeout action. -/
def isTimeout {Msg : Type} : Action Msg → Prop
  | .timeout => True
  | _ => False

/-- I/O automaton action classification. -/
def role {Msg : Type} : Action Msg → IOA.Role
  | .receive _ => .input
  | .decrement => .internal
  | .timeout => .output

theorem role_eq_input_of_isReceive {Msg : Type} {a : Action Msg} (h : isReceive a) :
    role a = .input := by
  cases a with
  | receive _ => rfl
  | decrement => cases h
  | timeout => cases h

/-- Base transition relation of the one-shot timeout receiver. -/
inductive Trans {Msg : Type} : State → Action Msg → State → Prop where
  | receive_active (m : Msg) (c : Nat) :
      Trans ⟨c, .active⟩ (.receive m) ⟨c, .disabled⟩
  | receive_done (m : Msg) (c : Nat) :
      Trans ⟨c, .done⟩ (.receive m) ⟨c, .done⟩
  | receive_disabled (m : Msg) (c : Nat) :
      Trans ⟨c, .disabled⟩ (.receive m) ⟨c, .disabled⟩
  | decrement (c : Nat) :
      Trans ⟨c + 1, .active⟩ .decrement ⟨c, .active⟩
  | timeout :
      Trans ⟨0, .active⟩ .timeout ⟨0, .done⟩

/-- Task index for internal `decrement` steps (bounds `[lo, hi]`). -/
def decTask : Fin 2 := ⟨0, Nat.zero_lt_succ 1⟩

/-- Task index for output `timeout` (bounds `[0, u]`). -/
def timeoutTask : Fin 2 := ⟨1, Nat.lt_succ_self 1⟩

theorem decTask_ne_timeoutTask : decTask ≠ timeoutTask := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  cases hv

/-- Task assignment mapping local actions to their unique task. -/
def taskOf {Msg : Type} : Action Msg → Option (Fin 2)
  | .receive _ => none
  | .decrement => some decTask
  | .timeout => some timeoutTask

/-- Lower timing bound per task: `lo` for decrement, `0` for timeout. -/
def lowerBound (p : Params) (c : Fin 2) : Real :=
  match c.val with
  | 0 => p.lo
  | _ => 0

/-- Upper timing bound per task: `some hi` for decrement, `some u` for timeout. -/
def upperBound (p : Params) (c : Fin 2) : Option Real :=
  match c.val with
  | 0 => some p.hi
  | _ => some p.u

/-- Underlying untimed I/O automaton for the one-shot timeout receiver. -/
def baseAutomaton (Msg : Type) (p : Params) : IOA.Automaton State (Action Msg) where
  role := role
  initial := fun s => s = initState p
  step := Trans
  initialized := ⟨initState p, rfl⟩
  step_labeled := by
    intro s a t hstep habs
    cases hstep <;> cases habs
  input_enabled := by
    intro s a hrole
    cases a with
    | receive m =>
      cases s with
      | mk c st =>
        cases st with
        | active => exact ⟨⟨c, .disabled⟩, Trans.receive_active m c⟩
        | done => exact ⟨⟨c, .done⟩, Trans.receive_done m c⟩
        | disabled => exact ⟨⟨c, .disabled⟩, Trans.receive_disabled m c⟩
    | decrement => cases hrole
    | timeout => cases hrole

/-- MMT timed I/O automaton for the one-shot timeout receiver. -/
def automaton (Msg : Type) (p : Params) : MMT.Automaton State (Action Msg) 2 where
  base := baseAutomaton Msg p
  task := taskOf
  task_local := by
    intro a
    cases a with
    | receive _ =>
      constructor
      · intro ⟨_, hc⟩
        cases hc
      · intro h
        cases h with
        | inl ho => cases ho
        | inr hi => cases hi
    | decrement =>
      constructor
      · intro _
        exact Or.inr rfl
      · intro _
        exact ⟨decTask, rfl⟩
    | timeout =>
      constructor
      · intro _
        exact Or.inl rfl
      · intro _
        exact ⟨timeoutTask, rfl⟩
  lower := lowerBound p
  upper := upperBound p
  lower_nonneg := by
    intro ⟨v, _⟩
    cases v with
    | zero => exact le_of_lt p.lo_pos
    | succ _ => exact le_refl 0
  upper_pos := by
    intro ⟨v, _⟩ u hu
    cases v with
    | zero =>
      injection hu with h
      rw [← h]
      exact lt_of_lt_of_le p.lo_pos p.lo_le_hi
    | succ _ =>
      injection hu with h
      rw [← h]
      exact p.u_pos
  lower_le_upper := by
    intro ⟨v, _⟩ u hu
    cases v with
    | zero =>
      injection hu with h
      rw [← h]
      exact p.lo_le_hi
    | succ _ =>
      injection hu with h
      rw [← h]
      exact le_of_lt p.u_pos

/-! ### Task Enablement Characterizations -/

theorem taskEnabled_dec_iff (Msg : Type) (p : Params) (s : State) :
    MMT.taskEnabled (automaton Msg p) s decTask ↔ s.status = .active ∧ 0 < s.count := by
  constructor
  · intro ⟨a, s', htask, hstep⟩
    cases a with
    | receive _ => cases htask
    | decrement =>
      cases hstep with
      | decrement c => exact ⟨rfl, Nat.succ_pos c⟩
    | timeout =>
      injection htask with h
      exact False.elim (decTask_ne_timeoutTask h.symm)
  · intro ⟨hst, hpos⟩
    cases s with
    | mk c st =>
      cases st with
      | active =>
        cases c with
        | zero => cases hpos
        | succ c' => exact ⟨.decrement, ⟨c', .active⟩, rfl, Trans.decrement c'⟩
      | done => cases hst
      | disabled => cases hst

theorem taskEnabled_timeout_iff (Msg : Type) (p : Params) (s : State) :
    MMT.taskEnabled (automaton Msg p) s timeoutTask ↔ s.status = .active ∧ s.count = 0 := by
  constructor
  · intro ⟨a, s', htask, hstep⟩
    cases a with
    | receive _ => cases htask
    | decrement =>
      injection htask with h
      exact False.elim (decTask_ne_timeoutTask h)
    | timeout =>
      cases hstep with
      | timeout => exact ⟨rfl, rfl⟩
  · intro ⟨hst, hzero⟩
    cases s with
    | mk c st =>
      cases st with
      | active =>
        cases c with
        | zero => exact ⟨.timeout, ⟨0, .done⟩, rfl, Trans.timeout⟩
        | succ _ => cases hzero
      | done => cases hst
      | disabled => cases hst

/-- Every `active` state has an enabled finite-upper task (`decTask` if `count > 0`,
`timeoutTask` if `count = 0`). -/
theorem hasEnabledFiniteTask_of_active (Msg : Type) (p : Params) {s : State}
    (h : s.status = .active) : MMT.HasEnabledFiniteTask (automaton Msg p) s := by
  cases s with
  | mk c st =>
    cases st with
    | active =>
      cases c with
      | zero =>
        exact ⟨timeoutTask, p.u, (taskEnabled_timeout_iff Msg p ⟨0, .active⟩).mpr ⟨rfl, rfl⟩, rfl⟩
      | succ c' =>
        exact ⟨decTask, p.hi,
          (taskEnabled_dec_iff Msg p ⟨c' + 1, .active⟩).mpr ⟨rfl, Nat.succ_pos c'⟩, rfl⟩
    | done => cases h
    | disabled => cases h

/-- A state has an enabled finite-upper task iff its status is `active`. -/
theorem hasEnabledFiniteTask_iff_active (Msg : Type) (p : Params) (s : State) :
    MMT.HasEnabledFiniteTask (automaton Msg p) s ↔ s.status = .active := by
  constructor
  · intro ⟨⟨v, hv⟩, _, hen, _⟩
    cases v with
    | zero =>
      exact ((taskEnabled_dec_iff Msg p s).mp hen).1
    | succ v' =>
      cases v' with
      | zero =>
        exact ((taskEnabled_timeout_iff Msg p s).mp hen).1
      | succ v'' =>
        exact False.elim (Nat.not_lt_zero v'' (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv)))
  · exact hasEnabledFiniteTask_of_active Msg p

/-! ### Transition and Execution Structural Lemmas -/

theorem trans_to_active {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hact' : s'.status = .active) :
    a = .decrement ∧ s.status = .active ∧ s.count = s'.count + 1 := by
  cases h with
  | receive_active _ _ => cases hact'
  | receive_done _ _ => cases hact'
  | receive_disabled _ _ => cases hact'
  | timeout => cases hact'
  | decrement _ => exact ⟨rfl, rfl, rfl⟩

theorem trans_of_timeout {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (ha : a = .timeout) :
    s = ⟨0, .active⟩ ∧ s' = ⟨0, .done⟩ := by
  cases h with
  | receive_active _ _ => cases ha
  | receive_done _ _ => cases ha
  | receive_disabled _ _ => cases ha
  | decrement _ => cases ha
  | timeout => exact ⟨rfl, rfl⟩

theorem trans_of_done {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hd : s.status = .done) :
    s' = s ∧ isReceive a := by
  cases h with
  | receive_active _ _ => cases hd
  | receive_done _ _ => exact ⟨rfl, trivial⟩
  | receive_disabled _ _ => cases hd
  | decrement _ => cases hd
  | timeout => cases hd

theorem trans_of_disabled {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hd : s.status = .disabled) :
    s' = s ∧ isReceive a := by
  cases h with
  | receive_active _ _ => cases hd
  | receive_done _ _ => cases hd
  | receive_disabled _ _ => exact ⟨rfl, trivial⟩
  | decrement _ => cases hd
  | timeout => cases hd

theorem trans_to_done {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hne : s.status ≠ .done) (hd' : s'.status = .done) :
    a = .timeout := by
  cases h with
  | receive_active _ _ => cases hd'
  | receive_done _ _ => exact False.elim (hne rfl)
  | receive_disabled _ _ => cases hd'
  | decrement _ => cases hd'
  | timeout => rfl

theorem trans_to_disabled {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hne : s.status ≠ .disabled) (hd' : s'.status = .disabled) :
    isReceive a := by
  cases h with
  | receive_active _ _ => trivial
  | receive_done _ _ => cases hd'
  | receive_disabled _ _ => exact False.elim (hne rfl)
  | decrement _ => cases hd'
  | timeout => cases hd'

theorem trans_of_receive_not_done {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hrec : isReceive a) (hnd : s.status ≠ .done) :
    s'.status = .disabled := by
  cases h with
  | receive_active _ _ => rfl
  | receive_done _ _ => exact False.elim (hnd rfl)
  | receive_disabled _ _ => rfl
  | decrement _ => cases hrec
  | timeout => cases hrec

theorem trans_of_active_pos_no_receive {Msg : Type} {s s' : State} {a : Action Msg} {c : Nat}
    (h : Trans s a s') (hs : s = ⟨c + 1, .active⟩) (hnr : ¬ isReceive a) :
    a = .decrement ∧ s' = ⟨c, .active⟩ := by
  cases h with
  | receive_active _ _ => exact False.elim (hnr trivial)
  | receive_done _ _ => cases hs
  | receive_disabled _ _ => cases hs
  | decrement c' =>
    injection hs with hcnt _
    injection hcnt with hc
    rw [hc]
    exact ⟨rfl, rfl⟩
  | timeout =>
    injection hs with hcnt _
    cases hcnt

theorem trans_of_active_zero_no_receive {Msg : Type} {s s' : State} {a : Action Msg}
    (h : Trans s a s') (hs : s = ⟨0, .active⟩) (hnr : ¬ isReceive a) :
    a = .timeout ∧ s' = ⟨0, .done⟩ := by
  cases h with
  | receive_active _ _ => exact False.elim (hnr trivial)
  | receive_done _ _ => cases hs
  | receive_disabled _ _ => cases hs
  | decrement _ =>
    injection hs with hcnt _
    cases hcnt
  | timeout =>
    exact ⟨rfl, rfl⟩

/-- Splitting a finite `MMT.TimedExecution` along an append decomposition of its events. -/
theorem timedExecution_split_append {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n}
    {cfg cfg' : MMT.Config S n}
    {es₁ es₂ : List (MMT.TimedAction Act)}
    (hex : MMT.TimedExecution M cfg (es₁ ++ es₂) cfg') :
    ∃ cfgMid, MMT.TimedExecution M cfg es₁ cfgMid ∧ MMT.TimedExecution M cfgMid es₂ cfg' := by
  induction es₁ generalizing cfg with
  | nil =>
    exact ⟨cfg, MMT.TimedExecution.nil cfg, hex⟩
  | cons e rest ih =>
    cases hex with
    | cons hstep hrest =>
      cases ih hrest with
      | intro cfgMid hmid =>
        exact ⟨cfgMid, MMT.TimedExecution.cons hstep hmid.1, hmid.2⟩

/-- Once `done`, the state never changes and every subsequent action is a receipt. -/
theorem exec_done_preserves {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hd : cfg.state.status = .done) :
    cfg'.state = cfg.state ∧ ∀ e ∈ es, isReceive e.action := by
  induction hex with
  | nil _ =>
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | @cons cfg cfg₁ cfg₂ e rest hstep hrest ih =>
    have ⟨hstate, hrec⟩ := trans_of_done hstep.base_step hd
    have hd₁ : cfg₁.state.status = .done := by rw [hstate]; exact hd
    have ⟨hfin, hall⟩ := ih hd₁
    refine ⟨Eq.trans hfin hstate, fun x hx => ?_⟩
    cases List.mem_cons.mp hx with
    | inl heq => rw [heq]; exact hrec
    | inr hmem => exact hall x hmem

/-- Once `disabled`, the state never changes and every subsequent action is a receipt. -/
theorem exec_disabled_preserves {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hd : cfg.state.status = .disabled) :
    cfg'.state = cfg.state ∧ ∀ e ∈ es, isReceive e.action := by
  induction hex with
  | nil _ =>
    exact ⟨rfl, fun _ hm => by cases hm⟩
  | @cons cfg cfg₁ cfg₂ e rest hstep hrest ih =>
    have ⟨hstate, hrec⟩ := trans_of_disabled hstep.base_step hd
    have hd₁ : cfg₁.state.status = .disabled := by rw [hstate]; exact hd
    have ⟨hfin, hall⟩ := ih hd₁
    refine ⟨Eq.trans hfin hstate, fun x hx => ?_⟩
    cases List.mem_cons.mp hx with
    | inl heq => rw [heq]; exact hrec
    | inr hmem => exact hall x hmem

/-- Every step in a timed execution ending in an `active` configuration must be a
`decrement`, and the execution length equals the drop in `count`. -/
theorem exec_to_active {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hact' : cfg'.state.status = .active) :
    cfg.state.status = .active ∧
    (∀ e ∈ es, e.action = .decrement) ∧
    cfg.state.count = cfg'.state.count + es.length := by
  induction hex with
  | nil _ =>
    exact ⟨hact', (fun _ hm => by cases hm), (Nat.add_zero _).symm⟩
  | @cons cfg cfg₁ cfg₂ e rest hstep hrest ih =>
    have ⟨hact₁, hall, hcnt₁⟩ := ih hact'
    have ⟨he, hact, hcnt⟩ := trans_to_active hstep.base_step hact₁
    refine ⟨hact, fun x hx => ?_, ?_⟩
    · cases List.mem_cons.mp hx with
      | inl heq => rw [heq]; exact he
      | inr hmem => exact hall x hmem
    · rw [hcnt, hcnt₁, Nat.add_assoc]
      rfl

theorem done_implies_timeout_in_exec {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hne : cfg.state.status ≠ .done) (hd' : cfg'.state.status = .done) :
    ∃ e ∈ es, e.action = .timeout := by
  induction hex with
  | nil _ =>
    exact False.elim (hne hd')
  | @cons cfg cfg₁ cfg₂ e rest hstep hrest ih =>
    cases Classical.em (cfg₁.state.status = .done) with
    | inl hd₁ =>
      exact ⟨e, List.mem_cons.mpr (Or.inl rfl), trans_to_done hstep.base_step hne hd₁⟩
    | inr hne₁ =>
      cases ih hne₁ hd' with
      | intro x hx =>
        exact ⟨x, List.mem_cons.mpr (Or.inr hx.1), hx.2⟩

theorem disabled_implies_receive_in_exec {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hne : cfg.state.status ≠ .disabled) (hd' : cfg'.state.status = .disabled) :
    ∃ e ∈ es, isReceive e.action := by
  induction hex with
  | nil _ =>
    exact False.elim (hne hd')
  | @cons cfg cfg₁ cfg₂ e rest hstep hrest ih =>
    cases Classical.em (cfg₁.state.status = .disabled) with
    | inl hd₁ =>
      exact ⟨e, List.mem_cons.mpr (Or.inl rfl), trans_to_disabled hstep.base_step hne hd₁⟩
    | inr hne₁ =>
      cases ih hne₁ hd' with
      | intro x hx =>
        exact ⟨x, List.mem_cons.mpr (Or.inr hx.1), hx.2⟩

/-! ### Maintained Invariant for Active Configurations -/

/-- Maintained invariant for active configurations:
`count ≤ p.k`, the current time lies in `[m * lo, m * hi]` for `m = p.k - count`
elapsed decrements, and the currently enabled task's episode start clock equals
the current time. -/
def ActiveInv (p : Params) (cfg : MMT.Config State 2) : Prop :=
  cfg.state.status = .active →
    cfg.state.count ≤ p.k ∧
    (↑(p.k - cfg.state.count) : Real) * p.lo ≤ cfg.time ∧
    cfg.time ≤ (↑(p.k - cfg.state.count) : Real) * p.hi ∧
    (0 < cfg.state.count → cfg.start decTask = cfg.time) ∧
    (cfg.state.count = 0 → cfg.start timeoutTask = cfg.time)

theorem activeInv_initial {Msg : Type} {p : Params}
    {cfg : MMT.Config State 2}
    (hinit : MMT.Initial (automaton Msg p) cfg) :
    ActiveInv p cfg := by
  intro _
  have hst : cfg.state = initState p := hinit.1
  have ht : cfg.time = 0 := hinit.2.1
  have hcnt : cfg.state.count = p.k := by rw [hst]; rfl
  have hact : cfg.state.status = .active := by rw [hst]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hcnt]
  · simp [hcnt, ht]
  · simp [hcnt, ht]
  · intro hpos
    have hen : MMT.taskEnabled (automaton Msg p) cfg.state decTask :=
      (taskEnabled_dec_iff Msg p cfg.state).mpr ⟨hact, hpos⟩
    rw [ht]
    exact hinit.2.2 decTask hen
  · intro hzero
    have hen : MMT.taskEnabled (automaton Msg p) cfg.state timeoutTask :=
      (taskEnabled_timeout_iff Msg p cfg.state).mpr ⟨hact, hzero⟩
    rw [ht]
    exact hinit.2.2 timeoutTask hen

theorem activeInv_step {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {e : MMT.TimedAction (Action Msg)}
    (hinv : ActiveInv p cfg)
    (hstep : MMT.Step (automaton Msg p) cfg e cfg') :
    ActiveInv p cfg' := by
  intro hact'
  have ⟨ha, hact, hcnt⟩ := trans_to_active hstep.base_step hact'
  have ⟨hle, hlb, hub, hdec, _⟩ := hinv hact
  have hsucc : cfg'.state.count + 1 ≤ p.k := by
    rw [← hcnt]
    exact hle
  have hle' : cfg'.state.count ≤ p.k := Nat.le_of_succ_le hsucc
  have hsub : p.k - cfg'.state.count = (p.k - cfg.state.count) + 1 := by
    rw [hcnt]
    exact nat_sub_eq_sub_succ_add_one hsucc
  have hpos : 0 < cfg.state.count := by
    rw [hcnt]
    exact Nat.succ_pos cfg'.state.count
  have hstart : cfg.start decTask = cfg.time := hdec hpos
  have htask : (automaton Msg p).task e.action = some decTask := by
    rw [ha]
    rfl
  refine ⟨hle', ?_, ?_, ?_, ?_⟩
  · have hstep_lb : cfg.start decTask + p.lo ≤ e.time := hstep.lower_bound decTask htask
    rw [hstart] at hstep_lb
    have h1 : (↑(p.k - cfg.state.count) : Real) * p.lo + p.lo ≤ cfg.time + p.lo :=
      add_le_add hlb (le_refl p.lo)
    rw [hsub, hstep.time_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact le_trans h1 hstep_lb
  · have hstep_ub : e.time ≤ cfg.start decTask + p.hi := hstep.upper_bound_self htask rfl
    rw [hstart] at hstep_ub
    have h1 : cfg.time + p.hi ≤ (↑(p.k - cfg.state.count) : Real) * p.hi + p.hi :=
      add_le_add hub (le_refl p.hi)
    rw [hsub, hstep.time_eq, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact le_trans hstep_ub h1
  · intro hpos'
    have hen' : MMT.taskEnabled (automaton Msg p) cfg'.state decTask :=
      (taskEnabled_dec_iff Msg p cfg'.state).mpr ⟨hact', hpos'⟩
    rw [hstep.time_eq]
    exact hstep.start_after_self htask hen'
  · intro hzero'
    have hnot : ¬ MMT.taskEnabled (automaton Msg p) cfg.state timeoutTask := by
      intro hen
      have hzero : cfg.state.count = 0 := ((taskEnabled_timeout_iff Msg p cfg.state).mp hen).2
      rw [hcnt] at hzero
      cases hzero
    have hen' : MMT.taskEnabled (automaton Msg p) cfg'.state timeoutTask :=
      (taskEnabled_timeout_iff Msg p cfg'.state).mpr ⟨hact', hzero'⟩
    rw [hstep.time_eq]
    exact hstep.start_newly_enabled hnot hen'

theorem activeInv_exec {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hex : MMT.TimedExecution (automaton Msg p) cfg es cfg')
    (hinv : ActiveInv p cfg) :
    ActiveInv p cfg' := by
  induction hex with
  | nil _ => exact hinv
  | cons hstep _ ih => exact ih (activeInv_step hinv hstep)

theorem activeInv_finiteRun {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hrun : MMT.FiniteRun (automaton Msg p) cfg es cfg') :
    ActiveInv p cfg' :=
  activeInv_exec hrun.2 (activeInv_initial hrun.1)

/-! ### Finite-Run Safety: Timeout Timing Bounds, Prefix Characterization, and Cancellation -/

/-- Exact characterization of any `timeout` event in a finite timed run:
it occurs in `[k * lo, k * hi + u]`, its prefix consists of exactly `k` decrements
(so no receipt or timeout precedes it), every subsequent event is a receipt (so
timeout occurs at most once), and the run ends in `⟨0, .done⟩`. -/
theorem timeout_bounds_and_prefix {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2}
    {pre suf : List (MMT.TimedAction (Action Msg))}
    {e : MMT.TimedAction (Action Msg)}
    (hrun : MMT.FiniteRun (automaton Msg p) cfg (pre ++ e :: suf) cfg')
    (he : e.action = .timeout) :
    ((↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ x ∈ pre, x.action = .decrement) ∧
    pre.length = p.k ∧
    (∀ x ∈ suf, isReceive x.action) ∧
    cfg'.state = ⟨0, .done⟩ := by
  cases timedExecution_split_append hrun.2 with
  | intro cfg₁ hsplit =>
    have hpre := hsplit.1
    have htail := hsplit.2
    cases htail with
    | @cons _ cfg₂ _ _ _ hstep hsuf =>
      have ⟨hs₁, hs₂⟩ := trans_of_timeout hstep.base_step he
      have hact₁ : cfg₁.state.status = .active := by rw [hs₁]
      have hcnt₁ : cfg₁.state.count = 0 := by rw [hs₁]
      have ⟨_, hall_pre, hlen⟩ := exec_to_active hpre hact₁
      have hpre_len : pre.length = p.k := by
        rw [hrun.1.1, hcnt₁, Nat.zero_add] at hlen
        exact hlen.symm
      have ⟨_, hlb₁, hub₁, _, hto_start⟩ := activeInv_finiteRun ⟨hrun.1, hpre⟩ hact₁
      rw [hcnt₁, Nat.sub_zero] at hlb₁ hub₁
      have hstart : cfg₁.start timeoutTask = cfg₁.time := hto_start hcnt₁
      have hlb : (↑p.k : Real) * p.lo ≤ e.time := le_trans hlb₁ hstep.time_ge
      have htask : (automaton Msg p).task e.action = some timeoutTask := by
        rw [he]
        rfl
      have hstep_ub : e.time ≤ cfg₁.start timeoutTask + p.u :=
        hstep.upper_bound_self htask rfl
      rw [hstart] at hstep_ub
      have hub : e.time ≤ (↑p.k : Real) * p.hi + p.u :=
        le_trans hstep_ub (add_le_add hub₁ (le_refl p.u))
      have hd₂ : cfg₂.state.status = .done := by rw [hs₂]
      have ⟨hfin, hall_suf⟩ := exec_done_preserves hsuf hd₂
      exact ⟨⟨hlb, hub⟩, hall_pre, hpre_len, hall_suf, Eq.trans hfin hs₂⟩

/-- Receipt cancellation: if a receipt occurs before any timeout in a finite run,
the receiver becomes `disabled` and stays `disabled` thereafter (no subsequent timeout). -/
theorem receive_before_timeout_disables {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2}
    {pre suf : List (MMT.TimedAction (Action Msg))}
    {r : MMT.TimedAction (Action Msg)}
    (hrun : MMT.FiniteRun (automaton Msg p) cfg (pre ++ r :: suf) cfg')
    (hrec : isReceive r.action)
    (hno_pre : ∀ x ∈ pre, x.action ≠ .timeout) :
    cfg'.state.status = .disabled ∧ ∀ x ∈ suf, isReceive x.action := by
  cases timedExecution_split_append hrun.2 with
  | intro cfg₁ hsplit =>
    have hpre := hsplit.1
    have htail := hsplit.2
    cases htail with
    | @cons _ cfg₂ _ _ _ hstep hsuf =>
      have hinit_nd : cfg.state.status ≠ .done := by
        rw [hrun.1.1]
        intro h
        cases h
      have hnd₁ : cfg₁.state.status ≠ .done := by
        intro hd₁
        cases done_implies_timeout_in_exec hpre hinit_nd hd₁ with
        | intro x hx => exact hno_pre x hx.1 hx.2
      have hdis₂ : cfg₂.state.status = .disabled :=
        trans_of_receive_not_done hstep.base_step hrec hnd₁
      have ⟨hfin, hall_suf⟩ := exec_disabled_preserves hsuf hdis₂
      exact ⟨by rw [hfin]; exact hdis₂, hall_suf⟩

/-! ### Finite Admissible Progress -/

/-- Every finite admissible run ends in `done` or `disabled` (never `active`, since
every active state enables a finite-upper task). -/
theorem finiteAdmissible_done_or_disabled {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hadm : MMT.FiniteAdmissible (automaton Msg p) cfg es cfg') :
    cfg'.state.status = .done ∨ cfg'.state.status = .disabled := by
  cases hst : cfg'.state.status with
  | active =>
    exact False.elim (hadm.2 (hasEnabledFiniteTask_of_active Msg p hst))
  | done => exact Or.inl rfl
  | disabled => exact Or.inr rfl

/-- Every finite admissible run contains either a `timeout` or a `receive`. -/
theorem finiteAdmissible_has_timeout_or_receive {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hadm : MMT.FiniteAdmissible (automaton Msg p) cfg es cfg') :
    (∃ e ∈ es, e.action = .timeout) ∨ (∃ e ∈ es, isReceive e.action) := by
  cases finiteAdmissible_done_or_disabled hadm with
  | inl hd =>
    have hinit_nd : cfg.state.status ≠ .done := by
      rw [hadm.1.1.1]
      intro h
      cases h
    exact Or.inl (done_implies_timeout_in_exec hadm.1.2 hinit_nd hd)
  | inr hdis =>
    have hinit_ndis : cfg.state.status ≠ .disabled := by
      rw [hadm.1.1.1]
      intro h
      cases h
    exact Or.inr (disabled_implies_receive_in_exec hadm.1.2 hinit_ndis hdis)

/-- Progress for finite admissible runs without a receipt: the run ends in `⟨0, .done⟩`
and contains a `timeout` event occurring in `[k * lo, k * hi + u]`. -/
theorem finiteAdmissible_progress_no_receive {Msg : Type} {p : Params}
    {cfg cfg' : MMT.Config State 2} {es : List (MMT.TimedAction (Action Msg))}
    (hadm : MMT.FiniteAdmissible (automaton Msg p) cfg es cfg')
    (hno : ∀ e ∈ es, ¬ isReceive e.action) :
    cfg'.state = ⟨0, .done⟩ ∧
    ∃ e ∈ es, e.action = .timeout ∧
      (↑p.k : Real) * p.lo ≤ e.time ∧ e.time ≤ (↑p.k : Real) * p.hi + p.u := by
  cases finiteAdmissible_has_timeout_or_receive hadm with
  | inr hrec =>
    cases hrec with
    | intro e he => exact False.elim (hno e he.1 he.2)
  | inl hto =>
    cases hto with
    | intro e he =>
      cases list_split_of_mem he.1 with
      | intro pre hpre =>
        cases hpre with
        | intro suf hsuf =>
          have hrun' : MMT.FiniteRun (automaton Msg p) cfg (pre ++ e :: suf) cfg' := by
            rw [← hsuf]
            exact hadm.1
          have ⟨hwin, _, _, _, hfin⟩ := timeout_bounds_and_prefix hrun' he.2
          exact ⟨hfin, e, he.1, he.2, hwin.1, hwin.2⟩

/-! ### Infinite Runs: Prefix Reuse, Safety Deadlines, and Progress -/

theorem prefixFrom_split {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) :
    ∀ (len k : Nat),
      r.prefixFrom k (len + 1) = r.prefixFrom k len ++ [r.event (k + len)]
  | 0, k => by
    unfold MMT.InfiniteRun.prefixFrom
    rw [Nat.add_zero]
    rfl
  | len + 1, k => by
    have ih := prefixFrom_split r len (k + 1)
    unfold MMT.InfiniteRun.prefixFrom
    rw [ih, Nat.succ_add k len]
    rfl

theorem prefixEvents_succ {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) (i : Nat) :
    r.prefixEvents (i + 1) = r.prefixEvents i ++ [r.event i] := by
  unfold MMT.InfiniteRun.prefixEvents
  have h := prefixFrom_split r i 0
  rw [Nat.zero_add i] at h
  exact h

theorem prefixFrom_length {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) :
    ∀ (len k : Nat), (r.prefixFrom k len).length = len
  | 0, _ => rfl
  | len + 1, k => by
    unfold MMT.InfiniteRun.prefixFrom
    exact congrArg Nat.succ (prefixFrom_length r len (k + 1))

theorem prefixEvents_length {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) (m : Nat) :
    (r.prefixEvents m).length = m :=
  prefixFrom_length r m 0

theorem event_mem_prefixFrom {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) :
    ∀ (len k j : Nat), k ≤ j → j < k + len → r.event j ∈ r.prefixFrom k len
  | 0, k, j, hkj, hjlt => by
    rw [Nat.add_zero] at hjlt
    exact False.elim (Nat.lt_irrefl k (Nat.lt_of_le_of_lt hkj hjlt))
  | len + 1, k, j, hkj, hjlt => by
    unfold MMT.InfiniteRun.prefixFrom
    cases Nat.lt_or_eq_of_le hkj with
    | inr heq =>
      rw [heq]
      exact List.mem_cons.mpr (Or.inl rfl)
    | inl hlt =>
      have hjlt' : j < (k + 1) + len := by
        rw [Nat.succ_add k len]
        exact hjlt
      exact List.mem_cons.mpr (Or.inr (event_mem_prefixFrom r len (k + 1) j hlt hjlt'))

theorem event_mem_prefixEvents {S Act : Type} {n : Nat}
    {M : MMT.Automaton S Act n} (r : MMT.InfiniteRun M) {j m : Nat} (h : j < m) :
    r.event j ∈ r.prefixEvents m := by
  have hlt : j < 0 + m := by
    rw [Nat.zero_add]
    exact h
  exact event_mem_prefixFrom r m 0 j (Nat.zero_le j) hlt

theorem infiniteRun_done_from {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p)) {m : Nat}
    (hd : (r.cfg m).state.status = .done) :
    ∀ j, m ≤ j → (r.cfg j).state = (r.cfg m).state ∧ isReceive (r.event j).action := by
  intro j hmj
  have hst : ∀ j, m ≤ j → (r.cfg j).state = (r.cfg m).state := by
    intro j hmj
    induction hmj with
    | refl => rfl
    | @step i _ ih =>
      have hd_i : (r.cfg i).state.status = .done := by rw [ih]; exact hd
      have hsame := (trans_of_done (r.step_ok i).base_step hd_i).1
      exact Eq.trans hsame ih
  have hstj := hst j hmj
  have hdj : (r.cfg j).state.status = .done := by rw [hstj]; exact hd
  exact ⟨hstj, (trans_of_done (r.step_ok j).base_step hdj).2⟩

/-- Derived deadlines and exact prefix/suffix characterization for any `timeout`
on an infinite run, proved by reusing `timeout_bounds_and_prefix` on the finite
prefix `r.prefix_finiteRun (i + 1)`. -/
theorem infiniteRun_timeout_bounds_and_prefix {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p)) {i : Nat}
    (he : (r.event i).action = .timeout) :
    i = p.k ∧
    ((↑p.k : Real) * p.lo ≤ (r.event i).time ∧ (r.event i).time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ j, j < i → (r.event j).action = .decrement) ∧
    (∀ j, i < j → isReceive (r.event j).action) := by
  have hrun := r.prefix_finiteRun (i + 1)
  rw [prefixEvents_succ r i] at hrun
  have ⟨hwin, hall_pre, hlen, _, hdone⟩ := timeout_bounds_and_prefix hrun he
  have hi_eq : i = p.k := by
    rw [prefixEvents_length r i] at hlen
    exact hlen
  have hd : (r.cfg (i + 1)).state.status = .done := by rw [hdone]
  refine ⟨hi_eq, hwin, ?_, ?_⟩
  · intro j hji
    exact hall_pre (r.event j) (event_mem_prefixEvents r hji)
  · intro j hij
    exact (infiniteRun_done_from r hd j hij).2

/-- Counter descent on an infinite run: as long as no receipt occurs before step `n ≤ k`,
the receiver remains `active` with counter `k - n`. -/
theorem infiniteRun_active_of_no_receive_lt {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p)) :
    ∀ n : Nat, n ≤ p.k →
      (∀ i, i < n → ¬ isReceive (r.event i).action) →
      (r.cfg n).state = ⟨p.k - n, .active⟩
  | 0, _, _ => by
    rw [Nat.sub_zero]
    exact r.initial_ok.1
  | n + 1, hn, hno => by
    have hprev : (r.cfg n).state = ⟨p.k - n, .active⟩ :=
      infiniteRun_active_of_no_receive_lt r n (Nat.le_of_succ_le hn)
        (fun i hi => hno i (Nat.lt_succ_of_lt hi))
    have hsub : p.k - n = (p.k - (n + 1)) + 1 := nat_sub_eq_sub_succ_add_one hn
    have hprev' : (r.cfg n).state = ⟨(p.k - (n + 1)) + 1, .active⟩ := by
      rw [hprev, hsub]
    exact (trans_of_active_pos_no_receive (r.step_ok n).base_step hprev'
      (hno n (Nat.lt_succ_self n))).2

/-- If no receipt occurs during the first `k + 1` steps of an infinite run, then `timeout`
fires at step `k` within `[k * lo, k * hi + u]`, preceded by `k` decrements and followed
solely by receipts. -/
theorem infiniteRun_timeout_of_no_early_receive {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p))
    (hno : ∀ i, i ≤ p.k → ¬ isReceive (r.event i).action) :
    (r.event p.k).action = .timeout ∧
    ((↑p.k : Real) * p.lo ≤ (r.event p.k).time ∧ (r.event p.k).time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ i, i < p.k → (r.event i).action = .decrement) ∧
    (∀ i, p.k < i → isReceive (r.event i).action) := by
  have hst : (r.cfg p.k).state = ⟨0, .active⟩ := by
    have h := infiniteRun_active_of_no_receive_lt r p.k (Nat.le_refl p.k)
      (fun i hi => hno i (Nat.le_of_succ_le hi))
    rw [Nat.sub_self] at h
    exact h
  have hto : (r.event p.k).action = .timeout :=
    (trans_of_active_zero_no_receive (r.step_ok p.k).base_step hst
      (hno p.k (Nat.le_refl p.k))).1
  have ⟨_, hwin, hpre, hsuf⟩ := infiniteRun_timeout_bounds_and_prefix r hto
  exact ⟨hto, hwin, hpre, hsuf⟩

/-- Real-time liveness on infinite runs (non-vacuous when receipts arrive after the
deadline): if every receipt occurs strictly after `k * hi + u`, then `timeout` must
occur at step `k` within `[k * lo, k * hi + u]`. -/
theorem infiniteRun_timeout_of_no_receive_before_deadline {Msg : Type} {p : Params}
    (r : MMT.InfiniteRun (automaton Msg p))
    (hlate : ∀ i, isReceive (r.event i).action → (↑p.k : Real) * p.hi + p.u < (r.event i).time) :
    (r.event p.k).action = .timeout ∧
    ((↑p.k : Real) * p.lo ≤ (r.event p.k).time ∧ (r.event p.k).time ≤ (↑p.k : Real) * p.hi + p.u) ∧
    (∀ i, i < p.k → (r.event i).action = .decrement) ∧
    (∀ i, p.k < i → isReceive (r.event i).action) := by
  have hno_prefix : ∀ n : Nat, n ≤ p.k + 1 → ∀ i, i < n → ¬ isReceive (r.event i).action := by
    intro n
    induction n with
    | zero =>
      intro _ i hi
      cases hi
    | succ n ih =>
      intro hn i hi
      have hn_le : n ≤ p.k := Nat.le_of_succ_le_succ hn
      have hprev : ∀ j, j < n → ¬ isReceive (r.event j).action :=
        ih (Nat.le_of_succ_le hn)
      have hi_le : i ≤ n := Nat.le_of_succ_le_succ hi
      cases Nat.lt_or_eq_of_le hi_le with
      | inl hlt => exact hprev i hlt
      | inr heq =>
        rw [heq]
        intro hrec
        have hst : (r.cfg n).state = ⟨p.k - n, .active⟩ :=
          infiniteRun_active_of_no_receive_lt r n hn_le hprev
        have hact : (r.cfg n).state.status = .active := by rw [hst]
        have hcnt : (r.cfg n).state.count = p.k - n := by rw [hst]
        have ⟨_, _, hub_cfg, hdec_start, hto_start⟩ :=
          activeInv_finiteRun (r.prefix_finiteRun n) hact
        rw [hcnt, nat_sub_sub_self hn_le] at hub_cfg
        have hrole : (automaton Msg p).base.role (r.event n).action = .input :=
          role_eq_input_of_isReceive hrec
        have hgt : (↑p.k : Real) * p.hi + p.u < (r.event n).time := hlate n hrec
        cases Nat.lt_or_eq_of_le hn_le with
        | inl hn_lt =>
          have hpos : 0 < (r.cfg n).state.count := by
            rw [hcnt, nat_sub_eq_sub_succ_add_one hn_lt]
            exact Nat.succ_pos _
          have hen : MMT.taskEnabled (automaton Msg p) (r.cfg n).state decTask :=
            (taskEnabled_dec_iff Msg p (r.cfg n).state).mpr ⟨hact, hpos⟩
          have hub_ev : (r.event n).time ≤ (r.cfg n).start decTask + p.hi :=
            (r.step_ok n).upper_bound_on_input hrole hen rfl
          rw [hdec_start hpos] at hub_ev
          have hub1 : (r.event n).time ≤ (↑(n + 1) : Real) * p.hi :=
            by
              rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
              exact le_trans hub_ev (add_le_add hub_cfg (le_refl p.hi))
          have hhi_nonneg : 0 ≤ p.hi :=
            le_trans (le_of_lt p.lo_pos) p.lo_le_hi
          have hub2 : (↑(n + 1) : Real) * p.hi ≤ (↑p.k : Real) * p.hi :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn_lt) hhi_nonneg
          have hub3 : (↑p.k : Real) * p.hi ≤ (↑p.k : Real) * p.hi + p.u := by
            have h0 := add_le_add (le_refl ((↑p.k : Real) * p.hi)) (le_of_lt p.u_pos)
            rw [add_zero] at h0
            exact h0
          exact lt_irrefl _ (lt_of_lt_of_le hgt (le_trans hub1 (le_trans hub2 hub3)))
        | inr hn_eq =>
          have hzero : (r.cfg n).state.count = 0 := by
            rw [hcnt, hn_eq, Nat.sub_self]
          have hen : MMT.taskEnabled (automaton Msg p) (r.cfg n).state timeoutTask :=
            (taskEnabled_timeout_iff Msg p (r.cfg n).state).mpr ⟨hact, hzero⟩
          have hub_ev : (r.event n).time ≤ (r.cfg n).start timeoutTask + p.u :=
            (r.step_ok n).upper_bound_on_input hrole hen rfl
          rw [hto_start hzero] at hub_ev
          have hub_cfg' : (r.cfg n).time ≤ (↑p.k : Real) * p.hi := by
            rw [← hn_eq]
            exact hub_cfg
          have hub1 : (r.event n).time ≤ (↑p.k : Real) * p.hi + p.u :=
            le_trans hub_ev (add_le_add hub_cfg' (le_refl p.u))
          exact lt_irrefl _ (lt_of_lt_of_le hgt hub1)
  exact infiniteRun_timeout_of_no_early_receive r
    (fun i hi => hno_prefix (p.k + 1) (Nat.le_refl _) i (Nat.succ_le_succ hi))

end DistributedAlgorithms.IOA.MMT.Timeout
