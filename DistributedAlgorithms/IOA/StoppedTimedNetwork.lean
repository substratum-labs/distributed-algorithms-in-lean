import DistributedAlgorithms.IOA.TimedSystemModels

/-! Stopping failures and uniform process timing uncertainty on the composed
per-head timed point-to-point network of Lynch, *Distributed Algorithms*, §23.4. -/
namespace DistributedAlgorithms.IOA.StoppedTimedNetwork

open MMT (taskEnabled)
open TimedSystemModels

/-- A common positive finite process step interval `[lower, upper]` with
`0 < lower ≤ upper`. -/
structure ProcessInterval where
  lower : Real
  upper : Real
  lower_pos : 0 < lower
  lower_le_upper : lower ≤ upper

namespace ProcessInterval

theorem lower_nonneg (I : ProcessInterval) : 0 ≤ I.lower :=
  le_of_lt I.lower_pos

theorem upper_pos (I : ProcessInterval) : 0 < I.upper :=
  lt_of_lt_of_le I.lower_pos I.lower_le_upper

/-- Timing uncertainty `upper / lower` of the common process interval. -/
noncomputable def uncertainty (I : ProcessInterval) : Real :=
  I.upper / I.lower

theorem uncertainty_ge_one (I : ProcessInterval) : I.uncertainty ≥ 1 :=
  (one_le_div I.lower_pos).2 I.lower_le_upper

/-- Uniform finite bounds assigning `[I.lower, I.upper]` to every task. -/
def toBounds (I : ProcessInterval) (Task : Type) : Bounds Task where
  lower _ := I.lower
  upper _ := some I.upper
  lower_nonneg _ := I.lower_nonneg
  upper_pos _ _ h := by cases h; exact I.upper_pos
  lower_le_upper _ _ h := by cases h; exact I.lower_le_upper

end ProcessInterval

/-- Transport a task partition across an automaton with identical action roles,
retaining the exact task identifiers and membership relation. -/
def transportTaskPartition {S T Act : Type}
    {A : IOA.Automaton S Act} {B : IOA.Automaton T Act}
    (hrole : ∀ a, B.role a = A.role a) (P : TaskPartition A) :
    TaskPartition B where
  Task := P.Task
  countable := P.countable
  member := P.member
  nonempty := P.nonempty
  covers a := by
    have hloc : LocallyControlled B a ↔ LocallyControlled A a := by
      simp [LocallyControlled, hrole a]
    exact hloc.trans (P.covers a)
  disjoint := P.disjoint

section Stopping

open PointToPoint

variable {Node Edge M Input Output Local : Type} [DecidableEq Node]

local notation "ActionType" => PointToPoint.Action Node Edge M Input Output Local

/-- Recognizes node `i`'s own stop input without needing `DecidableEq` on payloads. -/
def isOwnStop (i : Node) : ActionType → Bool
  | .stop j => decide (j = i)
  | _ => false

theorem isOwnStop_eq_true (i : Node) (a : ActionType) :
    isOwnStop i a = true ↔ a = .stop i := by
  cases a <;> simp [isOwnStop]

/-- Step relation for an endpoint wrapped with a stopping flag (`false` is live,
`true` is stopped). -/
def stopStep {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    (s : Bool × S) (a : ActionType) (t : Bool × S) : Prop :=
  match A.role a with
  | .input =>
      if isOwnStop i a = true then
        t = (true, s.2)
      else if s.1 = true then
        t = s
      else
        t.1 = false ∧ A.step s.2 a t.2
  | .output | .internal =>
      s.1 = false ∧ t.1 = false ∧ A.step s.2 a t.2
  | .absent => False

/-- Wrap an endpoint automaton's state `S` in `Bool × S` (`false` is live),
preserving action roles and adding crash-stop behavior on `.stop i`. -/
def stopProcess {S : Type} (A : IOA.Automaton S ActionType) (i : Node) :
    IOA.Automaton (Bool × S) ActionType where
  role := A.role
  initial s := s.1 = false ∧ A.initial s.2
  step := stopStep A i
  initialized := by
    obtain ⟨s₀, hs₀⟩ := A.initialized
    exact ⟨(false, s₀), rfl, hs₀⟩
  step_labeled := by
    intro s a t hstep habs
    simp [stopStep, habs] at hstep
  input_enabled := by
    intro s a ha
    by_cases hstop : isOwnStop i a = true
    · exact ⟨(true, s.2), by simp [stopStep, ha, hstop]⟩
    · cases hb : s.1 with
      | true => exact ⟨s, by simp [stopStep, ha, hstop, hb]⟩
      | false =>
        obtain ⟨u, hu⟩ := A.input_enabled s.2 a ha
        exact ⟨(false, u), by simp [stopStep, ha, hstop, hb, hu]⟩

theorem stopStep_own_stop {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    (hrole : A.role (.stop i) = .input) {s t : Bool × S} :
    stopStep A i s (.stop i) t ↔ t = (true, s.2) := by
  simp [stopStep, hrole, isOwnStop]

theorem stopStep_other_input_live {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    {s t : Bool × S} {a : ActionType}
    (hrole : A.role a = .input) (hne : a ≠ .stop i) (hlive : s.1 = false) :
    stopStep A i s a t ↔ t.1 = false ∧ A.step s.2 a t.2 := by
  have hnot : isOwnStop i a = false := by
    cases h : isOwnStop i a
    · rfl
    · exact (hne ((isOwnStop_eq_true i a).1 h)).elim
  simp [stopStep, hrole, hnot, hlive]

theorem stopStep_other_input_stopped {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    {s t : Bool × S} {a : ActionType}
    (hrole : A.role a = .input) (hne : a ≠ .stop i) (hstopped : s.1 = true) :
    stopStep A i s a t ↔ t = s := by
  have hnot : isOwnStop i a = false := by
    cases h : isOwnStop i a
    · rfl
    · exact (hne ((isOwnStop_eq_true i a).1 h)).elim
  simp [stopStep, hrole, hnot, hstopped]

theorem stopStep_local {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    {s t : Bool × S} {a : ActionType} (hloc : LocallyControlled A a) :
    stopStep A i s a t ↔ s.1 = false ∧ t.1 = false ∧ A.step s.2 a t.2 := by
  rcases hloc with h | h <;> simp [stopStep, h]

theorem stopStep_stutters_of_stopped {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    {s t : Bool × S} {a : ActionType}
    (hstep : stopStep A i s a t) (hstopped : s.1 = true) :
    t = s := by
  unfold stopStep at hstep
  cases hr : A.role a with
  | input =>
    simp only [hr] at hstep
    split at hstep
    · exact Prod.ext (by simp [hstep, hstopped]) (by simp [hstep])
    · simpa [hstopped] using hstep
  | output => simp [hr, hstopped] at hstep
  | internal => simp [hr, hstopped] at hstep
  | absent => simp [hr] at hstep

theorem stopStep_no_local_of_stopped {S : Type} (A : IOA.Automaton S ActionType) (i : Node)
    {s t : Bool × S} {a : ActionType}
    (hloc : LocallyControlled A a) (hstopped : s.1 = true) :
    ¬ stopStep A i s a t := by
  rw [stopStep_local A i hloc]
  simp [hstopped]

theorem stopProcess_task_disabled {S : Type} {A : IOA.Automaton S ActionType}
    (T : TaskPartition A) (i : Node) (c : T.Task) (s : Bool × S) (hstopped : s.1 = true) :
    ¬ (transportTaskPartition (A := A) (B := stopProcess A i) (fun _ => rfl) T).Enabled c s := by
  rintro ⟨a, t, hmem, hstep⟩
  exact stopStep_no_local_of_stopped A i (T.controlled hmem) hstopped hstep

theorem stopProcess_task_enabled_of_live_iff {S : Type} {A : IOA.Automaton S ActionType}
    (T : TaskPartition A) (i : Node) (c : T.Task) (s : Bool × S) (hlive : s.1 = false) :
    (transportTaskPartition (A := A) (B := stopProcess A i) (fun _ => rfl) T).Enabled c s ↔
      T.Enabled c s.2 := by
  constructor
  · rintro ⟨a, t, hmem, hstep⟩
    have hlocal := (stopStep_local A i (T.controlled hmem)).1 hstep
    exact ⟨a, t.2, hmem, hlocal.2.2⟩
  · rintro ⟨a, u, hmem, hstep⟩
    refine ⟨a, (false, u), hmem, ?_⟩
    exact (stopStep_local A i (T.controlled hmem)).2 ⟨hlive, rfl, hstep⟩

section StoppedNetwork

variable [DecidableEq Edge]

private theorem role_own_stop (G : Topology Node Edge) (i : Node) :
    PointToPoint.role G (.inl i) (.stop i : ActionType) = .input := by
  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]

private theorem role_target_receive (G : Topology Node Edge) (e : Edge) (m : M) :
    PointToPoint.role G (.inl (G.target e)) (.receive e m : ActionType) = .input := by
  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener]

variable {State : Node → Type} {G : Topology Node Edge}

/-- Endpoint state wrapped with a stopping flag (`false` is live, `true` is stopped). -/
abbrev StoppedState (State : Node → Type) (i : Node) : Type :=
  Bool × State i

local notation "StoppedNetState" => NetworkState (StoppedState State) Edge M

abbrev endpointStopped (s : StoppedNetState) (i : Node) : Bool :=
  (s (.inl i)).1

abbrev endpointBase (s : StoppedNetState) (i : Node) : State i :=
  (s (.inl i)).2

/-- Wrap every endpoint of `P` with crash-stop semantics while preserving
all action roles and all underlying FIFO links. -/
def stopEndpoints (P : Endpoints G State M Input Output Local) :
    Endpoints G (StoppedState State) M Input Output Local where
  process i := stopProcess (P.process i) i
  interface i a := P.interface i a

/-- A stopped endpoint remains input-enabled on incoming FIFO `receive` actions
by stuttering on its stopped state. -/
theorem stopProcess_receive_enabled_after_stop
    (P : Endpoints G State M Input Output Local)
    (e : Edge) (m : M) (s : Bool × State (G.target e))
    (hstopped : s.1 = true) :
    ((stopEndpoints P).process (G.target e)).step s (.receive e m) s := by
  have hrole : (P.process (G.target e)).role (.receive e m) = .input := by
    rw [P.interface (G.target e) (.receive e m)]
    exact role_target_receive G e m
  simp [stopEndpoints, stopProcess, stopStep, hrole, isOwnStop, hstopped]

variable [Countable Node] [Countable Edge] [Nonempty M]
variable (P : Endpoints G State M Input Output Local)
variable (processTasks : ∀ i, TaskPartition (P.process i))

/-- Transport each endpoint task partition across the preserved roles,
retaining the original task identifiers and membership predicate. -/
def stopProcessTasks (i : Node) :
    TaskPartition ((stopEndpoints P).process i) :=
  transportTaskPartition (A := P.process i) (B := (stopEndpoints P).process i)
    (fun _ => rfl) (processTasks i)

/-- Canonical equivalence between the task identifiers of the stopped and
original composed networks. -/
def stoppedTaskEquiv :
    (tasks (stopEndpoints P) (stopProcessTasks P processTasks)).Task ≃
      (tasks P processTasks).Task where
  toFun
    | ⟨.inl i, c⟩ => ⟨.inl i, c⟩
    | ⟨.inr e, u⟩ => ⟨.inr e, u⟩
  invFun
    | ⟨.inl i, c⟩ => ⟨.inl i, c⟩
    | ⟨.inr e, u⟩ => ⟨.inr e, u⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl
  right_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, _⟩ => rfl

variable {n : Nat}
variable (index : (tasks P processTasks).Task ≃ Fin n)

/-- Reindex the stopped network using the original finite-family indexing. -/
def stoppedIndex :
    (tasks (stopEndpoints P) (stopProcessTasks P processTasks)).Task ≃ Fin n :=
  (stoppedTaskEquiv P processTasks).trans index

theorem stoppedIndex_processTask (i : Node) (c : (processTasks i).Task) :
    stoppedIndex P processTasks index
        (processTask (stopEndpoints P) (stopProcessTasks P processTasks) i c) =
      index (processTask P processTasks i c) :=
  rfl

theorem stoppedIndex_linkTask (e : Edge) :
    stoppedIndex P processTasks index
        (linkTask (stopEndpoints P) (stopProcessTasks P processTasks) e) =
      index (linkTask P processTasks e) :=
  rfl

variable (procInterval : ProcessInterval) (link : Bounds Edge)

/-- The stopped timed network built via `timedNetwork` using the original
finite-family indexing, a common positive finite process interval, and
per-link FIFO head bounds. -/
noncomputable def stoppedTimedNetwork :
    MMT.Automaton StoppedNetState ActionType n :=
  timedNetwork (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun i => procInterval.toBounds (processTasks i).Task)
    link

theorem stoppedTimedNetwork_process_task_iff
    (i : Node) (c : (processTasks i).Task) (a : ActionType) :
    (stoppedTimedNetwork P processTasks index procInterval link).task a =
      some (index (processTask P processTasks i c)) ↔
      (processTasks i).member c a :=
  network_process_task_iff (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link i c a

/-- Any process action step in the stopped timed network obeys the common
positive finite process interval `[procInterval.lower, procInterval.upper]`. -/
theorem stoppedTimedNetwork_process_step_bounds
    (i : Node) (c : (processTasks i).Task)
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    (own : (processTasks i).member c event.action) :
    s.start (index (processTask P processTasks i c)) + procInterval.lower ≤ event.time ∧
      event.time ≤ s.start (index (processTask P processTasks i c)) + procInterval.upper :=
  network_process_step_bounds (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link i c step own rfl

/-- Taking node `i`'s own stop input on an actual timed network transition
marks `i` as stopped and retains its base state. -/
theorem stoppedTimedNetwork_stop_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstop : event.action = .stop i) :
    t.state (.inl i) = (true, endpointBase s.state i) := by
  have hpart := step.base_step.2 (.inl i)
  rw [hstop] at hpart
  have hrole : (P.process i).role (.stop i) = .input := by
    rw [P.interface i (.stop i)]
    exact role_own_stop G i
  change Participates (stopProcess (P.process i) i)
    (s.state (.inl i)) (.stop i) (t.state (.inl i)) at hpart
  simp [Participates, stopProcess, stopStep, hrole, isOwnStop] at hpart
  exact hpart

/-- Any actual timed network transition leaves an already stopped endpoint's
wrapped state unchanged. -/
theorem stoppedTimedNetwork_step_preserves_stopped_state
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true) :
    t.state (.inl i) = s.state (.inl i) := by
  have hpart := step.base_step.2 (.inl i)
  change Participates (stopProcess (P.process i) i)
    (s.state (.inl i)) event.action (t.state (.inl i)) at hpart
  unfold Participates at hpart
  split at hpart
  · exact hpart
  · exact stopStep_stutters_of_stopped (P.process i) i hpart hstopped

/-- Any actual timed network transition preserves an already stopped flag. -/
theorem stoppedTimedNetwork_step_preserves_stopped
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true) :
    endpointStopped t.state i = true := by
  have eq := stoppedTimedNetwork_step_preserves_stopped_state P processTasks index procInterval link
    step hstopped
  simpa [endpointStopped, eq] using hstopped

/-- Infinite timed runs preserve an already stopped flag at all later configurations. -/
theorem stoppedTimedNetwork_run_preserves_stopped
    (r : MMT.InfiniteRun (stoppedTimedNetwork P processTasks index procInterval link))
    {i : Node} {k m : Nat} (hle : k ≤ m)
    (hstopped : endpointStopped (r.cfg k).state i = true) :
    endpointStopped (r.cfg m).state i = true := by
  induction hle with
  | refl => exact hstopped
  | @step m _ ih =>
    exact stoppedTimedNetwork_step_preserves_stopped P processTasks index procInterval link
      (r.step_ok m) ih

/-- Every task of a stopped endpoint is disabled in the stopped timed network. -/
theorem stoppedTimedNetwork_process_task_disabled
    (s : StoppedNetState) {i : Node} (hstopped : endpointStopped s i = true)
    (c : (processTasks i).Task) :
    ¬ taskEnabled (stoppedTimedNetwork P processTasks index procInterval link) s
        (index (processTask P processTasks i c)) := by
  unfold stoppedTimedNetwork timedNetwork
  change ¬ taskEnabled _ s
    (stoppedIndex P processTasks index
      (processTask (stopEndpoints P) (stopProcessTasks P processTasks) i c))
  rw [enabled_ofPartition_iff]
  intro enabled
  have localEnabled := (family_task_enabled_iff (compatible (stopEndpoints P))
    (localTasks (stopEndpoints P) (stopProcessTasks P processTasks)) s (.inl i) c).1 enabled
  exact stopProcess_task_disabled (processTasks i) i c (s (.inl i)) hstopped localEnabled

/-- While an endpoint is live, each of its tasks is enabled in the stopped
timed network iff it is enabled in the underlying endpoint automaton. -/
theorem stoppedTimedNetwork_process_task_enabled_of_live_iff
    (s : StoppedNetState) {i : Node} (hlive : endpointStopped s i = false)
    (c : (processTasks i).Task) :
    taskEnabled (stoppedTimedNetwork P processTasks index procInterval link) s
        (index (processTask P processTasks i c)) ↔
      (processTasks i).Enabled c (endpointBase s i) := by
  unfold stoppedTimedNetwork timedNetwork
  change taskEnabled _ s
    (stoppedIndex P processTasks index
      (processTask (stopEndpoints P) (stopProcessTasks P processTasks) i c)) ↔ _
  rw [enabled_ofPartition_iff]
  exact (family_task_enabled_iff (compatible (stopEndpoints P))
    (localTasks (stopEndpoints P) (stopProcessTasks P processTasks)) s (.inl i) c).trans
    (stopProcess_task_enabled_of_live_iff (processTasks i) i c (s (.inl i)) hlive)

/-- A stopped endpoint has no scheduled local task step on an actual timed
network transition. -/
theorem stoppedTimedNetwork_no_process_task_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true)
    (c : (processTasks i).Task) :
    (stoppedTimedNetwork P processTasks index procInterval link).task event.action ≠
      some (index (processTask P processTasks i c)) := fun htask =>
  stoppedTimedNetwork_process_task_disabled P processTasks index procInterval link
    s.state hstopped c (MMT.taskEnabled_of_step _ step.base_step htask)

/-- No action belonging to a task of a stopped endpoint can fire on an actual
timed network transition. -/
theorem stoppedTimedNetwork_no_local_action_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true)
    {c : (processTasks i).Task} (hmem : (processTasks i).member c event.action) :
    False :=
  stoppedTimedNetwork_no_process_task_step P processTasks index procInterval link
    step hstopped c
    ((stoppedTimedNetwork_process_task_iff P processTasks index procInterval link
      i c event.action).2 hmem)

/-- No locally controlled action of a stopped endpoint can occur on an actual
timed network transition. -/
theorem stoppedTimedNetwork_no_locally_controlled_step
    {s t : MMT.Config StoppedNetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (stoppedTimedNetwork P processTasks index procInterval link) s event t)
    {i : Node} (hstopped : endpointStopped s.state i = true)
    (hloc : LocallyControlled (P.process i) event.action) :
    False := by
  obtain ⟨c, hmem⟩ := ((processTasks i).covers event.action).1 hloc
  exact stoppedTimedNetwork_no_local_action_step P processTasks index procInterval link
    step hstopped hmem

/-- FIFO receive task assignment is preserved unchanged in the stopped timed network. -/
theorem stoppedTimedNetwork_receive_task_iff (e : Edge) (a : ActionType) :
    (stoppedTimedNetwork P processTasks index procInterval link).task a =
      some (index (linkTask P processTasks e)) ↔
      ∃ m, a = .receive e m :=
  network_receive_task_iff (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link e a

/-- FIFO delivery enabledness depends only on the link queue being nonempty,
even when the target endpoint has stopped. -/
theorem stoppedTimedNetwork_delivery_enabled_iff
    (e : Edge) (s : StoppedNetState) :
    taskEnabled (stoppedTimedNetwork P processTasks index procInterval link) s
        (index (linkTask P processTasks e)) ↔
      linkQueue s e ≠ [] :=
  network_delivery_enabled_iff (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link e s

/-- Existing `network_head_deadline` applies by unfolding `stoppedTimedNetwork`:
a pending FIFO head is delivered by its link deadline even if endpoints stop. -/
theorem stoppedTimedNetwork_head_deadline
    (r : MMT.InfiniteRun (stoppedTimedNetwork P processTasks index procInterval link))
    (adm : r.Admissible) (e : Edge) {u : Real} (bound : link.upper e = some u)
    (i : Nat) (m : M) (head : ∃ rest, linkQueue (r.cfg i).state e = m :: rest) :
    ∃ j ≥ i, (r.event j).action = .receive e m ∧
      (r.event j).time ≤ (r.cfg i).start (index (linkTask P processTasks e)) + u ∧
      (∀ k, i ≤ k → k < j → ¬ ∃ x, (r.event k).action = .receive e x) := by
  unfold stoppedTimedNetwork at r
  exact network_head_deadline (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link
    r adm e bound i m head

/-- Existing `network_finite_head_deadline` applies by unfolding `stoppedTimedNetwork`. -/
theorem stoppedTimedNetwork_finite_head_deadline
    {s t : MMT.Config StoppedNetState n} {events : List (MMT.TimedAction ActionType)}
    (run : MMT.TimedExecution (stoppedTimedNetwork P processTasks index procInterval link) s events t)
    (stop : ¬ MMT.HasEnabledFiniteTask (stoppedTimedNetwork P processTasks index procInterval link) t.state)
    (e : Edge) {u : Real} (bound : link.upper e = some u)
    (m : M) (head : ∃ rest, linkQueue s.state e = m :: rest) :
    ∃ pre event post, events = pre ++ event :: post ∧ event.action = .receive e m ∧
      event.time ≤ s.start (index (linkTask P processTasks e)) + u ∧
      ∀ a ∈ pre, ¬ ∃ x, a.action = .receive e x := by
  unfold stoppedTimedNetwork at run stop
  exact network_finite_head_deadline (stopEndpoints P) (stopProcessTasks P processTasks)
    (stoppedIndex P processTasks index)
    (fun j => procInterval.toBounds (processTasks j).Task) link
    run stop e bound m head

/-- Even after the target endpoint has stopped, a pending FIFO head is still
delivered by its link deadline and the target endpoint remains stopped. -/
theorem stoppedTimedNetwork_head_deadline_after_stop
    (r : MMT.InfiniteRun (stoppedTimedNetwork P processTasks index procInterval link))
    (adm : r.Admissible) (e : Edge) {u : Real} (bound : link.upper e = some u)
    (i : Nat) (m : M) (head : ∃ rest, linkQueue (r.cfg i).state e = m :: rest)
    (hstopped : endpointStopped (r.cfg i).state (G.target e) = true) :
    ∃ j ≥ i, (r.event j).action = .receive e m ∧
      (r.event j).time ≤ (r.cfg i).start (index (linkTask P processTasks e)) + u ∧
      endpointStopped (r.cfg (j + 1)).state (G.target e) = true ∧
      (∀ k, i ≤ k → k < j → ¬ ∃ x, (r.event k).action = .receive e x) := by
  obtain ⟨j, hij, hrecv, hdue, hfirst⟩ :=
    stoppedTimedNetwork_head_deadline P processTasks index procInterval link r adm e bound i m head
  have hstill : endpointStopped (r.cfg (j + 1)).state (G.target e) = true :=
    stoppedTimedNetwork_run_preserves_stopped P processTasks index procInterval link r
      (Nat.le_succ_of_le hij) hstopped
  exact ⟨j, hij, hrecv, hdue, hstill, hfirst⟩

end StoppedNetwork

end Stopping

end DistributedAlgorithms.IOA.StoppedTimedNetwork
