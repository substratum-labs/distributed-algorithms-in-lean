import DistributedAlgorithms.IOA.MMT
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.SharedMemory.AtomicFirstAgreement
import Mathlib.Data.Nat.Find

/-! Process and channel timing on the asynchronous models of §23.4. -/
namespace DistributedAlgorithms.IOA.TimedSystemModels

open MMT (taskEnabled)

variable {S Act : Type} {n : Nat}

/-- The bound map keeps the lower bound and the optional deadline independent
for each task. -/
structure Bounds (Task : Type) where
  lower : Task → Real
  upper : Task → Option Real
  lower_nonneg : ∀ c, 0 ≤ lower c
  upper_pos : ∀ c u, upper c = some u → 0 < u
  lower_le_upper : ∀ c u, upper c = some u → lower c ≤ u


/-- Add timing to a finite task partition without changing the initial states,
action roles or transitions of the underlying I/O automaton. -/
noncomputable def ofPartition {A : IOA.Automaton S Act} (P : TaskPartition A)
    (index : P.Task ≃ Fin n) (bounds : Bounds P.Task) : MMT.Automaton S Act n := by
  classical
  let task (a : Act) := if h : ∃ c, P.member c a then some (index h.choose) else none
  exact {
    base := A
    task := task
    task_local := fun a => by
      rw [show (A.role a = .output ∨ A.role a = .internal) ↔ ∃ c, P.member c a from P.covers a]
      by_cases h : ∃ c, P.member c a <;> simp [task, h]
    lower := fun c => bounds.lower (index.symm c)
    upper := fun c => bounds.upper (index.symm c)
    lower_nonneg := fun c => bounds.lower_nonneg (index.symm c)
    upper_pos := fun c => bounds.upper_pos (index.symm c)
    lower_le_upper := fun c => bounds.lower_le_upper (index.symm c)
  }

theorem task_ofPartition_iff {A : IOA.Automaton S Act} (P : TaskPartition A)
    (index : P.Task ≃ Fin n) (bounds : Bounds P.Task) (a : Act) (c : P.Task) :
    (ofPartition P index bounds).task a = some (index c) ↔ P.member c a := by
  classical
  simp only [ofPartition]
  split
  · rename_i h
    simp only [Option.some.injEq, Equiv.apply_eq_iff_eq]
    exact ⟨fun eq => eq ▸ h.choose_spec, fun hc => P.disjoint h.choose_spec hc⟩
  · rename_i h
    simp [show ¬ P.member c a from fun hc => h ⟨c, hc⟩]

/-- External inputs and absent actions never acquire a local clock. -/
theorem task_ofPartition_none_iff {A : IOA.Automaton S Act} (P : TaskPartition A)
    (index : P.Task ≃ Fin n) (bounds : Bounds P.Task) (a : Act) :
    (ofPartition P index bounds).task a = none ↔ ¬ LocallyControlled A a := by
  constructor
  · intro no controlled
    obtain ⟨c, member⟩ := (P.covers a).1 controlled
    have someTask := (task_ofPartition_iff P index bounds a c).2 member
    rw [no] at someTask
    cases someTask
  · intro no
    cases eq : (ofPartition P index bounds).task a with
    | none => rfl
    | some c =>
      exact (no (((ofPartition P index bounds).task_local a).1 ⟨c, eq⟩)).elim

theorem enabled_ofPartition_iff {A : IOA.Automaton S Act} (P : TaskPartition A)
    (index : P.Task ≃ Fin n) (bounds : Bounds P.Task) (s : S) (c : P.Task) :
    taskEnabled (ofPartition P index bounds) s (index c) ↔ P.Enabled c s := by
  change (∃ a t, (ofPartition P index bounds).task a = some (index c) ∧ A.step s a t) ↔ _
  simp only [TaskPartition.Enabled, task_ofPartition_iff]

section SharedMemory

open DistributedAlgorithms.SharedMemory.AtomicFirstAgreement

variable {p : Nat} {V : Type}

/-- One timing interval per process, shared by memory accesses and decisions. -/
noncomputable def sharedMemory (bounds : Bounds (Fin p)) :
    MMT.Automaton (State p V) (Action p V) p :=
  ofPartition tasks (Equiv.refl _) bounds

theorem sharedMemory_task_iff (bounds : Bounds (Fin p)) (a : Action p V) (i : Fin p) :
    (sharedMemory bounds).task a = some i ↔ owner a = some i :=
  task_ofPartition_iff tasks (Equiv.refl _) bounds a i

/-- The local bound constrains actual process actions, including atomic accesses.
The interval is measured from the current enablement episode's start. -/
theorem sharedMemory_step_bounds (bounds : Bounds (Fin p))
    {s t : MMT.Config (State p V) p} {event : MMT.TimedAction (Action p V)}
    (step : MMT.Step (sharedMemory bounds) s event t) {i : Fin p}
    (own : owner event.action = some i) {u : Real} (upper : bounds.upper i = some u) :
    s.start i + bounds.lower i ≤ event.time ∧ event.time ≤ s.start i + u :=
  step.bounds_self ((sharedMemory_task_iff bounds event.action i).2 own) upper

end SharedMemory

/-- The first event ending a bounded task's current episode meets its
deadline, whether it is a firing or a disabling event. -/
theorem infinite_episode_closes {M : MMT.Automaton S Act n}
    (r : MMT.InfiniteRun M) (adm : r.Admissible) (c : Fin n) (u : Real)
    (bound : M.upper c = some u) (i : Nat)
    (enabled : taskEnabled M (r.cfg i).state c) :
    ∃ j ≥ i, (M.task (r.event j).action = some c ∨
      ¬ taskEnabled M (r.cfg (j + 1)).state c) ∧
      (r.event j).time ≤ (r.cfg i).start c + u ∧
      (∀ k, i ≤ k → k < j → M.task (r.event k).action ≠ some c) := by
  classical
  let closes (j : Nat) := i ≤ j ∧ (M.task (r.event j).action = some c ∨
    ¬ taskEnabled M (r.cfg (j + 1)).state c)
  have exists_close : ∃ j, closes j := by
    rcases r.eventually_fires_or_disabled adm c u bound i with ⟨j, hij, fires⟩ | ⟨j, hij, disabled⟩
    · exact ⟨j, hij, Or.inl fires⟩
    · cases j with
      | zero =>
        have eq : i = 0 := Nat.eq_zero_of_le_zero hij
        exact (disabled (eq ▸ enabled)).elim
      | succ j =>
        have lt : i < j + 1 := lt_of_le_of_ne hij (fun eq => disabled (eq ▸ enabled))
        exact ⟨j, Nat.le_of_lt_succ lt, Or.inr disabled⟩
  let j := Nat.find exists_close
  have chosen : closes j := Nat.find_spec exists_close
  have no_close (k : Nat) (lt : k < j) : ¬ closes k := Nat.find_min exists_close lt
  have before_enabled (k : Nat) (hik : i ≤ k) (hkj : k ≤ j) :
      taskEnabled M (r.cfg k).state c := by
    by_cases eq : i = k
    · exact eq ▸ enabled
    cases k with
    | zero => exact (eq (Nat.eq_zero_of_le_zero hik)).elim
    | succ k =>
      have hik' : i ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hik eq)
      by_contra disabled
      exact no_close k (Nat.lt_of_succ_le hkj) ⟨hik', Or.inr disabled⟩
  have no_fire (k : Nat) (hik : i ≤ k) (lt : k < j) :
      M.task (r.event k).action ≠ some c :=
    fun fires => no_close k lt ⟨hik, Or.inl fires⟩
  have start := r.start_persist c chosen.1 before_enabled no_fire
  have deadline := (r.step_ok j).upper_bound c u (before_enabled j chosen.1 le_rfl) bound
  exact ⟨j, chosen.1, chosen.2, start ▸ deadline, no_fire⟩

/-- In an admissibly ending finite suffix, an initially enabled bounded task
likewise has a first event ending the current episode. -/
theorem finite_episode_closes {M : MMT.Automaton S Act n}
    {s t : MMT.Config S n} {events : List (MMT.TimedAction Act)}
    (run : MMT.TimedExecution M s events t)
    (stop : ¬ MMT.HasEnabledFiniteTask M t.state)
    (c : Fin n) (u : Real) (bound : M.upper c = some u)
    (enabled : taskEnabled M s.state c) :
    ∃ pre e post before after, events = pre ++ e :: post ∧
      MMT.TimedExecution M s pre before ∧ MMT.Step M before e after ∧
      MMT.TimedExecution M after post t ∧
      (M.task e.action = some c ∨ ¬ taskEnabled M after.state c) ∧
      e.time ≤ s.start c + u ∧ ∀ a ∈ pre, M.task a.action ≠ some c := by
  classical
  induction run with
  | nil s => exact (stop ⟨c, u, enabled, bound⟩).elim
  | @cons s next t e es step run ih =>
    by_cases closes : M.task e.action = some c ∨ ¬ taskEnabled M next.state c
    · exact ⟨[], e, es, s, next, rfl, .nil s, step, run, closes,
        step.upper_bound c u enabled bound, by simp⟩
    have stays : taskEnabled M next.state c := by
      by_contra disabled
      exact closes (Or.inr disabled)
    have no_fire : M.task e.action ≠ some c := fun fires => closes (Or.inl fires)
    have start := step.start_preserved enabled stays no_fire
    obtain ⟨pre, event, post, before, after, shape, runPre, fire, runPost, done, deadline, clean⟩ := ih stop stays
    refine ⟨e :: pre, event, post, before, after, congrArg (e :: ·) shape,
      .cons step runPre, fire, runPost, done, start ▸ deadline, ?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact no_fire
    · exact clean a ha


section Network

open PointToPoint

variable {Node Edge M Input Output Local : Type} [DecidableEq Node] [DecidableEq Edge]
variable {State : Node → Type} {G : Topology Node Edge}
variable (P : Endpoints G State M Input Output Local)

local notation "ActionType" => PointToPoint.Action Node Edge M Input Output Local
local notation "NetState" => NetworkState State Edge M

abbrev linkQueue (s : NetState) (e : Edge) : List M := s (.inr e)

/-- The actual network step either stutters at the selected link, appends
a send there, or removes that link’s first queued message. -/
private theorem link_step {s t : NetState} {a : ActionType} (e : Edge)
    (step : (network P).step s a t) :
    match (port e a : Option (SerialFIFO.Port × M)) with
    | none => linkQueue t e = linkQueue s e
    | some (.send, m) => linkQueue t e = linkQueue s e ++ [m]
    | some (.receive, m) => linkQueue s e = m :: linkQueue t e
    | some (.pass, _) => False := by
  have localStep := step.2 (.inr e)
  change Participates (LabeledFIFO.channel (port e)) (linkQueue s e) a (linkQueue t e) at localStep
  unfold Participates LabeledFIFO.channel at localStep
  cases decoded : (port e a : Option (SerialFIFO.Port × M)) with
  | none => simpa [decoded] using localStep
  | some q =>
    rcases q with ⟨_ | _ | _, m⟩
    · simp [decoded] at localStep
      exact ReliableFIFO.step_send localStep
    · cases a <;> simp [PointToPoint.port] at decoded
    · simp [decoded] at localStep
      exact ReliableFIFO.step_receive localStep

variable [Countable Node] [Countable Edge] [Nonempty M]
variable (processTasks : ∀ i, TaskPartition (P.process i))

abbrev linkTask (e : Edge) : (tasks P processTasks).Task := ⟨.inr e, ()⟩

abbrev processTask (i : Node) (c : (processTasks i).Task) :
    (tasks P processTasks).Task := ⟨.inl i, c⟩

/-- Each process uses its own bound map. Each FIFO link times delivery
independently, starting a new interval when its next packet reaches the head. -/
def networkBounds (process : ∀ i, Bounds (processTasks i).Task) (link : Bounds Edge) :
    Bounds (tasks P processTasks).Task where
  lower
    | ⟨.inl i, c⟩ => (process i).lower c
    | ⟨.inr e, _⟩ => link.lower e
  upper
    | ⟨.inl i, c⟩ => (process i).upper c
    | ⟨.inr e, _⟩ => link.upper e
  lower_nonneg
    | ⟨.inl i, c⟩ => (process i).lower_nonneg c
    | ⟨.inr e, _⟩ => link.lower_nonneg e
  upper_pos
    | ⟨.inl i, c⟩ => (process i).upper_pos c
    | ⟨.inr e, _⟩ => link.upper_pos e
  lower_le_upper
    | ⟨.inl i, c⟩ => (process i).lower_le_upper c
    | ⟨.inr e, _⟩ => link.lower_le_upper e

variable (index : (tasks P processTasks).Task ≃ Fin n)
variable (process : ∀ i, Bounds (processTasks i).Task) (link : Bounds Edge)

/-- The directed network retains the existing product of endpoints and
input-enabled FIFO links, including its crash inputs. -/
noncomputable def timedNetwork : MMT.Automaton NetState ActionType n :=
  ofPartition (tasks P processTasks) index (networkBounds P processTasks process link)

theorem network_process_task_iff (i : Node) (c : (processTasks i).Task) (a : ActionType) :
    (timedNetwork P processTasks index process link).task a = some (index (processTask P processTasks i c)) ↔
      (processTasks i).member c a :=
  task_ofPartition_iff (tasks P processTasks) index _ a (processTask P processTasks i c)

/-- A process action is bounded by its own task, irrespective of the
separate deadlines on the channels. -/
theorem network_process_step_bounds (i : Node) (c : (processTasks i).Task)
    {s t : MMT.Config NetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (timedNetwork P processTasks index process link) s event t)
    (own : (processTasks i).member c event.action) {u : Real} (bound : (process i).upper c = some u) :
    s.start (index (processTask P processTasks i c)) + (process i).lower c ≤ event.time ∧
      event.time ≤ s.start (index (processTask P processTasks i c)) + u := by
  have task := (network_process_task_iff P processTasks index process link i c event.action).2 own
  have upper : (timedNetwork P processTasks index process link).upper (index (processTask P processTasks i c)) =
      some u := by
    change (networkBounds P processTasks process link).upper (index.symm (index (processTask P processTasks i c))) =
      some u
    rw [index.symm_apply_apply]
    exact bound
  have hit := step.bounds_self task upper
  change _ + (networkBounds P processTasks process link).lower (index.symm (index (processTask P processTasks i c))) ≤
    event.time ∧ _ at hit
  rw [index.symm_apply_apply] at hit
  exact hit

theorem network_receive_task_iff (e : Edge) (a : ActionType) :
    (timedNetwork P processTasks index process link).task a = some (index (linkTask P processTasks e)) ↔
      ∃ m, a = .receive e m := by
  unfold timedNetwork
  rw [task_ofPartition_iff]
  change (∃ m, (port e a : Option (SerialFIFO.Port × M)) = some (.receive, m)) ↔ _
  cases a <;> simp [port]

theorem network_delivery_enabled_iff (e : Edge) (s : NetState) :
    taskEnabled (timedNetwork P processTasks index process link) s (index (linkTask P processTasks e)) ↔
      linkQueue s e ≠ [] := by
  unfold timedNetwork
  rw [enabled_ofPartition_iff]
  refine (family_task_enabled_iff (compatible P) (localTasks P processTasks) s (.inr e) ()).trans ?_
  exact LabeledFIFO.deliveryTask_enabled_iff (port e) (.receive e) (fun m => by simp [port]) (linkQueue s e)

omit [Countable Node] [Countable Edge] [Nonempty M] in
private theorem link_keeps_head {s t : NetState} {a : ActionType} (e : Edge) (m : M)
    (step : (network P).step s a t) (head : ∃ rest, linkQueue s e = m :: rest)
    (no_delivery : ¬ ∃ x, a = .receive e x) :
    ∃ rest, linkQueue t e = m :: rest := by
  obtain ⟨rest, head⟩ := head
  have update := link_step P e step
  cases decoded : (port e a : Option (SerialFIFO.Port × M)) with
  | none => exact ⟨rest, (by simpa only [decoded] using update : linkQueue t e = _).trans head⟩
  | some q =>
    rcases q with ⟨_ | _ | _, x⟩
    · have eq : linkQueue t e = linkQueue s e ++ [x] := by simpa only [decoded] using update
      exact ⟨rest ++ [x], by rw [eq, head]; rfl⟩
    · cases a <;> simp [port] at decoded
    · exfalso
      apply no_delivery
      cases a <;> simp [port] at decoded
      exact ⟨_, congrArg₂ PointToPoint.Action.receive decoded.1 decoded.2⟩

omit [Countable Node] [Countable Edge] [Nonempty M] in
private theorem link_receive_head {s t : NetState} {e : Edge} {m : M}
    (step : (network P).step s (.receive e m) t) :
    linkQueue s e = m :: linkQueue t e := by
  simpa [port] using link_step P e step

private theorem link_closing_delivers
    {s t : MMT.Config NetState n} {event : MMT.TimedAction ActionType}
    (step : MMT.Step (timedNetwork P processTasks index process link) s event t)
    (e : Edge) (m : M) (head : ∃ rest, linkQueue s.state e = m :: rest)
    (closes : (timedNetwork P processTasks index process link).task event.action =
      some (index (linkTask P processTasks e)) ∨
      ¬ taskEnabled (timedNetwork P processTasks index process link) t.state
        (index (linkTask P processTasks e))) :
    event.action = .receive e m := by
  classical
  have task_iff := network_receive_task_iff P processTasks index process link e
  have fires : (timedNetwork P processTasks index process link).task event.action =
      some (index (linkTask P processTasks e)) := by
    by_contra no_fire
    apply closes.resolve_left no_fire
    apply (network_delivery_enabled_iff P processTasks index process link e t.state).2
    obtain ⟨_, eq⟩ := link_keeps_head P e m step.base_step head
      (fun recv => no_fire ((task_iff _).2 recv))
    simp [eq]
  obtain ⟨x, receive⟩ := (task_iff _).1 fires
  have base := step.base_step
  rw [receive] at base
  obtain ⟨_, eq⟩ := head
  have removed := link_receive_head P base
  rw [eq] at removed
  have same := (List.cons.inj removed).1
  exact same ▸ receive

private theorem link_keeps_head_execution
    {s t : MMT.Config NetState n} {events : List (MMT.TimedAction ActionType)}
    (run : MMT.TimedExecution (timedNetwork P processTasks index process link) s events t)
    (e : Edge) (m : M) (head : ∃ rest, linkQueue s.state e = m :: rest)
    (no_recv : ∀ a ∈ events, ¬ ∃ x, a.action = .receive e x) :
    ∃ rest, linkQueue t.state e = m :: rest := by
  induction run with
  | nil => exact head
  | @cons source next target a tail one _ ih =>
    exact ih (link_keeps_head P e m one.base_step head (no_recv a (by simp)))
      (fun a ha => no_recv a (List.mem_cons_of_mem _ ha))

/-- For a pending FIFO head in a time-divergent run, the first delivery
on the link removes that occurrence by the current head deadline. -/
theorem network_head_deadline (r : MMT.InfiniteRun (timedNetwork P processTasks index process link))
    (adm : r.Admissible) (e : Edge) {u : Real} (bound : link.upper e = some u)
    (i : Nat) (m : M) (head : ∃ rest, linkQueue (r.cfg i).state e = m :: rest) :
    ∃ j ≥ i, (r.event j).action = .receive e m ∧
      (r.event j).time ≤ (r.cfg i).start (index (linkTask P processTasks e)) + u ∧
      (∀ k, i ≤ k → k < j → ¬ ∃ x, (r.event k).action = .receive e x) := by
  let c := index (linkTask P processTasks e)
  have first := (network_delivery_enabled_iff P processTasks index process link e (r.cfg i).state).2
    (by obtain ⟨_, eq⟩ := head; simp [eq])
  have task_iff := network_receive_task_iff P processTasks index process link e
  obtain ⟨j, hij, close, deadline, past⟩ := infinite_episode_closes r adm c u
    (by simpa [timedNetwork, ofPartition, c, networkBounds] using bound) i first
  have keep (k : Nat) (low : i ≤ k) (hi : k ≤ j) :
      ∃ rest, linkQueue (r.cfg k).state e = m :: rest := by
    induction low with
    | refl => exact head
    | @step k hik ih =>
      exact link_keeps_head P e m (r.step_ok k).base_step
        (ih (Nat.le_of_succ_le hi))
        (fun recv => past k hik (Nat.lt_of_succ_le hi) ((task_iff _).2 recv))
  exact ⟨j, hij, link_closing_delivers P processTasks index process link (r.step_ok j) e m
      (keep j hij le_rfl) close, deadline,
    fun k lo hi recv => past k lo hi ((task_iff _).2 recv)⟩

/-- The same pending head must be delivered before a finite network run can
stop admissibly. -/
theorem network_finite_head_deadline
    {s t : MMT.Config NetState n} {events : List (MMT.TimedAction ActionType)}
    (run : MMT.TimedExecution (timedNetwork P processTasks index process link) s events t)
    (stop : ¬ MMT.HasEnabledFiniteTask (timedNetwork P processTasks index process link) t.state)
    (e : Edge) {u : Real} (bound : link.upper e = some u)
    (m : M) (head : ∃ rest, linkQueue s.state e = m :: rest) :
    ∃ pre event post, events = pre ++ event :: post ∧ event.action = .receive e m ∧
      event.time ≤ s.start (index (linkTask P processTasks e)) + u ∧
      ∀ a ∈ pre, ¬ ∃ x, a.action = .receive e x := by
  let c := index (linkTask P processTasks e)
  have first := (network_delivery_enabled_iff P processTasks index process link e s.state).2
    (by obtain ⟨_, eq⟩ := head; simp [eq])
  have task_iff := network_receive_task_iff P processTasks index process link e
  obtain ⟨pre, event, post, before, after, shape, preRun, step, _, close, due, past⟩ :=
    finite_episode_closes run stop c u
      (by simpa [timedNetwork, ofPartition, c, networkBounds] using bound) first
  have no_recv (a : MMT.TimedAction ActionType) (mem : a ∈ pre) :
      ¬ ∃ x, a.action = .receive e x := fun recv => past a mem ((task_iff _).2 recv)
  exact ⟨pre, event, post, shape, link_closing_delivers P processTasks index process link step e m
      (link_keeps_head_execution P processTasks index process link preRun e m head no_recv) close,
    due, no_recv⟩

end Network

end DistributedAlgorithms.IOA.TimedSystemModels
