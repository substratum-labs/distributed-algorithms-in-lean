import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement
import DistributedAlgorithms.IOA.TaskDeadlines

/-! Lynch, *Distributed Algorithms*, §9.6, printed p. 251. A stop is an input
to one process. It can replace that process’s payload arbitrarily. Its tasks
stay disabled even if subsequent inputs change the payload again. -/
namespace DistributedAlgorithms.SharedMemory.StoppingFailures

open IOA LocalReplay

variable {n : Nat} {M : Signature n}

inductive Action (M : Signature n) where
  | ordinary (a : LocalReplay.Action M)
  | stop (i : Fin n)

/-- The flag at i is part of process i's local state, alongside its payload. -/
structure State (M : Signature n) where
  data : SystemState M
  stopped : Fin n → Bool

/-- One possible stop outcome for each replacement payload, including on a repeated stop. -/
def halt (s : State M) (i : Fin n) (p : M.Proc i) : State M :=
  ⟨{ s.data with proc := Function.update s.data.proc i p }, Function.update s.stopped i true⟩

/-- A choice left to the model instance by §9.6. Only the input label and the
owner's payload are available to the handler. -/
structure LaterInput (M : Signature n) where
  effect : {i : Fin n} → M.Port i .input → M.Proc i → M.Proc i → Prop
  receptive : ∀ {i} (b : M.Port i .input) p, ∃ q, effect b p q

variable (R : Rules M) (I : LaterInput M)

/-- Reuse the Chapter 9 input frame, substituting the stopped input handler
for the ordinary one. Output and internal rules are unavailable here. -/
def afterStop (s : SystemState M) (a : LocalReplay.Action M) (t : SystemState M) : Prop :=
  match a with
  | ⟨i, .port .input b⟩ => I.effect b (s.proc i) (t.proc i) ∧ t.heap = s.heap ∧
      ∀ j, j ≠ i → t.proc j = s.proc j
  | _ => False

def Step (s : State M) : Action M → State M → Prop
  | .stop i, t => ∃ p, t = halt s i p
  | .ordinary a, t => t.stopped = s.stopped ∧
      if s.stopped a.1 then afterStop I s.data a t.data
      else (LocalReplay.system R).step s.data a t.data

def role : Action M → Role
  | .stop _ => .input
  | .ordinary a => systemRole a

private theorem afterStop_input {s t} {a : LocalReplay.Action M}
    (st : afterStop I s a t) : systemRole a = .input := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port d b => cases d <;> first | rfl | exact st.elim
  | _ => exact st.elim

def system : Automaton (State M) (Action M) where
  role := role
  initial s := (LocalReplay.system R).initial s.data ∧ ∀ i, s.stopped i = false
  initialized := by
    obtain ⟨s, hs⟩ := (LocalReplay.system R).initialized
    exact ⟨⟨s, fun _ => false⟩, hs, fun _ => rfl⟩
  step := Step R I
  step_labeled := by
    intro s a t st
    cases a with
    | stop => simp [role]
    | ordinary a =>
      obtain ⟨_, h⟩ := st
      split at h
      · rw [show role (.ordinary a) = .input from afterStop_input I h]
        decide
      · exact (LocalReplay.system R).step_labeled h
  input_enabled := by
    intro s a ha
    cases a with
    | stop i => exact ⟨_, s.data.proc i, rfl⟩
    | ordinary a =>
      by_cases stopped : s.stopped a.1 = true
      · obtain ⟨i, op⟩ := a
        cases op with
        | port d b =>
          cases d with
          | input =>
            obtain ⟨q, hq⟩ := I.receptive b (s.data.proc i)
            refine ⟨⟨⟨Function.update s.data.proc i q, s.data.heap⟩, s.stopped⟩, rfl, ?_⟩
            rw [ite_eq_left stopped]
            exact ⟨by simpa using hq, rfl, fun _ ne => Function.update_of_ne ne ..⟩
          | output => cases ha
        | _ => cases ha
      · obtain ⟨t, ht⟩ := (LocalReplay.system R).input_enabled s.data a ha
        exact ⟨⟨t, s.stopped⟩, rfl, by rwa [ite_eq_right stopped]⟩

/-- Every enabled ordinary transition of a live peer lifts with its original
poststate, regardless of stops at other coordinates. -/
theorem live_step_iff {s t : State M} {a : LocalReplay.Action M}
    (live : s.stopped a.1 = false) :
    (system R I).step s (.ordinary a) t ↔
      t.stopped = s.stopped ∧ (LocalReplay.system R).step s.data a t.data := by
  simp [system, Step, live]

/-- Users retain their Chapter 9 port and private steps. A stop has no user endpoint. -/
def users : Automaton (Users M) (Action M) where
  role
    | .ordinary a => usersRole a
    | .stop _ => .absent
  initial := (LocalReplay.users R).initial
  initialized := (LocalReplay.users R).initialized
  step s a t := match a with
    | .ordinary b => (LocalReplay.users R).step s b t
    | .stop _ => False
  step_labeled := by
    intro s a t st
    cases a with
    | stop => exact st.elim
    | ordinary => exact (LocalReplay.users R).step_labeled st
  input_enabled := by
    intro s a h
    cases a with
    | stop => cases h
    | ordinary b => exact (LocalReplay.users R).input_enabled s b h

def withUsers := product (system R I) (users R) (by
  intro a
  cases a with
  | ordinary b => exact LocalReplay.compatible R b
  | stop => simp [system, role, users])

theorem stop_sets (s : State M) (i : Fin n) (p : M.Proc i) : (halt s i p).stopped i = true :=
  Function.update_self ..

theorem stop_other (s : State M) {i j : Fin n} (p : M.Proc i) (ne : j ≠ i) :
    (halt s i p).data.proc j = s.data.proc j ∧ (halt s i p).stopped j = s.stopped j :=
  ⟨Function.update_of_ne ne .., Function.update_of_ne ne ..⟩

/-- Any product stop sets the owner's flag and frames every other process,
the shared heap, and every user. -/
theorem stop_frame {s t} {i : Fin n} (st : (withUsers R I).step s (.stop i) t) :
    t.1.stopped i = true ∧ t.1.data.heap = s.1.data.heap ∧ t.2 = s.2 ∧
      ∀ j, j ≠ i → t.1.data.proc j = s.1.data.proc j ∧ t.1.stopped j = s.1.stopped j := by
  obtain ⟨p, hp⟩ : ∃ p, t.1 = halt s.1 i p := st.2.1
  exact hp ▸ ⟨stop_sets .., rfl, st.2.2, fun _ ne => stop_other _ p ne⟩

/-- The information available to an ordinary process step, including the stop flag. -/
def peerView (j : Fin n) (s : State M) := (s.data.proc j, s.stopped j, s.data.heap)

private theorem replay_peer {s u t : State M} {a : LocalReplay.Action M}
    (same : peerView a.1 s = peerView a.1 u) (step : (system R I).step s (.ordinary a) t) :
    ∃ v, (system R I).step u (.ordinary a) v ∧ peerView a.1 t = peerView a.1 v := by
  obtain ⟨proc, flag, heap⟩ : s.data.proc a.1 = u.data.proc a.1 ∧
      s.stopped a.1 = u.stopped a.1 ∧ s.data.heap = u.data.heap := by
    simpa [peerView] using same
  let v : State M := ⟨⟨Function.update u.data.proc a.1 (t.data.proc a.1), t.data.heap⟩, u.stopped⟩
  obtain ⟨flags, effect⟩ := step
  refine ⟨v, ⟨rfl, ?_⟩, by simp [peerView, v, flags, flag]⟩
  rw [← flag]
  split at effect <;> rename_i branch
  · rw [ite_eq_left branch]
    obtain ⟨j, op⟩ := a
    cases op with
    | port d b =>
      cases d with
      | input =>
        exact ⟨by simpa [v, ← proc] using effect.1, effect.2.1.trans heap,
          fun _ ne => Function.update_of_ne ne ..⟩
      | output => exact effect.elim
    | _ => exact effect.elim
  · rw [ite_eq_right branch]
    exact ⟨effect.1, by simpa [v, ← proc, ← heap] using effect.2.1,
      fun _ ne => Function.update_of_ne ne ..⟩

/-- Across any stop at i, a peer can take the same label with the same
resulting local record, flag and heap in either direction. -/
theorem peer_opportunity {s u : State M} {i} (stop : (system R I).step s (.stop i) u)
    (a : LocalReplay.Action M) (other : a.1 ≠ i) (view : M.Proc a.1 × Bool × Heap M) :
    (∃ t, (system R I).step s (.ordinary a) t ∧ peerView a.1 t = view) ↔
      ∃ v, (system R I).step u (.ordinary a) v ∧ peerView a.1 v = view := by
  obtain ⟨p, rfl⟩ := stop
  have same : peerView a.1 s = peerView a.1 (halt s i p) := by
    simp [peerView, halt, Function.update_of_ne other]
  constructor <;> rintro ⟨t, step, obs⟩
  · obtain ⟨v, st, eq⟩ := replay_peer R I same step
    exact ⟨v, st, eq.symm.trans obs⟩
  · obtain ⟨v, st, eq⟩ := replay_peer R I same.symm step
    exact ⟨v, st, eq.symm.trans obs⟩

theorem stopped_step {s t : State M} {a i} (st : (system R I).step s a t)
    (old : s.stopped i = true) : t.stopped i = true := by
  cases a with
  | ordinary => exact (congrFun st.1 i).trans old
  | stop j =>
    obtain ⟨p, rfl⟩ := st
    by_cases same : i = j
    · subst j; exact stop_sets ..
    · exact (stop_other s p same).2.trans old

theorem no_controlled_step {s t : State M} {a : LocalReplay.Action M}
    (off : s.stopped a.1 = true) (ctrl : LocallyControlled (LocalReplay.system R) a) :
    ¬ (system R I).step s (.ordinary a) t := by
  rintro ⟨_, h⟩
  rw [ite_eq_left off] at h
  have inp := afterStop_input I h
  change systemRole a = .output ∨ systemRole a = .internal at ctrl
  rw [inp] at ctrl
  rcases ctrl with h | h <;> cases h

/-- Each action in this process task names its owner. Ownership places no
restriction on how finely a process partitions its locally controlled actions. -/
def Owned (P : TaskPartition (system R I)) (c : P.Task) (i : Fin n) : Prop :=
  ∀ a, P.member c (.ordinary a) → a.1 = i

theorem task_disabled (P : TaskPartition (system R I)) {c i} (own : Owned R I P c i)
    {s : State M} (off : s.stopped i = true) : ¬ P.Enabled c s := by
  rintro ⟨a, t, member, st⟩
  have ctrl := P.controlled member
  cases a with
  | ordinary b => exact no_controlled_step R I (by rw [own b member, off]) ctrl st
  | stop => rcases ctrl with eq | eq <;> cases eq

theorem stopped_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m) :
    (r.stateAt m).stopped i = true := by
  apply Path.preserves_from legal (Q := fun s => s.stopped i = true) (stopped_step R I) later
  obtain ⟨p, eq⟩ := legal k _ t hit
  rw [Path.poststate hit, eq]
  exact stop_sets ..

theorem no_controlled_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m t} {a : LocalReplay.Action M} (hit : r.events.get? k = some (.stop a.1, t))
    (later : k < m) (ctrl : LocallyControlled (LocalReplay.system R) a) (u : State M) :
    ¬ (system R I).step (r.stateAt m) (.ordinary a) u :=
  no_controlled_step R I (stopped_after_stop R I legal hit later) ctrl

theorem tasks_disabled_after_stop {r : Path (State M) (Action M)} (legal : r.Legal (system R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m)
    (P : TaskPartition (system R I)) {c} (own : Owned R I P c i) :
    ¬ P.Enabled c (r.stateAt m) :=
  task_disabled R I P own (stopped_after_stop R I legal hit later)

/-- The same boundary argument in the product includes private user steps,
where the whole process side stutters. -/
theorem closed_tasks_disabled_after_stop {r} (legal : Path.Legal r (withUsers R I))
    {k m i t} (hit : r.events.get? k = some (.stop i, t)) (later : k < m)
    (P : TaskPartition (system R I)) {c} (own : Owned R I P c i) :
    ¬ P.Enabled c (r.stateAt m).1 := by
  apply task_disabled R I P own
  refine Path.preserves_from legal (Q := fun s => s.1.stopped i = true) ?_ later ?_
  · intro s a u st old
    have part := st.2.1
    unfold Participates at part
    split at part
    · rw [part]; exact old
    · exact stopped_step R I part old
  · rw [Path.poststate hit]
    exact (stop_frame R I (legal k _ t hit)).1

/-- Keep the original process task classes when adding the new input labels. -/
def liftTasks (P : TaskPartition (LocalReplay.system R)) : TaskPartition (system R I) where
  Task := P.Task
  member c
    | .ordinary a => P.member c a
    | .stop _ => False
  nonempty c := by
    obtain ⟨a, h⟩ := P.nonempty c
    exact ⟨.ordinary a, h⟩
  covers a := by
    cases a with
    | ordinary b => exact P.covers b
    | stop => simp [LocallyControlled, system, role]
  disjoint := by
    intro c d a h g
    cases a with
    | ordinary => exact P.disjoint h g
    | stop => exact h.elim

namespace Example

open SplitRegisterAgreement (init read receive afterRead update)

abbrev sig := SplitRegisterAgreement.signature 2 Bool
abbrev rules := SplitRegisterAgreement.rules 2 Bool

/-- One allowed handler can either keep the record or receive the proposal. -/
def handler : LaterInput sig where
  effect b p q := q = p ∨ q = receive p b
  receptive _ _ := ⟨_, Or.inl rfl⟩

abbrev algorithm := system rules handler

/-- As in the register example, the access and decision actions of each
process form one task. Port inputs and stops are outside the partition. -/
def tasks : TaskPartition algorithm := liftTasks rules handler {
  Task := Fin 2
  member := fun i a => a.1 = i ∧ LocallyControlled (LocalReplay.system rules) a
  nonempty := fun i => ⟨read i, rfl, Or.inr rfl⟩
  covers := fun a => ⟨fun h => ⟨a.1, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
  disjoint := fun h g => h.1.symm.trans g.1 }

def start : State sig := ⟨SplitRegisterAgreement.start, fun _ => false⟩

/-- Process 1 has received its proposal and is ready to read the register. -/
def ready : State sig :=
  { start with data := update start.data 1 (receive (start.data.proc 1) false) none }

/-- The stop itself replaces process 0's empty input slot with some false. -/
def halted : State sig := halt ready 0 (receive (ready.data.proc 0) false)

/-- The independently chosen later-input rule replaces false with true. -/
def delivered : State sig :=
  { halted with data := update halted.data 0 (receive (halted.data.proc 0) true) none }

end Example

open Example in
/-- From the initial state, both the stop and the later input change process 0.
Its task remains disabled while process 1 reads the empty register. -/
theorem changing_input_peer_access :
    InitialExecution algorithm start [.ordinary (SplitRegisterAgreement.init 1 false)] ready ∧
    algorithm.step ready (.stop 0) halted ∧
    algorithm.step halted (.ordinary (SplitRegisterAgreement.init 0 true)) delivered ∧
    (ready.data.proc 0).input = none ∧ (halted.data.proc 0).input = some false ∧
    (delivered.data.proc 0).input = some true ∧ ¬ tasks.Enabled (0 : Fin 2) delivered ∧
    ∃ t, algorithm.step delivered (.ordinary (SplitRegisterAgreement.read 1)) t ∧
      (t.data.proc 1).phase = .write ∧ (t.data.proc 0).input = some true := by
  have recv := SplitRegisterAgreement.init_step start.data 1 false
  refine ⟨⟨⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩,
    .cons ((live_step_iff rules handler (t := ready) rfl).2 ⟨rfl, recv⟩) (.nil _)⟩,
    ⟨_, rfl⟩, ⟨rfl, ?_⟩, rfl, rfl, rfl, ?_, ?_⟩
  · change afterStop handler halted.data (SplitRegisterAgreement.init 0 true) delivered.data
    exact ⟨Or.inr rfl, rfl, fun _ ne => Function.update_of_ne ne ..⟩
  · exact task_disabled rules handler tasks (fun _ h => h.1) rfl
  · have peer := SplitRegisterAgreement.read_step delivered.data 1 (by rfl)
    let t : State sig := ⟨SplitRegisterAgreement.update delivered.data 1
      (SplitRegisterAgreement.afterRead (delivered.data.proc 1) none) none,
      delivered.stopped⟩
    exact ⟨t, (live_step_iff rules handler (s := delivered) (t := t) rfl).2 ⟨rfl, peer⟩, rfl, rfl⟩

end DistributedAlgorithms.SharedMemory.StoppingFailures
