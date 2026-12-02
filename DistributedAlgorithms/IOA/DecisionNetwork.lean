import DistributedAlgorithms.IOA.TaskDeadlines
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod

/-! The process and FIFO product of Lynch Examples 8.1.1, 8.1.2 and 8.2.1.
A single transition updates precisely the participating product coordinates. -/
namespace DistributedAlgorithms.IOA.DecisionNetwork

variable (I V Y : Type)

/-- One channel for each ordered pair of distinct processes. -/
abbrev Channel := {p : I × I // p.1 ≠ p.2}

/-- Product of process vectors and directed FIFO queues. The first index of an
entry is the observing process, the second its source. -/
structure State where
  entry : I × I → Option V
  queue : Channel I → List V

/-- All process entries are absent and all channels are empty initially. -/
def empty : State I V := ⟨fun _ => none, fun _ => []⟩

inductive Action
  | init (i : I) (v : V)
  | send (e : Channel I) (v : V)
  | deliver (e : Channel I) (v : V)
  | decide (i : I) (y : Y)

abbrev Task := Channel I ⊕ (Channel I ⊕ I)

namespace Task
variable {I}
abbrev send (e : Channel I) : Task I := .inl e
abbrev deliver (e : Channel I) : Task I := .inr (.inl e)
abbrev decide (i : I) : Task I := .inr (.inr i)
end Task

variable {I V Y}
variable [DecidableEq I]

def State.write (s : State I V) (key : I × I) (v : V) : State I V :=
  { s with entry := Function.update s.entry key (some v) }

def State.enqueue (s : State I V) (e : Channel I) (v : V) : State I V :=
  { s with queue := Function.update s.queue e (s.queue e ++ [v]) }

def State.receive (s : State I V) (e : Channel I) (v : V) (tail : List V) : State I V :=
  { s.write (e.val.2, e.val.1) v with queue := Function.update s.queue e tail }

/-- Both init and delivery can overwrite a previously filled slot. Sending
reads the current own entry. Neither sending nor deciding consumes an entry. -/
inductive Step (f : (I → V) → Y) (s : State I V) : Action I V Y → State I V → Prop
  | init (i v) : Step f s (.init i v) (s.write (i,i) v)
  | send (e : Channel I) (v) (own : s.entry (e.val.1, e.val.1) = some v) :
      Step f s (.send e v) (s.enqueue e v)
  | deliver (e v tail) (head : s.queue e = v :: tail) :
      Step f s (.deliver e v) (s.receive e v tail)
  | decide (i) (x : I → V) (complete : ∀ j, s.entry (i,j) = some (x j)) :
      Step f s (.decide i (f x)) s

def automaton (f : (I → V) → Y) : Automaton (State I V) (Action I V Y) where
  role
    | .init .. => .input
    | _ => .output
  initial s := s = empty I V
  step := Step f
  initialized := ⟨_, rfl⟩
  step_labeled := by rintro s a t st; cases st <;> intro h <;> cases h
  input_enabled := by
    intro s a input
    cases a with
    | init i v => exact ⟨_, .init i v⟩
    | send | deliver | decide => contradiction

def owner : Action I V Y → Option (Task I)
  | .init .. => none
  | .send e _ => some (.send e)
  | .deliver e _ => some (.deliver e)
  | .decide i _ => some (.decide i)

/-- Inputs have no task. Each directed send, each FIFO head delivery and
each process decision has its own class, independent of the value carried. -/
def tasks [Fintype I] [Nonempty V] (f : (I → V) → Y) : TaskPartition (automaton f) where
  Task := Task I
  member c a := owner a = some c
  nonempty := by
    let v := Classical.choice ‹Nonempty V›
    rintro (e | e | i)
    · exact ⟨.send e v, rfl⟩
    · exact ⟨.deliver e v, rfl⟩
    · exact ⟨.decide i (f fun _ => v), rfl⟩
  covers := by
    intro a
    cases a <;> simp [LocallyControlled, automaton, owner]
  disjoint := fun ha hb => Option.some.inj (ha.symm.trans hb)

variable {f : (I → V) → Y}

instance [Fintype I] [Nonempty V] : Fintype (tasks f).Task := inferInstanceAs (Fintype (Task I))

def bounds (ℓ d : Duration) : Task I → Option Duration
  | .inl _ => some ℓ
  | .inr (.inl _) => some d
  | .inr (.inr _) => some ℓ

/-- Values may change, but a filled entry stays filled. -/
def Filled (s : State I V) (key : I × I) : Prop := ∃ v, s.entry key = some v

private theorem write_filled {s : State I V} {key key' : I × I} {v : V}
    (h : Filled s key) : Filled (s.write key' v) key := by
  by_cases eq : key = key'
  · subst key
    exact ⟨v, Function.update_self ..⟩
  · simpa [Filled, State.write, Function.update_of_ne eq] using h

theorem filled_step {s t : State I V} {a} (st : Step f s a t) {key} (h : Filled s key) :
    Filled t key := by
  cases st with
  | init => exact write_filled h
  | send => exact h
  | deliver => exact write_filled h
  | decide => exact h

/-- Sending starts a persistent disjunction. A later delivery on this FIFO
fills the receiver's slot even when it pops an older message. -/
def WaitingOrReceived (s : State I V) (e : Channel I) : Prop :=
  s.queue e ≠ [] ∨ Filled s (e.val.2, e.val.1)

theorem waitingOrReceived_step {s t : State I V} {a} (st : Step f s a t) {e}
    (h : WaitingOrReceived s e) : WaitingOrReceived t e := by
  rcases h with queued | filled
  · cases st with
    | init => exact Or.inl queued
    | decide => exact Or.inl queued
    | send e' v own =>
      by_cases eq : e = e'
      · subst e'
        exact Or.inl (by simp [State.enqueue])
      · exact Or.inl (by simpa [State.enqueue, Function.update_of_ne eq] using queued)
    | deliver e' v tail head =>
      by_cases eq : e = e'
      · subst e'
        exact Or.inr ⟨v, Function.update_self ..⟩
      · exact Or.inl (by simpa [State.receive, Function.update_of_ne eq] using queued)
  · exact Or.inr (filled_step st filled)

variable [Fintype I] [Nonempty V]

theorem send_enabled {s : State I V} {e : Channel I}
    (own : Filled s (e.val.1, e.val.1)) : (tasks f).Enabled (.send e) s := by
  obtain ⟨v,h⟩ := own
  exact ⟨.send e v, _, rfl, Step.send e v h⟩

theorem deliver_enabled {s : State I V} {e : Channel I}
    (queued : s.queue e ≠ []) : (tasks f).Enabled (.deliver e) s := by
  cases head : s.queue e with
  | nil => exact (queued head).elim
  | cons v tail => exact ⟨.deliver e v, _, rfl, Step.deliver e v tail head⟩

theorem decide_enabled {s : State I V} {i : I}
    (full : ∀ j, Filled s (i,j)) : (tasks f).Enabled (.decide i) s :=
  ⟨.decide i (f fun j => (full j).choose), _, rfl,
    Step.decide i (fun j => (full j).choose) (fun j => (full j).choose_spec)⟩

end DistributedAlgorithms.IOA.DecisionNetwork
