import DistributedAlgorithms.IOA
import DistributedAlgorithms.IOA.Word

/-! Stateful finite and infinite execution fragments of I/O automata. -/
namespace DistributedAlgorithms.IOA

/-- A starting state followed by an ordered word of (action, poststate) pairs. -/
structure Path (S Act : Type) where
  start : S
  events : Word (Act × S)

namespace Path

/-- State after the first n event positions, or the terminal state if the word
has already ended. Only a present event constitutes a transition. -/
def stateAt (r : Path S Act) : Nat → S
  | 0 => r.start
  | n+1 => match r.events.get? n with
    | some (_, t) => t
    | none => r.stateAt n

def Legal (r : Path S Act) (A : Automaton S Act) : Prop :=
  ∀ n a t, r.events.get? n = some (a,t) → A.step (r.stateAt n) a t

def IsExecution (r : Path S Act) (A : Automaton S Act) : Prop :=
  A.initial r.start ∧ r.Legal A

noncomputable def actions (r : Path S Act) : Word Act :=
  r.events.filterMap (fun e => some e.1)

noncomputable def observable (r : Path S Act) (A : Automaton S Act) : Word Act :=
  r.actions.filter (external A)

/-- Remove an absent event or retain both its action and its projected poststate. -/
def localEvent (B : Automaton T Act) (coord : S → T) (e : Act × S) : Option (Act × T) :=
  if signature B e.1 then some (e.1, coord e.2) else none

noncomputable def project (r : Path S Act) (B : Automaton T Act) (coord : S → T) : Path T Act :=
  ⟨coord r.start, r.events.filterMap (localEvent B coord)⟩

/-- Local boundary corresponding to the global boundary n. -/
def localCount (r : Path S Act) (B : Automaton T Act) : Nat → Nat :=
  Word.rank (fun n => (r.events.get? n).any (fun e => signature B e.1))

theorem count_localEvent (r : Path S Act) (B : Automaton T Act) (coord : S → T) :
    r.events.count (localEvent B coord) = r.localCount B := by
  unfold Word.count localCount
  congr 1
  funext n
  cases h : r.events.get? n with
  | none => rfl
  | some e => cases hs : signature B e.1 <;> simp [localEvent, hs]

/-- The kth local event has the exact label and coordinate poststate of its
source event. Its index counts only earlier occurrences in the signature. -/
theorem project_event_iff (r : Path S Act) (B : Automaton T Act) (coord : S → T)
    (k : Nat) (a : Act) (u : T) :
    (r.project B coord).events.get? k = some (a,u) ↔
      ∃ n t, r.events.get? n = some (a,t) ∧ signature B a = true ∧
        r.localCount B n = k ∧ coord t = u := by
  rw [project, Word.filterMap_get?_iff, count_localEvent]
  constructor
  · rintro ⟨n, hk, he⟩
    obtain ⟨⟨b,t⟩, ht, h⟩ := Option.bind_eq_some_iff.mp he
    by_cases hb : signature B b = true <;> simp [localEvent, hb] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨n, t, ht, hb, hk, rfl⟩
  · rintro ⟨n, t, ht, hb, hk, rfl⟩
    exact ⟨n, hk, by simp [ht, localEvent, hb]⟩

theorem project_actions (r : Path S Act) (B : Automaton T Act) (coord : S → T) :
    (r.project B coord).actions = r.actions.filter (signature B) := by
  unfold actions project Word.filter
  rw [Word.filterMap_filterMap, Word.filterMap_filterMap]
  congr 1
  funext e
  cases h : signature B e.1 <;> simp [localEvent, Option.guard, h]

section Projection

variable {A : Automaton S Act} {B : Automaton T Act} {r : Path S Act} {coord : S → T}
variable (legal : r.Legal A)
variable (participant : ∀ {s a t}, A.step s a t → Participates B (coord s) a (coord t))

include legal participant

/-- At every global boundary the local state at the retained-event count is
exactly the corresponding coordinate, including throughout silent intervals. -/
theorem project_stateAt (n : Nat) :
    (r.project B coord).stateAt (r.localCount B n) = coord (r.stateAt n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (r.project B coord).stateAt (r.localCount B n +
      (if (r.events.get? n).any (fun e => signature B e.1) then 1 else 0)) = _
    cases he : r.events.get? n with
    | none => simpa [he, stateAt] using ih
    | some e =>
      obtain ⟨a,t⟩ := e
      have step := participant (legal n a t he)
      by_cases ha : B.role a = .absent
      · have fixed : coord t = coord (r.stateAt n) := by simpa [Participates, ha] using step
        simpa [stateAt, he, signature, ha, fixed] using ih
      · have present : signature B a = true := by simp [signature, ha]
        have retained := (project_event_iff r B coord _ a _).2 ⟨n, t, he, present, rfl, rfl⟩
        simp [he, present, stateAt, retained]

theorem project_legal : (r.project B coord).Legal B := by
  intro k a u he
  obtain ⟨n, t, ht, ha, rfl, rfl⟩ := (project_event_iff ..).mp he
  rw [project_stateAt legal participant]
  have present : B.role a ≠ .absent := by simpa [signature] using ha
  simpa [Participates, present] using participant (legal n a t ht)

/-- A silent suffix gives a genuinely finite projected path. Its terminal state
is the component coordinate at every global boundary throughout that suffix. -/
theorem project_terminal (n : Nat)
    (quiet : ∀ m, n ≤ m → ∀ a t, r.events.get? m = some (a,t) → signature B a = false) :
    ∃ xs : List (Act × T), xs.length = r.localCount B n ∧
      (r.project B coord).events = Word.ofList xs ∧
      ∀ m, n ≤ m → coord (r.stateAt m) = (r.project B coord).stateAt xs.length := by
  have tail m (hm : n ≤ m) : (r.events.get? m).bind (localEvent B coord) = none := by
    cases he : r.events.get? m with
    | none => rfl
    | some e => simp [localEvent, quiet m hm e.1 e.2 he]
  obtain ⟨xs, len, eq⟩ := Word.filterMap_finite_of_tail _ _ n tail
  rw [count_localEvent] at len
  refine ⟨xs, len, eq, ?_⟩
  intro m hm
  have counts : r.events.count (localEvent B coord) m = r.events.count (localEvent B coord) n := by
    induction hm with
    | refl => rfl
    | step h ih => simp [Word.count_succ, tail _ h, ih]
  rw [count_localEvent] at counts
  rw [← project_stateAt legal participant m, len, counts]

end Projection

def ofList (s : S) (xs : List (Act × S)) : Path S Act := ⟨s, Word.ofList xs⟩

theorem stateAt_cons (s : S) (a : Act) (t : S) (xs : List (Act × S)) (n) :
    (ofList s ((a,t)::xs)).stateAt (n+1) = (ofList t xs).stateAt n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (match xs[n]? with
      | some (_,u) => u
      | none => (ofList s ((a,t)::xs)).stateAt (n+1)) = _
    rw [ih]
    rfl

/-- Forgetting the intermediate states of a finite path gives the
endpoint-based execution on the same labels. -/
theorem toExecution {r : Path S Act} {A : Automaton S Act} (legal : r.Legal A)
    {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    Execution A r.start (xs.map Prod.fst) (r.stateAt xs.length) := by
  obtain ⟨s, events⟩ := r
  cases finite
  change Legal (ofList s xs) A at legal
  change Execution A s _ ((ofList s xs).stateAt xs.length)
  induction xs generalizing s with
  | nil => exact .nil _
  | cons e xs ih =>
    obtain ⟨a,t⟩ := e
    rw [List.length_cons, stateAt_cons]
    apply Execution.cons (legal 0 a t rfl)
    apply ih
    intro n b u hu
    rw [← stateAt_cons s a t]
    exact legal (n+1) b u hu

theorem actions_of_finite (r : Path S Act) {xs : List (Act × S)}
    (h : r.events = Word.ofList xs) : r.actions = Word.ofList (xs.map Prod.fst) := by
  simp [actions, h, List.filterMap_eq_map']

theorem observable_of_finite (r : Path S Act) (A : Automaton S Act) {xs : List (Act × S)}
    (h : r.events = Word.ofList xs) : r.observable A = Word.ofList (trace A (xs.map Prod.fst)) := by
  rw [observable, actions_of_finite r h, Word.filter_ofList]
  rfl

/-- Erasing internal actions commutes with projection when global visibility
intersected with the local signature is precisely local visibility. -/
theorem project_observable (r : Path S Act) (A : Automaton S Act) (B : Automaton T Act)
    (coord : S → T) (law : ∀ a, (external A a && signature B a) = external B a) :
    (r.observable A).filter (signature B) = (r.project B coord).observable B := by
  unfold observable
  rw [project_actions, Word.filter_filter, Word.filter_filter]
  congr 1
  funext a
  rw [law]
  cases h : B.role a <;> simp [signature, external, h]

theorem observable_filter_eq (r : Path S Act) (A : Automaton S Act) (B : Automaton T Act)
    (law : ∀ a, (external A a && signature B a) = external B a) :
    (r.observable A).filter (signature B) = (r.observable A).filter (external B) := by
  unfold observable
  rw [Word.filter_filter, Word.filter_filter]
  congr 1
  funext a
  rw [← law a]
  cases external A a <;> rfl

end Path

/-- An external trace is the observable word of one initialized execution. -/
def IsTrace (A : Automaton S Act) (w : Word Act) : Prop :=
  ∃ r : Path S Act, r.IsExecution A ∧ r.observable A = w

end DistributedAlgorithms.IOA
