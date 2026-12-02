import DistributedAlgorithms.IOA.Projection
import DistributedAlgorithms.IOA.TaskPartition

/-! Fair executions and traces of compatible products.
Lynch, *Distributed Algorithms*, §8.3, Theorem 8.4 (pp. 212–214). -/

namespace DistributedAlgorithms.IOA

/-- There is a witness at or after every natural-number boundary. -/
def UnboundedlyOften (p : Nat → Prop) : Prop := ∀ n, ∃ m, n ≤ m ∧ p m

namespace Path

variable {A : Automaton S Act} (r : Path S Act) (P : TaskPartition A)

/-- An occurrence uses a present event of this path whose action belongs to the task. -/
def TaskOccurs (c : P.Task) (n : Nat) : Prop :=
  ∃ a t, r.events.get? n = some (a, t) ∧ P.member c a

/-- On the clock of this path, each task acts unboundedly often or is disabled
unboundedly often. After a finite word ends, `stateAt` repeats the terminal state. -/
def Fair : Prop :=
  ∀ c, UnboundedlyOften (r.TaskOccurs P c) ∨ UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n))

def IsFairExecution : Prop := r.IsExecution A ∧ r.Fair P

private theorem stateAt_of_end {n m : Nat} (stop : r.events.get? n = none) (le : n ≤ m) :
    r.stateAt m = r.stateAt n := by
  induction le with
  | refl => rfl
  | step h ih => simp [stateAt, r.events.none_of_le stop h, ih]

/-- Finite fairness is exactly disablement of every task at the final state. -/
theorem fair_iff_of_finite {xs : List (Act × S)} (finite : r.events = Word.ofList xs) :
    r.Fair P ↔ ∀ c, ¬ P.Enabled c (r.stateAt xs.length) := by
  have stop : r.events.get? xs.length = none := by simp [finite, Word.ofList]
  constructor
  · intro fair c
    rcases fair c with acts | disabled
    · obtain ⟨m, le, a, t, he, _⟩ := acts xs.length
      rw [r.events.none_of_le stop le] at he
      contradiction
    · obtain ⟨m, le, off⟩ := disabled xs.length
      rwa [r.stateAt_of_end stop le] at off
  · intro terminal c
    right
    intro n
    refine ⟨max n xs.length, Nat.le_max_left .., ?_⟩
    change ¬ P.Enabled c (r.stateAt (max n xs.length))
    rw [r.stateAt_of_end stop (Nat.le_max_right n xs.length)]
    exact terminal c

/-- On an infinite word every position is real. Only the labels of its events
and the states at its boundaries enter the usual infinite fairness condition. -/
theorem fair_iff_of_infinite {v : Nat → Act × S} (infinite : r.events = Word.ofStream v) :
    r.Fair P ↔ ∀ c, UnboundedlyOften (fun n => P.member c (v n).1) ∨
      UnboundedlyOften (fun n => ¬ P.Enabled c (r.stateAt n)) := by
  have occurs (c : P.Task) (n : Nat) : r.TaskOccurs P c n ↔ P.member c (v n).1 := by
    cases he : v n with
    | mk a t => simp [TaskOccurs, infinite, Word.ofStream, he]
  simp only [Fair, UnboundedlyOften, occurs]

end Path

/-- A fair trace is the observable word of some initialized fair execution. -/
def IsFairTrace {A : Automaton S Act} (P : TaskPartition A) (w : Word Act) : Prop :=
  ∃ r : Path S Act, r.IsFairExecution P ∧ r.observable A = w

section Family

variable {ι Act : Type} [Countable ι] {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
variable (h : FamilyCompatible A) (P : ∀ i, TaskPartition (A i)) (r : Path ((i : ι) → S i) Act)

omit [Countable ι] in
/-- Once the retained-event count attains its maximum, all later events are
silent for this component. This includes a component with no retained events. -/
private theorem quiet_of_bounded_count (i : ι) {bound : Nat}
    (bounded : ∀ n, r.localCount (A i) n ≤ bound) :
    ∃ n, ∀ m, n ≤ m → ∀ a t, r.events.get? m = some (a, t) → signature (A i) a = false := by
  classical
  let count := r.localCount (A i)
  let reached := fun k => ∃ n, count n = k
  obtain ⟨n, hn⟩ := Nat.findGreatest_spec (P := reached) (bounded 0) ⟨0, rfl⟩
  have largest (m : Nat) : count m ≤ count n := by
    rw [hn]
    exact Nat.le_findGreatest (P := reached) (bounded m) ⟨m, rfl⟩
  refine ⟨n, ?_⟩
  intro m le a t he
  cases ha : signature (A i) a with
  | false => rfl
  | true =>
    have mono : count n ≤ count m := Word.rank_mono _ le
    have inc : count (m+1) = count m + 1 := by
      simp [count, Path.localCount, Word.rank, he, ha]
    have := largest (m+1)
    omega

/-- With bounded count the projection is a finite word, and every local task
is disabled at its exact terminal boundary, even for an infinite product execution. -/
theorem family_fair_projection_of_bounded_count (run : r.IsFairExecution (familyTaskPartition h P))
    (i : ι) {bound : Nat} (bounded : ∀ n, r.localCount (A i) n ≤ bound) :
    ∃ xs : List (Act × S i), (r.project (A i) (fun s => s i)).events = Word.ofList xs ∧
      ∀ c, ¬ (P i).Enabled c ((r.project (A i) (fun s => s i)).stateAt xs.length) := by
  obtain ⟨n, quiet⟩ := quiet_of_bounded_count r i bounded
  obtain ⟨xs, _, events, terminal⟩ := Path.project_terminal run.1.2 (fun st => st.2 i) n quiet
  refine ⟨xs, events, ?_⟩
  intro c
  rcases run.2 ⟨i, c⟩ with acts | disabled
  · obtain ⟨m, le, a, t, he, member⟩ := acts n
    have sig := (P i).signature_of_member member
    rw [quiet m le a t he] at sig
    contradiction
  · obtain ⟨m, le, off⟩ := disabled n
    rw [← terminal m le]
    exact fun on => off ((family_task_enabled_iff h P _ i c).2 on)

/-- Theorem 8.4, execution clause. The projection retains initialization,
legality and fairness with respect to the component's own task partition. -/
theorem family_fair_execution_projection (run : r.IsFairExecution (familyTaskPartition h P))
    (i : ι) : (r.project (A i) (fun s => s i)).IsFairExecution (P i) := by
  refine ⟨family_execution_projection h r run.1 i, ?_⟩
  by_cases bounded : ∃ bound, ∀ n, r.localCount (A i) n ≤ bound
  · obtain ⟨_, bound⟩ := bounded
    obtain ⟨xs, events, terminal⟩ := family_fair_projection_of_bounded_count h P r run i bound
    exact (Path.fair_iff_of_finite _ _ events).2 terminal
  · have transfer {p q : Nat → Prop} (often : UnboundedlyOften p)
        (atCount : ∀ m, p m → q (r.localCount (A i) m)) : UnboundedlyOften q := by
      intro k
      have reaches : ∃ n, k ≤ r.localCount (A i) n := by
        by_contra! below
        exact bounded ⟨k, fun n => Nat.le_of_lt (below n)⟩
      obtain ⟨n, hn⟩ := reaches
      obtain ⟨m, le, hm⟩ := often n
      exact ⟨_, Nat.le_trans hn (Word.rank_mono _ le), atCount m hm⟩
    intro c
    rcases run.2 ⟨i, c⟩ with acts | disabled
    · left
      apply transfer acts
      rintro m ⟨a, t, he, member⟩
      exact ⟨a, t i, (r.project_event_iff ..).2
        ⟨m, t, he, (P i).signature_of_member member, rfl, rfl⟩, member⟩
    · right
      apply transfer disabled
      intro m off
      rw [Path.project_stateAt run.1.2 (fun st => st.2 i)]
      exact fun on => off ((family_task_enabled_iff h P _ i c).2 on)

/-- Theorem 8.4, trace clause. Project the fair execution witnessing the word
and use the observable-word equality from Theorem 8.1. -/
theorem family_fair_trace_projection {w : Word Act} (hw : IsFairTrace (familyTaskPartition h P) w)
    (i : ι) : IsFairTrace (P i) (w.filter (signature (A i))) := by
  obtain ⟨r, run, rfl⟩ := hw
  exact ⟨_, family_fair_execution_projection h P r run i, (family_observable_projection h r i).symm⟩

end Family
end DistributedAlgorithms.IOA
