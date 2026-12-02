import DistributedAlgorithms.IOA.FamilyProduct
import Mathlib.Basic.Countable.Basic

/-! Task partitions for compatible products of I/O automata.
Lynch, *Distributed Algorithms*, pp. 202, 207–209 and Exercise 8.3. -/

namespace DistributedAlgorithms.IOA

def LocallyControlled (A : Automaton S Act) (a : Act) : Prop :=
  A.role a = .output ∨ A.role a = .internal

/-- The nonempty, disjoint task classes cover exactly the locally controlled actions. -/
structure TaskPartition (A : Automaton S Act) where
  Task : Type
  [countable : Countable Task]
  member : Task → Act → Prop
  nonempty : ∀ c, ∃ a, member c a
  covers : ∀ a, LocallyControlled A a ↔ ∃ c, member c a
  disjoint : ∀ {c d a}, member c a → member d a → c = d

attribute [instance] TaskPartition.countable

theorem TaskPartition.controlled {A : Automaton S Act} (P : TaskPartition A)
    {c a} (ha : P.member c a) : LocallyControlled A a :=
  (P.covers a).2 ⟨c, ha⟩

theorem TaskPartition.signature_of_member {A : Automaton S Act} (P : TaskPartition A)
    {c a} (ha : P.member c a) : signature A a = true := by
  rcases P.controlled ha with ho | hi <;> simp [signature, *]

/-- A task is enabled at a state if some action in the class has an outgoing step. -/
def TaskPartition.Enabled {A : Automaton S Act} (P : TaskPartition A) (c : P.Task) (s : S) : Prop :=
  ∃ a t, P.member c a ∧ A.step s a t

section Family

variable {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
variable (h : FamilyCompatible A)

include h in
private theorem other_role {i j : ι} (ne : i ≠ j) {a : Act}
    (ha : LocallyControlled (A i) a) : (A j).role a = .input ∨ (A j).role a = .absent := by
  have compat := h.pairwise i j ne a
  rcases ha with ho | hi
  · cases hj : (A j).role a <;> simp_all
  · exact Or.inr (compat.2.1 hi)

private theorem family_controlled_iff (a : Act) :
    LocallyControlled (familyProduct A h) a ↔ ∃ i, LocallyControlled (A i) a := by
  classical
  change (familyRole A a = .output ∨ familyRole A a = .internal) ↔ _
  simp only [LocallyControlled, exists_or]
  unfold familyRole
  split <;> rename_i ho
  · simp [ho]
  · split <;> rename_i hi
    · simp [hi]
    · split <;> simp [ho, hi]

/-- The product tasks are the union of the component classes. Unique control
keeps classes from different components disjoint. -/
def familyTaskPartition [Countable ι] (P : ∀ i, TaskPartition (A i)) :
    TaskPartition (familyProduct A h) where
  Task := (i : ι) × (P i).Task
  member c a := (P c.1).member c.2 a
  nonempty c := (P c.1).nonempty c.2
  covers a := by
    rw [family_controlled_iff h]
    constructor
    · rintro ⟨i, hi⟩
      obtain ⟨c, hc⟩ := ((P i).covers a).1 hi
      exact ⟨⟨i, c⟩, hc⟩
    · rintro ⟨⟨i, c⟩, hc⟩
      exact ⟨i, (P i).controlled hc⟩
  disjoint := by
    rintro ⟨i, c⟩ ⟨j, d⟩ a hc hd
    by_cases eq : i = j
    · subst j
      exact congrArg (Sigma.mk i) ((P i).disjoint hc hd)
    · have hj := (P j).controlled hd
      rcases other_role h eq ((P i).controlled hc) with hj' | hj' <;>
        simp [LocallyControlled, hj'] at hj

/-- Lift a particular step of the controlling component, preserving its
poststate. Other participants can take the action by input enabling. -/
theorem family_lift_controlled_step {s : (i : ι) → S i} {i a u}
    (owned : LocallyControlled (A i) a) (step : (A i).step (s i) a u) :
    ∃ t, (familyProduct A h).step s a t ∧ t i = u := by
  classical
  have present := (A i).step_labeled step
  have other (j : ι) (ne : i ≠ j) : ∃ v, Participates (A j) (s j) a v := by
    rcases other_role h ne owned with hj | hj
    · simpa [Participates, hj] using (A j).input_enabled (s j) a hj
    · exact ⟨s j, by simp [Participates, hj]⟩
  let t (j : ι) : S j := if eq : i = j then eq ▸ u else (other j eq).choose
  refine ⟨t, ⟨fun absent => present ((familyRole_absent_iff A a).1 absent i), ?_⟩, by simp [t]⟩
  intro j
  by_cases eq : i = j
  · subst j
    simpa [t, Participates, present] using step
  · simpa [t, eq] using (other j eq).choose_spec

/-- Exercise 8.3 for Theorem 8.4. Enabledness of an inherited task can be
tested at its owner's coordinate in any product state. -/
theorem family_task_enabled_iff [Countable ι] (P : ∀ i, TaskPartition (A i))
    (s : (i : ι) → S i) (i : ι) (c : (P i).Task) :
    (familyTaskPartition h P).Enabled ⟨i, c⟩ s ↔ (P i).Enabled c (s i) := by
  constructor
  · rintro ⟨a, t, ha, st⟩
    have owned := (P i).controlled ha
    have present : (A i).role a ≠ .absent := by rcases owned with ho | hi <;> simp [*]
    exact ⟨a, t i, ha, by simpa [Participates, present] using st.2 i⟩
  · rintro ⟨a, u, ha, st⟩
    obtain ⟨t, step, _⟩ := family_lift_controlled_step h ((P i).controlled ha) st
    exact ⟨a, t, ha, step⟩

end Family
end DistributedAlgorithms.IOA
