import DistributedAlgorithms.IOA.GeneralTimedAdmissible

/-! Composition and projection for arbitrary finite compatible families of
general timed automata, following Lynch, *Distributed Algorithms*, §23.2.

We define the dependent product of a finite pairwise-compatible indexed family of
general timed automata reusing `GeneralTimed` semantics, prove finite execution and
observation projection, construct the actual projected `InfiniteRun` for every component
of an admissible product run together with a strong index/state/time certificate, and
prove exact canonical unit-interval trace correspondence with
`GeneralTimedAdmissible.runUnitTrace` and `GeneralTimedAdmissible.projectUnitTrace`. -/

namespace DistributedAlgorithms.IOA.GeneralTimedFamily

open Classical

/-! ### Compatible Finite Indexed Families and Product Automaton -/

/-- A finite indexed family of general timed automata whose distinct components
satisfy `GeneralTimed.Compatible` (disjoint outputs and private internal actions). -/
structure FamilyCompatible {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) : Prop where
  finite : ∃ indices : List ι, ∀ i : ι, i ∈ indices
  pairwise : ∀ i j, i ≠ j → GeneralTimed.Compatible (A i) (A j)

/-- Every action belongs to the signatures of only finitely many components. -/
theorem FamilyCompatible.finite_participation {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (a : Act) :
    ∃ participants : List ι, ∀ i, i ∈ participants ↔ (A i).role a ≠ .absent := by
  obtain ⟨indices, hindices⟩ := compat.finite
  refine ⟨indices.filter fun i => decide ((A i).role a ≠ .absent), ?_⟩
  intro i
  rw [List.mem_filter]
  simp [hindices i]

/-- Inherited role of an action in the family product: output takes precedence, then
private internal, then input, otherwise absent. -/
noncomputable def familyRole {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) (a : Act) : Role :=
  if ∃ i, (A i).role a = .output then .output
  else if ∃ i, (A i).role a = .internal then .internal
  else if ∃ i, (A i).role a = .input then .input
  else .absent

theorem familyRole_absent_iff {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act) (a : Act) :
    familyRole A a = .absent ↔ ∀ i, (A i).role a = .absent := by
  unfold familyRole
  by_cases out : ∃ i, (A i).role a = .output
  · rw [ite_eq_left out]
    obtain ⟨i, hi⟩ := out
    constructor
    · intro h
      cases h
    · intro h
      have habs := h i
      rw [hi] at habs
      cases habs
  · by_cases priv : ∃ i, (A i).role a = .internal
    · rw [ite_eq_right out, ite_eq_left priv]
      obtain ⟨i, hi⟩ := priv
      constructor
      · intro h
        cases h
      · intro h
        have habs := h i
        rw [hi] at habs
        cases habs
    · by_cases inp : ∃ i, (A i).role a = .input
      · rw [ite_eq_right out, ite_eq_right priv, ite_eq_left inp]
        obtain ⟨i, hi⟩ := inp
        constructor
        · intro h
          cases h
        · intro h
          have habs := h i
          rw [hi] at habs
          cases habs
      · rw [ite_eq_right out, ite_eq_right priv, ite_eq_right inp]
        simp only [true_iff]
        intro i
        cases hr : (A i).role a with
        | input => exact (inp ⟨i, hr⟩).elim
        | output => exact (out ⟨i, hr⟩).elim
        | internal => exact (priv ⟨i, hr⟩).elim
        | absent => rfl

/-- The product role of an action seen from any component containing it in its signature.
Pairwise compatibility rules out mixing internal and visible roles. -/
theorem familyRole_of_participant {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (a : Act) :
    match (A i).role a with
    | .input => familyRole A a = .input ∨ familyRole A a = .output
    | .output => familyRole A a = .output
    | .internal => familyRole A a = .internal
    | .absent => True := by
  cases hi : (A i).role a with
  | absent => trivial
  | output =>
    unfold familyRole
    exact ite_eq_left ⟨i, hi⟩
  | input =>
    have priv : ¬ ∃ j, (A j).role a = .internal := by
      rintro ⟨j, hj⟩
      by_cases e : i = j
      · subst j
        rw [hi] at hj
        cases hj
      · have habs := (compat.pairwise i j e a).2.2 hj
        rw [hi] at habs
        cases habs
    unfold familyRole
    by_cases out : ∃ j, (A j).role a = .output
    · right
      exact ite_eq_left out
    · left
      rw [ite_eq_right out, ite_eq_right priv, ite_eq_left ⟨i, hi⟩]
  | internal =>
    have out : ¬ ∃ j, (A j).role a = .output := by
      rintro ⟨j, hj⟩
      by_cases e : i = j
      · subst j
        rw [hi] at hj
        cases hj
      · have habs := (compat.pairwise i j e a).2.1 hi
        rw [hj] at habs
        cases habs
    unfold familyRole
    rw [ite_eq_right out, ite_eq_left ⟨i, hi⟩]

/-- Dependent product of a finite compatible family of general timed automata.
Present discrete actions are taken simultaneously by all participating coordinates while
absent coordinates stutter. Every positive delay is taken simultaneously by all components.
Positivity also applies when the family is empty. -/
noncomputable def product {ι Act : Type} {S : ι → Type}
    (A : (i : ι) → GeneralTimed.Automaton (S i) Act)
    (_compat : FamilyCompatible A) :
    GeneralTimed.Automaton ((i : ι) → S i) Act where
  role a := familyRole A a
  initial s := ∀ i, (A i).initial (s i)
  initialized :=
    ⟨fun i => Classical.choose (A i).initialized,
     fun i => Classical.choose_spec (A i).initialized⟩
  discrete s a t :=
    familyRole A a ≠ .absent ∧
      ∀ i, GeneralTimed.Participates (A i) (s i) a (t i)
  discrete_labeled h := h.1
  delay s d t := 0 < d ∧ ∀ i, (A i).delay (s i) d (t i)
  delay_pos := And.left
  delay_add h₁ h₂ := ⟨add_pos h₁.1 h₂.1, fun i => (A i).delay_add (h₁.2 i) (h₂.2 i)⟩
  delay_split h pos lt := by
    refine ⟨fun i => Classical.choose ((A i).delay_split (h.2 i) pos lt),
      ⟨pos, ?_⟩, ⟨sub_pos.mpr lt, ?_⟩⟩
    · intro i
      exact (Classical.choose_spec ((A i).delay_split (h.2 i) pos lt)).1
    · intro i
      exact (Classical.choose_spec ((A i).delay_split (h.2 i) pos lt)).2

theorem product_step_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A)
    {s t : (i : ι) → S i} (event : GeneralTimed.Event Act) :
    GeneralTimed.Step (product A compat) s event t ↔
      (match event with
        | .act a => familyRole A a ≠ .absent
        | .wait d => 0 < d) ∧
        ∀ i, GeneralTimed.AlignedStep (A i) (s i) event (t i) := by
  cases event <;> rfl

/-! ### Finite Execution Projection and Local-Global Visibility -/

/-- Finite execution projection onto component `i`, retaining all waits and all discrete
actions in `(A i)`'s signature. -/
theorem project_execution {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι)
    {s t : (j : ι) → S j} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.Execution (product A compat) s events t) :
    GeneralTimed.Execution (A i) (s i) (GeneralTimed.project (A i) events) (t i) := by
  induction run with
  | nil => exact .nil _
  | @cons s mid _ event _ step _ ih =>
    have h := ((product_step_iff compat event).mp step).2 i
    cases event with
    | wait _ => exact .cons h ih
    | act a =>
      by_cases ha : (A i).role a = .absent
      · have eq : mid i = s i := by
          simpa [GeneralTimed.AlignedStep, GeneralTimed.Participates, ha] using h
        simpa [GeneralTimed.project, ha, eq] using ih
      · have localStep : (A i).discrete (s i) a (mid i) := by
          simpa [GeneralTimed.AlignedStep, GeneralTimed.Participates, ha] using h
        simpa [GeneralTimed.project, ha] using
          (GeneralTimed.Execution.cons (event := .act a) localStep ih)

/-- Finite run projection onto component `i`. -/
theorem project_finiteRun {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι)
    {s t : (j : ι) → S j} {events : List (GeneralTimed.Event Act)}
    (run : GeneralTimed.FiniteRun (product A compat) s events t) :
    GeneralTimed.FiniteRun (A i) (s i) (GeneralTimed.project (A i) events) (t i) :=
  ⟨run.1 i, project_execution compat i run.2⟩

/-- An action is locally visible in component `i` iff it is globally visible in the
compatible product and belongs to component `i`'s signature. -/
theorem visible_component_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (a : Act) :
    GeneralTimed.visible (A i).role a = true ↔
      GeneralTimed.visible (familyRole A) a = true ∧ (A i).role a ≠ .absent := by
  have hrole := familyRole_of_participant compat i a
  cases hi : (A i).role a with
  | absent =>
    simp [GeneralTimed.visible, hi]
  | internal =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | output =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | input =>
    rw [hi] at hrole
    rcases hrole with hfam | hfam <;> simp [GeneralTimed.visible, hi, hfam]

theorem visible_component_eq_and {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (a : Act) :
    GeneralTimed.visible (A i).role a =
      (GeneralTimed.visible (familyRole A) a && ((A i).role a != .absent)) := by
  have hrole := familyRole_of_participant compat i a
  cases hi : (A i).role a with
  | absent =>
    simp [GeneralTimed.visible, hi]
  | internal =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | output =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | input =>
    rw [hi] at hrole
    rcases hrole with hfam | hfam <;> simp [GeneralTimed.visible, hi, hfam]

theorem visible_component_eq_of_present {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) {a : Act}
    (hp : (A i).role a ≠ .absent) :
    GeneralTimed.visible (A i).role a = GeneralTimed.visible (familyRole A) a := by
  have hrole := familyRole_of_participant compat i a
  cases hi : (A i).role a with
  | absent => exact (hp hi).elim
  | internal =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | output =>
    rw [hi] at hrole
    simp [GeneralTimed.visible, hi, hrole]
  | input =>
    rw [hi] at hrole
    rcases hrole with hfam | hfam <;> simp [GeneralTimed.visible, hi, hfam]

/-- Local visible occurrences along an event list equal the global visible occurrences
filtered to labels in component `i`'s signature, with the same final time. -/
theorem observe_component_eq_filter_present {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe (A i).role now events =
      ((GeneralTimed.observe (familyRole A) now events).1.filter
          (fun entry => (A i).role entry.1 != .absent),
        (GeneralTimed.observe (familyRole A) now events).2) := by
  induction events generalizing now with
  | nil => rfl
  | cons ev tail ih =>
    cases ev with
    | wait d =>
      exact ih (now + d)
    | act a =>
      have hrest := ih now
      have hfst : (GeneralTimed.observe (A i).role now tail).1 =
          (GeneralTimed.observe (familyRole A) now tail).1.filter
            (fun entry => (A i).role entry.1 != .absent) :=
        congrArg Prod.fst hrest
      have hsnd : (GeneralTimed.observe (A i).role now tail).2 =
          (GeneralTimed.observe (familyRole A) now tail).2 :=
        by
          have h := congrArg Prod.snd hrest
          exact h
      cases hfam : GeneralTimed.visible (familyRole A) a with
      | false =>
        have hloc := visible_component_eq_and compat i a
        rw [hfam, Bool.false_and] at hloc
        simp [GeneralTimed.observe, hloc, hfam, hfst, hsnd]
      | true =>
        have hloc := visible_component_eq_and compat i a
        rw [hfam, Bool.true_and] at hloc
        cases hpres : ((A i).role a != .absent) with
        | false =>
          rw [hpres] at hloc
          simp [GeneralTimed.observe, hloc, hfam, hpres, hfst, hsnd]
        | true =>
          rw [hpres] at hloc
          simp [GeneralTimed.observe, hloc, hfam, hpres, hfst, hsnd]

theorem observe_project_eq_filter_present {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe (A i).role now (GeneralTimed.project (A i) events) =
      ((GeneralTimed.observe (familyRole A) now events).1.filter
          (fun entry => (A i).role entry.1 != .absent),
        (GeneralTimed.observe (familyRole A) now events).2) := by
  rw [GeneralTimed.observe_project]
  exact observe_component_eq_filter_present compat i now events

theorem observe_component_eq_projectObservation {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe (A i).role now events =
      GeneralTimedTrace.projectObservation (A i)
        (GeneralTimed.observe (familyRole A) now events) := by
  induction events generalizing now with
  | nil => rfl
  | cons ev tail ih =>
    cases ev with
    | wait d =>
      exact ih (now + d)
    | act a =>
      have hrest := ih now
      have hfst : (GeneralTimed.observe (A i).role now tail).1 =
          GeneralTimedTrace.projectTimedTrace (A i).role
            (GeneralTimed.observe (familyRole A) now tail).1 :=
        congrArg Prod.fst hrest
      have hsnd : (GeneralTimed.observe (A i).role now tail).2 =
          (GeneralTimed.observe (familyRole A) now tail).2 :=
        by
          have h := congrArg Prod.snd hrest
          exact h
      cases hfam : GeneralTimed.visible (familyRole A) a with
      | false =>
        have hloc := visible_component_eq_and compat i a
        rw [hfam, Bool.false_and] at hloc
        simp [GeneralTimed.observe, GeneralTimedTrace.projectObservation,
          hloc, hfam, hfst, hsnd]
      | true =>
        cases hloc : GeneralTimed.visible (A i).role a with
        | false =>
          simp [GeneralTimed.observe, GeneralTimedTrace.projectObservation,
            GeneralTimedTrace.projectTimedTrace, hloc, hfam, hfst, hsnd]
        | true =>
          simp [GeneralTimed.observe, GeneralTimedTrace.projectObservation,
            GeneralTimedTrace.projectTimedTrace, hloc, hfam, hfst, hsnd]

theorem observe_project_eq_projectObservation {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι) (now : Real)
    (events : List (GeneralTimed.Event Act)) :
    GeneralTimed.observe (A i).role now (GeneralTimed.project (A i) events) =
      GeneralTimedTrace.projectObservation (A i)
        (GeneralTimed.observe (familyRole A) now events) := by
  rw [GeneralTimed.observe_project]
  exact observe_component_eq_projectObservation compat i now events

/-! ### Admissible Infinite Run Projection and Structural Certificate -/

private theorem not_labelPresent_iff {S Act : Type} {A : GeneralTimed.Automaton S Act}
    {e : GeneralTimed.Event Act} :
    ¬ GeneralTimed.LabelPresent A.role e ↔ ∃ a, e = .act a ∧ A.role a = .absent := by
  cases e with
  | wait _ =>
    constructor
    · intro h
      exact (h trivial).elim
    · rintro ⟨_, h, _⟩
      cases h
  | act a =>
    constructor
    · intro h
      exact ⟨a, rfl, Classical.byContradiction h⟩
    · rintro ⟨b, hb, habs⟩ h
      cases hb
      exact h habs

theorem dropped_state_eq {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {k : Nat}
    (hdrop : ¬ GeneralTimed.LabelPresent (A i).role (r.event k)) :
    r.state (k + 1) i = r.state k i := by
  obtain ⟨a, hev, habs⟩ := not_labelPresent_iff.mp hdrop
  have hstep := ((product_step_iff compat (r.event k)).mp (r.step k)).2 i
  rw [hev] at hstep
  simpa [GeneralTimed.AlignedStep, GeneralTimed.Participates, habs] using hstep

theorem dropped_duration_zero {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {k : Nat}
    (hdrop : ¬ GeneralTimed.LabelPresent (A i).role (r.event k)) :
    (r.event k).duration = 0 := by
  obtain ⟨a, hev, _⟩ := not_labelPresent_iff.mp hdrop
  rw [hev]
  rfl

theorem dropped_elapsed_eq {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {k : Nat}
    (hdrop : ¬ GeneralTimed.LabelPresent (A i).role (r.event k)) :
    GeneralTimed.elapsed r.event (k + 1) = GeneralTimed.elapsed r.event k := by
  have hdur := dropped_duration_zero r i hdrop
  simp [GeneralTimed.elapsed, hdur]

theorem retained_step {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {k : Nat}
    (hret : GeneralTimed.LabelPresent (A i).role (r.event k)) :
    GeneralTimed.Step (A i) (r.state k i) (r.event k) (r.state (k + 1) i) := by
  have hstep := ((product_step_iff compat (r.event k)).mp (r.step k)).2 i
  cases hev : r.event k with
  | wait _ =>
    rw [hev] at hstep
    exact hstep
  | act a =>
    rw [hev] at hstep hret
    have ha : (A i).role a ≠ .absent := hret
    simpa [GeneralTimed.Step, GeneralTimed.AlignedStep, GeneralTimed.Participates, ha]
      using hstep

private theorem dropped_interval_state_add {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) (m d : Nat)
    (hdrop : ∀ j, m ≤ j → j < m + d →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    r.state (m + d) i = r.state m i := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : r.state (m + d + 1) i = r.state (m + d) i :=
      dropped_state_eq r i (hdrop (m + d) (by omega) (by omega))
    have hprev : r.state (m + d) i = r.state m i :=
      ih fun j hmj hj => hdrop j hmj (by omega)
    rw [show m + (d + 1) = m + d + 1 by omega, hstep, hprev]

private theorem dropped_interval_state {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {m n : Nat}
    (hmn : m ≤ n)
    (hdrop : ∀ j, m ≤ j → j < n →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    r.state n i = r.state m i := by
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [← hadd]
  exact dropped_interval_state_add r i m (n - m)
    (fun j hmj hj => hdrop j hmj (by omega))

private theorem dropped_interval_elapsed_add {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) (m d : Nat)
    (hdrop : ∀ j, m ≤ j → j < m + d →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    GeneralTimed.elapsed r.event (m + d) = GeneralTimed.elapsed r.event m := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep :
        GeneralTimed.elapsed r.event (m + d + 1) = GeneralTimed.elapsed r.event (m + d) :=
      dropped_elapsed_eq r i (hdrop (m + d) (by omega) (by omega))
    have hprev : GeneralTimed.elapsed r.event (m + d) = GeneralTimed.elapsed r.event m :=
      ih fun j hmj hj => hdrop j hmj (by omega)
    rw [show m + (d + 1) = m + d + 1 by omega, hstep, hprev]

private theorem dropped_interval_elapsed {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι) {m n : Nat}
    (hmn : m ≤ n)
    (hdrop : ∀ j, m ≤ j → j < n →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    GeneralTimed.elapsed r.event n = GeneralTimed.elapsed r.event m := by
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [← hadd]
  exact dropped_interval_elapsed_add r i m (n - m)
    (fun j hmj hj => hdrop j hmj (by omega))

/-- Admissibility guarantees that retained positions (waits or discrete labels present in
component `i`) occur cofinally, without assuming infinitely many visible actions. -/
theorem exists_retained_ge {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) :
    ∃ j, m ≤ j ∧ GeneralTimed.LabelPresent (A i).role (r.event j) := by
  apply Classical.byContradiction
  intro hno
  have hdrop : ∀ j, m ≤ j → ¬ GeneralTimed.LabelPresent (A i).role (r.event j) := by
    intro j hmj hret
    exact hno ⟨j, hmj, hret⟩
  obtain ⟨k, hk⟩ := hr (GeneralTimed.elapsed r.event m)
  cases Nat.le_total k m with
  | inl hkm =>
    have hle : GeneralTimed.elapsed r.event k ≤ GeneralTimed.elapsed r.event m :=
      r.elapsed_mono hkm
    linarith
  | inr hmk =>
    have heq : GeneralTimed.elapsed r.event k = GeneralTimed.elapsed r.event m :=
      dropped_interval_elapsed r i hmk (fun j hmj _ => hdrop j hmj)
    linarith

private noncomputable def nextRetained {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) : Nat :=
  Nat.find (exists_retained_ge r hr i m)

private theorem nextRetained_ge {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) :
    m ≤ nextRetained r hr i m :=
  (Nat.find_spec (exists_retained_ge r hr i m)).1

private theorem nextRetained_present {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) :
    GeneralTimed.LabelPresent (A i).role (r.event (nextRetained r hr i m)) :=
  (Nat.find_spec (exists_retained_ge r hr i m)).2

private theorem nextRetained_min {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) {j : Nat}
    (hmj : m ≤ j) (hlt : j < nextRetained r hr i m) :
    ¬ GeneralTimed.LabelPresent (A i).role (r.event j) := by
  intro hret
  exact Nat.find_min (exists_retained_ge r hr i m) hlt ⟨hmj, hret⟩

private theorem nextRetained_le {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (m : Nat) {j : Nat}
    (hmj : m ≤ j) (hret : GeneralTimed.LabelPresent (A i).role (r.event j)) :
    nextRetained r hr i m ≤ j :=
  Nat.find_min' (exists_retained_ge r hr i m) ⟨hmj, hret⟩

/-- Cursor pointing to the first unconsumed product-run index prior to the `n`-th
retained step of component `i`. -/
noncomputable def retainedCursor {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) : Nat → Nat
  | 0 => 0
  | n + 1 => nextRetained r hr i (retainedCursor r hr i n) + 1

/-- Index in the product run of the `n`-th retained step of component `i`. -/
noncomputable def retainedIndex {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) : Nat :=
  nextRetained r hr i (retainedCursor r hr i n)

private theorem retainedCursor_zero {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible) (i : ι) :
    retainedCursor r hr i 0 = 0 := rfl

private theorem retainedCursor_succ {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    retainedCursor r hr i (n + 1) = retainedIndex r hr i n + 1 := rfl

private theorem retainedCursor_le_retainedIndex {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    retainedCursor r hr i n ≤ retainedIndex r hr i n :=
  nextRetained_ge r hr i (retainedCursor r hr i n)

theorem retainedIndex_present {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    GeneralTimed.LabelPresent (A i).role (r.event (retainedIndex r hr i n)) :=
  nextRetained_present r hr i (retainedCursor r hr i n)

private theorem retainedIndex_lt_succ {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    retainedIndex r hr i n < retainedIndex r hr i (n + 1) := by
  have hge : retainedIndex r hr i n + 1 ≤ retainedIndex r hr i (n + 1) :=
    retainedCursor_le_retainedIndex r hr i (n + 1)
  omega

theorem retainedIndex_lt_of_lt {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) {m n : Nat} (hmn : m < n) :
    retainedIndex r hr i m < retainedIndex r hr i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hstep := retainedIndex_lt_succ r hr i n
    by_cases heq : m = n
    · rw [heq]
      exact hstep
    · have hlt : m < n := by omega
      exact Nat.lt_trans (ih hlt) hstep

private theorem dropped_between_cursor_and_index {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) {j : Nat}
    (hlo : retainedCursor r hr i n ≤ j) (hhi : j < retainedIndex r hr i n) :
    ¬ GeneralTimed.LabelPresent (A i).role (r.event j) :=
  nextRetained_min r hr i (retainedCursor r hr i n) hlo hhi

private theorem state_at_retainedIndex_eq_cursor {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    r.state (retainedIndex r hr i n) i = r.state (retainedCursor r hr i n) i :=
  dropped_interval_state r i (retainedCursor_le_retainedIndex r hr i n)
    (fun _ hlo hhi => dropped_between_cursor_and_index r hr i n hlo hhi)

private theorem elapsed_at_retainedIndex_eq_cursor {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    GeneralTimed.elapsed r.event (retainedIndex r hr i n) =
      GeneralTimed.elapsed r.event (retainedCursor r hr i n) :=
  dropped_interval_elapsed r i (retainedCursor_le_retainedIndex r hr i n)
    (fun _ hlo hhi => dropped_between_cursor_and_index r hr i n hlo hhi)

private theorem le_retainedCursor {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    n ≤ retainedCursor r hr i n := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hge := retainedCursor_le_retainedIndex r hr i n
    rw [retainedCursor_succ]
    omega

private theorem retainedIndex_surj {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (k : Nat)
    (hk : GeneralTimed.LabelPresent (A i).role (r.event k)) :
    ∃ n, retainedIndex r hr i n = k := by
  have hex : ∃ n, k < retainedCursor r hr i n :=
    ⟨k + 1, by have := le_retainedCursor r hr i (k + 1); omega⟩
  have hspec : k < retainedCursor r hr i (Nat.find hex) := Nat.find_spec hex
  cases hm : Nat.find hex with
  | zero =>
    rw [hm, retainedCursor_zero] at hspec
    omega
  | succ n =>
    have hnot : ¬ (k < retainedCursor r hr i n) :=
      Nat.find_min hex (by omega)
    rw [hm, retainedCursor_succ] at hspec
    have hle_cur : retainedCursor r hr i n ≤ k := by omega
    have hle_idx : retainedIndex r hr i n ≤ k :=
      nextRetained_le r hr i (retainedCursor r hr i n) hle_cur hk
    exact ⟨n, by omega⟩

theorem retainedIndex_range_iff {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (k : Nat) :
    (∃ n, retainedIndex r hr i n = k) ↔
      GeneralTimed.LabelPresent (A i).role (r.event k) := by
  constructor
  · rintro ⟨n, rfl⟩
    exact retainedIndex_present r hr i n
  · exact retainedIndex_surj r hr i k

/-- The actual projected `InfiniteRun` of component `i` obtained from an admissible
product run `r` by dropping precisely the absent discrete positions. -/
noncomputable def projectInfiniteRun {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) : GeneralTimed.InfiniteRun (A i) where
  state n := r.state (retainedCursor r hr i n) i
  event n := r.event (retainedIndex r hr i n)
  initial := r.initial i
  step n := by
    have hstep := retained_step r i (retainedIndex_present r hr i n)
    rw [state_at_retainedIndex_eq_cursor r hr i n] at hstep
    exact hstep

theorem projectInfiniteRun_elapsed_cursor {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    GeneralTimed.elapsed (projectInfiniteRun r hr i).event n =
      GeneralTimed.elapsed r.event (retainedCursor r hr i n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change GeneralTimed.elapsed (projectInfiniteRun r hr i).event n +
        (r.event (retainedIndex r hr i n)).duration =
      GeneralTimed.elapsed r.event (retainedIndex r hr i n) +
        (r.event (retainedIndex r hr i n)).duration
    rw [ih, ← elapsed_at_retainedIndex_eq_cursor r hr i n]

theorem projectInfiniteRun_elapsed_index {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (n : Nat) :
    GeneralTimed.elapsed (projectInfiniteRun r hr i).event n =
      GeneralTimed.elapsed r.event (retainedIndex r hr i n) := by
  rw [projectInfiniteRun_elapsed_cursor, elapsed_at_retainedIndex_eq_cursor]

theorem projectInfiniteRun_admissible {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) :
    (projectInfiniteRun r hr i).Admissible := by
  intro bound
  obtain ⟨k, hk⟩ := hr bound
  have hle : GeneralTimed.elapsed r.event k ≤
      GeneralTimed.elapsed r.event (retainedCursor r hr i k) :=
    r.elapsed_mono (le_retainedCursor r hr i k)
  have hel := projectInfiniteRun_elapsed_cursor r hr i k
  exact ⟨k, by linarith⟩

/-- Strong structural certificate relating an infinite product run `r` to a projected
component run `rᵢ` for coordinate `i`. -/
structure InfiniteRunProjection {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι)
    (rᵢ : GeneralTimed.InfiniteRun (A i)) where
  /-- Strictly increasing map from step indices of `rᵢ` to retained step indices of `r`. -/
  index : Nat → Nat
  strictMono : ∀ ⦃m n⦄, m < n → index m < index n
  /-- The range of `index` consists precisely of all waits and all present discrete labels. -/
  range_iff : ∀ k, (∃ n, index n = k) ↔ GeneralTimed.LabelPresent (A i).role (r.event k)
  /-- Initial state equality. -/
  init_state : rᵢ.state 0 = r.state 0 i
  /-- Event equality at every retained position. -/
  event_eq : ∀ n, rᵢ.event n = r.event (index n)
  /-- Component source state equality at every retained position. -/
  src_state_eq : ∀ n, rᵢ.state n = r.state (index n) i
  /-- Component destination (post-)state equality at every retained position. -/
  dst_state_eq : ∀ n, rᵢ.state (n + 1) = r.state (index n + 1) i
  /-- Elapsed time equality at every retained position. -/
  elapsed_eq : ∀ n,
    GeneralTimed.elapsed rᵢ.event n = GeneralTimed.elapsed r.event (index n)
  /-- Elapsed time equality immediately after every retained step. -/
  post_elapsed_eq : ∀ n,
    GeneralTimed.elapsed rᵢ.event (n + 1) = GeneralTimed.elapsed r.event (index n + 1)
  /-- Dropped positions preserve component `i`'s state. -/
  dropped_state : ∀ k, ¬ GeneralTimed.LabelPresent (A i).role (r.event k) →
    r.state (k + 1) i = r.state k i
  /-- Dropped positions have duration zero. -/
  dropped_duration : ∀ k, ¬ GeneralTimed.LabelPresent (A i).role (r.event k) →
    (r.event k).duration = 0

/-- Certificate witnessing that `projectInfiniteRun r hr i` is the exact
projection of `r` onto component `i`. -/
noncomputable def projectInfiniteRun_certificate {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible) (i : ι) :
    InfiniteRunProjection r i (projectInfiniteRun r hr i) where
  index := retainedIndex r hr i
  strictMono := fun _ _ h => retainedIndex_lt_of_lt r hr i h
  range_iff := retainedIndex_range_iff r hr i
  init_state := rfl
  event_eq := fun _ => rfl
  src_state_eq := fun n => (state_at_retainedIndex_eq_cursor r hr i n).symm
  dst_state_eq := fun _ => rfl
  elapsed_eq := projectInfiniteRun_elapsed_index r hr i
  post_elapsed_eq := fun n => projectInfiniteRun_elapsed_cursor r hr i (n + 1)
  dropped_state := fun _ hdrop => dropped_state_eq r i hdrop
  dropped_duration := fun _ hdrop => dropped_duration_zero r i hdrop

/-! ### Canonical Unit-Interval Admissible Trace Correspondence -/

private theorem prefixObsInRange_succ {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) (lo hi : Real) (N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange r lo hi (N + 1) =
      match r.observation N with
      | some entry =>
          if lo ≤ entry.2 ∧ entry.2 < hi then
            GeneralTimedAdmissible.prefixObsInRange r lo hi N ++ [entry]
          else
            GeneralTimedAdmissible.prefixObsInRange r lo hi N
      | none => GeneralTimedAdmissible.prefixObsInRange r lo hi N := rfl

private theorem projectTimedTrace_append {Act : Type} (role : Act → Role)
    (xs ys : List (Act × Real)) :
    GeneralTimedTrace.projectTimedTrace role (xs ++ ys) =
      GeneralTimedTrace.projectTimedTrace role xs ++
        GeneralTimedTrace.projectTimedTrace role ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold GeneralTimedTrace.projectTimedTrace at ih ⊢
    cases h : GeneralTimed.visible role x.1 with
    | false =>
      simp [h, ih]
    | true =>
      simp [h, ih]

private theorem projectTimedTrace_singleton_true {Act : Type} (role : Act → Role)
    {entry : Act × Real} (h : GeneralTimed.visible role entry.1 = true) :
    GeneralTimedTrace.projectTimedTrace role [entry] = [entry] := by
  simp [GeneralTimedTrace.projectTimedTrace, h]

private theorem projectTimedTrace_singleton_false {Act : Type} (role : Act → Role)
    {entry : Act × Real} (h : GeneralTimed.visible role entry.1 = false) :
    GeneralTimedTrace.projectTimedTrace role [entry] = [] := by
  simp [GeneralTimedTrace.projectTimedTrace, h]

private theorem dropped_prefixObsInRange_project {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι)
    (lo hi : Real) {k : Nat}
    (hdrop : ¬ GeneralTimed.LabelPresent (A i).role (r.event k)) :
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi (k + 1)) =
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi k) := by
  obtain ⟨a, hev, habs⟩ := not_labelPresent_iff.mp hdrop
  have hvis_i : GeneralTimed.visible (A i).role a = false := by
    simp [GeneralTimed.visible, habs]
  rw [prefixObsInRange_succ]
  unfold GeneralTimed.InfiniteRun.observation
  rw [hev]
  by_cases hfam : GeneralTimed.visible (product A compat).role a = true
  · simp only [hfam, ite_true]
    by_cases hcond :
        lo ≤ GeneralTimed.elapsed r.event k ∧ GeneralTimed.elapsed r.event k < hi
    · simp [hcond]
      rw [projectTimedTrace_append,
        projectTimedTrace_singleton_false (A i).role hvis_i, List.append_nil]
    · simp [hcond]
  · simp [hfam]

private theorem dropped_interval_prefixObsInRange_add {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι)
    (lo hi : Real) (m d : Nat)
    (hdrop : ∀ j, m ≤ j → j < m + d →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi (m + d)) =
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi m) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep := dropped_prefixObsInRange_project r i lo hi
      (hdrop (m + d) (by omega) (by omega))
    have hprev := ih fun j hmj hj => hdrop j hmj (by omega)
    rw [show m + (d + 1) = m + d + 1 by omega, hstep, hprev]

private theorem dropped_interval_prefixObsInRange {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (i : ι)
    (lo hi : Real) {m n : Nat} (hmn : m ≤ n)
    (hdrop : ∀ j, m ≤ j → j < n →
      ¬ GeneralTimed.LabelPresent (A i).role (r.event j)) :
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi n) =
    GeneralTimedTrace.projectTimedTrace (A i).role
      (GeneralTimedAdmissible.prefixObsInRange r lo hi m) := by
  have hadd : m + (n - m) = n := Nat.add_sub_of_le hmn
  rw [← hadd]
  exact dropped_interval_prefixObsInRange_add r i lo hi m (n - m)
    (fun j hmj hj => hdrop j hmj (by omega))

private theorem retained_observation_eq {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (N : Nat) :
    (projectInfiniteRun r hr i).observation N =
      r.observation (retainedIndex r hr i N) := by
  have hret := retainedIndex_present r hr i N
  have hel := projectInfiniteRun_elapsed_index r hr i N
  unfold GeneralTimed.InfiniteRun.observation
  change (match r.event (retainedIndex r hr i N) with
      | .act a =>
          if GeneralTimed.visible (A i).role a then
            some (a, GeneralTimed.elapsed (projectInfiniteRun r hr i).event N)
          else none
      | .wait _ => none) =
    match r.event (retainedIndex r hr i N) with
    | .act a =>
        if GeneralTimed.visible (familyRole A) a then
          some (a, GeneralTimed.elapsed r.event (retainedIndex r hr i N))
        else none
    | .wait _ => none
  cases hev : r.event (retainedIndex r hr i N) with
  | wait _ => rfl
  | act a =>
    rw [hev] at hret
    have hvis :
        GeneralTimed.visible (A i).role a = GeneralTimed.visible (familyRole A) a :=
      visible_component_eq_of_present compat i hret
    simp only [hvis, hel]

private theorem observation_some_visible {S Act : Type} {A : GeneralTimed.Automaton S Act}
    (r : GeneralTimed.InfiniteRun A) {k : Nat} {entry : Act × Real}
    (h : r.observation k = some entry) :
    GeneralTimed.visible A.role entry.1 = true := by
  unfold GeneralTimed.InfiniteRun.observation at h
  cases hev : r.event k with
  | wait _ =>
    rw [hev] at h
    cases h
  | act a =>
    rw [hev] at h
    by_cases hvis : GeneralTimed.visible A.role a = true
    · simp only [hvis, ite_true] at h
      cases h
      exact hvis
    · simp [hvis] at h

/-- For every prefix length `N` of the projected run, its visible observations in `[lo, hi)`
equal the component filter of the product run's prefix at `retainedCursor r hr i N`,
preserving multiplicity and simultaneous-event order. -/
theorem projectInfiniteRun_prefixObsInRange {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible)
    (i : ι) (lo hi : Real) (N : Nat) :
    GeneralTimedAdmissible.prefixObsInRange (projectInfiniteRun r hr i) lo hi N =
      GeneralTimedTrace.projectTimedTrace (A i).role
        (GeneralTimedAdmissible.prefixObsInRange r lo hi (retainedCursor r hr i N)) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hskip :
        GeneralTimedTrace.projectTimedTrace (A i).role
          (GeneralTimedAdmissible.prefixObsInRange r lo hi (retainedIndex r hr i N)) =
        GeneralTimedTrace.projectTimedTrace (A i).role
          (GeneralTimedAdmissible.prefixObsInRange r lo hi (retainedCursor r hr i N)) :=
      dropped_interval_prefixObsInRange r i lo hi
        (retainedCursor_le_retainedIndex r hr i N)
        (fun _ hlo hhi => dropped_between_cursor_and_index r hr i N hlo hhi)
    have hprev :
        GeneralTimedAdmissible.prefixObsInRange (projectInfiniteRun r hr i) lo hi N =
          GeneralTimedTrace.projectTimedTrace (A i).role
            (GeneralTimedAdmissible.prefixObsInRange r lo hi (retainedIndex r hr i N)) := by
      rw [ih, hskip]
    rw [retainedCursor_succ, prefixObsInRange_succ, prefixObsInRange_succ]
    have hobs := retained_observation_eq r hr i N
    rw [← hobs]
    cases h : (projectInfiniteRun r hr i).observation N with
    | none =>
      exact hprev
    | some entry =>
      have hvis : GeneralTimed.visible (A i).role entry.1 = true :=
        observation_some_visible (projectInfiniteRun r hr i) h
      by_cases hcond : lo ≤ entry.2 ∧ entry.2 < hi
      · simp [hcond]
        rw [projectTimedTrace_append,
          projectTimedTrace_singleton_true (A i).role hvis, hprev]
      · simpa [hcond] using hprev

/-- Exact canonical unit-interval bucket trace correspondence between the projected
admissible infinite run of component `i` and the product run `r`. -/
theorem projectInfiniteRun_runUnitTrace {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible) (i : ι) :
    GeneralTimedAdmissible.runUnitTrace (projectInfiniteRun r hr i)
      (projectInfiniteRun_admissible r hr i) =
      GeneralTimedAdmissible.projectUnitTrace (A i).role
        (GeneralTimedAdmissible.runUnitTrace r hr) := by
  funext n
  have hrᵢ := projectInfiniteRun_admissible r hr i
  obtain ⟨N, hN⟩ := hrᵢ ((n + 1 : Nat) : Real)
  have hN_le : ((n + 1 : Nat) : Real) ≤
      GeneralTimed.elapsed (projectInfiniteRun r hr i).event N :=
    le_of_lt hN
  have hC_le : ((n + 1 : Nat) : Real) ≤
      GeneralTimed.elapsed r.event (retainedCursor r hr i N) := by
    rw [← projectInfiniteRun_elapsed_cursor r hr i N]
    exact hN_le
  rw [GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange
        (projectInfiniteRun r hr i) hrᵢ n N hN_le]
  unfold GeneralTimedAdmissible.projectUnitTrace
  rw [GeneralTimedAdmissible.runUnitTrace_eq_prefixObsInRange
        r hr n (retainedCursor r hr i N) hC_le]
  exact projectInfiniteRun_prefixObsInRange r hr i (n : Real) ((n + 1 : Nat) : Real) N

/-- Admissible trace projection corollary for compatible finite general timed families. -/
theorem hasAdmissibleTrace_project {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    (compat : FamilyCompatible A) (i : ι)
    {β : GeneralTimedAdmissible.UnitTimedTrace Act}
    (h : GeneralTimedAdmissible.HasAdmissibleTrace (product A compat) β) :
    GeneralTimedAdmissible.HasAdmissibleTrace (A i)
      (GeneralTimedAdmissible.projectUnitTrace (A i).role β) := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨projectInfiniteRun r hr i, projectInfiniteRun_admissible r hr i,
    projectInfiniteRun_runUnitTrace r hr i⟩

/-- Combined projection theorem bundling the projected admissible run, its structural
certificate, and exact canonical unit-interval trace correspondence. -/
theorem project_admissible_infiniteRun {ι Act : Type} {S : ι → Type}
    {A : (i : ι) → GeneralTimed.Automaton (S i) Act}
    {compat : FamilyCompatible A}
    (r : GeneralTimed.InfiniteRun (product A compat)) (hr : r.Admissible) (i : ι) :
    ∃ (rᵢ : GeneralTimed.InfiniteRun (A i)) (hrᵢ : rᵢ.Admissible),
      Nonempty (InfiniteRunProjection r i rᵢ) ∧
      GeneralTimedAdmissible.runUnitTrace rᵢ hrᵢ =
        GeneralTimedAdmissible.projectUnitTrace (A i).role
          (GeneralTimedAdmissible.runUnitTrace r hr) :=
  ⟨projectInfiniteRun r hr i, projectInfiniteRun_admissible r hr i,
    ⟨projectInfiniteRun_certificate r hr i⟩,
    projectInfiniteRun_runUnitTrace r hr i⟩

end DistributedAlgorithms.IOA.GeneralTimedFamily
