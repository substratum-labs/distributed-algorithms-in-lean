import DistributedAlgorithms.IOA

/-! Composition of compatible I/O automata, following Lynch, *Distributed
Algorithms*, §§8.1–8.2 and MIT 6.852 lecture 7, slides 24–29. -/
namespace DistributedAlgorithms.IOA

variable {ι Act : Type} {S : ι → Type}

/-- Each action belongs to finitely many signatures. Distinct components have
disjoint outputs and each internal action is private to its owner. -/
structure FamilyCompatible (A : (i : ι) → Automaton (S i) Act) : Prop where
  pairwise : ∀ i j, i ≠ j → Compatible (A i) (A j)
  finite_participation : ∀ a, ∃ participants : List ι,
    ∀ i, i ∈ participants ↔ (A i).role a ≠ .absent

variable (A : (i : ι) → Automaton (S i) Act)

noncomputable def familyRole (a : Act) : Role := by
  classical
  exact if ∃ i, (A i).role a = .output then .output
    else if ∃ i, (A i).role a = .internal then .internal
    else if ∃ i, (A i).role a = .input then .input
    else .absent

theorem familyRole_absent_iff (a : Act) :
    familyRole A a = .absent ↔ ∀ i, (A i).role a = .absent := by
  classical
  unfold familyRole
  split <;> rename_i out
  · obtain ⟨i, hi⟩ := out
    simp [show ¬ ∀ j, (A j).role a = .absent from fun h => by simpa [hi] using h i]
  split <;> rename_i priv
  · obtain ⟨i, hi⟩ := priv
    simp [show ¬ ∀ j, (A j).role a = .absent from fun h => by simpa [hi] using h i]
  split <;> rename_i inp
  · obtain ⟨i, hi⟩ := inp
    simp [show ¬ ∀ j, (A j).role a = .absent from fun h => by simpa [hi] using h i]
  · simp only [true_iff]
    intro i
    cases hr : (A i).role a with
    | input => exact (inp ⟨i, hr⟩).elim
    | output => exact (out ⟨i, hr⟩).elim
    | internal => exact (priv ⟨i, hr⟩).elim
    | absent => rfl

private theorem input_participant (a : Act) (ha : familyRole A a = .input) (i : ι)
    (hi : (A i).role a ≠ .absent) : (A i).role a = .input := by
  classical
  unfold familyRole at ha
  split at ha <;> try contradiction
  rename_i out
  split at ha <;> try contradiction
  rename_i priv
  cases hr : (A i).role a with
  | input => rfl
  | output => exact (out ⟨i, hr⟩).elim
  | internal => exact (priv ⟨i, hr⟩).elim
  | absent => exact (hi hr).elim

/-- All participants take the same action and all other coordinates are fixed.
The construction applies in particular to every at-most-countable index type. -/
noncomputable def familyProduct (_h : FamilyCompatible A) : Automaton ((i : ι) → S i) Act where
  role := familyRole A
  initial s := ∀ i, (A i).initial (s i)
  step s a t := familyRole A a ≠ .absent ∧ ∀ i, Participates (A i) (s i) a (t i)
  initialized := ⟨fun i => (A i).initialized.choose, fun i => (A i).initialized.choose_spec⟩
  step_labeled := And.left
  input_enabled := by
    intro s a ha
    let next (i : ι) := if hi : (A i).role a = .absent then s i
      else ((A i).input_enabled (s i) a (input_participant A a ha i hi)).choose
    refine ⟨next, by simp [ha], ?_⟩
    intro i
    by_cases hi : (A i).role a = .absent
    · simp [next, Participates, hi]
    · simpa [next, Participates, hi] using
        ((A i).input_enabled (s i) a (input_participant A a ha i hi)).choose_spec

/-- Every product step has a nonempty finite set of participants. Each takes
an actual local step, and each coordinate outside the set is unchanged. -/
theorem family_step_support (h : FamilyCompatible A) {s t : (i : ι) → S i} {a : Act}
    (step : (familyProduct A h).step s a t) :
    ∃ members : List ι, members ≠ [] ∧
      (∀ i, i ∈ members ↔ signature (A i) a = true) ∧
      (∀ i ∈ members, (A i).step (s i) a (t i)) ∧
      (∀ i, i ∉ members → t i = s i) := by
  obtain ⟨members, mem⟩ := h.finite_participation a
  refine ⟨members, ?_, fun i => by simpa [signature] using mem i, ?_, ?_⟩
  · rintro rfl
    apply step.1
    apply (familyRole_absent_iff A a).2
    intro i
    exact Classical.byContradiction (fun ha => List.not_mem_nil ((mem i).2 ha))
  · intro i hi
    simpa [Participates, (mem i).mp hi] using step.2 i
  · intro i hi
    have absent : (A i).role a = .absent :=
      Classical.byContradiction (fun ha => hi ((mem i).2 ha))
    simpa [Participates, absent] using step.2 i

/-- The product role seen from a component that has the action in its signature. -/
theorem familyRole_of_participant (h : FamilyCompatible A) (i : ι) (a : Act) :
    match (A i).role a with
    | .input => familyRole A a = .input ∨ familyRole A a = .output
    | .output => familyRole A a = .output
    | .internal => familyRole A a = .internal
    | .absent => True := by
  classical
  cases hi : (A i).role a with
  | absent => trivial
  | output => simp [familyRole, show ∃ j, (A j).role a = .output from ⟨i, hi⟩]
  | input =>
    have priv : ¬ ∃ j, (A j).role a = .internal := by
      rintro ⟨j, hj⟩
      by_cases e : i = j
      · subst j; simp [hi] at hj
      · have := ((h.pairwise i j e a).2.2 hj)
        simp [hi] at this
    by_cases out : ∃ j, (A j).role a = .output <;>
      simp [familyRole, out, priv, show ∃ j, (A j).role a = .input from ⟨i, hi⟩]
  | internal =>
    have out : ¬ ∃ j, (A j).role a = .output := by
      rintro ⟨j, hj⟩
      by_cases e : i = j
      · subst j; simp [hi] at hj
      · have := (h.pairwise i j e a).2.1 hi
        simp [hj] at this
    simp [familyRole, out, show ∃ j, (A j).role a = .internal from ⟨i, hi⟩]

/-- On product-visible actions the full local signature selects exactly the
local external actions. Every locally external action is product-visible. -/
theorem family_external_signature (h : FamilyCompatible A) (i : ι) (a : Act) :
    (external (familyProduct A h) a && signature (A i) a) = external (A i) a := by
  have law := familyRole_of_participant A h i a
  cases hi : (A i).role a <;> cases hp : familyRole A a <;>
    simp_all [external, signature, familyProduct]

end DistributedAlgorithms.IOA
