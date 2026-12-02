import DistributedAlgorithms.IOA.TraceProperty

/-! Composition of trace properties (Lynch, *Distributed Algorithms*,
§§8.5.2 and 8.5.4, Theorem 8.10). A product word must use the product
alphabet and every component must accept its own observable subsequence. -/
namespace DistributedAlgorithms.IOA

variable {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}

namespace ExternalSignature

/-- An output has at most one owner, and each action is visible in only
finitely many component signatures. Inputs may be shared. -/
structure FamilyCompatible (s : ι → ExternalSignature Act) : Prop where
  disjoint_outputs : ∀ i j, i ≠ j → ∀ a, (s i).role a = .output → (s j).role a ≠ .output
  finite_participation : ∀ a, ∃ participants : List ι,
    ∀ i, i ∈ participants ↔ (s i).external a = true

theorem Matches.external_eq {sig : ExternalSignature Act} {B : Automaton T Act}
    (m : sig.Matches B) : sig.external = IOA.external B := by
  funext a
  apply Bool.eq_iff_iff.mpr
  simp only [ExternalSignature.external, IOA.external, Bool.or_eq_true, beq_iff_eq, m.1 a, m.2 a]

/-- Filter the finite automaton support to remove owners of hidden actions. -/
theorem familyCompatible_of_matches {s : ι → ExternalSignature Act}
    (h : IOA.FamilyCompatible A) (m : ∀ i, (s i).Matches (A i)) : FamilyCompatible s where
  disjoint_outputs i j ne a hi hj :=
    (h.pairwise i j ne a).1 (((m i).2 a).1 hi) (((m j).2 a).1 hj)
  finite_participation a := by
    obtain ⟨participants, mem⟩ := h.finite_participation a
    refine ⟨participants.filter (fun i => (s i).external a), fun i => ?_⟩
    rw [List.mem_filter, mem]
    refine ⟨And.right, fun visible => ⟨?_, visible⟩⟩
    rw [(m i).external_eq] at visible
    intro absent
    simp [IOA.external, absent] at visible

/-- The union of the outputs takes precedence over the union of the inputs. -/
noncomputable def product (s : ι → ExternalSignature Act) : ExternalSignature Act := by
  classical
  exact {
    role := fun a => if ∃ i, (s i).role a = .output then .output
      else if ∃ i, (s i).role a = .input then .input else .absent
    noInternal := by intro a; split <;> first | decide | split <;> decide }

theorem product_output_iff (s : ι → ExternalSignature Act) (a : Act) :
    (product s).role a = .output ↔ ∃ i, (s i).role a = .output := by
  classical
  simp only [product]
  split <;> rename_i out
  · simp [out]
  · split <;> simp [out]

theorem product_input_iff (s : ι → ExternalSignature Act) (a : Act) :
    (product s).role a = .input ↔
      (∃ i, (s i).role a = .input) ∧ ¬ ∃ i, (s i).role a = .output := by
  classical
  simp only [product]
  split <;> rename_i out
  · simp [out]
  · split <;> rename_i inp <;> simp [inp, out]

/-- Private automaton actions cannot mask an input of another component.
Thus both external roles of the two products agree. -/
theorem product_matches {s : ι → ExternalSignature Act}
    (h : IOA.FamilyCompatible A) (m : ∀ i, (s i).Matches (A i)) :
    (product s).Matches (familyProduct A h) := by
  classical
  have role (a : Act) (r : Role) (ext : r = .input ∨ r = .output) :
      (product s).role a = r ↔ familyRole A a = r := by
    simp only [product, familyRole, exists_congr (fun i => (m i).1 a),
      exists_congr (fun i => (m i).2 a)]
    by_cases hidden : ∃ i, (A i).role a = .internal
    · have noInput : ¬ ∃ j, (A j).role a = .input := by
        obtain ⟨i, hi⟩ := hidden
        rintro ⟨j, hj⟩
        by_cases eq : i = j
        · subst j
          simp [hi] at hj
        · simp [(h.pairwise i j eq a).2.1 hi] at hj
      by_cases out : ∃ i, (A i).role a = .output
      · simp [out]
      · rcases ext with rfl | rfl <;> simp [out, noInput, hidden]
    · simp [hidden]
  exact ⟨fun a => role a _ (Or.inl rfl), fun a => role a _ (Or.inr rfl)⟩

end ExternalSignature

/-- Every position retained by a filter satisfies its alphabet predicate. -/
theorem Word.over_filter (w : Word Act) (p : Act → Bool) : (w.filter p).Over p := by
  intro k a ha
  obtain ⟨_, _, selected⟩ := (Word.filterMap_get?_iff w (Option.guard p) k a).1 ha
  obtain ⟨_, _, kept⟩ := Option.bind_eq_some_iff.mp selected
  obtain ⟨rfl, visible⟩ := Option.guard_eq_some_iff.mp kept
  exact visible

namespace TraceProperty

variable (P : ι → TraceProperty Act)

/-- Composition of compatible properties uses only their signatures and languages. -/
noncomputable def product (_h : ExternalSignature.FamilyCompatible fun i => (P i).sig) :
    TraceProperty Act where
  sig := ExternalSignature.product fun i => (P i).sig
  accepts w := w.Over (ExternalSignature.product fun i => (P i).sig).external ∧
    ∀ i, (P i).accepts (w.filter (P i).sig.external)
  accepts_over := And.left

theorem product_accepts_iff (h : ExternalSignature.FamilyCompatible fun i => (P i).sig)
    (w : Word Act) : (product P h).accepts w ↔
      w.Over (product P h).sig.external ∧ ∀ i, (P i).accepts (w.filter (P i).sig.external) :=
  Iff.rfl

variable {P}

/-- On a globally observable word, filtering by a matching property's alphabet
gives the same subsequence as the full local automaton signature. This works
also when the word is infinite and only finitely many letters survive. -/
theorem product_accepts_iff_of_over (h : FamilyCompatible A)
    (m : ∀ i, (P i).sig.Matches (A i)) {w : Word Act} (over : w.Over (external (familyProduct A h))) :
    (product P (ExternalSignature.familyCompatible_of_matches h m)).accepts w ↔
      ∀ i, (P i).accepts (w.filter (signature (A i))) := by
  rw [product_accepts_iff]
  change (w.Over (ExternalSignature.product fun i => (P i).sig).external ∧ _) ↔ _
  rw [(ExternalSignature.product_matches h m).external_eq, and_iff_right over]
  exact forall_congr' fun i => by rw [(m i).external_eq, family_external_word_filter h over i]

/-- Lynch, Theorem 8.10, all-traces clause, by trace projection (Theorem 8.1). -/
theorem satisfies_product (h : FamilyCompatible A) (sat : ∀ i, (P i).Satisfies (A i)) :
    (product P (ExternalSignature.familyCompatible_of_matches h (fun i => (sat i).1))).Satisfies
      (familyProduct A h) := by
  refine ⟨ExternalSignature.product_matches h (fun i => (sat i).1), ?_⟩
  intro w hw
  have over : w.Over (external (familyProduct A h)) := by
    obtain ⟨r, _, rfl⟩ := hw
    exact r.actions.over_filter _
  apply (product_accepts_iff_of_over h (fun i => (sat i).1) over).2
  exact fun i => (sat i).2 _ (family_trace_projection h hw i)

/-- Lynch, Theorem 8.10, fair-traces clause, by fair trace projection
(Theorem 8.4) for the task classes inherited from the components. -/
theorem fairSatisfies_product [Countable ι] (h : FamilyCompatible A)
    (tasks : ∀ i, TaskPartition (A i)) (sat : ∀ i, (P i).FairSatisfies (tasks i)) :
    (product P (ExternalSignature.familyCompatible_of_matches h (fun i => (sat i).1))).FairSatisfies
      (familyTaskPartition h tasks) := by
  refine ⟨ExternalSignature.product_matches h (fun i => (sat i).1), ?_⟩
  intro w hw
  have over : w.Over (external (familyProduct A h)) := by
    obtain ⟨r, _, rfl⟩ := hw
    exact r.actions.over_filter _
  apply (product_accepts_iff_of_over h (fun i => (sat i).1) over).2
  exact fun i => (sat i).2 _ (family_fair_trace_projection h tasks hw i)

end TraceProperty
end DistributedAlgorithms.IOA
