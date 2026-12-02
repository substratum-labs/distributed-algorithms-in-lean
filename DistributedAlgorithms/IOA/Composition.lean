import DistributedAlgorithms.IOA

namespace DistributedAlgorithms.IOA

/-- A schedule is executable exactly when every action is present and both
filtered local schedules are executable between the corresponding endpoints. -/
theorem execution_product_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s t : S × T) (w : List Act) :
    Execution (product A B h) s w t ↔
      (∀ a ∈ w, signature A a = true ∨ signature B a = true) ∧
      Execution A s.1 (w.filter (signature A)) t.1 ∧
      Execution B s.2 (w.filter (signature B)) t.2 := by
  constructor
  · intro run
    refine ⟨?_, project_left A B h run, project_right A B h run⟩
    induction run with
    | nil => simp
    | @cons s t u a as st run ih =>
      intro b hb
      simp only [List.mem_cons] at hb
      rcases hb with rfl | hb
      · have hp := st.1
        cases ha : A.role b <;> cases hb : B.role b <;>
          simp_all [product, combinedRole, signature]
      · exact ih b hb
  · rintro ⟨present, left, right⟩
    induction w generalizing s with
    | nil =>
      cases s with
      | mk s₁ s₂ =>
        cases t with
        | mk t₁ t₂ =>
          cases left
          cases right
          exact .nil _
    | cons a w ih =>
      have hp := present a (by simp)
      have prest : ∀ b ∈ w, signature A b = true ∨ signature B b = true := by
        intro b hb; exact present b (by simp [hb])
      by_cases ha : A.role a = .absent <;> by_cases hb : B.role a = .absent
      · simp [signature, ha, hb] at hp
      · have rb : Execution B s.2 (a :: w.filter (signature B)) t.2 := by
          simpa [List.filter_cons, signature, hb] using right
        cases rb with
        | @cons _ mid _ _ _ bst br =>
          have al : Execution A s.1 (w.filter (signature A)) t.1 := by
            simpa [List.filter_cons, signature, ha] using left
          apply Execution.cons (t := (s.1, mid))
          · simp [product, Participates, ha, hb, bst, combinedRole]
            cases hr : B.role a <;> simp_all
          · exact ih (s.1, mid) prest al br
      · have la : Execution A s.1 (a :: w.filter (signature A)) t.1 := by
          simpa [List.filter_cons, signature, ha] using left
        cases la with
        | @cons _ mid _ _ _ ast ar =>
          have br : Execution B s.2 (w.filter (signature B)) t.2 := by
            simpa [List.filter_cons, signature, hb] using right
          apply Execution.cons (t := (mid, s.2))
          · simp [product, Participates, ha, hb, ast, combinedRole]
            cases hr : A.role a <;> simp_all
          · exact ih (mid, s.2) prest ar br
      · have la : Execution A s.1 (a :: w.filter (signature A)) t.1 := by
          simpa [List.filter_cons, signature, ha] using left
        have rb : Execution B s.2 (a :: w.filter (signature B)) t.2 := by
          simpa [List.filter_cons, signature, hb] using right
        cases la with
        | @cons _ midA _ _ _ ast ar =>
          cases rb with
          | @cons _ midB _ _ _ bst br =>
            apply Execution.cons (t := (midA, midB))
            · simp [product, Participates, ha, hb, ast, bst]
              cases hA : A.role a <;> cases hB : B.role a <;> simp_all [combinedRole]
            · exact ih (midA, midB) prest ar br

theorem initialExecution_product_iff (A : Automaton S Act) (B : Automaton T Act)
    (h : Compatible A B) (s t : S × T) (w : List Act) :
    InitialExecution (product A B h) s w t ↔
      (∀ a ∈ w, signature A a = true ∨ signature B a = true) ∧
      InitialExecution A s.1 (w.filter (signature A)) t.1 ∧
      InitialExecution B s.2 (w.filter (signature B)) t.2 := by
  simp only [InitialExecution, execution_product_iff, product_initial_iff]
  constructor
  · rintro ⟨⟨ha, hb⟩, hp, la, lb⟩; exact ⟨hp, ⟨ha, la⟩, hb, lb⟩
  · rintro ⟨hp, ⟨ha, la⟩, hb, lb⟩; exact ⟨⟨ha, hb⟩, hp, la, lb⟩

end DistributedAlgorithms.IOA
