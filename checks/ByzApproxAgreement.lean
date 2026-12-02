import DistributedAlgorithms.ByzApproxAgreement

open DistributedAlgorithms.ByzApproxAgreement

example (e : Execution n ℝ) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ d lo hi, e.good lo = true ∧ e.good hi = true ∧ e.input lo ≤ d ∧ d ≤ e.input hi ∧
      (∀ q, e.good q = true → decision e f q = d ∧
        (∀ t < f + 2, observe e f t q = none) ∧ (∀ t ≥ f + 2, observe e f t q = some d)) ∧
      ∀ p q, e.good p = true → e.good q = true → dist (decision e f p) (decision e f q) ≤ ε :=
  solves_approximate_agreement e size budget ε positive

example : rank 1 = 1 ∧ rank 4 = 2 ∧ rank 5 = 2 ∧ rank 10 = 5 := by decide

private def singleton : Execution 1 Int where
  input _ := -7
  good _ := true
  fallback := 41
  faultyInitial _ _ := []
  faultyWire _ _ _ _ _ := []

#guard initialValue singleton 0 0 == -7 && slotDecision singleton 0 0 0 == -7
#guard (List.range 4).map (fun t => observe singleton 0 t 0) == [none, none, some (-7), some (-7)]

-- The faulty initial slots contain an outlier, a malformed occurrence, an omission, and a duplicate.
#guard (List.finRange 4).map (initialValue fourProcessExample 3) == [99, 11, 11, 11]
#guard (List.finRange 4).map (fun p => initialValue fourProcessExample p p) == [1, 7, 19, 11]

-- Applying the rank directly to two honest recipients' first-round views gives different values.
private def rawRank (q : Fin 4) : Int :=
  rankedValue (fun origin => initialValue fourProcessExample origin q) q.pos

#guard (rawRank 0, rawRank 1) == (19, 11)
#guard ([0, 1, 2] : List (Fin 4)).all fun q =>
  (List.finRange 4).map (decisionVector fourProcessExample 1 q) == [1, 7, 19, 11]
#guard sortedValues (decisionVector fourProcessExample 1 0) == [19, 11, 7, 1]
example : decision fourProcessExample 1 0 = 11 := fourProcessExample_decision
#guard ([0, 1, 2] : List (Fin 4)).all fun q =>
  (List.range 5).map (fun t => observe fourProcessExample 1 t q) == [none, none, none, some 11, some 11]

-- This interior decision differs from every honest input.
#guard ((List.finRange 4).filter fourProcessExample.good).all fun p =>
  fourProcessExample.input p != decision fourProcessExample 1 0

private def five : Execution 5 Int where
  input p := ([9, 30, -8, 0, 30] : List Int)[p.val]'p.isLt
  good _ := true
  fallback := -1
  faultyInitial _ _ := []
  faultyWire _ _ _ _ _ := []

-- The repeated largest value occupies both first and second place. Third place has value 9.
#guard sortedValues (decisionVector five 0 2) == [30, 30, 9, 0, -8]
#guard decision five 0 2 == 30 && (sortedValues (decisionVector five 0 2))[2]? == some 9
#guard (List.range 4).map (fun t => observe five 0 t 2) == [none, none, some 30, some 30]

#print axioms initialValue_honest
#print axioms slotDecision_honest
#print axioms decisionVector_agreement
#print axioms rank_bounds
#print axioms sortedValues_perm
#print axioms sortedValues_descending
#print axioms agreement
#print axioms rankedValue_hull
#print axioms decision_hull
#print axioms interval_validity
#print axioms termination
#print axioms solves_approximate_agreement
#print axioms fourProcessExample_decision

-- Independently read every inner EIG observation at its own clock. A decision
-- one global round later exists exactly when this vector is available to rank.
example {V : Type} [LinearOrder V] (e : Execution n V) (f t : Nat) (q : Fin n) (d : V) :
    observe e f (t + 1) q = some d ↔
      ∃ vector : Fin n → V,
        (∀ i, DistributedAlgorithms.ByzantineTree.observe (slotExecution e i) f t q = some (vector i)) ∧
        rankedValue vector q.pos = d := by
  by_cases ready : f + 1 ≤ t
  · have outer : f + 2 ≤ t + 1 := by omega
    simp only [observe, ite_eq_left outer, Option.some.injEq]
    constructor
    · intro equality
      exact ⟨decisionVector e f q, fun i => by
        simp [DistributedAlgorithms.ByzantineTree.observe, ready, decisionVector, slotDecision],
        equality⟩
    · rintro ⟨v, slots, result⟩
      have values : decisionVector e f q = v := by
        funext i
        simpa [DistributedAlgorithms.ByzantineTree.observe, ready, decisionVector, slotDecision] using slots i
      simpa [decision, values] using result
  · have outer : ¬ f + 2 ≤ t + 1 := by omega
    simp only [observe, ite_eq_right outer, reduceCtorEq, false_iff]
    rintro ⟨v, slots, _⟩
    simpa [DistributedAlgorithms.ByzantineTree.observe, ready] using slots q
