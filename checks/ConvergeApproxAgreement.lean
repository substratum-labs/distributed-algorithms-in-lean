import DistributedAlgorithms.ConvergeApproxAgreement

/-! # Focused checks for Lynch §7.2, Lemmas 7.16–7.17 through Theorem 7.20 -/

open DistributedAlgorithms.ConvergeApproxAgreement

-- The nonterminating execution stays in the actual honest input hull and
-- contracts from boundary zero for arbitrarily many rounds.
example (e : Execution n f ℝ) (t : ℕ) (q : Fin n) (hq : q ∉ e.bad) :
    lower e e.input ≤ Iteration.run e t q ∧ Iteration.run e t q ≤ upper e e.input :=
  Iteration.range_preserved e (Nat.zero_le t) (fun _ hp => honest_bounds e e.input hp) q hq

example (e : Execution n f ℝ) (hf : 0 < f) (t : ℕ) :
    diameter e (Iteration.run e t) ≤ diameter e e.input / (count n f : ℝ)^t := by
  simpa only [Nat.zero_add, Iteration.run] using Iteration.iterated_diameter e hf 0 t

-- At every decided boundary, including all silent rounds, the public
-- decision is exactly the estimate in the physical local state.
example (e : Execution n f ℚ) (q : Fin n) {t : ℕ} (decided : deadline e q ≤ t) :
    observe e t q = some (localState e t q).estimate := by
  rw [(decision_at_deadline e q).2 t decided]
  change some _ = some ((run e (min t (deadline e q + 1))).value q)
  rw [value_frozen e q (le_min decided (Nat.le_succ _))]

-- State the cross-time safety property at the external observation interface.
example (e : Execution n f ℝ) (p q : Fin n) (hp : p ∉ e.bad) (hq : q ∉ e.bad)
    (r t : ℕ) {u v : ℝ} (seen : observe e r p = some u) (seen' : observe e t q = some v) :
    dist u v ≤ e.ε := by
  obtain ⟨_, _, _, _, localSpec, agreement⟩ := solves_approximate_agreement e
  obtain ⟨_, _, early, late⟩ := localSpec p hp
  obtain ⟨_, _, early', late'⟩ := localSpec q hq
  have hr : deadline e p ≤ r := le_of_not_gt (fun h => by simp [early r h] at seen)
  have ht : deadline e q ≤ t := le_of_not_gt (fun h => by simp [early' t h] at seen')
  rw [late r hr, Option.some.injEq] at seen
  rw [late' t ht, Option.some.injEq] at seen'
  simpa only [← seen, ← seen'] using agreement p hp q hq

-- A delivered halt immediately supplies the tagged value. Every subsequent
-- slot, including one with a contradictory payload, retains it.
example (e : Execution n f ℚ) (r t : ℕ) (afterTag : r < t) (q p : Fin n) (v : ℚ)
    (empty : (run e r).memory q p = none) (tag : transmit e r (run e r) q p = .halt v) :
    slots e r (run e r) q p = v ∧ slots e t (run e t) q p = v := by
  obtain ⟨now, mem⟩ := accept_halt e q p empty tag
  exact ⟨now, (retained_slot e afterTag q p mem).2⟩

-- One arbitrary fixed fault suffices to separate the earliest and last
-- clocks by more than any requested number of rounds. The other honest
-- observer's clock, and the entire honest input vector, stay fixed.
example (e : Execution n f ℝ) (hf : 0 < f) (p q b : Fin n)
    (hp : p ∉ e.bad) (hq : q ∉ e.bad) (hb : b ∈ e.bad) (hne : p ≠ q) (k : ℕ) :
    ∃ v, let e' := withFirstOutlier e q b v
      e'.input = e.input ∧ firstDeadline e' + k < lastDeadline e' := by
  obtain ⟨v, _, _, far, fixed⟩ :=
    lastDeadline_unbounded_fixed_honest_width e hf q b hq hb (deadline e p + k)
  refine ⟨v, rfl, ?_⟩
  have first := (deadline_between (withFirstOutlier e q b v) (q := p) hp).1
  rw [fixed p hne] at first
  exact lt_of_le_of_lt (Nat.add_le_add_right first k) far

-- Independent exhaustive comparisons of all admissible indices to the
-- trimmed interval on small sizes, including the tight population bound.
#guard (List.range 8).all fun d => (List.range 18).all fun extra =>
  let f := d + 1
  let n := 3*f + 1 + extra
  let inside := (List.range n).filter fun i => f ≤ i && i + f < n && (i-f) % f == 0
  (List.range (count n f)).map (index f) == inside

#print axioms two_le_count
#print axioms index_trimmed
#print axioms index_fits_iff
#print axioms ranked_hull
#print axioms rank_shift
#print axioms selected_mem
#print axioms interleaving
#print axioms mean_mem
#print axioms update_mem
#print axioms sum_sub_le_endpoints
#print axioms update_sub_le
#print axioms mem_honest
#print axioms honest_nonempty
#print axioms honest_bounds
#print axioms lower_attained
#print axioms upper_attained
#print axioms firstSlots_honest
#print axioms firstSlots_sub_le
#print axioms diameter_le_fullWidth
#print axioms clock_exists
#print axioms deadline_pos
#print axioms deadline_width
#print axioms deadline_le
#print axioms transmit_run
#print axioms slots_zero
#print axioms value_succ
#print axioms honest_memory
#print axioms honest_slot
#print axioms retained_slot
#print axioms accept_halt
#print axioms value_frozen
#print axioms decision_at_deadline
#print axioms localState_active_step
#print axioms localState_after_tag
#print axioms transmit_tag_then_silent
#print axioms Iteration.honest_slot
#print axioms Iteration.range_preserved
#print axioms Iteration.diameter_succ_le
#print axioms Iteration.iterated_diameter
#print axioms Iteration.no_fault_mean
#print axioms deadline_between
#print axioms firstDeadline_attained
#print axioms lastDeadline_attained
#print axioms all_decided_iff
#print axioms boundary_mem_previous
#print axioms hull_nested
#print axioms diameter_succ_le
#print axioms iterated_diameter
#print axioms no_fault_round_one
#print axioms diameter_at_firstDeadline
#print axioms tolerance_of_input_width
#print axioms decision_in_hull
#print axioms decision_sub_le
#print axioms deadline_one_iff
#print axioms other_deadline_unchanged
#print axioms lastDeadline_unbounded_fixed_honest_width
#print axioms solves_approximate_agreement
