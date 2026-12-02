import DistributedAlgorithms

open DistributedAlgorithms.ResourceAllocation

#check @needsExclusion_safe_iff
#check @twoExclusion_not_from_needs
#check @solves_oneExclusion_iff_mutex
#check @HasIndependentProgress
#check @RestrictedAccess.step_access_mem
#check @RestrictedAccess.heap_frame_outside_needs
#check @Solves.active_enabled
#check @Solves.lockoutFree_of_time_bounds
#check @lemma_11_1_part1
#check @lemma_11_1_part2

example (i : Fin 2) : (dpNeeds 2 i).card = 2 :=
  dpNeeds_card (by decide) i

example : (needsExclusion (dpNeeds 4)).excluded {(0 : Fin 4), 1} :=
  (needsExclusion_pair_excluded_iff (dpNeeds 4) 0 1).mpr
    ((dp_overlap_iff_cyclicNeighbor (by decide) 0 1).mpr (.inl (by decide)))

example : (needsExclusion (dpNeeds 4)).Safe {(0 : Fin 4), 2} := by
  change ¬ (needsExclusion (dpNeeds 4)).excluded {(0 : Fin 4), 2}
  rw [needsExclusion_pair_excluded_iff, dp_overlap_iff_cyclicNeighbor (by decide)]
  rintro (h | h) <;> exact absurd h (by decide)

example : (kExclusion 3 2).Safe {(0 : Fin 3), 2} := by
  apply (kExclusion_safe_iff 3 2 _).mpr
  decide

example : ¬ Nonempty (NeedAccess (dpNeeds 4) (fun _ _ _ => Unit) 0 2) := by
  rintro ⟨access⟩
  exact (show (2 : Fin 4) ∉ dpNeeds 4 0 by decide) access.mem

#print axioms needsExclusion_safe_iff
#print axioms twoExclusion_not_from_needs
#print axioms solves_oneExclusion_iff_mutex
#print axioms RestrictedAccess.step_access_mem
#print axioms RestrictedAccess.heap_frame_outside_needs
#print axioms dp_overlap_iff_cyclicNeighbor
#print axioms Solves.active_enabled
#print axioms Solves.lockoutFree_of_time_bounds
#print axioms lemma_11_1_part1
#print axioms lemma_11_1_part2
