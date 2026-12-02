import DistributedAlgorithms.HSElection
open DistributedAlgorithms.HS

def twoIds (i : Fin 2) : Nat := i.val + 1

def twoMax : Fin 2 := ⟨1, by decide⟩

-- Both ports have the same destination, while the packets retain distinct sides.
example : route twoMax .left = route twoMax .right := by decide
example :
    Transit.mk twoMax (.reply (twoIds twoMax) 0 .left) ∈ (execute twoIds 1).flight ∧
    Transit.mk twoMax (.reply (twoIds twoMax) 0 .right) ∈ (execute twoIds 1).flight := by
  have hinj : Function.Injective twoIds := by
    intro a b h
    apply Fin.ext
    simp only [twoIds] at h
    omega
  have hmax : ∀ i, twoIds i ≤ twoIds twoMax := by
    intro i
    have hi := i.isLt
    simp only [twoIds, twoMax]
    omega
  have hl : Transit.mk (route twoMax .left) (.out (twoIds twoMax) 0 .left (2 ^ 0 - 1)) ∈
      (execute twoIds 0).flight := by decide
  have hr : Transit.mk (route twoMax .right) (.out (twoIds twoMax) 0 .right (2 ^ 0 - 1)) ∈
      (execute twoIds 0).flight := by decide
  simpa using maximum_short_phase_replies twoIds hinj twoMax hmax 0 0 (by decide) hl hr

#print axioms DistributedAlgorithms.HS.directedOffset_forward
#print axioms DistributedAlgorithms.HS.directedOffset_backward
#print axioms DistributedAlgorithms.HS.maximum_short_probe_reply
#print axioms DistributedAlgorithms.HS.maximum_short_phase_replies

-- Neither phase reachability nor delivery of confirmations is a caller premise.
example {n : Nat} [NeZero n] (ids : Fin n → Nat) (h : Function.Injective ids) :
    ∃ i t, ((execute ids t).nodes i).announced = true ∧
      ∀ u j, ((execute ids u).nodes j).announced = true → u = t ∧ j = i := by
  obtain ⟨i, _, ⟨t, ht⟩, unique⟩ := elects_unique_maximum ids h
  refine ⟨i, t, ht, ?_⟩
  intro u j hj
  have same := unique u j hj
  subst j
  refine ⟨?_, rfl⟩
  rcases Nat.lt_trichotomy u t with earlier | eq | later
  · have := no_later_announcement ids i u t hj earlier
    simp_all
  · exact eq
  · have := no_later_announcement ids i t u ht later
    simp_all

#print axioms DistributedAlgorithms.HS.no_later_announcement
#print axioms DistributedAlgorithms.HS.maximum_elected_eventually
#print axioms DistributedAlgorithms.HS.elects_unique_maximum
