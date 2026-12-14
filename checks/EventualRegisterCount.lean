import DistributedAlgorithms.MutualExclusion.EventualRegisterCount

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.LocalReplay (Signature)
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.RegisterCount
open DistributedAlgorithms.MutualExclusion.EventualRegisterCount

#print axioms processClock
#print axioms roundSuffix_eventuallyTimed
#print axioms prefix_extension_of_period
#print axioms prefix_extension
#print axioms roundSuffix_not_lowerBounded_of_lt
#print axioms roundSuffix_not_upperBounded_of_gt
#print axioms eventualEntryFinite
#print axioms eventualExitFinite
#print axioms eventualDrainFinite
#print axioms covering_induction_of_steps
#print axioms theorem_24_7

private def signature : Signature 2 where
  Var := Unit
  Value _ := Unit
  Proc _ := Unit
  User _ := Unit
  Port _ _ := Unit
  Local _ := Unit
  Access _ _ := Unit
  Private _ := Unit

private def machine : Machine signature where
  procStart _ _ := True
  varStart _ _ := True
  userStart _ _ := True
  procInit _ := ⟨(), trivial⟩
  varInit _ := ⟨(), trivial⟩
  userInit _ := ⟨(), trivial⟩
  port _ _ _ := True
  localStep _ _ _ := True
  ready _ _ := True
  outcome _ _ _ _ _ := True
  accessTotal _ _ _ _ := ⟨(), (), trivial⟩
  userPort _ _ _ := True
  privateStep _ _ _ := True
  procInput _ _ := ⟨(), trivial⟩
  userInput _ _ := ⟨(), trivial⟩

private theorem enabled (s : Config (cyclic signature)) (_ : Reachable machine (cyclic signature) s)
    (i) (_ : Active (regionAt (cyclic signature) s i)) : Enabled machine (cyclic signature) s i :=
  (enabled_iff_local machine _ s i).mpr ⟨.internal (), (), trivial⟩

private def start : Config (cyclic signature) :=
  (⟨fun _ => (), fun _ => ()⟩, fun _ => .remainder)

private def pulse : Label signature := ⟨0, .internal ()⟩

private theorem pulse_step (s : Config (cyclic signature)) :
    (closed machine (cyclic signature)).step s pulse s :=
  ⟨⟨⟨trivial, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

-- Two owned actions in the prefix share a timestamp. The strict positive lower
-- bound only starts at stabilization. The real bounded suffix can use equality.
example : ∃ s : Config (cyclic signature), ∃ e : EventuallyTimedExecution machine 1 1,
    e.boundary = s ∧ e.prefixRun.actions = [⟨0, .port .input .tryEntry⟩, pulse, pulse] ∧
    e.prefixRun.times = [0, 0, 0] ∧ regionAt (cyclic signature) s 0 = .trying ∧
    e.suffix.TimeDivergent := by
  obtain ⟨s, request, trying, _, _⟩ :=
    try_step_cyclic (i := (0 : Fin 2)) machine (s := start) rfl
  let pref : TimedPrefix machine s :=
    { init := start
      actions := [⟨0, .port .input .tryEntry⟩, pulse, pulse]
      exec := ⟨⟨⟨fun _ => trivial, fun _ => trivial⟩, fun _ => rfl⟩,
        .cons request (.cons (pulse_step s) (.cons (pulse_step s) (.nil s)))⟩
      times := [0, 0, 0]
      times_len := rfl
      times_mono := by simp
      boundTime := 0
      bound_nonneg := le_rfl
      times_in_bounds := by simp }
  obtain ⟨e, hb, ha, ht, _, _, _⟩ :=
    prefix_extension enabled pref (lower := 1) (upper := 1) (by norm_num) le_rfl
  exact ⟨s, e, hb, ha, ht, trying, e.timed.divergent⟩

-- The same scheduler misses the lower bound if it visits too early, and the
-- upper bound if it stalls a process already trying at stabilization.
example (s : Config (cyclic signature)) (reach : Reachable machine (cyclic signature) s)
    (trying : regionAt (cyclic signature) s 0 = .trying) :
    ¬ (roundSuffix machine s 0 1).LowerBounded 2 0 ∧
    ¬ (roundSuffix machine s 0 3).UpperBounded 2 0 :=
  ⟨roundSuffix_not_lowerBounded_of_lt enabled reach (Or.inl trying) 0 (by norm_num),
   roundSuffix_not_upperBounded_of_gt (A := machine) (Or.inl trying) 0 (by norm_num)⟩
