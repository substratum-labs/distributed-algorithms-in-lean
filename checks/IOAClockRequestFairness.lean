import DistributedAlgorithms.IOA.ClockRequestFairness

namespace DistributedAlgorithms.IOA.ClockRequestFairness.Checks

-- Pin the schedules independently of their fairness classifications.
example (n : Nat) : (ticking (0, false)).events.get? n = some (.tick, (n + 1, false)) := by
  simp [ticking, Word.ofStream]

example : threeTicks.events = Word.ofList
    [(.tick, (1, false)), (.tick, (2, false)), (.tick, (3, false))] ∧
    threeTicks.stateAt 3 = (3, false) := ⟨rfl, rfl⟩

example : answered.events = Word.prepend
    [(.tick, (1, false)), (.tick, (2, false)), (.request, (2, true)),
     (.tick, (3, true)), (.tick, (4, true)), (.clock 4, (4, false))]
    (Word.ofStream fun n => (.tick, (4 + n + 1, false))) := rfl

example : unanswered.events = Word.prepend
    [(.tick, (1, false)), (.tick, (2, false)), (.request, (2, true))]
    (Word.ofStream fun n => (.tick, (2 + n + 1, true))) := rfl

/-- At the reply position a stale reading of 3 has no legal successor. -/
theorem wrong_reply (s : State) : ¬ system.step (answered.stateAt 5) (.clock 3) s :=
  fun step => (by decide : 3 ≠ 4) step.2.1

-- Every value is in the same task, but exactly the current reading has a step.
example (n v : Nat) : tasks.member .replies (.clock v) ∧
    ((∃ s, system.step (unanswered.stateAt (3 + n)) (.clock v) s) ↔ v = 2 + n) := by
  rw [(unanswered_suffix n).1]
  exact ⟨rfl, fun ⟨_, h⟩ => h.2.1, fun h => ⟨_, rfl, h, rfl⟩⟩

private theorem ticking_silent (s : State) : (ticking s).observable system = Word.ofList [] := by
  unfold Path.observable Path.actions Word.filter
  rw [Word.filterMap_filterMap]
  exact Word.filterMap_eq_nil _ _ (fun _ => rfl)

/-- Erasing internal ticks leaves just the request and reply events that occurred. -/
theorem visible_words : (ticking (0, false)).observable system = Word.ofList [] ∧
    threeTicks.observable system = Word.ofList [] ∧
    answered.observable system = Word.ofList [.request, .clock 4] ∧
    unanswered.observable system = Word.ofList [.request] := by
  refine ⟨ticking_silent _, threeTicks.observable_of_finite system rfl, ?_, ?_⟩
  · rw [answered, Path.join_observable, ticking_silent]
    change Word.prepend [Action.request, .clock 4] (Word.ofList []) = _
    simp only [Word.prepend, Word.ofList_cons]
  · rw [unanswered, Path.join_observable, ticking_silent]
    change Word.prepend [Action.request] (Word.ofList []) = _
    simp only [Word.prepend, Word.ofList_cons]

#print axioms tick_enabled
#print axioms reply_enabled_iff
#print axioms finite_unfair
#print axioms unanswered_suffix
#print axioms clock_executions
#print axioms wrong_reply
#print axioms visible_words

end DistributedAlgorithms.IOA.ClockRequestFairness.Checks
