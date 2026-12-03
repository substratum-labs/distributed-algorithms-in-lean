import DistributedAlgorithms.IOA.FIFOExecutions

/-! In the untimed FIFO model, fairness ensures delivery without bounding
how many other events precede it. -/

namespace DistributedAlgorithms.IOA.FIFODelay

open SerialFIFO Port FIFOExecutions FIFOExecutions.Message

/-- Send copies of one message before draining the queue at the same rate. -/
def delayed (copies : Nat) : Path (List Message) (Port × Message) where
  start := []
  events :=
    { get? := fun i =>
        if i < copies then some ((send, one), List.replicate (i + 1) one)
        else if i < 2 * copies then some ((receive, one), List.replicate (2 * copies - (i + 1)) one)
        else none
      noHoles := by
        intro i j lt present
        by_cases hi : i < copies
        · simp [hi]
        by_cases hj : j < 2 * copies
        · simp [hi, show i < 2 * copies by omega]
        · have hnc : ¬ j < copies := by omega
          simp [hj, hnc] at present }

theorem delayed_stateAt (copies i : Nat) :
    (delayed copies).stateAt i = List.replicate (min i (2 * copies - i)) one := by
  induction i with
  | zero => simp [Path.stateAt, delayed]
  | succ i ih =>
    simp only [Path.stateAt, delayed]
    by_cases beforeDrain : i < copies
    · simp [beforeDrain, Nat.min_eq_left (show i + 1 ≤ 2 * copies - (i + 1) by omega)]
    · by_cases draining : i < 2 * copies
      · simp [beforeDrain, draining,
          Nat.min_eq_right (show 2 * copies - (i + 1) ≤ i + 1 by omega)]
      · simp [beforeDrain, draining, show 2 * copies - (i + 1) = 0 by omega]
        change (delayed copies).stateAt i = []
        simpa [show 2 * copies - i = 0 by omega] using ih

theorem delayed_execution (copies : Nat) : (delayed copies).IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro i a q hit
  rw [delayed_stateAt]
  by_cases beforeDrain : i < copies
  · simp only [delayed, beforeDrain, ite_true, Option.some.injEq] at hit
    rcases hit with ⟨rfl, rfl⟩
    have hm : min i (2 * copies - i) = i := Nat.min_eq_left (by omega)
    simp [SerialFIFO.single, SerialFIFO.channel, hm, List.replicate_succ']
  · by_cases draining : i < 2 * copies
    · simp only [delayed, beforeDrain, ite_false, draining, ite_true, Option.some.injEq] at hit
      rcases hit with ⟨rfl, rfl⟩
      have hm : min i (2 * copies - i) = 2 * copies - i := Nat.min_eq_right (by omega)
      rw [hm, show 2 * copies - i = (2 * copies - (i + 1)) + 1 by omega]
      simp [SerialFIFO.single, SerialFIFO.channel, List.replicate_succ]
    · simp [delayed, beforeDrain, draining] at hit

theorem delayed_fair (copies : Nat) : (delayed copies).Fair receiveTask := by
  intro ()
  right
  intro n
  refine ⟨max n (2 * copies), Nat.le_max_left .., ?_⟩
  intro enabled
  apply (enabled_iff _).1 enabled
  rw [delayed_stateAt]
  simp [show 2 * copies - max n (2 * copies) = 0 by omega]

/-- Fairness supplies eventual delivery with no uniform bound in event counts. -/
theorem fair_delay_unbounded (steps : Nat) :
    ∃ r : Path (List Message) (Port × Message), r.IsFairExecution receiveTask ∧
      r.events.get? 0 = some ((send, one), [one]) ∧
      ∀ j ≤ steps, ¬ r.TaskOccurs receiveTask () j := by
  let r := delayed (steps + 1)
  refine ⟨r, ⟨delayed_execution _, delayed_fair _⟩, ?_, ?_⟩
  · simp [r, delayed]
  · intro j before
    rintro ⟨a, q, event, member⟩
    have lt : j < steps + 1 := by omega
    simp only [r, delayed, lt, ite_true, Option.some.injEq] at event
    obtain ⟨rfl, rfl⟩ := event
    cases (show send = receive from member)

end DistributedAlgorithms.IOA.FIFODelay
