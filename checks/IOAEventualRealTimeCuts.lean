import DistributedAlgorithms.IOA.EventualRealTimeCuts

open DistributedAlgorithms.IOA.EventualRealTimeCuts

/-- Two distinct actors may have simultaneous services. Successive pairs
are one unit apart. -/
def pairedServiceOrder : ServiceOrder 2 where
  time := fun k => (k / 2 : Nat)
  actor := fun k => ⟨k % 2, Nat.mod_lt _ (by decide)⟩
  time_mono := by
    intro i j h
    change ((i / 2 : Nat) : ℝ) ≤ ((j / 2 : Nat) : ℝ)
    exact_mod_cast Nat.div_le_div_right (c := 2) h
  gst := 0
  spacing := 1
  spacing_pos := by norm_num
  same_actor_spacing := by
    intro i j _ h heq
    have hm : i % 2 = j % 2 := congrArg Fin.val heq
    have hdiv : i / 2 + 1 ≤ j / 2 := by omega
    exact_mod_cast hdiv

example : pairedServiceOrder.time 0 = pairedServiceOrder.time 1 := by norm_num [pairedServiceOrder]

example : pairedServiceOrder.actor 0 ≠ pairedServiceOrder.actor 1 := by decide

/-- Three service cuts cannot all be assigned the same timestamp under the
two-actor positive spacing contract. -/
example (O : ServiceOrder 2) (h : O.gst ≤ O.time 0) :
    ¬ O.time 2 ≤ O.time 0 := by
  intro htime
  have hspan : O.time 2 ≤ O.time 0 + 0 := by simpa using htime
  have hcuts := O.cutGap_lt h (show 0 ≤ 2 by decide) hspan
  norm_num [ServiceOrder.slotCount] at hcuts

#print axioms ServiceOrder.cutGap_lt
#print axioms RealTiming.toClockTiming
