import DistributedAlgorithms.IOA.EventualDistributedClock

open DistributedAlgorithms.IOA.EventualDistributedClock

private def relay : LocalState 3 :=
  protocolStep 2 (initState 3) [⟨0, 7⟩, ⟨0, 7⟩, ⟨0, 6⟩]

-- Repeated and reordered advertisements from one sender relay 7 but do not advance to 8.
example : relay.clock = 7 ∧ relay.clock ≠ 8 := by decide
example : relay.watermark 0 = some 7 := by decide
example : relay.watermark 1 = none := by decide

-- A second sender at the same level now enables an advance.
example : (protocolStep 2 relay [⟨1, 7⟩]).clock = 8 := by decide

-- A distinct lower observation does not support the higher quorum threshold.
example : (protocolStep 2 relay [⟨1, 5⟩]).clock = 7 := by decide

-- An unseen sender cannot contribute even at zero.
example : (protocolStep 2 (initState 3) [⟨0, 0⟩, ⟨0, 0⟩]).clock = 0 := by decide
example : (protocolStep 2 (initState 3) [⟨0, 0⟩, ⟨1, 0⟩]).clock = 1 := by decide

-- No same-cut advertisement can be mistaken for an earlier delivered occurrence.
example (E : Execution 3 1) (p q : Fin 3) (t : Nat) :
    ¬ E.delivered t t p q := by
  intro delivered
  exact (Nat.lt_irrefl t) (E.delivered_valid t t p q delivered).2

#print axioms Execution.watermark_sound
#print axioms Execution.globalMax_upper_rate
#print axioms Execution.globalMax_survivor_support
#print axioms post_gst_send_processed
#print axioms survivor_advance_one
#print axioms clocks_unbounded
#print axioms eventual_skew_globalMax
#print axioms globalMax_lower_rate
#print axioms eventual_clock
