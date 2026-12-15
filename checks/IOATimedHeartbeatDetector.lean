import DistributedAlgorithms.IOA.TimedRoundBarrier
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

open DistributedAlgorithms.IOA.TimedHeartbeatDetector

namespace TimedHeartbeatDetectorChecks

private def timing : TimingParams where
  a := 4
  b := 4
  d := 6
  m := 2
  ha_pos := by norm_num
  ha_le_b := le_rfl
  hd_nonneg := by norm_num
  hm_ge_two := le_rfl

/-- Both processes tick every four units. Process 0 gets its first
heartbeat only after its second tick. Both FIFO directions are reliable. -/
private def event (k : ℕ) : Event 2 :=
  if k % 4 = 1 then .tick 0
  else if k % 4 = 2 then .tick 1
  else if k % 4 = 3 then .recv 1 0 (k - 2)
  else if 8 ≤ k then .recv 0 1 (k - 6)
  else .idle

private theorem tick_iff (k : ℕ) (p : Fin 2) :
    event k = .tick p ↔ (p = 0 ∧ k % 4 = 1) ∨ (p = 1 ∧ k % 4 = 2) := by
  fin_cases p <;> unfold event <;> split_ifs <;> simp_all

private theorem recv_iff (r s : ℕ) (q p : Fin 2) :
    event r = .recv q p s ↔
      (q = 1 ∧ p = 0 ∧ r % 4 = 3 ∧ s = r - 2) ∨
      (q = 0 ∧ p = 1 ∧ r % 4 = 0 ∧ 8 ≤ r ∧ s = r - 6) := by
  fin_cases q <;> fin_cases p <;> unfold event <;> split_ifs <;> simp_all <;> omega

private theorem alive (k : ℕ) (p : Fin 2) : aliveOf event k p := by
  intro j _
  unfold event
  split_ifs <;> simp

private def run : Execution 2 timing where
  time k := k
  event := event
  time_zero := by norm_num
  time_mono := by
    intro u v h
    exact_mod_cast h
  time_divergent := exists_nat_gt
  event_zero := rfl
  crash_unique := by
    intro k _ p h _
    exact (alive k p k le_rfl h).elim
  tick_alive := fun {k p} _ => alive k p
  recv_valid := by
    intro r s q p h
    rcases (recv_iff r s q p).mp h with ⟨rfl, rfl, hr, rfl⟩ | ⟨rfl, rfl, hr, hb, rfl⟩
    · refine ⟨by decide, (tick_iff _ _).mpr (Or.inl ⟨rfl, by omega⟩), by omega, ?_⟩
      change (r : ℝ) ≤ ((r - 2 : ℕ) : ℝ) + 6
      exact_mod_cast (show r ≤ r - 2 + 6 by omega)
    · refine ⟨by decide, (tick_iff _ _).mpr (Or.inr ⟨rfl, by omega⟩), by omega, ?_⟩
      change (r : ℝ) ≤ ((r - 6 : ℕ) : ℝ) + 6
      exact_mod_cast (show r ≤ r - 6 + 6 by omega)
  recv_deliver := by
    intro s p q ht hne
    rcases (tick_iff s p).mp ht with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
    · have hq : q = 1 := by fin_cases q <;> simp_all
      exact ⟨s + 2, (recv_iff _ _ _ _).mpr (Or.inl ⟨hq, rfl, by omega, by omega⟩)⟩
    · have hq : q = 0 := by fin_cases q <;> simp_all
      exact ⟨s + 6, (recv_iff _ _ _ _).mpr (Or.inr ⟨hq, rfl, by omega, by omega, by omega⟩)⟩
  recv_unique := by
    intro r₁ r₂ s q p h₁ h₂
    rcases (recv_iff r₁ s q p).mp h₁ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;>
      rcases (recv_iff r₂ s _ _).mp h₂ with ⟨hq, _, _, _⟩ | ⟨hq, _, _, _, _⟩ <;>
      first | contradiction | omega
  recv_fifo := by
    intro r₁ r₂ s₁ s₂ q p h₁ h₂ hs
    rcases (recv_iff r₁ s₁ q p).mp h₁ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _, _⟩ <;>
      rcases (recv_iff r₂ s₂ _ _).mp h₂ with ⟨hq, _, _, _⟩ | ⟨hq, _, _, _, _⟩ <;>
      first | contradiction | omega
  tick_spacing := by
    intro u v p huv hu hv
    rcases (tick_iff u p).mp hu with ⟨rfl, h₁⟩ | ⟨rfl, h₁⟩ <;>
      rcases (tick_iff v _).mp hv with ⟨hp, h₂⟩ | ⟨hp, h₂⟩ <;>
      try contradiction
    all_goals
      change (u : ℝ) + 4 ≤ (v : ℝ)
      exact_mod_cast (show u + 4 ≤ v by omega)
  tick_max_gap := by
    intro u v p _ hgap _
    change (u : ℝ) + 4 < (v : ℝ) at hgap
    have huv : u + 4 < v := by exact_mod_cast hgap
    let i : ℕ := if p = 0 then 1 else 2
    let w := u + 4 - (u + 4 - i) % 4
    have hi : i = 1 ∨ i = 2 := by unfold i; split <;> simp
    have hw : u < w ∧ w ≤ u + 4 ∧ w % 4 = i := by
      dsimp [w]
      omega
    refine ⟨w, hw.1, by omega, (tick_iff w p).mpr ?_, ?_⟩
    · fin_cases p <;> simp_all [i]
    · change (w : ℝ) ≤ (u : ℝ) + 4
      exact_mod_cast hw.2.1

private theorem firstAge : run.age 1 0 1 = 1 := by
  simpa only [run.age_zero] using
    run.age_succ_tick (k := 0) (q := 0) (p := 1) (by decide) (by decide)

private theorem beforeSecondTick : run.age 4 0 1 = 1 := by
  have unchanged (k : ℕ) (hk : k = 1 ∨ k = 2 ∨ k = 3) :
      run.age (k + 1) 0 1 = run.age k 0 1 := by
    apply run.age_succ_other (by decide)
    · rcases hk with rfl | rfl | rfl <;> decide
    · intro s
      rcases hk with rfl | rfl | rfl <;> simp [run, event]
  calc
    run.age 4 0 1 = run.age 3 0 1 := unchanged 3 (by decide)
    _ = run.age 2 0 1 := unchanged 2 (by decide)
    _ = run.age 1 0 1 := unchanged 1 (by decide)
    _ = 1 := firstAge

private theorem falseReport : run.reported 5 0 1 = true := by
  have hAge : run.age 5 0 1 = 2 := by
    simpa only [beforeSecondTick] using
      run.age_succ_tick (k := 4) (q := 0) (p := 1) (by decide) (by decide)
  exact (run.reported_eq_true_iff _ _ _).2
    ⟨5, le_rfl, by decide, alive 5 0, by decide, by rw [hAge]; decide⟩

/-- A too-short timeout reports a process that never crashes. -/
private theorem short_timeout_inaccurate : ¬ run.toHistory.StrongAccuracy := by
  intro ha
  exact ha 5 1 0 (alive 5 1) (alive 5 0) falseReport

/-- The delayed receipt resets the counter while the existing report persists. -/
private theorem late_receipt_does_not_retract_report :
    run.age 8 0 1 = 0 ∧ run.reported 8 0 1 = true :=
  ⟨run.age_succ_recv (alive 8 0) (show run.event 8 = .recv 0 1 2 by decide),
    run.reported_mono (by decide) falseReport⟩

#print axioms short_timeout_inaccurate
#print axioms late_receipt_does_not_retract_report
#print axioms Execution.tick_finset_elapsed
#print axioms Execution.age_provenance_window
#print axioms Execution.timeout_window_and_elapsed
#print axioms Execution.receipt_in_window_of_alive_sender
#print axioms Execution.no_false_timeout
#print axioms Execution.strong_accuracy_all_observers
#print axioms Execution.recv_time_le_crash_add_d
#print axioms Execution.crash_detection_deadline
#print axioms Execution.crash_detection_after_real_time
#print axioms Execution.toHistory_strongAccuracy
#print axioms Execution.toHistory_strongCompleteness
#print axioms Execution.toHistory_perfect
#print axioms Execution.toHistory_common_completeness_cutoff

/-- An unsafe report does not prove that the earlier packet has drained. -/
private theorem short_timeout_precedes_earlier_packet :
    run.reported 5 0 1 = true ∧ run.event 2 = .tick 1 ∧
      ¬ ∃ r < 5, run.event r = .recv 0 1 2 := by
  refine ⟨falseReport, by decide, ?_⟩
  rintro ⟨r, hr, hrecv⟩
  rcases (recv_iff r 2 0 1).mp hrecv with ⟨hzero, _⟩ | ⟨_, _, _, hlate, _⟩
  · exact (by decide : (0 : Fin 2) ≠ 1) hzero
  · omega

open DistributedAlgorithms.IOA.TimedRoundBarrier

private def roundTag : RoundTagMap 2 :=
  fun s p q => if s = 2 ∧ p = 1 ∧ q = 0 then some 7 else none

/-- The premature timeout lets the receiver advance before the tagged packet arrives. -/
private theorem short_timeout_advances_before_receipt :
    Advance run roundTag 7 5 0 ∧ ¬ Heard run roundTag 7 5 0 1 := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · intro p hp
    fin_cases p
    · exact (hp rfl).elim
    · exact Or.inr falseReport
  · rintro ⟨r, hr, s, hrecv, _, htag⟩
    have hs : s = 2 := by simpa [roundTag] using htag
    subst s
    rcases (recv_iff r 2 0 1).mp hrecv with ⟨hzero, _⟩ | ⟨_, _, _, hlate, _⟩
    · exact (by decide : (0 : Fin 2) ≠ 1) hzero
    · omega

/-- The actual delivery discharges its own round slot and no other round. -/
private theorem round_receipt_matches_tag :
    Heard run roundTag 7 8 0 1 ∧ ¬ Heard run roundTag 6 8 0 1 := by
  refine ⟨⟨8, le_rfl, 2, by decide, by decide, by decide⟩, ?_⟩
  rintro ⟨_, _, s, _, _, htag⟩
  by_cases hs : s = 2 <;> simp [roundTag, hs] at htag

#print axioms short_timeout_precedes_earlier_packet
#print axioms short_timeout_advances_before_receipt
#print axioms round_receipt_matches_tag
#print axioms reported_drains
#print axioms ready_mono
#print axioms advance_preserves_sent
#print axioms advance_not_heard_crashed_and_unsent
#print axioms advance_by

end TimedHeartbeatDetectorChecks
