import DistributedAlgorithms.IOA.TimedRoundConsensus
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedRoundBarrier
open DistributedAlgorithms.IOA.TimedRoundConsensus

namespace TimedRoundConsensusChecks

private def timing : TimingParams where
  a := 1
  b := 1
  d := 0
  m := 4
  ha_pos := by norm_num
  ha_le_b := le_rfl
  hd_nonneg := le_rfl
  hm_ge_two := by decide

private def event (crash k : Nat) : Event 1 :=
  if k = 0 then .idle else if k < crash then .tick 0
  else if k = crash then .crash 0 else .idle

private theorem tick_event {crash k : Nat} {p : Fin 1} :
    event crash k = .tick p ↔ 0 < k ∧ k < crash := by
  have hp : p = 0 := Subsingleton.elim _ _
  subst p
  unfold event
  split_ifs <;> simp_all [Nat.pos_iff_ne_zero]

private theorem crash_event {crash k : Nat} {p : Fin 1} :
    event crash k = .crash p ↔ 0 < k ∧ k = crash := by
  have hp : p = 0 := Subsingleton.elim _ _
  subst p
  unfold event
  split_ifs <;> simp_all <;> omega

private theorem no_recv (crash r s : Nat) (q p : Fin 1) :
    event crash r ≠ .recv q p s := by
  unfold event
  split_ifs <;> simp

private def run (crash : Nat) (hc : 0 < crash) : Execution 1 timing where
  time k := k
  event := event crash
  time_zero := by norm_num
  time_mono := by
    intro u v huv
    exact_mod_cast huv
  time_divergent := exists_nat_gt
  event_zero := rfl
  crash_unique := by
    intro u v p hu hv
    exact (crash_event.mp hu).2.trans (crash_event.mp hv).2.symm
  tick_alive := by
    intro k p hk j hj hcr
    have h₁ := (tick_event.mp hk).2
    have h₂ := (crash_event.mp hcr).2
    omega
  recv_valid := by
    intro r s q p hr
    exact (no_recv crash r s q p hr).elim
  recv_deliver := by
    intro _ _ _ _ h
    exact (h (Subsingleton.elim _ _)).elim
  recv_unique := by
    intro r s t q p hr _
    exact (no_recv crash r t q p hr).elim
  recv_fifo := by
    intro r₁ r₂ s₁ s₂ q p hr _ _
    exact (no_recv crash r₁ s₁ q p hr).elim
  tick_spacing := by
    intro u v p huv _ _
    change (u : ℝ) + 1 ≤ v
    exact_mod_cast (show u + 1 ≤ v by omega)
  tick_max_gap := by
    intro u v p huv hgap halive
    change (u : ℝ) + 1 < v at hgap
    have hs : u + 1 < v := by exact_mod_cast hgap
    have hvc : v < crash := by
      by_contra hv
      exact halive crash (by omega) (crash_event.mpr ⟨hc, rfl⟩)
    exact ⟨u + 1, by omega, by omega, tick_event.mpr ⟨by omega, by omega⟩, by
      change ((u + 1 : Nat) : ℝ) ≤ (u : ℝ) + 1
      simp⟩

private theorem safe_timeout : timing.SafeTimeout := by
  norm_num [TimingParams.SafeTimeout, timing]

/-- Round r sends on the (2r+1)-st tick and finishes at the (2r+2)-nd,
unless the process has stopped before that tick. -/
private def phaseCut (crash cut : Nat) : Option Nat :=
  if cut < crash then some cut else none

private theorem phaseCut_some {crash cut k : Nat} :
    phaseCut crash cut = some k ↔ cut < crash ∧ cut = k := by
  unfold phaseCut
  split_ifs <;> simp_all

private def trace (crash : Nat) (hc : 0 < crash) : Protocol (run crash hc) where
  send r _ := phaseCut crash (2 * r + 1)
  finish r _ := phaseCut crash (2 * r + 2)
  slots _ _ _ := true
  crash_of_omitted_slot := by simp
  send_tick := by
    intro r p s hs
    obtain ⟨hbefore, rfl⟩ := phaseCut_some.mp hs
    exact tick_event.mpr ⟨by omega, hbefore⟩
  send_after_prev_finish := by
    intro r p s hs
    obtain ⟨hbefore, rfl⟩ := phaseCut_some.mp hs
    exact ⟨2 * r + 2, phaseCut_some.mpr ⟨by omega, rfl⟩, by omega⟩
  finish_after_send := by
    intro r p k hk
    obtain ⟨hbefore, rfl⟩ := phaseCut_some.mp hk
    exact ⟨2 * r + 1, phaseCut_some.mpr ⟨by omega, rfl⟩, by omega⟩
  finish_advance := by
    intro r p k hk
    obtain ⟨hbefore, rfl⟩ := phaseCut_some.mp hk
    exact ⟨tick_event.mpr ⟨by omega, hbefore⟩, fun q hqp =>
      (hqp (Subsingleton.elim _ _)).elim⟩
  eager_send_zero := by
    intro p k hk
    obtain ⟨hkpos, hbefore⟩ := tick_event.mp hk
    exact ⟨1, by omega, phaseCut_some.mpr ⟨by omega, rfl⟩⟩
  eager_send_succ := by
    intro r p c k hfinish hck hk
    have hbefore := (tick_event.mp hk).2
    have hc := (phaseCut_some.mp hfinish).2
    exact ⟨2 * (r + 1) + 1, by omega, phaseCut_some.mpr ⟨by omega, rfl⟩⟩
  eager_finish := by
    intro r p s k hsend hsk hk
    have hbefore := (tick_event.mp hk.1).2
    have hs := (phaseCut_some.mp hsend).2
    exact ⟨2 * r + 2, by omega, phaseCut_some.mpr ⟨by omega, rfl⟩⟩

/-- A recorded send followed by a crash does not count as a completed round
or decision, even after waiting past the crash cut. -/
private theorem crash_after_send_never_decides :
    (trace 2 (by decide)).send 0 0 = some 1 ∧
      (run 2 (by decide)).event 2 = .crash 0 ∧
      ∀ k, observedDecision (trace 2 (by decide)) (fun _ => true) 0 k 0 = none := by
  refine ⟨rfl, rfl, fun k => ?_⟩
  exact observedDecision_none_of_not_finished _ _ rfl

/-- A process cannot decide on its send tick. A later crash does not retract
the decision made at the finish tick. -/
private theorem decision_cut_and_persistence :
    observedDecision (trace 3 (by decide)) (fun _ => true) 0 1 0 = none ∧
      observedDecision (trace 3 (by decide)) (fun _ => true) 0 2 0 = some true ∧
      (run 3 (by decide)).event 3 = .crash 0 ∧
      observedDecision (trace 3 (by decide)) (fun _ => true) 0 4 0 = some true := by
  let T := trace 3 (by decide)
  have hf : T.finish 0 0 = some 2 := rfl
  have hdec : observedDecision T (fun _ => true) 0 2 0 = some true := by
    rw [observedDecision_of_finish T _ hf (Nat.le_refl 2)]
    rw [actual_state_eq_run T _ safe_timeout]
    have halive := (live_succ_iff T 0 0).mpr ⟨2, hf⟩
    have hvalue := DistributedAlgorithms.StoppingConsensus.unanimous_validity
      (fun _ => true) (schedule T) (partialSends T) false true (fun _ => rfl) 0 0 halive
    simpa [DistributedAlgorithms.StoppingConsensus.decision, halive] using hvalue
  exact ⟨observedDecision_none_of_lt T _ hf (by decide), hdec, rfl,
    decision_irrevocable T _ hdec (by decide)⟩

/-- One sending tick can carry a round payload to one peer while the
other peer receives only the heartbeat. -/
private theorem directed_payload_slots :
    let sends : Nat → Fin 3 → Option Nat :=
      fun r p => if r = 0 ∧ p = 0 then some 1 else none
    let slots : DistributedAlgorithms.StoppingConsensus.PartialSends 3 :=
      fun _ _ q => q == 1
    tagOf sends slots 1 0 1 = some 0 ∧ tagOf sends slots 1 0 2 = none := by
  dsimp only
  constructor
  · unfold tagOf
    split
    · rename_i h
      have hzero : Nat.find h = 0 := Nat.eq_zero_of_le_zero
        (Nat.find_min' h (by decide))
      rw [hzero]
    · rename_i h
      exact (h ⟨0, by decide⟩).elim
  · unfold tagOf
    split
    · rename_i h
      obtain ⟨r, _, hr⟩ := h
      exact ((by decide : ((2 : Fin 3) == 1) ≠ true) hr).elim
    · rfl

#print axioms directed_payload_slots
#print axioms crash_after_send_never_decides
#print axioms decision_cut_and_persistence
#print axioms tagOf_eq_some_iff
#print axioms no_tick_after_omitted_slot
#print axioms slot_of_finish
#print axioms heard_iff_send
#print axioms emitted_iff_send
#print axioms actual_state_eq_run
#print axioms correct_finishes
#print axioms events_length_le_crashedCount
#print axioms decision_irrevocable
#print axioms uniform_agreement
#print axioms unanimous_validity
#print axioms input_validity
#print axioms correct_decides

end TimedRoundConsensusChecks
