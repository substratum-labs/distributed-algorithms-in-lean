import DistributedAlgorithms.IOA.TimedAlternatingConsensusProgress

open DistributedAlgorithms.IOA.TimedHeartbeatDetector
open DistributedAlgorithms.IOA.TimedAlternatingConsensus

open DistributedAlgorithms.IOA.TimedAlternatingConsensusProgress

namespace TimedAlternatingConsensusChecks

private def timing : TimingParams where
  a := 1
  b := 1
  d := 0
  m := 4
  ha_pos := by norm_num
  ha_le_b := le_rfl
  hd_nonneg := le_rfl
  hm_ge_two := by decide

private def event (lastTick k : Nat) : Event 1 :=
  if k = 0 then .idle else if k ≤ lastTick then .tick 0
  else if k = lastTick + 1 then .crash 0 else .idle

private def stamp (lastTick k : Nat) : Nat :=
  if k ≤ lastTick then k else k - 1

private theorem tick_event {lastTick k : Nat} {p : Fin 1} :
    event lastTick k = .tick p ↔ 0 < k ∧ k ≤ lastTick := by
  have hp : p = 0 := Subsingleton.elim _ _
  subst p
  unfold event
  split_ifs <;> simp_all; omega

private theorem crash_event {lastTick k : Nat} {p : Fin 1} :
    event lastTick k = .crash p ↔ k = lastTick + 1 := by
  have hp : p = 0 := Subsingleton.elim _ _
  subst p
  unfold event
  split_ifs <;> simp_all; omega

private theorem no_recv (lastTick r s : Nat) (q p : Fin 1) :
    event lastTick r ≠ .recv q p s := by
  unfold event
  split_ifs <;> simp

private def run (lastTick : Nat) : Execution 1 timing where
  time k := stamp lastTick k
  event := event lastTick
  time_zero := by simp [stamp]
  time_mono := by
    intro u v huv
    exact_mod_cast (show stamp lastTick u ≤ stamp lastTick v by
      unfold stamp
      split_ifs <;> omega)
  time_divergent := by
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    refine ⟨k + 1, lt_of_lt_of_le hk ?_⟩
    exact_mod_cast (show k ≤ stamp lastTick (k + 1) by
      unfold stamp
      split_ifs <;> omega)
  event_zero := rfl
  crash_unique := by
    intro u v p hu hv
    exact (crash_event.mp hu).trans (crash_event.mp hv).symm
  tick_alive := by
    intro k p hk j hj hstop
    have h₁ := (tick_event.mp hk).2
    have h₂ := crash_event.mp hstop
    omega
  recv_valid := by
    intro r s q p hr
    exact (no_recv lastTick r s q p hr).elim
  recv_deliver := by
    intro _ _ _ _ h
    exact (h (Subsingleton.elim _ _)).elim
  recv_unique := by
    intro r s t q p hr _
    exact (no_recv lastTick r t q p hr).elim
  recv_fifo := by
    intro r₁ r₂ s₁ s₂ q p hr _ _
    exact (no_recv lastTick r₁ s₁ q p hr).elim
  tick_spacing := by
    intro u v p huv hut hvt
    have hu := (tick_event.mp hut).2
    have hv := (tick_event.mp hvt).2
    change (stamp lastTick u : ℝ) + 1 ≤ stamp lastTick v
    rw [show stamp lastTick u = u from ite_eq_left hu, show stamp lastTick v = v from ite_eq_left hv]
    exact_mod_cast (show u + 1 ≤ v by omega)
  tick_max_gap := by
    intro u v p huv hgap hlive
    have hv : v ≤ lastTick := by
      by_contra h
      exact hlive (lastTick + 1) (by omega) (crash_event.mpr rfl)
    have hu := Nat.le_trans huv hv
    change (stamp lastTick u : ℝ) + 1 < stamp lastTick v at hgap
    rw [show stamp lastTick u = u from ite_eq_left hu, show stamp lastTick v = v from ite_eq_left hv] at hgap
    have hlt : u + 1 < v := by exact_mod_cast hgap
    refine ⟨u + 1, by omega, by omega, tick_event.mpr ⟨by omega, by omega⟩, ?_⟩
    change (stamp lastTick (u + 1) : ℝ) ≤ (stamp lastTick u : ℝ) + 1
    rw [show stamp lastTick (u + 1) = u + 1 from ite_eq_left (by omega),
        show stamp lastTick u = u from ite_eq_left hu]
    simp

/-- A sole process with input zero crashes at its first decision attempt, or
    finishes the decision before its transport stops at the same timestamp. -/
private def zeroTrace (abort : Bool) : Trace (run 1) where
  input _ := false
  state k _ := if k ≤ 1 ∨ abort = true then .running 0 else .decided 0
  tag _ _ _ := none
  interrupted k := k == 1 && abort
  crashMask _ _ _ := false
  init _ := rfl
  step k p := by
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    by_cases hk : k = 1
    · subst k
      cases abort <;>
        simp [run, event, stepLocal, computedMove, localMove, Move.apply]
    · by_cases hz : k = 0
      · subst k
        simp [run, event, stepLocal]
      · have hgt : 1 < k := by omega
        have hgt' : 1 < k + 1 := by omega
        simp [run, event, stepLocal, hz, not_le_of_gt hgt, not_le_of_gt hgt']
        split <;> simp
  tag_eq _ p q := by
    have hpq : q = p := Subsingleton.elim _ _
    simp [tagOf, hpq]
  interrupted_stop {k} h := by
    have hh : k = 1 ∧ abort = true := by simpa using h
    have hk := hh.1
    subst k
    exact ⟨0, 2, rfl, by decide, rfl, rfl⟩
  decide_quiescent {k} {r} {p} ht _ _ := by
    have hk : k = 1 := by
      have h := tick_event.mp ht
      omega
    subst k
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    exact ⟨2, by decide, rfl, rfl⟩

/-- A sole process with input one advances once and decides without a peer receipt. -/
private noncomputable def oneTrace : Trace (run 2) where
  input _ := true
  state k _ := if k ≤ 1 then .running 0 else if k = 2 then .running 1 else .decided 1
  tag _ _ _ := none
  interrupted _ := false
  crashMask _ _ _ := false
  init _ := rfl
  step k p := by
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    by_cases k0 : k = 0
    · subst k
      rfl
    by_cases k1 : k = 1
    · subst k
      rfl
    by_cases k2 : k = 2
    · subst k
      have heard : ¬ HeardAny (run 2) (fun _ _ _ => none) 1 2 0 := by
        rintro ⟨p, hne, _⟩
        exact hne (Subsingleton.elim _ _)
      have ready : DistributedAlgorithms.IOA.TimedRoundBarrier.Ready (run 2) (fun _ _ _ => none) 0 2 0 := by
        intro p hne
        exact (hne (Subsingleton.elim _ _)).elim
      have move := computedMove_running_succ_decide (input := fun _ => true) heard ready
      change LocalState.decided 1 = stepLocal (Event.tick 0) (.running 1)
        (computedMove (run 2) (fun _ _ _ => none) (fun _ => true) (.running 1) 2 0)
        false 0
      rw [move]
      rfl
    · have hk : 2 < k := by omega
      have hk1 : ¬ k ≤ 1 := by omega
      have hks1 : ¬ k + 1 ≤ 1 := by omega
      have hks2 : k + 1 ≠ 2 := by omega
      simp [run, event, stepLocal, k0, not_le_of_gt hk, hk1, hks1, k2, hks2]
      split <;> simp
  tag_eq _ p q := by
    have hpq : q = p := Subsingleton.elim _ _
    simp [tagOf, hpq]
  interrupted_stop h := by cases h
  decide_quiescent {k} {r} {p} ht _ hmove := by
    have htick := tick_event.mp ht
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    have hk : k = 2 := by
      by_contra hk
      have heq : k = 1 := by omega
      subst k
      change Move.initAdvance = Move.decide r at hmove
      cases hmove
    subst k
    exact ⟨3, by decide, rfl, rfl⟩

private theorem singletonPhaseOne :
    (oneTrace.state 2 0).decision = none ∧
    (oneTrace.state 3 0).decision = some true ∧
    (run 2).time 2 = 2 ∧
    ¬ ∃ c, oneTrace.PhysicalFault c 0 := by
  refine ⟨rfl, rfl, by norm_num [run, stamp], ?_⟩
  rintro ⟨c, hc, hd⟩
  have hcut : c = 3 := crash_event.mp hc
  subst c
  cases hd

-- An interrupted attempt does not commit, even at later cuts.
private theorem interruptedAttempt :
    (zeroTrace true).AttemptedDecision 1 0 0 ∧
      ¬ (zeroTrace true).CompletedDecision 1 0 0 ∧
      ∀ k, ¬ (zeroTrace true).DecidedVal k 0 false := by
  refine ⟨⟨rfl, rfl⟩, ?_, ?_⟩
  · intro h
    cases h.2.1
  · intro k
    simp [Trace.DecidedVal, zeroTrace, LocalState.decision]

private theorem gracefulDecision :
    (zeroTrace false).CompletedDecision 1 0 0 ∧
      (zeroTrace false).DecidedVal 3 0 false ∧
      (zeroTrace false).GracefulStop 2 0 ∧
      ¬ (zeroTrace false).PhysicalFault 2 0 := by
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, ⟨rfl, rfl⟩, fun h => by cases h.2⟩

-- A matching receipt wins even if the preceding-phase barrier is ready.
example : localMove true (.running 2) true true = .relay 2 := rfl
example : localMove true (.running 2) false true = .decide 2 := rfl
example : localMove true (.running 2) false false = .noop := rfl

-- An interrupted broadcast carries the tag only on the selected direction.
example :
    tagOf (.tick (0 : Fin 3)) (.decide 1) true (fun _ q => q == 1) 0 1 = some 2 ∧
    tagOf (.tick (0 : Fin 3)) (.decide 1) true (fun _ q => q == 1) 0 2 = none := by
  decide

private theorem noFaultsSingleton : AtMostPhysicalFaults oneTrace 0 := by
  classical
  have hempty : physicalFaultSet oneTrace = ∅ := by
    ext p
    have hp : p = 0 := Subsingleton.elim _ _
    subst p
    simp [mem_physicalFaultSet, HasPhysicalFault, singletonPhaseOne.2.2.2]
  simp [AtMostPhysicalFaults, hempty]

-- Instantiate the all-population deadline on the fully timed singleton fixture.
example : ∃ k r, r ≤ 2 ∧ oneTrace.CompletedDecision k 0 r ∧ (run 2).time k ≤ 6 := by
  have hsafe : timing.SafeTimeout := by norm_num [TimingParams.SafeTimeout, timing]
  have h := termination_and_deadline_zero_faults oneTrace hsafe noFaultsSingleton (0 : Fin 1)
  norm_num [fastStep, timing] at h
  exact h

-- The zero-failure bound carries no timeout. With one failure only the larger branch wins.
example : sharpDeadline timing 0 = 6 ∧ sharpDeadline timing 1 = 11 := by
  norm_num [sharpDeadline, fastStep, timeoutStep, timing]

#print axioms noFaultsSingleton
#print axioms exists_quietPhase_le
#print axioms phase_le_of_quiet
#print axioms crash_detection_horizon
#print axioms nonquiet_sentToOrByP
#print axioms quietPhase_decided_or_fault_charged
#print axioms termination_and_deadline_zero_faults
#print axioms general_termination_and_deadline
#print axioms sharp_termination_and_deadline
#print axioms completedDecision_bounds_of_physicallyCorrect
#print axioms consensus_termination_agreement_validity
#print axioms singletonPhaseOne
#print axioms interruptedAttempt
#print axioms gracefulDecision
#print axioms attemptedDecision_never_sends_own_phase
#print axioms no_decision_attempt_at_succ_of_completed_decision
#print axioms tag_pos_originates_from_decision_attempt
#print axioms no_tag_add_two_of_completed_decision
#print axioms completedDecision_persists
#print axioms interrupted_implies_physicalFault
#print axioms uniform_agreement
#print axioms uniform_agreement_decision
#print axioms uniform_agreement_completed
#print axioms binary_validity

end TimedAlternatingConsensusChecks
