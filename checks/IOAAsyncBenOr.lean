import DistributedAlgorithms.IOA.AsyncBenOrTermination

open DistributedAlgorithms.IOA.AsyncBenOr
open MeasureTheory hiding cylinder

#print axioms quorum_intersects
#print axioms proposal_unique
#print axioms decision_locks
#print axioms locked_finish
#print axioms uniform_agreement
#print axioms uniform_validity
#print axioms correct_completes_every_round
#print axioms lucky_epoch_locks
#print axioms target_observed
#print axioms Scheduler.offers_bound
#print axioms trial_tail
#print axioms fairTape_fresh
#print axioms almost_sure_termination
#print axioms ben_or_consensus
#print axioms unanimous_decides_first_round

-- Counting three copies of one message cannot satisfy a distinct-sender wait.
example : ({(0 : Fin 3), 0, 0} : Finset (Fin 3)).card ≠ 3 - 1 := by decide

-- At n = 2f, a deciding set of size f+1 cannot be collected from only
-- the guaranteed n-f correct senders. Even first-phase quorums may be disjoint.
example : Disjoint ({0} : Finset (Fin 2)) ({1} : Finset (Fin 2)) := by decide
example : ¬ 1 < 2 - 1 := by decide

-- Revealing a single bit and reusing it for every coin fails freshness.
theorem commonTape_not_fresh :
    ¬ Fresh ((1 / 2 : ENNReal) • Measure.dirac (fun _ : Nat => false) +
      (1 / 2 : ENNReal) • Measure.dirac (fun _ : Nat => true)) := by
  intro h
  have eq := h [false] true
  simp only [Measure.real, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ (cylinder_measurable _)] at eq
  norm_num [cylinder, history] at eq

namespace PartialBroadcast

open Finset

private def C : Finset (Fin 3) := {0, 1}

private def proposalWait (r : Nat) : Wait 3 := ⟨8 * r + 3, C⟩
private def finishWait (r : Nat) : Wait 3 := ⟨8 * r + 5, C⟩

/-- Actor 2 starts its first report, which reaches actor 0 but never
reaches actor 1. The two correct actors continue with unanimous input. -/
private def trace : Trace 3 where
  entry r p := if r = 0 ∨ p ∈ C then some (8 * r - 2, false) else none
  report r p := if r = 0 ∨ p ∈ C then some (8 * r + 1) else none
  propose r p := if p ∈ C then some (proposalWait r, some false) else none
  finish r p := if p ∈ C then some (finishWait r, false, true) else none
  reportReceipt r p q :=
    if (p ∈ C ∧ q ∈ C) ∨ (r = 0 ∧ p = 2 ∧ q = 0) then some (8 * r + 2) else none
  proposalReceipt r p q :=
    if p ∈ C ∧ q ∈ C then some (8 * r + 4) else none

private theorem propose_of_mem {r p} (hp : p ∈ C) :
    trace.propose r p = some (proposalWait r, some false) := by simp [trace, hp]

private theorem finish_of_mem {r p} (hp : p ∈ C) :
    trace.finish r p = some (finishWait r, false, true) := by simp [trace, hp]

private theorem valid : Valid trace 1 (fun _ => false) (fun _ _ => false) := by
  constructor
  · intro p
    simp [trace]
  · intro r p t v
    by_cases hp : p ∈ C
    · have ht : 8 * (r + 1) - 2 = 8 * r + 5 + 1 := by omega
      simp [trace, hp, finishWait, ht, eq_comm, and_comm]
    · simp [trace, hp]
  · intro r p t h
    by_cases hp : r = 0 ∨ p ∈ C
    · refine ⟨8 * r - 2, false, by simp [trace, hp], ?_⟩
      have ht : 8 * r + 1 = t := by simpa [trace, hp] using h
      omega
    · simp [trace, hp] at h
  · intro r p q t h
    by_cases hp : (p ∈ C ∧ q ∈ C) ∨ (r = 0 ∧ p = 2 ∧ q = 0)
    · have sent : r = 0 ∨ p ∈ C := hp.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)
      have ht : 8 * r + 2 = t := by simpa [trace, hp] using h
      exact ⟨8 * r + 1, by omega, by simp [trace, sent]⟩
    · simp [trace, hp] at h
  · intro r p q t h
    by_cases hp : p ∈ C ∧ q ∈ C
    · have ht : 8 * r + 4 = t := by simpa [trace, hp] using h
      exact ⟨proposalWait r, some false, propose_of_mem hp.1, by simp [proposalWait, ← ht]⟩
    · simp [trace, hp] at h
  · intro r p w a h
    by_cases hp : p ∈ C
    · obtain ⟨rfl, rfl⟩ := Option.some.inj ((propose_of_mem hp).symm.trans h)
      refine ⟨⟨8 * r + 1, by simp [proposalWait], by simp [trace, hp]⟩, by change C.card = 3 - 1; decide,
        ?_, ?_⟩
      · intro q hq
        change q ∈ C at hq
        exact ⟨8 * r + 2, by simp [proposalWait], by simp [trace, hq, hp]⟩
      · intro b
        cases b
        · simp only [true_iff]
          exact ⟨C, subset_rfl, by decide, fun q hq => ⟨8 * r - 2, by simp [trace, hq]⟩⟩
        · simp only [Option.some.injEq, Bool.false_eq_true, false_iff]
          rintro ⟨S, _, hcard, he⟩
          obtain ⟨q, hq⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
          obtain ⟨t, ht⟩ := he q hq
          by_cases hall : r = 0 ∨ q ∈ C <;> simp [trace, hall] at ht
    · simp [trace, hp] at h
  · intro r p w b d h
    by_cases hp : p ∈ C
    · obtain ⟨rfl, rfl, rfl⟩ := Option.some.inj ((finish_of_mem hp).symm.trans h)
      have proposed {q} (hq : q ∈ C) : trace.Proposed r q false :=
        ⟨proposalWait r, propose_of_mem hq⟩
      refine ⟨⟨proposalWait r, some false, propose_of_mem hp, by simp [proposalWait, finishWait]⟩,
        by change C.card = 3 - 1; decide, ?_,
        Or.inl ⟨0, by change (0 : Fin 3) ∈ C; decide, proposed (by decide)⟩, ?_⟩
      · intro q hq
        change q ∈ C at hq
        exact ⟨8 * r + 4, by simp [finishWait], by simp [trace, hq, hp]⟩
      · simp only [true_iff]
        exact ⟨C, subset_rfl, by decide, fun _ hq => proposed hq⟩
    · simp [trace, hp] at h

private theorem fair : Fair trace 1 C := by
  constructor
  · decide
  · intro r p hp _
    simp [trace, hp]
  · intro r p q hp hq _
    simp [trace, hp, hq]
  · intro r p q hp hq _
    simp [trace, hp, hq]
  · intro r p hp _ _
    simp [trace, hp]
  · intro r p hp _ _
    simp [trace, hp]
  · intro p hp
    exact ⟨1, fun r hr => by simp [trace, hp, show r ≠ 0 by omega]⟩

private def scheduler : Scheduler 3 1 (fun _ => false) where
  trace _ := trace
  coin _ _ _ := false
  correct _ := C
  request _ := none
  valid _ := valid
  fair _ := fair
  observes _ _ _ _ := ⟨fun _ _ _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩
  requests _ _ r p := by
    simp only [reduceCtorEq, false_iff]
    rintro ⟨w, ⟨b, d, hw, hempty⟩, _⟩
    by_cases hp : p ∈ C
    · have hwait := congrArg Prod.fst (Option.some.inj ((finish_of_mem hp).symm.trans hw))
      change finishWait r = w at hwait
      subst w
      exact hempty 0 (by change (0 : Fin 3) ∈ C; decide) false ⟨proposalWait r, propose_of_mem (by decide)⟩
    · simp [trace, hp] at hw
  reveal _ _ _ _ h := by contradiction

example : trace.report 0 2 = some 1 ∧ trace.reportReceipt 0 2 0 = some 2 ∧
    trace.reportReceipt 0 2 1 = none := by decide

example : fairTape {ω | ¬ ∀ p ∈ scheduler.correct ω, ∃ r v, (scheduler.trace ω).Decided r p v} = 0 :=
  (ben_or_consensus scheduler (by decide)).2.2

end PartialBroadcast
