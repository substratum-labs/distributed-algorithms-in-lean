import Mathlib.Algebra.Order.Archimedean.Real.Basic
import DistributedAlgorithms.IOA.MMTGeneralTimedInfinite

namespace MMTInfiniteChecks

open DistributedAlgorithms.IOA
open MMTGeneralTimed

private def loop : MMT.Automaton Unit Bool 0 where
  base :=
    { role := fun _ => .input
      initial := fun _ => True
      step := fun _ _ _ => True
      initialized := ⟨(), trivial⟩
      step_labeled := by intro s a t h hrole; cases hrole
      input_enabled := fun _ _ _ => ⟨(), trivial⟩ }
  task := fun _ => none
  task_local := by
    intro a
    simp
  lower := Fin.elim0
  upper := Fin.elim0
  lower_nonneg := fun c => Fin.elim0 c
  upper_pos := fun c => Fin.elim0 c
  lower_le_upper := fun c => Fin.elim0 c

private def zeroRun : MMT.InfiniteRun loop where
  cfg := fun _ => MMT.Config.mkInitial () 0
  event := fun k => ⟨k % 2 == 0, 0⟩
  initial_ok := ⟨trivial, rfl, fun c => Fin.elim0 c⟩
  step_ok := fun _ =>
    { base_step := trivial
      time_ge := le_refl 0
      time_eq := rfl
      lower_bound := fun c => Fin.elim0 c
      upper_bound := fun c => Fin.elim0 c
      start_reset := fun c => Fin.elim0 c
      start_preserve := fun c => Fin.elim0 c }

private theorem zeroRun_not_admissible : ¬ zeroRun.Admissible := by
  intro h
  obtain ⟨k, hk⟩ := h 0
  exact (lt_irrefl (0 : Real)) hk

/-- Two separate unit waits precede every action. -/
private def splitRun : GeneralTimed.InfiniteRun (toGeneralTimed loop) where
  state := fun k => ⟨(), ((k - k / 3 : Nat) : Real), Fin.elim0, Fin.elim0⟩
  event := fun k => if k % 3 = 2 then .act true else .wait 1
  initial := by
    exact ⟨trivial, Nat.cast_zero, fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
  step := by
    intro k
    split
    next hk =>
      have h : k + 1 - (k + 1) / 3 = k - k / 3 := by omega
      refine ⟨trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · exact congrArg (fun n : Nat => (n : Real)) h
      all_goals exact fun c => Fin.elim0 c
    next hk =>
      have h : k + 1 - (k + 1) / 3 = (k - k / 3) + 1 := by omega
      refine ⟨zero_lt_one, rfl, ?_, rfl, rfl, fun c => Fin.elim0 c⟩
      change ((k + 1 - (k + 1) / 3 : Nat) : Real) = ((k - k / 3 : Nat) : Real) + 1
      rw [h, Nat.cast_add, Nat.cast_one]

private theorem splitRun_has_late_actions : ∀ i, ∃ j ≥ i, ∃ a, splitRun.event j = .act a := by
  intro i
  refine ⟨3 * i + 2, by omega, true, ?_⟩
  change (if (3 * i + 2) % 3 = 2 then _ else _) = _
  rw [ite_eq_left (by omega)]

private theorem splitRun_admissible : splitRun.Admissible := by
  intro bound
  obtain ⟨i, hi⟩ := exists_nat_gt bound
  refine ⟨3 * i, ?_⟩
  rw [← infiniteRun_now_eq_elapsed splitRun]
  change bound < ((3 * i - (3 * i) / 3 : Nat) : Real)
  have h : 3 * i - (3 * i) / 3 = i + i := by omega
  rw [h, Nat.cast_add]
  exact lt_of_lt_of_le hi (le_add_of_nonneg_right (Nat.cast_nonneg i))

private def onlyWaitRun : GeneralTimed.InfiniteRun (toGeneralTimed loop) where
  state := fun k => ⟨(), (k : Real), Fin.elim0, Fin.elim0⟩
  event := fun _ => .wait 1
  initial := ⟨trivial, Nat.cast_zero, fun c => Fin.elim0 c, fun c => Fin.elim0 c⟩
  step := fun _ =>
    ⟨zero_lt_one, rfl, Nat.cast_succ _, rfl, rfl, fun c => Fin.elim0 c⟩

private theorem onlyWaitRun_lacks_late_actions :
    ¬ (∀ i, ∃ j ≥ i, ∃ a, onlyWaitRun.event j = .act a) := by
  intro h
  obtain ⟨j, _, a, e⟩ := h 0
  cases e

/-- Successive actions at time zero retain their original order, and the
translated infinite run remains Zeno. -/
example : ∃ r : GeneralTimed.InfiniteRun (toGeneralTimed loop), ∃ f : Nat → Nat,
    InfiniteActionMatch zeroRun r f ∧ f 0 < f 1 ∧
    r.event (f 0) = .act true ∧ r.event (f 1) = .act false ∧
    GeneralTimed.elapsed r.event (f 0) = 0 ∧ GeneralTimed.elapsed r.event (f 1) = 0 ∧
    ¬ r.Admissible := by
  obtain ⟨r, ⟨f, h⟩, hadm⟩ := mmt_to_gta_infiniteRun zeroRun
  exact ⟨r, f, h, h.strictMono (by decide), h.event_act 0, h.event_act 1,
    h.elapsed_eq 0, h.elapsed_eq 1, fun hr => zeroRun_not_admissible (hadm.mpr hr)⟩

/-- The reverse translation accepts split waits and places the first recovered
action at time two. -/
example : ∃ r : MMT.InfiniteRun loop, InfiniteRunMatch r splitRun ∧ r.Admissible ∧
    r.event 0 = ⟨true, 2⟩ := by
  obtain ⟨r, ⟨f, h⟩, hadm⟩ := gta_to_mmt_infiniteRun splitRun splitRun_has_late_actions
  have h2 : splitRun.event 2 = .act true := rfl
  obtain ⟨i, hi⟩ := h.surj_act 2 true h2
  have hle : f 0 ≤ 2 := by
    rw [← hi]
    exact h.strictMono.monotone (Nat.zero_le i)
  have he : splitRun.event (f 0) = .act (r.event 0).action := h.event_act 0
  have hf : f 0 = 2 := by
    have h0 : f 0 ≠ 0 := by
      intro hzero
      rw [hzero] at he
      cases he
    have h1 : f 0 ≠ 1 := by
      intro hone
      rw [hone] at he
      cases he
    omega
  refine ⟨r, ⟨f, h⟩, hadm.mpr splitRun_admissible, ?_⟩
  apply timedAction_ext
  · rw [hf, h2] at he
    exact (GeneralTimed.Event.act.inj he).symm
  · have ht := h.elapsed_eq 0
    rw [hf] at ht
    rw [← ht]
    norm_num [GeneralTimed.elapsed, GeneralTimed.Event.duration, splitRun]

/-- A run with no discrete actions has no infinite-action correspondence.
It belongs to the separate wait-only case. -/
example : ¬ ∃ r : MMT.InfiniteRun loop, InfiniteRunMatch r onlyWaitRun := by
  rintro ⟨r, hr⟩
  exact onlyWaitRun_lacks_late_actions hr.hasInfinitelyManyActions

#print axioms mmt_to_gta_infiniteRun
#print axioms gta_to_mmt_infiniteRun
#print axioms InfiniteRunMatch.admissible_iff
#print axioms InfiniteActionMatch.observation_at
#print axioms InfiniteActionMatch.observation_of_not_mem

end MMTInfiniteChecks
