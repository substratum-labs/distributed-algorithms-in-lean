import DistributedAlgorithms.IOA.MMTAdmissibleTrace
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.NormNum

namespace MMTAdmissibleTraceChecks

open DistributedAlgorithms.IOA
open MMTAdmissibleTrace GeneralTimedAdmissible

private def loop : MMT.Automaton Unit Bool 0 where
  base :=
    { role := fun _ => .input
      initial := fun _ => True
      step := fun _ _ _ => True
      initialized := ⟨(), trivial⟩
      step_labeled := by intro s a t h role; cases role
      input_enabled := fun _ _ _ => ⟨(), trivial⟩ }
  task := fun _ => none
  task_local := by intro a; simp
  lower := Fin.elim0
  upper := Fin.elim0
  lower_nonneg := fun c => Fin.elim0 c
  upper_pos := fun c => Fin.elim0 c
  lower_le_upper := fun c => Fin.elim0 c

private theorem compatible : MMT.Compatible loop loop := by
  intro a
  simp [loop]

private def config (t : ℝ) : MMT.Config Unit 0 :=
  ⟨(), t, Fin.elim0⟩

private theorem loop_step (a : Bool) {t t' : ℝ} (ht : t ≤ t') :
    MMT.Step loop (config t) ⟨a, t'⟩ (config t') where
  base_step := trivial
  time_ge := ht
  time_eq := rfl
  lower_bound := fun c => Fin.elim0 c
  upper_bound := fun c => Fin.elim0 c
  start_reset := fun c => Fin.elim0 c
  start_preserve := fun c => Fin.elim0 c

private theorem stopped :
    MMT.FiniteAdmissible loop (config 0) [⟨true, 0⟩, ⟨false, 0⟩] (config 0) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · exact ⟨trivial, rfl, fun c => Fin.elim0 c⟩
  · exact .cons (loop_step true (le_refl 0)) (.cons (loop_step false (le_refl 0)) (.nil _))
  · rintro ⟨c, _⟩
    exact Fin.elim0 c

private def divergent : MMT.InfiniteRun loop where
  cfg k := config k
  event k := ⟨true, (k + 1 : ℕ)⟩
  initial_ok := ⟨trivial, Nat.cast_zero, fun c => Fin.elim0 c⟩
  step_ok k := loop_step true (Nat.cast_le.mpr (Nat.le_succ k))

private theorem divergent_admissible : divergent.Admissible := by
  intro b
  exact exists_nat_gt b

private def stoppedTrace : UnitTimedTrace Bool :=
  fun k => if k = 0 then [(true, 0), (false, 0)] else []

private theorem stoppedTrace_eq :
    finiteUnitTrace loop [⟨true, 0⟩, ⟨false, 0⟩] = stoppedTrace := by
  funext k
  by_cases hk : k = 0
  · subst k
    norm_num [finiteUnitTrace, filterTimeRange, MMT.timedTrace, external, loop, stoppedTrace]
  · have h : (0 : ℝ) < (k : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
    norm_num [finiteUnitTrace, filterTimeRange, MMT.timedTrace, external, loop, stoppedTrace,
      hk, not_le_of_gt h]

private theorem stoppedTrace_project :
    projectUnitTrace loop.base.role stoppedTrace = stoppedTrace := by
  funext k
  by_cases hk : k = 0 <;>
    simp [projectUnitTrace, GeneralTimedTrace.projectTimedTrace, GeneralTimed.visible, stoppedTrace,
      loop, hk]

-- Paste two actual stopped components and retain both events in their given order.
example : MMTAdmissibleTrace.HasAdmissibleTrace (MMT.product loop loop compatible) stoppedTrace := by
  apply (MMTAdmissibleTrace.hasAdmissibleTrace_product_iff compatible stoppedTrace).mpr
  have h : MMTAdmissibleTrace.HasAdmissibleTrace loop stoppedTrace :=
    Or.inl ⟨config 0, _, config 0, stopped, stoppedTrace_eq⟩
  refine ⟨?_, ?_, ?_⟩
  · intro k
    by_cases hk : k = 0
    · subst k
      simp [stoppedTrace, GeneralTimedTrace.TimedOrdered, GeneralTimed.visible, MMT.product,
        DistributedAlgorithms.IOA.product, combinedRole, loop]
    · simp [stoppedTrace, hk, GeneralTimedTrace.TimedOrdered]
  · rwa [stoppedTrace_project]
  · rwa [stoppedTrace_project]

-- A timestamp at an interval's right endpoint belongs to the next bucket.
example : infiniteUnitTrace divergent divergent_admissible 0 = [] ∧
    infiniteUnitTrace divergent divergent_admissible 1 = [(true, 1)] := by
  constructor
  · rw [infiniteUnitTrace_eq_prefix divergent divergent_admissible 0 1 (by norm_num [divergent, config])]
    norm_num [finiteUnitTrace, filterTimeRange, MMT.InfiniteRun.prefixEvents,
      MMT.InfiniteRun.prefixFrom, divergent, MMT.timedTrace, external, loop]
  · rw [infiniteUnitTrace_eq_prefix divergent divergent_admissible 1 2 (by norm_num [divergent, config])]
    norm_num [finiteUnitTrace, filterTimeRange, MMT.InfiniteRun.prefixEvents,
      MMT.InfiniteRun.prefixFrom, divergent, MMT.timedTrace, external, loop]

-- The product cannot realize a trace that places time 1 in bucket 0.
example : ¬ MMTAdmissibleTrace.HasAdmissibleTrace (MMT.product loop loop compatible)
    (fun k => if k = 0 then [(true, 1)] else []) := by
  intro h
  have hwf := ((MMTAdmissibleTrace.hasAdmissibleTrace_product_iff compatible _).mp h).1 0
  have htime := hwf.2.2 (true, 1) (by simp)
  norm_num at htime

#print axioms infiniteUnitTrace_eq_prefix
#print axioms hasAdmissibleTrace_iff_gta
#print axioms MMTAdmissibleTrace.hasAdmissibleTrace_product_iff

end MMTAdmissibleTraceChecks
