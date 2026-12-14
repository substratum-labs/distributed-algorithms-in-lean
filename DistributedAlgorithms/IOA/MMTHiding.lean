import DistributedAlgorithms.IOA.ExecutionHiding
import DistributedAlgorithms.IOA.MMT

/-! Hiding output actions in an MMT automaton preserves task timing. -/
namespace DistributedAlgorithms.IOA.MMT

variable {S A : Type} {n : Nat}
variable (M : Automaton S A n) (selected : A → Prop) [DecidablePred selected]
variable (outputs : ∀ a, selected a → M.base.role a = .output)

/-- Making selected outputs internal leaves the task partition and bounds intact. -/
def hideOutputs : Automaton S A n where
  base := IOA.hideOutputs M.base selected outputs
  task := M.task
  task_local := by
    intro a
    rw [IOA.hideOutputs_role]
    by_cases hs : selected a
    · simp [hs, outputs a hs, M.task_local]
    · simpa [hs] using M.task_local a
  lower := M.lower
  upper := M.upper
  lower_nonneg := M.lower_nonneg
  upper_pos := M.upper_pos
  lower_le_upper := M.lower_le_upper

theorem step_hideOutputs_iff (s t : Config S n) (e : TimedAction A) :
    Step (hideOutputs M selected outputs) s e t ↔ Step M s e t := by
  constructor <;> intro h
  all_goals
    exact ⟨h.base_step, h.time_ge, h.time_eq, h.lower_bound, h.upper_bound,
      h.start_reset, h.start_preserve⟩

theorem execution_hideOutputs_iff (s t : Config S n) (es : List (TimedAction A)) :
    TimedExecution (hideOutputs M selected outputs) s es t ↔ TimedExecution M s es t := by
  constructor <;> intro h
  · induction h with
    | nil s => exact .nil s
    | cons st _ ih => exact .cons ((step_hideOutputs_iff M selected outputs _ _ _).mp st) ih
  · induction h with
    | nil s => exact .nil s
    | cons st _ ih => exact .cons ((step_hideOutputs_iff M selected outputs _ _ _).mpr st) ih

theorem finiteAdmissible_hideOutputs_iff (s t : Config S n) (es : List (TimedAction A)) :
    FiniteAdmissible (hideOutputs M selected outputs) s es t ↔ FiniteAdmissible M s es t := by
  change (Initial M s ∧ TimedExecution (hideOutputs M selected outputs) s es t) ∧
    ¬ HasEnabledFiniteTask M t.state ↔ FiniteAdmissible M s es t
  rw [execution_hideOutputs_iff]
  rfl

theorem infiniteRun_hideOutputs_iff (cfg : Nat → Config S n) (event : Nat → TimedAction A) :
    (∃ r : InfiniteRun (hideOutputs M selected outputs),
      r.cfg = cfg ∧ r.event = event ∧ r.Admissible) ↔
    (∃ r : InfiniteRun M, r.cfg = cfg ∧ r.event = event ∧ r.Admissible) := by
  constructor
  · rintro ⟨r, rfl, rfl, ha⟩
    exact ⟨⟨r.cfg, r.event, r.initial_ok, fun k =>
      (step_hideOutputs_iff M selected outputs _ _ _).mp (r.step_ok k)⟩, rfl, rfl, ha⟩
  · rintro ⟨r, rfl, rfl, ha⟩
    exact ⟨⟨r.cfg, r.event, r.initial_ok, fun k =>
      (step_hideOutputs_iff M selected outputs _ _ _).mpr (r.step_ok k)⟩, rfl, rfl, ha⟩

/-- Hiding erases only the selected occurrences and preserves every retained occurrence time. -/
theorem timedTrace_hideOutputs (es : List (TimedAction A)) :
    timedTrace (hideOutputs M selected outputs) es =
      (timedTrace M es).filter (fun e => !decide (selected e.action)) := by
  simp only [timedTrace, List.filter_filter]
  apply List.filter_congr
  intro e _
  change IOA.external (IOA.hideOutputs M.base selected outputs) e.action = _
  unfold IOA.external
  rw [IOA.hideOutputs_role]
  by_cases h : selected e.action <;> simp [h]

end DistributedAlgorithms.IOA.MMT
