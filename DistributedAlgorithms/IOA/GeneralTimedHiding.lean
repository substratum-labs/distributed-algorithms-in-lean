import DistributedAlgorithms.IOA.GeneralTimedAdmissible

/-! Output hiding for general timed automata (Lynch, §23.2.3). -/

namespace DistributedAlgorithms.IOA.GeneralTimed

variable {S Act : Type}
variable (A : Automaton S Act) (selected : Act → Prop) [DecidablePred selected]
variable (outputs : ∀ a, selected a → A.role a = .output)

/-- Reclassify selected outputs as internal, preserving all transitions. -/
def hideOutputs (_outputs : ∀ a, selected a → A.role a = .output) : Automaton S Act :=
  { A with
    role := fun a => if selected a then .internal else A.role a
    discrete_labeled := by
      intro s a t h
      by_cases hs : selected a
      · simp [hs]
      · simpa [hs] using A.discrete_labeled h }

theorem step_hideOutputs_iff (s t : S) (e : Event Act) :
    Step (hideOutputs A selected outputs) s e t ↔ Step A s e t := by
  cases e <;> rfl

theorem execution_hideOutputs_iff (s t : S) (es : List (Event Act)) :
    Execution (hideOutputs A selected outputs) s es t ↔ Execution A s es t := by
  constructor <;> intro run
  · induction run with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons ((step_hideOutputs_iff A selected outputs _ _ _).mp step) ih
  · induction run with
    | nil s => exact .nil s
    | cons step _ ih => exact .cons ((step_hideOutputs_iff A selected outputs _ _ _).mpr step) ih

theorem finiteRun_hideOutputs_iff (s t : S) (es : List (Event Act)) :
    FiniteRun (hideOutputs A selected outputs) s es t ↔ FiniteRun A s es t :=
  and_congr_right (fun _ => execution_hideOutputs_iff A selected outputs s t es)

private theorem visible_hideOutputs (a : Act) :
    visible (hideOutputs A selected outputs).role a =
      (visible A.role a && !decide (selected a)) := by
  by_cases h : selected a <;> simp [visible, hideOutputs, h]

/-- Hiding removes the selected occurrences and preserves the final elapsed time. -/
theorem observe_hideOutputs (now : Real) (es : List (Event Act)) :
    observe (hideOutputs A selected outputs).role now es =
      let obs := observe A.role now es
      (obs.1.filter (fun e => !decide (selected e.1)), obs.2) := by
  induction es generalizing now with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | wait d => exact ih (now + d)
    | act a =>
      rw [observe, observe, ih]
      by_cases hs : selected a
      · simp [hideOutputs, hs, outputs a hs, visible]
      · by_cases hv : visible A.role a = true <;> simp [visible_hideOutputs, hs, hv]
open GeneralTimedAdmissible

private def hideRun (r : InfiniteRun A) : InfiniteRun (hideOutputs A selected outputs) :=
  ⟨r.state, r.event, r.initial, fun k => (step_hideOutputs_iff A selected outputs _ _ _).mpr (r.step k)⟩

private def unhideRun (r : InfiniteRun (hideOutputs A selected outputs)) : InfiniteRun A :=
  ⟨r.state, r.event, r.initial, fun k => (step_hideOutputs_iff A selected outputs _ _ _).mp (r.step k)⟩

private theorem prefixObs_hideRun (r : InfiniteRun A) (lo hi : Real) (N : Nat) :
    prefixObsInRange (hideRun A selected outputs r) lo hi N =
      (prefixObsInRange r lo hi N).filter (fun e => !decide (selected e.1)) := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [prefixObsInRange, ih]
    simp only [InfiniteRun.observation, hideRun, visible_hideOutputs]
    cases r.event k with
    | wait _ => rfl
    | act a =>
      by_cases h : selected a
      · by_cases ht : lo ≤ elapsed r.event k ∧ elapsed r.event k < hi <;>
          simp [h, outputs a h, visible, ht, List.filter_append]
      · by_cases hv : visible A.role a = true
        · by_cases ht : lo ≤ elapsed r.event k ∧ elapsed r.event k < hi <;>
            simp [h, hv, ht, List.filter_append]
        · simp [h, hv]

private theorem runUnitTrace_hideRun (r : InfiniteRun A) (hr : r.Admissible)
    (hiddenAdm : (hideRun A selected outputs r).Admissible) :
    runUnitTrace (hideRun A selected outputs r) hiddenAdm =
      fun n => (runUnitTrace r hr n).filter (fun e => !decide (selected e.1)) := by
  funext n
  obtain ⟨N, hN⟩ := hr ((n + 1 : Nat) : Real)
  rw [runUnitTrace_eq_prefixObsInRange (hideRun A selected outputs r) hiddenAdm n N
      (show ((n + 1 : Nat) : Real) ≤ elapsed (hideRun A selected outputs r).event N from hN.le),
    runUnitTrace_eq_prefixObsInRange r hr n N hN.le]
  exact prefixObs_hideRun A selected outputs r _ _ _

/-- The hidden admissible traces are exactly the original admissible traces
with selected output occurrences removed in each interval. -/
theorem hasAdmissibleTrace_hideOutputs_iff (β : UnitTimedTrace Act) :
    HasAdmissibleTrace (hideOutputs A selected outputs) β ↔
      ∃ α, HasAdmissibleTrace A α ∧
        β = fun n => (α n).filter (fun e => !decide (selected e.1)) := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    let original := unhideRun A selected outputs r
    exact ⟨runUnitTrace original hr, ⟨original, hr, rfl⟩,
      runUnitTrace_hideRun A selected outputs original hr hr⟩
  · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
    exact ⟨hideRun A selected outputs r, hr, runUnitTrace_hideRun A selected outputs r hr hr⟩

end DistributedAlgorithms.IOA.GeneralTimed
