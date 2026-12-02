import DistributedAlgorithms.IOA

namespace DistributedAlgorithms.IOA

/-- Finite external behavior exists when an initialized finite schedule has this trace. -/
def FiniteTrace (A : Automaton S Act) (w : List Act) : Prop :=
  ∃ s t as, A.initial s ∧ Execution A s as t ∧ trace A as = w

/-- Hidden actions retain their steps; absent actions remain absent. -/
def hide (A : Automaton S Act) (H : Act → Bool) : Automaton S Act where
  role a := if A.role a = .absent then .absent else if H a then .internal else A.role a
  initial := A.initial
  step := A.step
  initialized := A.initialized
  step_labeled := by
    intro s a t st
    have ha := A.step_labeled st
    simp [ha]
    split <;> simp_all
  input_enabled := by
    intro s a ha
    have orig : A.role a = .input := by
      by_cases absent : A.role a = .absent
      · simp [absent] at ha
      · by_cases hidden : H a = true
        · simp [absent, hidden] at ha
        · simpa [absent, hidden] using ha
    exact A.input_enabled s a orig

theorem execution_hide_iff (A : Automaton S Act) (H : Act → Bool)
    (s t : S) (as : List Act) :
    Execution (hide A H) s as t ↔ Execution A s as t := by
  constructor <;> intro run <;> induction run with
  | nil => exact .nil _
  | cons st _ ih => exact .cons st ih

theorem trace_hide (A : Automaton S Act) (H : Act → Bool) (as : List Act) :
    trace (hide A H) as = (trace A as).filter (fun a => !H a) := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    cases hr : A.role a <;> cases hh : H a <;>
      simp_all [trace, external, hide]

theorem finiteTrace_hide_iff (A : Automaton S Act) (H : Act → Bool) (w : List Act) :
    FiniteTrace (hide A H) w ↔
      ∃ v, FiniteTrace A v ∧ v.filter (fun a => !H a) = w := by
  constructor
  · rintro ⟨s,t,as,init,run,tr⟩
    exact ⟨trace A as, ⟨s,t,as,init,(execution_hide_iff A H s t as).mp run,rfl⟩,
      (trace_hide A H as).symm.trans tr⟩
  · rintro ⟨v, ⟨s,t,as,init,run,tr⟩, filtered⟩
    exact ⟨s,t,as,init,(execution_hide_iff A H s t as).mpr run,
      (trace_hide A H as).trans (by rw [tr]; exact filtered)⟩

end DistributedAlgorithms.IOA
