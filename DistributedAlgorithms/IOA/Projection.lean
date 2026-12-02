import DistributedAlgorithms.IOA.ExecutionPath
import DistributedAlgorithms.IOA.FamilyProduct

/-! Execution and trace projection for compatible compositions.
Lynch, *Distributed Algorithms*, §§8.1–8.2, Theorem 8.1 (p. 211).
MIT 6.852 lecture 7, slides 24–29. -/
namespace DistributedAlgorithms.IOA

section Family

variable {ι Act : Type} {S : ι → Type} {A : (i : ι) → Automaton (S i) Act}
variable (h : FamilyCompatible A)

/-- Theorem 8.1, execution clause. Project this execution onto any component. -/
theorem family_execution_projection (r : Path ((i : ι) → S i) Act)
    (run : r.IsExecution (familyProduct A h)) (i : ι) :
    (r.project (A i) (fun s => s i)).IsExecution (A i) :=
  ⟨run.1 i, Path.project_legal run.2 (fun st => st.2 i)⟩

/-- Projecting the observable word by the full signature gives precisely the
observable word of the projected path. -/
theorem family_observable_projection (r : Path ((i : ι) → S i) Act) (i : ι) :
    (r.observable (familyProduct A h)).filter (signature (A i)) =
      (r.project (A i) (fun s => s i)).observable (A i) :=
  r.project_observable _ _ _ (family_external_signature A h i)

/-- Theorem 8.1, trace clause. The witness is the projection of a witnessing execution. -/
theorem family_trace_projection {w : Word Act} (hw : IsTrace (familyProduct A h) w) (i : ι) :
    IsTrace (A i) (w.filter (signature (A i))) := by
  obtain ⟨r, run, rfl⟩ := hw
  exact ⟨_, family_execution_projection h r run i, (family_observable_projection h r i).symm⟩

theorem family_trace_signature_eq_external {w : Word Act}
    (hw : IsTrace (familyProduct A h) w) (i : ι) :
    w.filter (signature (A i)) = w.filter (external (A i)) := by
  obtain ⟨r, _, rfl⟩ := hw
  exact r.observable_filter_eq _ _ (family_external_signature A h i)

end Family

section Binary

variable {A : Automaton S Act} {B : Automaton T Act}

/-- Forgetting finite stateful product paths gives the two finite executions
with the original projected endpoints and signature-filtered schedules. -/
theorem finite_binary_execution_projection (h : Compatible A B) (r : Path (S × T) Act)
    (legal : r.Legal (product A B h)) {xs : List (Act × (S × T))}
    (finite : r.events = Word.ofList xs) :
    Execution A r.start.1 ((xs.map Prod.fst).filter (signature A)) (r.stateAt xs.length).1 ∧
    Execution B r.start.2 ((xs.map Prod.fst).filter (signature B)) (r.stateAt xs.length).2 := by
  have run := Path.toExecution legal finite
  exact ⟨project_left A B h run, project_right A B h run⟩

/-- For finite binary paths the word projections are the original list traces. -/
theorem finite_binary_trace_projection (h : Compatible A B) (r : Path (S × T) Act)
    {xs : List (Act × (S × T))} (finite : r.events = Word.ofList xs) :
    (r.observable (product A B h)).filter (signature A) =
      Word.ofList (trace A ((xs.map Prod.fst).filter (signature A))) ∧
    (r.observable (product A B h)).filter (signature B) =
      Word.ofList (trace B ((xs.map Prod.fst).filter (signature B))) := by
  have leftLaw a : (external (product A B h) a && signature A a) = external A a := by
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [external, signature, product, combinedRole]
  have rightLaw a : (external (product A B h) a && signature B a) = external B a := by
    have hc := h a
    cases ha : A.role a <;> cases hb : B.role a <;>
      simp_all [external, signature, product, combinedRole]
  rw [r.observable_filter_eq _ _ leftLaw, r.observable_filter_eq _ _ rightLaw,
    r.observable_of_finite _ finite, Word.filter_ofList, Word.filter_ofList,
    trace_project_left A B h, trace_project_right A B h]
  exact ⟨rfl, rfl⟩

end Binary
end DistributedAlgorithms.IOA
