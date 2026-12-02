import DistributedAlgorithms.IOA.TracePropertyDecomposition

open DistributedAlgorithms.IOA

namespace IOATracePropertyDecompositionChecks

inductive Action where
  | input | done | outside
  deriving DecidableEq

def sig : ExternalSignature Action where
  role
    | .input => .input
    | .done => .output
    | .outside => .absent
  noInternal := by intro a; cases a <;> decide

def inputs (n : Nat) := List.replicate n Action.input

def completed (n : Nat) := Word.ofList (inputs n ++ [.done])

/-- Any finite number of inputs followed by a single completion output. -/
def completion : TraceProperty Action where
  sig := sig
  accepts w := ∃ n, w = completed n
  accepts_over := by
    rintro _ ⟨n, rfl⟩
    apply (Word.over_ofList_iff ..).2
    intro a ha
    simp only [inputs, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
    rcases ha with ⟨_, rfl⟩ | rfl <;> rfl

theorem completed_in_both (n : Nat) :
    completion.safetyClosure.accepts (completed n) ∧ completion.livenessComponent.accepts (completed n) :=
  (completion.accepts_iff_safetyClosure_and_livenessComponent _).1 ⟨n, rfl⟩

theorem input_prefix_hasExtension (n : Nat) : completion.HasExtension (inputs n) :=
  ⟨completed n, ⟨n, rfl⟩, (Word.ofList_le_ofList_iff ..).2 ⟨[.done], rfl⟩⟩

/-- The prefix can still complete, so the live component does not add it. -/
theorem input_prefix_in_safety_only (n : Nat) :
    completion.safetyClosure.accepts (Word.ofList (inputs n)) ∧
    ¬ completion.livenessComponent.accepts (Word.ofList (inputs n)) := by
  have hs := (TraceProperty.safetyClosure_accepts_ofList_iff _).2 (input_prefix_hasExtension n)
  refine ⟨hs, fun hl => ?_⟩
  obtain ⟨k, eq⟩ := (completion.accepts_iff_safetyClosure_and_livenessComponent _).2 ⟨hs, hl⟩
  have last : (completed k).get? k = some .done := by
    simp [completed, Word.ofList, inputs]
  rw [← eq] at last
  have mem : .done ∈ inputs n := List.mem_of_getElem? last
  simp [inputs, List.mem_replicate] at mem

def inputStream := Word.ofStream (fun _ => Action.input)

private theorem input_cut (n : Nat) : Word.ofList (inputStream.finiteCut n) = Word.ofList (inputs n) := by
  apply Word.ext
  funext i
  change (inputStream.finiteCut n)[i]? = (inputs n)[i]?
  rw [Word.get?_finiteCut, inputs, List.getElem?_replicate]
  rfl

private theorem stream_not_in_liveness (f : Nat → Action) :
    ¬ completion.livenessComponent.accepts (Word.ofStream f) := by
  have infinite (xs : List Action) : Word.ofStream f ≠ Word.ofList xs := by
    intro eq
    have atEnd := congrArg (fun w : Word Action => w.get? xs.length) eq
    simp [Word.ofStream, Word.ofList] at atEnd
  rintro (⟨n, eq⟩ | ⟨xs, eq, _, _⟩)
  · exact infinite _ eq
  · exact infinite xs eq

theorem input_stream_in_safety_only :
    completion.safetyClosure.accepts inputStream ∧ ¬ completion.livenessComponent.accepts inputStream := by
  constructor
  · have safe := TraceProperty.safetyClosure_isSafety (P := completion) ⟨completed 0, 0, rfl⟩
    apply safe.limitClosed inputStream.finiteCut inputStream.finiteCut_mono _ inputStream.isLUB_finiteCuts
    intro n
    rw [input_cut]
    exact (input_prefix_in_safety_only n).1
  · exact stream_not_in_liveness _

/-- Stop adding inputs after stage `k`. The finite limit is still in the safety closure. -/
theorem stabilizing_input_limit (k : Nat) :
    IsLUB (Set.range (fun n => Word.ofList (inputs (min n k)))) (Word.ofList (inputs k)) ∧
    completion.safetyClosure.accepts (Word.ofList (inputs k)) := by
  have mono : Monotone (fun n => Word.ofList (inputs n)) := by
    simpa only [input_cut] using inputStream.finiteCut_mono
  have inc : Monotone (fun n => Word.ofList (inputs (min n k))) :=
    fun _ _ h => mono (by omega)
  have limit : IsLUB (Set.range (fun n => Word.ofList (inputs (min n k)))) (Word.ofList (inputs k)) := by
    constructor
    · rintro _ ⟨n, rfl⟩
      exact mono (Nat.min_le_right n k)
    · intro _ upper
      simpa only [Nat.min_self] using upper (Set.mem_range_self k)
  have safe := TraceProperty.safetyClosure_isSafety (P := completion) ⟨completed 0, 0, rfl⟩
  exact ⟨limit, safe.limitClosed _ inc (fun n => (input_prefix_in_safety_only (min n k)).1) limit⟩

def afterCompletion : List Action := [.done, .input]

private theorem afterCompletion_over : (Word.ofList afterCompletion).Over sig.external := by
  apply (Word.over_ofList_iff ..).2
  simp [afterCompletion, sig, ExternalSignature.external]

theorem after_completion_no_extension : ¬ completion.HasExtension afterCompletion := by
  rintro ⟨_, ⟨n, rfl⟩, pre⟩
  cases n with
  | zero =>
    have impossible : (none : Option Action) = some .input := pre (i := 1) rfl
    contradiction
  | succ n =>
    have impossible := pre (i := 0) (a := .done) rfl
    simp [completed, Word.ofList, inputs, List.replicate_succ] at impossible

theorem after_completion_in_liveness_only :
    completion.livenessComponent.accepts (Word.ofList afterCompletion) ∧
    ¬ completion.safetyClosure.accepts (Word.ofList afterCompletion) :=
  ⟨Or.inr ⟨_, rfl, afterCompletion_over, after_completion_no_extension⟩,
    fun hs => after_completion_no_extension ((TraceProperty.safetyClosure_accepts_ofList_iff _).1 hs)⟩

theorem after_completion_no_safety_extension : ¬ completion.safetyClosure.HasExtension afterCompletion :=
  fun ⟨_, hs, pre⟩ => after_completion_no_extension (hs _ pre)

theorem completion_safetyClosure_not_live : ¬ completion.safetyClosure.IsLive :=
  fun live => after_completion_no_safety_extension (live afterCompletion afterCompletion_over)

def afterCompletionStream := Word.ofStream (fun | 0 => Action.done | _+1 => .input)

/-- Only finite dead ends are added. Continuing an admissible dead end forever
produces a word outside both components. -/
theorem infinite_after_completion_in_neither :
    afterCompletionStream.Over sig.external ∧
    ¬ completion.safetyClosure.accepts afterCompletionStream ∧
    ¬ completion.livenessComponent.accepts afterCompletionStream := by
  have pre : Word.ofList afterCompletion ≤ afterCompletionStream := by
    intro i a ha
    cases i with
    | zero => exact ha
    | succ i =>
      cases i with
      | zero => exact ha
      | succ i => simp [afterCompletion, Word.ofList] at ha
  refine ⟨(Word.over_ofStream_iff ..).2 ?_, fun hs => after_completion_no_extension (hs _ pre),
    stream_not_in_liveness _⟩
  intro i
  cases i <;> rfl

theorem outside_rejected :
    ¬ completion.safetyClosure.accepts (Word.ofList [.outside]) ∧
    ¬ completion.livenessComponent.accepts (Word.ofList [.outside]) :=
  ⟨fun hs => Bool.noConfusion (completion.safetyClosure.accepts_over hs 0 .outside rfl),
    fun hl => Bool.noConfusion (completion.livenessComponent.accepts_over hl 0 .outside rfl)⟩

def emptyOnly : TraceProperty Action where
  sig := ⟨fun _ => .absent, fun _ => by decide⟩
  accepts w := w = Word.ofList []
  accepts_over := by
    rintro w rfl
    exact (Word.over_ofList_iff ..).2 (by simp)

theorem empty_signature_equal_extension : emptyOnly.HasExtension [] :=
  ⟨Word.ofList [], rfl, le_rfl⟩

/-- On an empty interface each witness accepts exactly the empty word. -/
theorem empty_signature_components (w : Word Action) :
    (emptyOnly.safetyClosure.accepts w ↔ w = Word.ofList []) ∧
    (emptyOnly.livenessComponent.accepts w ↔ w = Word.ofList []) := by
  have uniqueWord (over : w.Over emptyOnly.sig.external) : w = Word.ofList [] := by
    apply Word.ext
    funext i
    change w.get? i = none
    cases ha : w.get? i with
    | none => rfl
    | some a => exact Bool.noConfusion (over i a ha)
  have both := (emptyOnly.accepts_iff_safetyClosure_and_livenessComponent (Word.ofList [])).1 rfl
  exact ⟨⟨fun hs => uniqueWord (emptyOnly.safetyClosure.accepts_over hs), fun eq => eq ▸ both.1⟩,
    ⟨fun hl => uniqueWord (emptyOnly.livenessComponent.accepts_over hl), fun eq => eq ▸ both.2⟩⟩

/-- An empty language has no extension even for the cut of length zero. -/
theorem empty_language_closure_not_safety (P : TraceProperty Act) (empty : ∀ w, ¬ P.accepts w) :
    ¬ P.safetyClosure.IsSafety := by
  intro safe
  obtain ⟨w, hw⟩ := safe.nonempty
  obtain ⟨v, accepted, _⟩ := hw (w.finiteCut 0) (w.isLUB_finiteCuts.1 (Set.mem_range_self 0))
  exact empty v accepted

#print axioms Word.exists_stage_of_ofList_le_isLUB
#print axioms TraceProperty.HasExtension
#print axioms TraceProperty.safetyClosure
#print axioms TraceProperty.safetyClosure_contains
#print axioms TraceProperty.safetyClosure_accepts_ofList_iff
#print axioms TraceProperty.safetyClosure_isSafety
#print axioms TraceProperty.safetyClosure_least
#print axioms TraceProperty.livenessComponent
#print axioms TraceProperty.livenessComponent_isLive
#print axioms TraceProperty.accepts_iff_safetyClosure_and_livenessComponent
#print axioms TraceProperty.exists_safety_liveness_decomposition

#print axioms completed_in_both
#print axioms input_prefix_hasExtension
#print axioms input_prefix_in_safety_only
#print axioms input_stream_in_safety_only
#print axioms stabilizing_input_limit
#print axioms after_completion_no_extension
#print axioms after_completion_in_liveness_only
#print axioms after_completion_no_safety_extension
#print axioms completion_safetyClosure_not_live
#print axioms infinite_after_completion_in_neither
#print axioms outside_rejected
#print axioms empty_signature_equal_extension
#print axioms empty_signature_components
#print axioms empty_language_closure_not_safety

end IOATracePropertyDecompositionChecks
