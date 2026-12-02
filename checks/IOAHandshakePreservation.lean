import DistributedAlgorithms.IOA.HandshakePreservation

namespace DistributedAlgorithms.IOA.HandshakePreservation.Checks

open Action

/-- The second a sets the error flag. Both subsequent b outputs leave it set.
After one healthy b, another b would be disabled. -/
theorem duplicate_input :
    IsTrace responder (Word.ofList [a, a, b, b]) ∧
    ¬ alternating.accepts (Word.ofList [a, a, b, b]) ∧
    (∀ t, ¬ responder.step (a, false) b t) := by
  refine ⟨(isTrace_ofList_iff_finiteTrace ..).2 ?_, fun h => ?_, fun _ step => ?_⟩
  · refine ⟨(a, false), (b, true), [a, a, b, b], rfl, ?_, rfl⟩
    exact .cons (t := (b, false)) rfl (.cons (t := (b, true)) rfl
      (.cons (t := (b, true)) rfl (.cons rfl (.nil _))))
  · have wrong := h (i := 1) (a := a) rfl
    cases wrong
  · exact Action.noConfusion step.1

/-- The initiator accepts an unsolicited b at the start and can still emit a. -/
theorem unsolicited_input :
    IsTrace initiator (Word.ofList [b, a]) ∧ ¬ alternating.accepts (Word.ofList [b, a]) := by
  refine ⟨(isTrace_ofList_iff_finiteTrace ..).2 ?_, fun h => ?_⟩
  · exact ⟨a, b, [b, a], rfl, .cons (t := a) rfl (.cons ⟨rfl, rfl⟩ (.nil _)), rfl⟩
  · cases h (i := 0) (a := b) rfl

/-- Each preservation proof coexists with an initialized, rejected local trace. -/
example : alternating.Preserves initiator ∧ ¬ alternating.Satisfies initiator ∧
    alternating.Preserves responder ∧ ¬ alternating.Satisfies responder :=
  ⟨initiator_preserves, fun h => unsolicited_input.2 (h.2 _ unsolicited_input.1),
    responder_preserves, fun h => duplicate_input.2.1 (h.2 _ duplicate_input.1)⟩

private def ready (p : Action) : (i : Bool) → LocalState i
  | false => p
  | true => (p, false)

private theorem shared_step (p : Action) : handshake.step (ready p) p (ready (other p)) := by
  refine ⟨by change handshake.role p ≠ .absent; simp [output_role], fun i => ?_⟩
  cases i <;> cases p <;> first | rfl | exact ⟨rfl, rfl⟩

private theorem start : handshake.initial (ready a) := by intro i; cases i <;> rfl

/-- The closed product may stop immediately or after one full exchange. -/
theorem closed_examples :
    IsTrace handshake (Word.ofList []) ∧ IsTrace handshake (Word.ofList [a, b]) ∧
    ¬ IsTrace handshake (Word.ofList [a, a, b, b]) := by
  refine ⟨(isTrace_ofList_iff_finiteTrace ..).2 ⟨_, _, [], start, .nil _, rfl⟩,
    (isTrace_ofList_iff_finiteTrace ..).2 ?_, fun tr => duplicate_input.2.1 (trace_alternates tr)⟩
  refine ⟨_, _, [a, b], start, .cons (shared_step a) (.cons (shared_step b) (.nil _)), ?_⟩
  apply List.filter_eq_self.mpr
  intro x _
  simp [external, output_role]

example (f : Nat → Action) (tr : IsTrace handshake (Word.ofStream f)) : f = letter a := by
  funext n
  exact (Option.some.inj (trace_alternates tr (i := n) (a := f n) rfl)).symm

example : alternating.Satisfies handshake := ⟨signature_matches, fun _ => trace_alternates⟩

#print axioms alternating_isSafety
#print axioms initiator_preserves
#print axioms responder_preserves
#print axioms trace_alternates
#print axioms duplicate_input
#print axioms unsolicited_input
#print axioms closed_examples

end DistributedAlgorithms.IOA.HandshakePreservation.Checks
