import DistributedAlgorithms.SharedMemory.CanonicalAtomicObject

namespace DistributedAlgorithms.SharedMemory.CanonicalObject
open DistributedAlgorithms.IOA

private def register : VariableType Nat (Option Nat) Nat where
  init := 0
  apply s
    | none => (s, s)
    | some x => (x, x)

private def twoStops (i : Nat) : ExtAction (Option Nat) Nat :=
  .stop (if i = 0 then 3 else 9)

private theorem twoStopsPrefix (n : Nat) : AtomicTracePrefix register twoStops n [] := by
  refine ⟨⟨?_, ?_, ?_⟩, .nil, by simp, ?_, ?_⟩
  · intro s j p hj hs hs'
    exact ⟨fun _ h => by simp [twoStops] at h, fun _ h => by simp [twoStops] at h⟩
  · intro r p y hr h
    simp [twoStops] at h
  · intro i j p x₁ x₂ hj hi h h'
    simp [twoStops] at h
  · simp
  · intro r p y hr h
    simp [twoStops] at h

/-- The finite stopped ports need continually available internal task turns.
The external trace remains exactly the two original stops. -/
example : ∃ (exec : InfiniteExecution (canonicalAutomaton register)) (len : Nat),
    WeaklyFair register exec ∧ WellFormedInfiniteInputs exec ∧
    (∀ k, len ≤ k → ∃ p, exec.action k = .dummy p) ∧
    (∀ k, len ≤ k → trace (canonicalAutomaton register) (exec.prefixActions k) =
      [.stop 3, .stop 9]) := by
  have complete : TraceCompleteThrough twoStops 2 := by
    intro i p x hi h
    simp [twoStops] at h
  obtain ⟨exec, len, fair, wf, dummy, h⟩ := fair_realize_finite_stopped_trace
    (twoStopsPrefix 2) complete (q := 3) (s := 0) (by decide) rfl
  exact ⟨exec, len, fair, wf, dummy, fun k hk => (h k hk).trans rfl⟩

example : Nonempty (AtomicTraceWitness register twoStops) :=
  atomicTraceWitness_of_finite_prefixes (fun n => ⟨[], twoStopsPrefix n⟩)

private def callThenStop (i : Nat) : ExtAction (Option Nat) Nat :=
  if i = 0 then .invoke 3 (some 7) else .stop 3

/-- A stop at event index 1 allows cut 1, but forbids an effect at cut 2. -/
example (w : AtomicTracePrefix register callThenStop 2 [(0, 2)]) : False := by
  obtain ⟨_, _, p, x, hinv, noStop, _⟩ := w.invocation (0, 2) (by simp)
  have hp : (3 : Nat) = p := (ExtAction.invoke.inj (show
    ExtAction.invoke 3 (some 7) = ExtAction.invoke p x from hinv)).1
  subst p
  exact noStop 1 (by decide) rfl

#print axioms atomicTraceWitness_of_finite_prefixes
#print axioms realize_stop_aware_prefixes
#print axioms fair_realize_finite_stopped_trace

end DistributedAlgorithms.SharedMemory.CanonicalObject
