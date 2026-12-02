import DistributedAlgorithms.SharedMemory.VariableTypeComposition

namespace DistributedAlgorithms.SharedMemory.VariableTypeComposition.Checks

open SplitRegisterAgreement (register)

-- Distinct owners cannot contribute equal symbols to either disjoint union.
example {I : Type} (T : I → SplitRegisterAgreement.VariableType) {i j : I}
    (h : i ≠ j) (a : (T i).Invocation) (b : (T j).Invocation) :
    (⟨i, a⟩ : (compose T).Invocation) ≠ ⟨j, b⟩ :=
  fun eq => h (congrArg Sigma.fst eq)

example {I : Type} (T : I → SplitRegisterAgreement.VariableType) {i j : I}
    (h : i ≠ j) (r : (T i).Response) (q : (T j).Response) :
    (⟨i, r⟩ : (compose T).Response) ≠ ⟨j, q⟩ :=
  fun eq => h (congrArg Sigma.fst eq)

-- A countably infinite family. The post-state includes every untouched register.
example (s : Nat → Nat) (i v : Nat) :
    (compose (fun k => register Nat k)).apply ⟨i, .write v⟩ s =
      (⟨i, .ack⟩, Function.update s i v) := by
  exact (apply_eq_iff _ _ _ _ _).2
    ⟨rfl, Function.update_self .., fun _ h => Function.update_of_ne h ..⟩

-- The sequence starts with unrelated types and non-default initial values.
-- Read both coordinates, write each one in turn, then read the updated pair.
private noncomputable abbrev cells := twoRegisters 4 "red"
private abbrev state := pairState 4 "red"

example : cells.initial = state 4 "red" := twoRegisters_initial _ _

example : cells.apply ⟨.x, .read⟩ (state 4 "red") =
    (⟨.x, .value 4⟩, state 4 "red") := read_x _ _ _

example : cells.apply ⟨.y, .read⟩ (state 4 "red") =
    (⟨.y, .value "red"⟩, state 4 "red") := read_y _ _ _

example : cells.apply ⟨.x, .write 8⟩ (state 4 "red") =
    (⟨.x, .ack⟩, state 8 "red") := write_x _ _ _ _

example : cells.apply ⟨.y, .write "blue"⟩ (state 8 "red") =
    (⟨.y, .ack⟩, state 8 "blue") := write_y _ _ _ _

example : cells.apply ⟨.x, .read⟩ (state 8 "blue") =
    (⟨.x, .value 8⟩, state 8 "blue") := read_x _ _ _

example : cells.apply ⟨.y, .read⟩ (state 8 "blue") =
    (⟨.y, .value "blue"⟩, state 8 "blue") := read_y _ _ _

-- Same initial values, same payload and even the same post-state.
example : ((twoRegisters 7 7).apply ⟨.x, .write 7⟩ (twoRegisters 7 7).initial).1 ≠
    ((twoRegisters 7 7).apply ⟨.y, .write 7⟩ (twoRegisters 7 7).initial).1 :=
  write_responses_ne _ _ _ _

#print axioms compose_initial
#print axioms unique_owner
#print axioms apply_eq_iff
#print axioms twoRegisters_initial
#print axioms read_x
#print axioms read_y
#print axioms write_x
#print axioms write_y
#print axioms write_responses_ne

end DistributedAlgorithms.SharedMemory.VariableTypeComposition.Checks
