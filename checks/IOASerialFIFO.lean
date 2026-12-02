import DistributedAlgorithms.IOA.SerialFIFO

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.SerialFIFO
open Port

namespace SerialFIFOChecks

-- No message equality decision or inhabitant is required.
example (m : M) :
    (product (downstream M) (upstream M) (compatible M)).role (pass, m) = .output ∧
    (series M).role (pass, m) = .internal ∧ (single M).role (pass, m) = .absent :=
  ⟨rfl, rfl, rfl⟩

example {v : List (Port × M)} (h : FiniteTrace (series M) v) : FiniteTrace (single M) v :=
  (isTrace_ofList_iff_finiteTrace _ _).mp
    (SerialFIFO.trace_inclusion ((isTrace_ofList_iff_finiteTrace _ _).mpr h))

example {f : Nat → Port × M} (h : IsTrace (series M) (Word.ofStream f)) :
    IsTrace (single M) (Word.ofStream f) := SerialFIFO.trace_inclusion h

-- Both passes move the boundary in the same represented queue.
example (x y : M) :
    Represents ((twoMessagePath x y).stateAt 2) [x, y] ∧
    Represents ((twoMessagePath x y).stateAt 3) [x, y] ∧
    Represents ((twoMessagePath x y).stateAt 4) [x, y] := ⟨rfl, rfl, rfl⟩

-- Before the first pass even the oldest message cannot be received.
example (x y : M) (t : List M × List M) :
    ¬ (series M).step ((twoMessagePath x y).stateAt 2) (receive, x) t := by
  intro st
  have impossible : [] = x :: t.1 := st.2.1.2
  cases impossible

-- On the same initialized path the next receive cannot skip the older message.
-- Before hiding, the observation records the two distinct handoffs as well.
theorem distinct_run (x y : M) (different : x ≠ y) :
    (twoMessagePath x y).IsExecution (series M) ∧
    (∀ t, ¬ (series M).step ((twoMessagePath x y).stateAt 3) (receive, y) t) ∧
    (twoMessagePath x y).observable (product (downstream M) (upstream M) (compatible M)) =
      Word.ofList [(send, x), (send, y), (pass, x), (pass, y), (receive, x), (receive, y)] ∧
    (twoMessagePath x y).observable (series M) =
      Word.ofList [(send, x), (send, y), (receive, x), (receive, y)] := by
  refine ⟨twoMessage_execution x y, twoMessage_refusal different, ?_, twoMessage_observable x y⟩
  rw [Path.observable_of_finite _ _ rfl]
  rfl

#check distinct_run false true (by decide)
#print axioms simulation
#print axioms SerialFIFO.trace_inclusion
#print axioms distinct_run

end SerialFIFOChecks
