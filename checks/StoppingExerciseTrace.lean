import DistributedAlgorithms.StoppingTreeAgreement
import Lean.Data.Json

/-!
# A paired stopping trace

A finite witness for Exercises 6.4 and 6.10 in Nancy A. Lynch,
*Distributed Algorithms* (1996). Book processes 1–4 are Lean processes 0–3.
Boundary `t` follows `t` rounds. The ports in that row belong to the next send.
-/

namespace StoppingExerciseTrace
open DistributedAlgorithms.StoppingConsensus DistributedAlgorithms.StoppingTree
open Lean (Json toJson)

def f : Nat := 2

def input (p : Fin 4) : Nat := if p = 0 then 1 else 0

def stop (p : Fin 4) : Option Nat :=
  match p.val with
  | 0 => some 0
  | 1 => some 1
  | _ => none

/-- The emission gate consults this mask only in the sender's crash round. -/
def fragment (_t : Nat) (p q : Fin 4) : Bool :=
  match p.val with
  | 0 => q == 1
  | 1 => q == 0 || q == 2
  | _ => false

def ports (t : Nat) (p : Fin 4) : List (Fin 4) :=
  if t < f + 1 then (List.finRange 4).filter (emitted stop fragment t p) else []

-- In round 1, process 1 sends to the already stopped process 0 and to process 2.
example : live stop 1 0 = false ∧ ports 1 1 = [0, 2] := by decide
example : 1 ∈ run input stop fragment 2 2 ∧ 1 ∉ run input stop fragment 2 3 := by decide
example : lookup input stop fragment f 1 3 [0] = none := by decide

-- Follow the two relays back to the first delivery, checking only the relevant label.
example : lookup input stop fragment f 3 3 [0, 1, 2] = some 1 := by
  change treeRun input stop fragment f 3 3 ([0, 1] ++ [2]) = some 1
  rw [lookup_received, ite_eq_left (by decide)]
  change treeRun input stop fragment f 2 2 ([0] ++ [1]) = some 1
  rw [lookup_received, ite_eq_left (by decide)]
  decide

def printTrace : IO Unit := do
  for t in List.range (f + 2) do
    let keys := (List.range (t + 1)).flatMap (paths 4)
    for q in List.finRange 4 do
      let localTree := treeRun input stop fragment f t q
      let labels := keys.map fun path => (path.map Fin.val, localTree path)
      let values := (run input stop fragment t q).mergeSort
      let row := Json.mkObj [
        ("t", toJson t),
        ("q", toJson q.val),
        ("live", toJson (live stop t q)),
        ("values", toJson values),
        ("flood", toJson (observe input stop fragment 0 f t q)),
        ("tree", toJson (treeObserve input stop fragment 0 f t q)),
        ("ports", toJson ((ports t q).map Fin.val)),
        ("labels", toJson labels)]
      IO.println row.compress

end StoppingExerciseTrace

def main : IO Unit := StoppingExerciseTrace.printTrace
