import DistributedAlgorithms.EarlyStopping
import Lean.Data.Json

/-! Traces of locally observed early decisions. Each row follows one process
at a completed-round boundary. A missing count is reported only on an update. -/
namespace EarlyStoppingTrace
open DistributedAlgorithms.StoppingConsensus
open Lean (Json toJson)

abbrev Crash := Option (Nat × Nat)

private def four (a b c d : Crash) (p : Fin 4) : Crash :=
  match p.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

def scenario (number : Nat) : Nat × (Fin 4 → Crash) :=
  match number with
  | 0 => (0, fun _ => none)
  | 1 => (3, fun _ => none)
  | 2 => (3, four (some (0, 2)) none none none)
  | 3 => (3, four (some (0, 2)) (some (1, 4)) none none)
  | 4 => (3, four (some (1, 2)) none none none)
  | 5 => (3, four (some (2, 4)) none none none)
  | 6 => (2, four (some (0, 0)) (some (0, 8)) none none)
  | 7 => (2, four (some (0, 14)) none none (some (5, 3)))
  | _ => (3, four (some (0, 2)) (some (1, 4)) (some (2, 8)) none)

def trace : IO Unit := do
  for c in List.range 9 do
    let (f, crashes) := scenario c
    let s : Schedule 4 := fun p => (crashes p).map Prod.fst
    let g : PartialSends 4 := fun _ p q =>
      ((crashes p).map (fun (_, mask) => mask.testBit q.val)).getD false
    for mask in ([0, 1, 5, 15] : List Nat) do
      let x : Fin 4 → Nat := fun p => if mask.testBit p.val then 1 else 0
      for r in List.range 6 do
        for q in List.finRange 4 do
          let alive := live s r q
          let missing : Option Nat := match r with
            | 0 => none
            | t+1 => if alive then some (DistributedAlgorithms.EarlyStopping.missingCount q
                (DistributedAlgorithms.EarlyStopping.inbox x s g t q)) else none
          let v := DistributedAlgorithms.EarlyStopping.observe x s g 0 f r q
          IO.println (Json.arr #[toJson c, toJson mask, toJson r, toJson q.val,
            toJson alive, toJson ((run x s g r q).mergeSort), toJson missing, toJson v]).compress

end EarlyStoppingTrace

def main : IO Unit := EarlyStoppingTrace.trace
