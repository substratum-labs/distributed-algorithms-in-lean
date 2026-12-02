import DistributedAlgorithms.StoppingPrefix
import Lean.Data.Json

namespace DistributedAlgorithms.StoppingPrefix.Trace

open StoppingRounds (Execution run event arrival)
open StoppingConsensus (live)
open StoppingReplay (adapter)
open Lean (Json toJson)

/-- A diagnostic local protocol for observing the cutoff. The validity theorem
uses its own premise `ByzantineLower.Solves P f`. -/
private def probe : ByzantineLower.Protocol 3 Nat Nat where
  init p x := p.val + 1 + (if x then 1 else 0)
  send _ _ _ s := some s
  next _ _ _ inbox := ((List.finRange 3).map (fun p => (inbox p).getD 0)).sum
  decide _ t s := if t = 1 then some (s % 2 == 1) else none

private def execution (c mask : Nat) : Execution 3 where
  input p := mask.testBit p.val
  stop p := match c with
    | 1 => if p = 0 then some 1 else none
    | 2 => if p = 0 then some 0 else if p = 2 then some 1 else none
    | 3 => if p = 0 ∨ p = 2 then some 1 else none
    | _ => none
  fragment _ p q := (p == 0 && q == 1) || (p == 2 && q == 0)

private abbrev A := adapter probe

section
private abbrev original := execution 2 0
private abbrev extended := extend original 1

-- Transition 0 retains process 0's partial send. At the cutoff, process 2
-- decides in both runs. Its outgoing wire can already differ on transition 1.
example : arrival A extended 0 0 1 = some 1 ∧ arrival A extended 0 0 2 = none ∧
    event A original 1 2 = some true ∧ event A extended 1 2 = some true ∧
    arrival A original 1 2 1 = none ∧ arrival A extended 1 2 1 = some 5 := by decide

-- One boundary later the original observer is frozen and the extension has
-- advanced. The original decision event has disappeared while its latch persists.
example : live original.stop 2 2 = false ∧ (run A original 2 2).state = 5 ∧
    live extended.stop 2 2 = true ∧ (run A extended 2 2).state = 11 ∧
    event A original 2 2 = none ∧ (run A original 2 2).seen = some true := by decide
end

private def observation (e : Execution 3) (t : Nat) (q : Fin 3) : Json :=
  let record := run A e t q
  Json.mkObj [
    ("stop", toJson (e.stop q)), ("live", toJson (live e.stop t q)),
    ("state", toJson record.state), ("event", toJson (event A e t q)),
    ("seen", toJson record.seen), ("wire", toJson ((List.finRange 3).map (fun p => arrival A e t p q)))]

def rows : IO Unit := do
  for c in List.range 4 do
    for mask in List.range 8 do
      let e := execution c mask
      for h in List.range 4 do
        let ext := extend e h
        for t in List.range 4 do
          for q in List.finRange 3 do
            let row := Json.mkObj [
              ("c", toJson c), ("mask", toJson mask), ("h", toJson h),
              ("t", toJson t), ("q", toJson q.val),
              ("original", observation e t q), ("extended", observation ext t q)]
            IO.println row.compress

end DistributedAlgorithms.StoppingPrefix.Trace

def main : IO Unit := DistributedAlgorithms.StoppingPrefix.Trace.rows
