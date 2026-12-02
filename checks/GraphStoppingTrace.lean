import DistributedAlgorithms.GraphStopping
import Lean.Data.Json

namespace DistributedAlgorithms.GraphStopping.Trace

open ByzantineConnectivity (Adjacency)
open StoppingConsensus (live)
open Lean (Json toJson)

/-- A diagnostic that makes each present port contribute to the next state. -/
private def probe : Protocol 3 Nat Nat Nat where
  init _ x := x
  send _ _ _ s := some s
  next _ _ _ received := ((List.finRange 3).map (fun p => (received p).getD 0)).sum
  decide _ t s := if t = 1 then some s else none

private def graph (g : Nat) : Adjacency 3 := fun p q =>
  if g = 0 then p.val + 1 == q.val || q.val + 1 == p.val else p != q

private def inputs : Nat → Fin 3 → Nat
  | 0 => fun _ => 2
  | 1 => (#v[2, 4, 7] : Vector Nat 3).get
  | _ => (#v[7, 4, 2] : Vector Nat 3).get

private def execution (i schedule : Nat) : Execution 3 Nat where
  input := inputs i
  stop p := match schedule with
    | 1 => if p = 1 then some 0 else none
    | 2 => if p = 1 then some 1 else none
    | 3 => if p = 1 then some 1 else if p = 0 then some 0 else none
    | _ => none
  fragment _ p q := (p == 1 && q == 0) || (p == 0 && q == 1)

private abbrev path := graph 0
private abbrev crashes := execution 1 3

-- A loopless receiver uses a local self port. Only adjacent peers have wires.
example : arrival path probe crashes 0 2 2 = none ∧
    stoppingInbox path probe crashes 0 2 2 = some 7 ∧
    arrival path probe (execution 1 0) 0 0 2 = none ∧
    arrival (graph 1) probe (execution 1 0) 0 0 2 = some 2 := by decide

-- The center receives node 0's last send. On its own crash transition the
-- center sends to the frozen node 0 and omits its other neighbor, node 2.
example : arrival path probe crashes 0 0 1 = some 2 ∧
    arrival path probe crashes 1 1 0 = some 13 ∧ arrival path probe crashes 1 1 2 = none ∧
    arrival path probe (extend crashes 1) 1 1 2 = some 13 := by decide

example : live crashes.stop 1 1 = true ∧ event path probe crashes 1 1 = some 13 ∧
    live crashes.stop 2 1 = false ∧ stoppingState path probe crashes 2 1 = 13 ∧
    event path probe crashes 2 1 = none ∧ seen path probe crashes 3 1 = some 13 := by decide

-- With observations at every live boundary, the first one can differ from
-- the last one. Node 0's only event precedes the very first transition.
private def immediate := {probe with decide := fun _ _ s => some s}

example : event path immediate crashes 0 0 = some 2 ∧ event path immediate crashes 1 0 = none ∧
    seen path immediate crashes 3 0 = some 2 ∧ event path immediate crashes 1 1 = some 13 ∧
    seen path immediate crashes 3 1 = some 4 := by decide

-- The faulty transcript supplies a real payload to node 2. Its contribution
-- to the update depends on the receive mask at that endpoint.
private def injected : Run 3 Nat Nat where
  input := inputs 1
  good p := p != 0
  faultyWire _ p q := if p = 0 ∧ q = 2 then some 97 else none

example : injected.faultyWire 0 0 2 = some 97 ∧
    inbox path probe injected 0 (state path probe injected 0) 2 0 = none ∧
    state path probe injected 1 2 = 11 ∧ state (graph 1) probe injected 1 2 = 108 := by decide

private def row (g i schedule t : Nat) (q : Fin 3) : Json :=
  let E := graph g
  let e := execution i schedule
  Json.mkObj [
    ("graph", toJson g), ("inputs", toJson i), ("schedule", toJson schedule),
    ("t", toJson t), ("q", toJson q.val), ("live", toJson (live e.stop t q)),
    ("state", toJson (stoppingState E probe e t q)), ("event", toJson (event E probe e t q)),
    ("seen", toJson (seen E probe e t q)),
    ("wire", toJson ((List.finRange 3).map (fun p => arrival E probe e t p q)))]

def rows : IO Unit := do
  for g in List.range 2 do
    for i in List.range 3 do
      for schedule in List.range 4 do
        for t in List.range 4 do
          for q in List.finRange 3 do
            IO.println (row g i schedule t q).compress

end DistributedAlgorithms.GraphStopping.Trace

def main : IO Unit := DistributedAlgorithms.GraphStopping.Trace.rows
