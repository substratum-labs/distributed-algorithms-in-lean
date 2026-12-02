import DistributedAlgorithms.StoppingReplay
import Lean.Data.Json

namespace StoppingReplayTrace

open DistributedAlgorithms
open StoppingReplay (adapter replay)
open StoppingRounds (Execution run arrival event)
open StoppingConsensus (live)
open ByzantineLower (Protocol state inbox observe)
open Lean (Json toJson)

def probe : Protocol 3 Nat Nat where
  init p x := 2 * p.val + (if x then 1 else 0)
  send p q t s :=
    if (s + q.val + t) % 5 = 4 then none else some ((s + 2 * p.val + q.val + 1) % 11)
  next q t s received :=
    let weight (p : Fin 3) := match received p with
      | none => 0
      | some m => (p.val + 1) * (m + 1)
    (s + ((List.finRange 3).map weight).sum + q.val + t) % 17
  decide _ t s := if t = 1 then some (s % 2 == 1) else none

def execution (c mask : Nat) : Execution 3 where
  input p := mask.testBit p.val
  stop p :=
    if p = 0 ∧ (c = 1 ∨ c = 3) then some 1
    else if p = 2 ∧ c = 2 then some 0
    else if p = 2 ∧ c = 3 then some 2
    else none
  fragment _ p q := (p == 0 && q == 1) || (p == 2 && q == 0)

section

private abbrev e := execution 1 5
private abbrev r := replay probe e
private abbrev P := adapter probe

-- At boundary zero, the statically bad sender is live and reaches both peers.
-- Receiver 1 also uses its self message, although no self packet crossed the wire.
example : r.good 0 = false ∧ live e.stop 0 0 = true ∧
    arrival P e 0 0 1 = some 3 ∧ arrival P e 0 0 2 = some 4 ∧
    arrival P e 0 1 1 = none ∧ inbox probe r 0 (state probe r 0) 1 1 = some 6 ∧
    (run P e 1 1).state = 7 := by decide

-- Both intended payloads are present. The crash delivers just the one to 1.
-- On the following transition even that peer hears silence.
example : probe.send 0 1 1 (run P e 1 0).state = some 6 ∧
    probe.send 0 2 1 (run P e 1 0).state = some 7 ∧
    arrival P e 1 0 1 = some 6 ∧ arrival P e 1 0 2 = none ∧
    (∀ q, arrival P e 2 0 q = none) ∧
    (run P e 2 1).state = 6 ∧ (run P e 2 2).state = 8 := by decide

-- At survivor 1 the actual observation disappears while the first decision persists.
example : event P e 0 1 = none ∧ event P e 1 1 = some true ∧
    observe probe r 2 1 = none ∧ event P e 2 1 = none ∧
    (run P e 2 1).seen = some true := by decide

-- Process 0 decides while live and then freezes. Its Byzantine ghost takes another step.
example : live e.stop 1 0 = true ∧ event P e 1 0 = some true ∧
    live e.stop 2 0 = false ∧ event P e 2 0 = none ∧ (run P e 2 0).seen = some true ∧
    (run P e 2 0).state = 15 ∧ state probe r 2 0 = 14 := by decide

end

def rows (c mask : Nat) : IO Unit := do
  let e := execution c mask
  let P := adapter probe
  let r := replay probe e
  for t in List.range 4 do
    let stopping := run P e t
    let byz := state probe r t
    for q in List.finRange 3 do
      let row := Json.mkObj [
        ("case", toJson c), ("mask", toJson mask), ("t", toJson t), ("q", toJson q.val),
        ("good", toJson (r.good q)), ("live", toJson (live e.stop t q)),
        ("state", toJson (stopping q).state),
        ("arrival", toJson ((List.finRange 3).map (fun p => arrival P e t p q))),
        ("inbox", toJson ((List.finRange 3).map (inbox probe r t byz q))),
        ("byzState", toJson (byz q)), ("byzObs", toJson (observe probe r t q)),
        ("event", toJson (event P e t q)), ("seen", toJson (stopping q).seen)]
      IO.println row.compress

end StoppingReplayTrace

def main : IO Unit := do
  for c in List.range 4 do
    for mask in List.range 8 do
      StoppingReplayTrace.rows c mask
