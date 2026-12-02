import DistributedAlgorithms.SimultaneousStopping
import Lean.Data.Json

namespace DistributedAlgorithms.SimultaneousStopping.Trace

open ByzantineConnectivity (Adjacency)
open GraphStopping
open StoppingConsensus (Schedule live)
open Lean (Json toJson)

private def path : Adjacency 3 := fun p q => p.val + 1 == q.val || q.val + 1 == p.val

/-- A temporal diagnostic: the local input selects a first round and value,
and a later observation can report a different value. -/
private def probe : Protocol 3 Nat Nat Nat where
  init _ x := x
  send _ _ _ s := some s
  next _ _ s _ := s
  decide _ t s := if t = s % 3 then some s else if t = 3 then some 9 else none

private def inputs : Nat → Fin 3 → Nat
  | 0 => fun _ => 6
  | 1 => fun _ => 4
  | _ => (#v[6, 4, 5] : Vector Nat 3).get

private def stops : Nat → Schedule 3
  | 0 => fun _ => none
  | 1 => (#v[some 1, some 2, some 3] : Vector (Option Nat) 3).get
  | _ => (#v[some 0, none, some 1] : Vector (Option Nat) 3).get

private def execution (i schedule : Nat) : Execution 3 Nat where
  input := inputs i
  stop := stops schedule
  fragment _ p q := p < q

-- The first boundary can vary with the input assignment, on the same graph and schedule.
example : (∀ q, firstEvent? path probe (execution 0 0) 0 q = some 6) ∧
    (∀ q, firstEvent? path probe (execution 1 0) 1 q = some 4) := by decide

private abbrev mixed := execution 2 0

-- All three uncrashed processes report 9 at time 3. Their first events were at 0, 1 and 2.
example : (∀ q, event path probe mixed 3 q = some 9 ∧
      observe path probe (replay path probe mixed) 3 q = some 9 ∧
      firstEvent? path probe mixed 3 q = none) ∧
    firstEvent? path probe mixed 0 0 = some 6 ∧
    firstEvent? path probe mixed 1 1 = some 4 ∧
    firstEvent? path probe mixed 2 2 = some 5 := by decide

example : ¬ ∃ t, ∀ q, ∃ b, FirstEvent path probe mixed q t b := by
  rintro ⟨t, common⟩
  obtain ⟨a, fa⟩ := common 0
  obtain ⟨b, fb⟩ := common 1
  have first0 := (firstEvent?_eq_some_iff path probe mixed 0 0 6).mp (by decide)
  have first1 := (firstEvent?_eq_some_iff path probe mixed 1 1 4).mp (by decide)
  have h0 := (firstEvent_unique path probe mixed first0 fa).1
  have h1 := (firstEvent_unique path probe mixed first1 fb).1
  omega

-- Node 0 decides before the very first transition and crashes on that transition.
example : (execution 2 2).stop 0 = some 0 ∧ live (execution 2 2).stop 0 0 = true ∧
    event path probe (execution 2 2) 0 0 = some 6 ∧ firstEvent? path probe (execution 2 2) 0 0 = some 6 ∧
    event path probe (execution 2 2) 1 0 = none ∧ seen path probe (execution 2 2) 1 0 = some 6 := by
  decide

private abbrev allCrash := execution 1 1

-- Node 0 first decides on its last live boundary. After every process has stopped,
-- all three records still contain 4, including node 2's record after its later output of 9.
example : allCrash.stop 0 = some 1 ∧ live allCrash.stop 1 0 = true ∧
    firstEvent? path probe allCrash 1 0 = some 4 ∧ event path probe allCrash 3 2 = some 9 ∧
    ∀ q, live allCrash.stop 4 q = false ∧ event path probe allCrash 4 q = none ∧
      seen path probe allCrash 4 q = some 4 := by decide

-- Rescuing node 0 at zero changes both event columns at time 1.
example : (replay path probe (extend (execution 1 2) 0)).good 0 = true ∧
    event path probe (execution 1 2) 1 0 = none ∧ firstEvent? path probe (execution 1 2) 1 0 = none ∧
    event path probe (extend (execution 1 2) 0) 1 0 = some 4 ∧
    firstEvent? path probe (extend (execution 1 2) 0) 1 0 = some 4 := by decide

-- Node 2 omits its last send to node 1. Extending at that very transition restores the wire.
example : arrival path probe (execution 2 2) 1 2 1 = none ∧
    arrival path probe (extend (execution 2 2) 1) 1 2 1 = some 5 := by decide

-- Separate from the grid: all inputs are 4 and every process stops on transition zero.
private def silentCrash : Execution 3 Nat := {execution 1 0 with stop := fun _ => some 0}

private theorem silent_event (t : Nat) (q : Fin 3) : event path probe silentCrash t q = none := by
  cases t with
  | zero => revert q; decide
  | succ t => simp [event, live, silentCrash]

example (t : Nat) (q : Fin 3) : silentCrash.stop q = some 0 ∧ event path probe silentCrash t q = none ∧
    firstEvent? path probe silentCrash t q = none ∧ seen path probe silentCrash t q = none := by
  refine ⟨rfl, silent_event t q, ?_, (seen_eq_none_iff path probe silentCrash t q).2
    (fun j _ => silent_event j q)⟩
  simp [firstEvent?, silent_event]

private def row (i schedule h t : Nat) (q : Fin 3) : Json :=
  let e := execution i schedule
  let ext := extend e h
  Json.mkObj [
    ("inputs", toJson i), ("schedule", toJson schedule), ("h", toJson h),
    ("t", toJson t), ("q", toJson q.val), ("live", toJson (live e.stop t q)),
    ("event", toJson (event path probe e t q)), ("first", toJson (firstEvent? path probe e t q)),
    ("seen", toJson (seen path probe e t q)), ("rescuedGood", toJson ((replay path probe ext).good q)),
    ("extendedEvent", toJson (event path probe ext t q)),
    ("extendedFirst", toJson (firstEvent? path probe ext t q))]

def rows : IO Unit := do
  for i in List.range 3 do
    for schedule in List.range 3 do
      for h in List.range 4 do
        for t in List.range 5 do
          for q in List.finRange 3 do
            IO.println (row i schedule h t q).compress

end DistributedAlgorithms.SimultaneousStopping.Trace

def main : IO Unit := DistributedAlgorithms.SimultaneousStopping.Trace.rows
