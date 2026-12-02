import DistributedAlgorithms.OptEIGStop
import Lean.Data.Json

namespace OptEIGStopChecks
open DistributedAlgorithms OptEIGStop
open StoppingConsensus (Schedule PartialSends live emitted)

-- Freeze the public statements against fresh inputs, schedules, fragments and values.
section Interface
open DistributedAlgorithms.StoppingTree (paths)
variable {n : Nat} {V : Type} [DecidableEq V]
variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (f : Nat)

example (t : Nat) (v : Fin n) (h : live s (t+1) v = false) :
    run x s g f (t+1) v = run x s g f t v :=
  frozen x s g f t v h

example (own : V) (box : Fin n → Option (Report n V)) :
    ((children box).find? (fun r => r.value != own)).map Report.value =
      SparseStopping.firstDifferent own (fun u => (box u).map Report.value) :=
  first_projects own box

example (own : V) (v : Fin n) (t : Nat) (st : State n V)
    (self : Option (Report n V)) (box : Fin n → Option (Report n V)) :
    project (update own v t st self box) =
      SparseStopping.install own t (project st) (fun u => (box u).map Report.value) :=
  update_projects own v t st self box

example (t : Nat) (v : Fin n) :
    project (run x s g f t v) = SparseStopping.run x s g f t v :=
  run_projects x s g f t v

example (t : Nat) (u : Fin n) :
    (payload x s g f t u).map Report.value = SparseStopping.payload x s g f t u :=
  payload_projects x s g f t u

example (t : Nat) (u v : Fin n) :
    (packet x s g f t u v).map Report.value =
      SparseStopping.packet s g t (SparseStopping.payload x s g f t) u v :=
  packet_projects x s g f t u v

example (t : Nat) (u v : Fin n) :
    packet x s g f t u v = if emitted s g t u v then offer x s g f t u else none :=
  packet_eq_offer x s g f t u v

example (t : Nat) (v : Fin n) (alive : live s (t+1) v = true)
    (old : (run x s g f t v).first = none) :
    (run x s g f (t+1) v).first =
      ((children (fun u => packet x s g f t u v)).find? (fun r => r.value != x v)).map (t, ·) :=
  first_conflict x s g f t v alive old

example (t : Nat) (v : Fin n) (a : V) :
    a ∈ values (run x s g f t v) ↔ a ∈ OptFloodSet.learned x s g f t v :=
  values_match_learned x s g f t v a

example (t : Nat) (v : Fin n) :
    (run x s g f t v).first = none ↔ ∀ a ∈ values (run x s g f t v), a = x v :=
  quiet_iff x s g f t v

example {t v r} (mem : r ∈ (run x s g f t v).slots) :
    r.label.length ≤ t ∧ r.label ∈ paths n r.label.length ∧
    r.value = x (r.label.head?.getD v) :=
  slot_history x s g f mem

example (t : Nat) (v : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f t v) l = some a ↔ ⟨l, a⟩ ∈ (run x s g f t v).slots :=
  lookup_iff x s g f t v l a

example {t T v l a} (later : t ≤ T)
    (read : lookup (run x s g f t v) l = some a) : lookup (run x s g f T v) l = some a :=
  lookup_retained x s g f later read

example (t : Nat) (v : Fin n) : lookup (run x s g f t v) [] = some (x v) :=
  lookup_root x s g f t v

example {t v k r} (stored : (run x s g f t v).first = some (k, r)) :
    lookup (run x s g f t v) r.label = some r.value ∧
      r.label ∈ paths n (k+1) ∧ v ∉ r.label :=
  cached_parent x s g f stored

example {t u r} (sent : offer x s g f t u = some r) :
    lookup (run x s g f t u) r.label = some r.value ∧
    r.label ∈ paths n t ∧ u ∉ r.label ∧ r.label.length = t ∧ t ≤ f :=
  offered_parent x s g f sent

example {t u v r} (got : packet x s g f t u v = some r) :
    r.label.length = t ∧ t ≤ f ∧ (r.child u).label ∈ paths n (t+1) ∧
    (∀ j ∈ (r.child u).label, r.value ∈ values (run x s g f t j)) :=
  packet_path x s g f got

example (T : Nat) (v u : Fin n) (l : List (Fin n)) (a : V) :
    lookup (run x s g f T v) (l ++ [u]) = some a ↔
    l.length < T ∧ live s (l.length+1) v = true ∧
      decorationSource x s g f l.length u v = some ⟨l, a⟩ :=
  lookup_child_iff x s g f T v u l a

example (t : Nat) (v : Fin n) (past : f+1 ≤ t) :
    payload x s g f t v = none ∧ run x s g f (t+1) v = run x s g f t v :=
  after_deadline x s g f t v past

example (u : Fin n) : offer x s g f 0 u = some ⟨[], x u⟩ :=
  offer_initial x s g f u

example (t : Nat) (u : Fin n) (r : Report n V) :
    offer x s g f (t+1) u = some r ↔ live s (t+1) u = true ∧ t+1 ≤ f ∧
      (run x s g f (t+1) u).first = some (t, r) :=
  offer_relay_iff x s g f t u r

example (t : Nat) (u : Fin n) :
    (offer x s g f (t+1) u).isSome = true ↔ live s (t+1) u = true ∧ t+1 ≤ f ∧
      (∀ a ∈ values (run x s g f t u), a = x u) ∧
      (∃ a ∈ values (run x s g f (t+1) u), a ≠ x u) :=
  offer_on_first_conflict x s g f t u

example {t h u p q} (pt : 0 < t) (ph : 0 < h)
    (ht : offer x s g f t u = some p) (hh : offer x s g f h u = some q) : t = h :=
  unique_rebroadcast x s g f pt ph ht hh

example (d : V) (t : Nat) (v : Fin n) :
    StoppingConsensus.decideValue d (values (run x s g f t v)) =
      if (SparseStopping.run x s g f t v).witness.isSome then d else x v :=
  choice_projects x s g f d t v

example (d : V) (v : Fin n) :
    decision x s g f d v = SparseStopping.decision x s g d f v :=
  decision_matches_sparse x s g f d v

example (d : V) (t : Nat) (v : Fin n) :
    observe x s g f d t v = SparseStopping.observe x s g f d t v :=
  observation_matches_sparse x s g f d t v

example (d : V) (budget : (StoppingConsensus.events s).length ≤ f) (u v : Fin n) (a b : V)
    (du : decision x s g f d u = some a) (dv : decision x s g f d v = some b) : a = b :=
  agreement x s g f d budget u v a b du dv

example (d val : V) (all : ∀ v, x v = val) (v : Fin n)
    (alive : live s (f+1) v = true) : decision x s g f d v = some val :=
  unanimous_validity x s g f d val all v alive

example (d : V) (v : Fin n) (alive : live s (f+1) v = true) :
    ∃ a, ∀ t, observe x s g f d t v = if f+1 ≤ t then some a else none :=
  termination x s g f d v alive

example (T : Nat) (u : Fin n) : (offerRounds x s g f T u).length ≤ 2 :=
  offerRounds_bound x s g f T u

example (T : Nat) (u v : Fin n) : (edgeRounds x s g f T u v).length ≤ 2 :=
  edgeRounds_bound x s g f T u v

example (T : Nat) :
    messages x s g f T = SparseStopping.messages x s g f T :=
  messages_match_sparse x s g f T

example (T : Nat) : messages x s g f T ≤ 2*n*(n-1) :=
  messages_bound x s g f T

end Interface

-- Audit each public theorem in the implementation module.
#print axioms frozen
#print axioms first_projects
#print axioms update_projects
#print axioms run_projects
#print axioms payload_projects
#print axioms packet_projects
#print axioms packet_eq_offer
#print axioms first_conflict
#print axioms values_match_learned
#print axioms quiet_iff
#print axioms slot_history
#print axioms lookup_iff
#print axioms lookup_retained
#print axioms lookup_root
#print axioms cached_parent
#print axioms offered_parent
#print axioms packet_path
#print axioms lookup_child_iff
#print axioms after_deadline
#print axioms offer_initial
#print axioms offer_relay_iff
#print axioms offer_on_first_conflict
#print axioms unique_rebroadcast
#print axioms choice_projects
#print axioms decision_matches_sparse
#print axioms observation_matches_sparse
#print axioms agreement
#print axioms unanimous_validity
#print axioms termination
#print axioms offerRounds_bound
#print axioms edgeRounds_bound
#print axioms messages_match_sparse
#print axioms messages_bound

private def never {n : Nat} : Schedule n := fun _ => none
private def empty {n : Nat} : PartialSends n := fun _ _ _ => false

-- Both origins stop in the first send. Each sends 7 on just one port.
-- 2 gets [1], 3 gets [0], and 4 misses both. All other inputs are 2.
private def forkInput (u : Fin 5) := if u.val < 2 then 7 else 2
private def forkStop (u : Fin 5) : Option Nat := if u.val < 2 then some 0 else none
private def forkPorts : PartialSends 5 := fun _ u v => (u == 0 && v == 3) || (u == 1 && v == 2)

private abbrev fork := run forkInput forkStop forkPorts 3
private abbrev wire := packet forkInput forkStop forkPorts 3
private abbrev due := offer forkInput forkStop forkPorts 3

example : wire 0 0 3 = some ⟨[], 7⟩ ∧ wire 0 0 4 = none ∧
    wire 0 3 3 = none ∧ lookup (fork 1 3) [3] = some 2 ∧
    lookup (fork 1 3) [0] = some 7 ∧ lookup (fork 1 4) [0] = none ∧
    (fork 1 0).slots = [⟨[], 7⟩] := by decide

-- At 4 the two actual packets erase to exactly the same value. Fin port 2
-- wins with parent [1], although [0,3] is lexicographically smaller than [1,2].
example : (fork 1 4).first = none ∧ wire 1 2 4 = some ⟨[1], 7⟩ ∧
    wire 1 3 4 = some ⟨[0], 7⟩ ∧ lookup (fork 2 4) [0,3] = some 7 ∧
    lookup (fork 2 4) [1,2] = some 7 ∧ (fork 2 4).first = some (1, ⟨[1,2], 7⟩) ∧
    due 2 4 = some ⟨[1,2], 7⟩ := by decide

-- Silent 4 does not copy its first layer. Sender 2 copies only [1] during
-- its relay. At the next boundary the wire back to 2 contains 2 in its parent.
example : due 1 4 = none ∧ lookup (fork 1 4) [2] = some 2 ∧ lookup (fork 2 4) [2,4] = none ∧
    lookup (fork 1 2) [4] = some 2 ∧ lookup (fork 2 2) [4,2] = none ∧
    lookup (fork 2 2) [1,2] = some 7 ∧ wire 1 2 2 = none ∧
    wire 2 4 2 = some ⟨[1,2], 7⟩ ∧ lookup (fork 3 2) [1,2,4] = some 7 ∧
    (fork 3 2).first = some (0, ⟨[1], 7⟩) ∧ due 3 2 = none ∧ due 3 4 = none := by decide

-- Emission still occupies the port to frozen 0. Its root and cache freeze.
example : wire 1 2 0 = some ⟨[1], 7⟩ ∧ lookup (fork 2 0) [1,2] = none ∧
    fork 3 0 = fork 0 0 ∧ wire 2 4 4 = none ∧ lookup (fork 3 4) [1,2,4] = some 7 := by decide

example : offerRounds forkInput forkStop forkPorts 3 4 4 = [0,2] ∧
    edgeRounds forkInput forkStop forkPorts 3 4 2 0 = [0,1] ∧
    edgeRounds forkInput forkStop forkPorts 3 4 0 2 = [] ∧
    (List.range 4).map (roundMessages forkInput forkStop forkPorts 3) = [14,8,4,0] ∧
    messages forkInput forkStop forkPorts 3 4 = 26 := by decide

-- A crashing relay still offers its cached child. One fragment reaches 2
-- and frozen 0. The empty fragment reaches nobody. The relay cannot self-copy.
private def relayInput (v : Fin 4) := if v = 0 then 1 else 0
private def relayStop (v : Fin 4) : Option Nat := if v = 0 then some 0 else if v = 1 then some 1 else none
private def relayPorts (send : Bool) : PartialSends 4 := fun _ u v =>
  (u == 0 && v == 1) || (send && u == 1 && (v == 0 || v == 2))

example : let st := run relayInput relayStop (relayPorts true) 2
    let port := packet relayInput relayStop (relayPorts true) 2
    live relayStop 1 1 = true ∧ live relayStop 2 1 = false ∧ port 1 1 2 = some ⟨[0], 1⟩ ∧
    port 1 1 3 = none ∧ lookup (st 2 2) [0,1] = some 1 ∧ lookup (st 2 3) [0,1] = none ∧
    port 1 1 0 = some ⟨[0], 1⟩ ∧ lookup (st 2 0) [0,1] = none ∧ lookup (st 2 1) [0,1] = none ∧
    (st 2 1).first = some (0, ⟨[0], 1⟩) ∧ offer relayInput relayStop (relayPorts true) 2 2 1 = none := by
  decide

example : offer relayInput relayStop (relayPorts false) 2 1 1 = some ⟨[0], 1⟩ ∧
    roundMessages relayInput relayStop (relayPorts false) 2 1 = 0 ∧
    offerRounds relayInput relayStop (relayPorts false) 2 3 1 = [0,1] ∧
    edgeRounds relayInput relayStop (relayPorts false) 2 3 1 2 = [0] ∧
    (run relayInput relayStop (relayPorts false) 2 2 2).first = none := by decide

-- Three distinct foreign roots arrive together. The two unselected values
-- remain decorated. A witness learned on the last update can never be offered.
private def distinctInput (v : Fin 4) := v.val
example : let st := run distinctInput never empty 0 1 3
    st.first = some (0, ⟨[0], 0⟩) ∧ values st = [3,3,0,1,2] ∧
    offer distinctInput never empty 0 1 3 = none ∧
    observe distinctInput never empty 0 99 0 3 = none ∧
    observe distinctInput never empty 0 99 1 3 = some 99 := by decide

-- A receiver freezes before the deadline. Another process reaches it, then
-- stops on the next transition and retains the observable decision.
private def boundaryStop (v : Fin 3) : Option Nat := if v = 0 then some 0 else if v = 1 then some 2 else none
example : let obs := observe (fun _ : Fin 3 => 8) boundaryStop empty 1 99
    obs 2 0 = none ∧ obs 1 1 = none ∧ obs 2 1 = some 8 ∧ live boundaryStop 3 1 = false ∧
    obs 3 1 = some 8 ∧ obs 2 2 = some 8 := by decide

-- Application-level none remains a populated decoration and a decision.
example : let x := fun _ : Fin 1 => (none : Option Bool)
    lookup (run x never empty 0 1 0) [0] = some none ∧
    observe x never empty 0 (some true) 1 0 = some none ∧
    messages x never empty 0 2 = 0 := by decide

example : messages (fun i : Fin 0 => i.val) never empty 1 3 = 0 := by decide

-- Two live peers attain the per-edge and total packet bounds.
example : let x := fun i : Fin 2 => i.val
    edgeRounds x never empty 1 3 0 1 = [0,1] ∧ edgeRounds x never empty 1 3 1 0 = [0,1] ∧
    roundMessages x never empty 1 2 = 0 ∧ messages x never empty 1 3 = 4 := by decide

-- Values erased from the deep winning packet agree under exactly the same
-- schedule even though the other incoming parent has a different label.
example : let ps := SparseStopping.payload forkInput forkStop forkPorts 3 1
    SparseStopping.packet forkStop forkPorts 1 ps 2 4 = some 7 ∧
    SparseStopping.packet forkStop forkPorts 1 ps 3 4 = some 7 ∧
    SparseStopping.run forkInput forkStop forkPorts 3 2 4 = ⟨some 7, some 1⟩ ∧
    (StoppingConsensus.events forkStop).length ≤ 3 ∧
    decision forkInput forkStop forkPorts 3 99 2 = some 99 ∧
    decision forkInput forkStop forkPorts 3 99 4 = some 99 := by decide

/-! Emit one JSON object per sender and send boundary. The fragment and outgoing
arrays use destination-port order, including the diagonal. Null denotes an absent
packet or an empty cache. The slots are all populated decorations at the boundary.
Use `lean --run checks/OptEIGStop.lean` in the project's Lean environment. -/

open Lean (Json toJson)

private def reportJson (r : Report n Nat) : Json :=
  Json.mkObj [("label", toJson (r.label.map Fin.val)), ("value", toJson r.value)]

private def trace {n : Nat} (name : String) (x : Fin n → Nat) (s : Schedule n)
    (g : PartialSends n) (f : Nat) : IO Unit := do
  for t in List.range (f+3) do
    for u in List.finRange n do
      let st := run x s g f t u
      let first := st.first.map fun (k, r) =>
        Json.mkObj [("arrival", toJson k), ("child", reportJson r)]
      let wire := (List.finRange n).map fun v => (packet x s g f t u v).map reportJson
      let row := Json.mkObj [
        ("case", toJson name), ("n", toJson n), ("f", toJson f), ("t", toJson t),
        ("sender", toJson u.val), ("input", toJson (x u)), ("stop", toJson (s u)),
        ("fragment", toJson ((List.finRange n).map (g t u))), ("live", toJson (live s t u)),
        ("slots", toJson (st.slots.map reportJson)), ("first", toJson first),
        ("payload", toJson ((payload x s g f t u).map reportJson)),
        ("offer", toJson ((offer x s g f t u).map reportJson)), ("outgoing", toJson wire),
        ("default", toJson 99), ("observed", toJson (observe x s g f 99 t u)),
        ("roundMessages", toJson (roundMessages x s g f t)), ("messages", toJson (messages x s g f t))]
      IO.println row.compress

def traces : IO Unit := do
  trace "crossed-parents" forkInput forkStop forkPorts 3
  trace "partial-relay" relayInput relayStop (relayPorts true) 2
  trace "empty-relay" relayInput relayStop (relayPorts false) 2
  trace "last-update" distinctInput never empty 0
  trace "later-stop" (fun _ : Fin 3 => 8) boundaryStop empty 1

end OptEIGStopChecks

def main : IO Unit := OptEIGStopChecks.traces
