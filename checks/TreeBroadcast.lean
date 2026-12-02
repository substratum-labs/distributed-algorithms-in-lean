import DistributedAlgorithms.TreePayload

open DistributedAlgorithms
open DistributedAlgorithms.Synchronous
open DistributedAlgorithms.TreeBroadcast

example (e : Fin 2 → Fin 2 → Bool) (r : Fin 2) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (u v : Fin 2) :
    (run (registration e) (registrationInput e r D) 1 v).children u = true ↔
      (run (BFS.protocol e r) (fun _ => ()) D u).parent = some v :=
  registration_iff_parent e r D symm u v

#print axioms registration_iff_parent

example (e : Fin 2 → Fin 2 → Bool) (r v : Fin 2) (D : Nat)
    (unreachable : ∀ t, ¬ Walk e (fun u => u == r) t v) :
    registrationInput e r D v = none :=
  unreachable_parent_none e r D v unreachable

-- Bidirectional diamond plus an isolated vertex. The port order picks 1 for 3.
def diamondTree (u v : Fin 5) : Bool :=
  ((u.val == 0 && (v.val == 1 || v.val == 2)) ||
   (v.val == 0 && (u.val == 1 || u.val == 2)) ||
   (u.val == 3 && (v.val == 1 || v.val == 2)) ||
   (v.val == 3 && (u.val == 1 || u.val == 2)))

example : (run (registration diamondTree) (registrationInput diamondTree 0 3) 1 1).children 3 = true ∧
    (run (registration diamondTree) (registrationInput diamondTree 0 3) 1 2).children 3 = false ∧
    registrationInput diamondTree 0 3 4 = none ∧
    messages (registration diamondTree) (registrationInput diamondTree 0 3) 1 = 3 ∧
    messages (BFS.protocol diamondTree 0) (fun _ => ()) 4 = 8 := by decide

-- Self-loops cannot make the root register itself.
example : messages (registration (fun (_ _ : Fin 1) => true))
    (registrationInput (fun (_ _ : Fin 1) => true) 0 1) 1 = 0 := by decide

-- Without a reverse edge, an actual parent selection does not deliver a registration.
def oneWay (u v : Fin 2) : Bool := u == 0 && v == 1
example : registrationInput oneWay 0 1 1 = some 0 ∧
    (run (registration oneWay) (registrationInput oneWay 0 1) 1 0).children 1 = false := by decide

#print axioms unreachable_parent_none
#print axioms root_parent_none
#print axioms registration_quiet

-- The diamond has four reachable vertices and one isolated vertex. Setup costs
-- three, each fresh payload costs three, and the unused diamond edge costs zero.
example : messages (payloadProtocol diamondTree Nat) (payloadInput diamondTree 0 3 17) 2 = 3 ∧
    messages (payloadProtocol diamondTree Bool) (payloadInput diamondTree 0 3 false) 2 = 3 ∧
    payloadOnEdge diamondTree 0 3 17 2 3 4 = 0 ∧
    (run (payloadProtocol diamondTree Nat) (payloadInput diamondTree 0 3 17) 4 4).value = none := by decide

-- At distance two, a nested optional payload is absent in round one and
-- received as a present payload in round two.
example : (run (payloadProtocol diamondTree (Option Nat)) (payloadInput diamondTree 0 2 (none : Option Nat)) 1 3).value = none ∧
    (run (payloadProtocol diamondTree (Option Nat)) (payloadInput diamondTree 0 2 (none : Option Nat)) 2 3).value = some none := by decide
example : messages (payloadProtocol (fun (_ _ : Fin 1) => true) Nat)
    (payloadInput (fun (_ _ : Fin 1) => true) 0 0 17) 4 = 0 := by decide

#print axioms registration_messages
#print axioms cached_walk_iff
#print axioms receives_iff_distance_le
#print axioms messages_le_tree_edges
#print axioms messages_eq_tree_edges
#print axioms payload_on_edge
#print axioms payload_integrity
