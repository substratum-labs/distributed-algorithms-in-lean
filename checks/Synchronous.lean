import DistributedAlgorithms
#check DistributedAlgorithms.Synchronous.run
#print axioms DistributedAlgorithms.Synchronous.run_invariant
#print axioms DistributedAlgorithms.Synchronous.flood_iff_walk
#print axioms DistributedAlgorithms.Synchronous.messages_le_rounds

open DistributedAlgorithms.Synchronous

def pathEdge (u v : Fin 3) : Bool := (u.val == 0 && v.val == 1) || (u.val == 1 && v.val == 2)
def firstSeed (v : Fin 3) : Bool := v.val == 0
def lastSeed (v : Fin 3) : Bool := v.val == 2

example : run (flood pathEdge) firstSeed 1 2 = false := by decide
example : run (flood pathEdge) firstSeed 2 2 = true := by decide
example : ¬ Walk pathEdge lastSeed 2 0 := by
  intro h
  have := (flood_iff_walk pathEdge lastSeed 2 0).mpr h
  contradiction
example : roundMessages (flood pathEdge) (fun _ => false) = 0 := by decide
example : roundMessages (flood pathEdge) (fun _ => true) = 2 := by decide
example : messages (flood pathEdge) firstSeed 2 = 3 := by decide

example (t : Nat) : ¬ Walk pathEdge lastSeed t 0 := by
  intro h
  have onlyLast : ∀ {t v}, Walk pathEdge lastSeed t v → v.val = 2 := by
    intro t v walk
    induction walk with
    | seed v h => simpa [lastSeed] using h
    | wait _ ih => exact ih
    | hop _ e ih =>
      simp [pathEdge, ih] at e
  have h' := onlyLast h
  omega

example (v : Fin 3) : run (flood pathEdge) firstSeed 0 v = firstSeed v := rfl
example : messages (flood pathEdge) firstSeed 0 = 0 := rfl
example : delivery (flood pathEdge) firstSeed 0 2 = none := by decide
example : delivery (flood pathEdge) firstSeed 0 1 = some () := by decide
example : run (flood pathEdge) (fun _ => false) 2 2 = false := by decide

-- IDs are supplied by the engine, not stored in the unit input or Boolean state.
def numbered : Protocol 3 Unit Bool Unit where
  edge := pathEdge
  init := fun v _ => v.val == 0
  send := fun sender old recipient =>
    if sender.val == 0 && old && recipient.val == 1 then some () else none
  update := fun recipient _ inbox => recipient.val == 1 && (inbox 0).isSome

example : run numbered (fun _ => ()) 0 0 = true := by decide
example : run numbered (fun _ => ()) 0 1 = false := by decide
example : delivery numbered (run numbered (fun _ => ()) 0) 0 2 = none := by decide
example : run numbered (fun _ => ()) 1 1 = true := by decide
example : run numbered (fun _ => ()) 1 2 = false := by decide
example : run numbered (fun _ => ()) 2 1 = false := by decide
example (s : Fin 3 → Bool) (v : Fin 3) :
    round numbered s v = numbered.update v (s v) (fun u => delivery numbered s u v) := rfl
example : numbered.send 0 true 1 = some () := by decide
example : numbered.send 1 true 1 = none := by decide
example : numbered.send 0 true 2 = none := by decide
example : numbered.send 0 false 1 = none := by decide
example : numbered.update 1 false (fun _ => some ()) = true := by decide
example : numbered.update 2 false (fun _ => some ()) = false := by decide
example (input : Fin 3 → Unit) : run numbered input 0 = fun v => numbered.init v (input v) :=
  run_zero numbered input
example (input : Fin 3 → Unit) (t : Nat) :
    run numbered input (t + 1) = round numbered (run numbered input t) :=
  run_succ numbered input t
