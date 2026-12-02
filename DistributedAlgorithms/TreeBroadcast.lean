import DistributedAlgorithms.BFSParents

namespace DistributedAlgorithms.TreeBroadcast

open Synchronous

/-- Local registration state: a node knows only its own parent and incoming ports. -/
structure RegistrationState (n : Nat) where
  parent : Option (Fin n)
  sent : Bool
  children : Fin n → Bool

/-- One synchronous registration round, started at an externally supplied boundary. -/
def registration {n : Nat} (edge : Fin n → Fin n → Bool) :
    Protocol n (Option (Fin n)) (RegistrationState n) Unit where
  edge := edge
  init := fun _ p => ⟨p, false, fun _ => false⟩
  send := fun _ s v => if !s.sent && s.parent == some v then some () else none
  update := fun _ s inbox => ⟨s.parent, true, fun u => s.children u || (inbox u).isSome⟩

/-- The only input to a node is its own parent at the supplied BFS boundary. -/
def registrationInput {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n)
    (D : Nat) (v : Fin n) : Option (Fin n) :=
  (run (BFS.protocol edge root) (fun _ => ()) D v).parent

/-- Reliable reverse delivery records exactly the senders that selected this node. -/
theorem registration_iff_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (symmetric : ∀ u v, edge u v = edge v u)
    (u v : Fin n) :
    (run (registration edge) (registrationInput edge root D) 1 v).children u = true ↔
      (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v := by
  have neighbor : (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v →
      edge u v = true := by
    intro h
    rw [symmetric]
    exact BFS.parent_edge edge root D v u h
  simp only [run, round, step, registration, delivery, registrationInput]
  by_cases hp : (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v
  · simp [hp, neighbor hp]
  · simp [hp]

/-- A parent can only be installed when the search marks its owner. -/
theorem parent_some_marked {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) (t : Nat) :
    (run (BFS.protocol edge root) (fun _ => ()) t v).parent.isSome = true →
      (run (BFS.protocol edge root) (fun _ => ()) t v).marked = true := by
  induction t with
  | zero => simp [run, BFS.protocol]
  | succ t ih =>
    change (if (run (BFS.protocol edge root) (fun _ => ()) t v).marked then
      { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
      else match BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (BFS.protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).parent.isSome = true → _
    change _ → (if (run (BFS.protocol edge root) (fun _ => ()) t v).marked then
      { (run (BFS.protocol edge root) (fun _ => ()) t v) with active := false }
      else match BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (BFS.protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).marked = true
    cases hm : (run (BFS.protocol edge root) (fun _ => ()) t v).marked <;>
      cases hf : BFS.firstSender (fun u => delivery (BFS.protocol edge root)
        (run (BFS.protocol edge root) (fun _ => ()) t) u v) <;> simp_all

/-- Unreachable vertices retain no parent in the actual BFS execution. -/
theorem unreachable_parent_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) (v : Fin n)
    (unreachable : ∀ t, ¬ Walk edge (fun u => u == root) t v) :
    registrationInput edge root D v = none := by
  have notMarked : (run (BFS.protocol edge root) (fun _ => ()) D v).marked ≠ true :=
    fun h => unreachable D ((BFS.marked_iff_walk edge root D v).mp h)
  unfold registrationInput
  cases hp : (run (BFS.protocol edge root) (fun _ => ()) D v).parent with
  | none => rfl
  | some u =>
    have h := parent_some_marked edge root v D (by simp [hp])
    exact False.elim (notMarked h)

/-- The root never registers, including when it has a self-loop. -/
theorem root_parent_none {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (D : Nat) : registrationInput edge root D root = none :=
  BFS.root_parent edge root D

/-- A registration is sent only in the initial round. -/
theorem registration_quiet {n : Nat} (edge : Fin n → Fin n → Bool)
    (input : Fin n → Option (Fin n)) (t : Nat) (u v : Fin n) :
    delivery (registration edge) (run (registration edge) input (t + 1)) u v = none := by
  simp [delivery, run, round, step, registration]

/-- The cache obtained after one registration round is retained thereafter. -/
theorem cache_stable {n : Nat} (edge : Fin n → Fin n → Bool) (input : Fin n → Option (Fin n))
    (t : Nat) (u v : Fin n) :
    (run (registration edge) input (t+1) u).children v = (run (registration edge) input 1 u).children v := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change ((run (registration edge) input (t+1) u).children v ||
      (delivery (registration edge) (run (registration edge) input (t+1)) v u).isSome) = _
    rw [registration_quiet,ih]; simp only [Option.isSome_none, Bool.or_false]

end DistributedAlgorithms.TreeBroadcast
