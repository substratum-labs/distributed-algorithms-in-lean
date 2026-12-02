import DistributedAlgorithms.BFS

namespace DistributedAlgorithms.BFS

open Synchronous

/-- Shortest distance d, expressed independently of the search states. -/
def AtDistance {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d : Nat) : Prop :=
  Walk e (fun u => u == r) d v ∧ ∀ k < d, ¬ Walk e (fun u => u == r) k v

private theorem marked_later {n} (e : Fin n → Fin n → Bool) (r v : Fin n) {a b : Nat} (h : a ≤ b)
    (seen : (run (protocol e r) (fun _ => ()) a v).marked = true) :
    (run (protocol e r) (fun _ => ()) b v).marked = true := by
  induction h with
  | refl => exact seen
  | step _ ih => exact marked_persistent e r v _ ih

theorem parent_stable {n} (e : Fin n → Fin n → Bool) (r v : Fin n) {a b : Nat} (h : a ≤ b)
    (seen : (run (protocol e r) (fun _ => ()) a v).marked = true) :
    (run (protocol e r) (fun _ => ()) b v).parent = (run (protocol e r) (fun _ => ()) a v).parent := by
  induction h with
  | refl => rfl
  | step h ih => exact (parent_persistent e r v _ (marked_later e r v h seen)).trans ih

private theorem frontier_shortest {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d : Nat)
    (front : (run (protocol e r) (fun _ => ()) d v).active = true) : AtDistance e r v d := by
  apply (first_marked_iff e r d v).mp
  refine ⟨active_marked e r v d front,?_⟩
  intro k hk
  cases d with
  | zero => omega
  | succ d =>
    apply Bool.eq_false_iff.mpr
    intro old
    have prev := marked_later e r v (show k ≤ d by omega) old
    let s := run (protocol e r) (fun _ => ()) d
    change (step (protocol e r) s v).active = true at front
    have hm : (s v).marked = true := prev
    simp [step,protocol,hm] at front

/-- At first discovery the recorded parent sent an actual search, follows a real
incoming edge, and has shortest distance exactly one less. -/
theorem parent_at_discovery {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d : Nat)
    (dist : AtDistance e r v (d+1)) :
    ∃ u, (run (protocol e r) (fun _ => ()) (d+1) v).parent = some u ∧
      delivery (protocol e r) (run (protocol e r) (fun _ => ()) d) u v = some () ∧
      e u v = true ∧ AtDistance e r u d := by
  obtain ⟨seen,early⟩ := (first_marked_iff e r (d+1) v).mpr dist
  obtain ⟨u,ptr,edge,active⟩ := first_discovery_parent e r d v (early d (by omega)) seen
  refine ⟨u,ptr,?_,edge,frontier_shortest e r u d active⟩
  change (if e u v then (if (run (protocol e r) (fun _ => ()) d u).active then some () else none) else none) = _
  simp [edge, active]

/-- A path follows the actual stored parent field, at one fixed observation
round, from each child towards the root. Length counts real directed edges. -/
inductive ParentChain {n : Nat} (e : Fin n → Fin n → Bool) (r : Fin n)
    (states : Fin n → State n) : Fin n → Nat → Prop where
  | root : ParentChain e r states r 0
  | child {p v k} : (states v).parent = some p → e p v = true →
      ParentChain e r states p k → ParentChain e r states v (k+1)

/-- At any observation after discovery, following d stored parents leads to
the root, where d is the shortest directed distance. -/
theorem parent_chain_to_root {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (d t : Nat)
    (dist : AtDistance e r v d) (later : d ≤ t) :
    ParentChain e r (run (protocol e r) (fun _ => ()) t) v d := by
  induction d generalizing v with
  | zero =>
    have h := dist.1
    cases h with
    | seed _ hs =>
      obtain rfl : v = r := by simpa using hs
      exact .root
  | succ d ih =>
    obtain ⟨u, ptr, _, edge, shortest⟩ := parent_at_discovery e r v d dist
    have seen := (marked_iff_walk e r (d+1) v).mpr dist.1
    exact .child ((parent_stable e r v later seen).trans ptr) edge (ih u shortest (by omega))

/-- Every marked vertex already has its shortest parent path in the current snapshot. -/
theorem marked_parent_chain {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (t : Nat)
    (seen : (run (protocol e r) (fun _ => ()) t v).marked = true) :
    ∃ d ≤ t, AtDistance e r v d ∧ ParentChain e r (run (protocol e r) (fun _ => ()) t) v d := by
  have first (k : Nat) (hk : Walk e (fun u => u == r) k v) :
      ∃ d ≤ k, AtDistance e r v d := by
    induction k with
    | zero => exact ⟨0, by omega, hk, by omega⟩
    | succ k ih =>
      by_cases prev : Walk e (fun u => u == r) k v
      · obtain ⟨d,le,dist⟩ := ih prev
        exact ⟨d,by omega,dist⟩
      · refine ⟨k+1,by omega,hk,?_⟩
        intro j hj walk
        have earlier := (marked_iff_walk e r j v).mpr walk
        exact prev ((marked_iff_walk e r k v).mp (marked_later e r v (by omega) earlier))
  obtain ⟨d,le,dist⟩ := first t ((marked_iff_walk e r t v).mp seen)
  exact ⟨d,le,dist,parent_chain_to_root e r v d t dist le⟩

end DistributedAlgorithms.BFS
