import DistributedAlgorithms.BFS

namespace DistributedAlgorithms.BFS

open Synchronous

/-- Count directed edges whose tail belongs to the indicated set of vertices. -/
def edgesFrom {n : Nat} (edge : Fin n → Fin n → Bool) (tails : Fin n → Bool) : Nat :=
  occupied ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v))
    (fun (u,v) => edge u v && tails u)

private theorem count_split (ports : List α) (a b c : α → Bool)
    (h : ∀ p, (a p).toNat + (b p).toNat = (c p).toNat) :
    occupied ports a + occupied ports b = occupied ports c := by
  induction ports with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p
    cases ha : a p <;> cases hb : b p <;> cases hc : c p <;>
      simp_all [occupied] <;> omega

private theorem count_mono (ports : List α) (a b : α → Bool) (h : ∀ p, a p = true → b p = true) :
    occupied ports a ≤ occupied ports b := by
  induction ports with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have hp := h p
    cases ha : a p <;> cases hb : b p <;> simp_all [occupied] <;> omega

/-- At the end of a round, the vertices whose one broadcast has been spent
are exactly the vertices that were marked at its start. -/
private theorem spent_step {n} (e : Fin n → Fin n → Bool) (r : Fin n) (s : Fin n → State n) (v : Fin n) :
    ((step (protocol e r) s v).marked && !(step (protocol e r) s v).active) = (s v).marked := by
  simp only [step, protocol]
  cases hm : (s v).marked <;> simp only [Bool.false_eq_true, reduceIte]
  · split <;> simp [hm]
  · rfl

private theorem delivered_active {n} (e : Fin n → Fin n → Bool) (r : Fin n) (s : Fin n → State n) (u v : Fin n) :
    (delivery (protocol e r) s u v).isSome = (e u v && (s u).active) := by
  cases edge : e u v <;> cases front : (s u).active <;> simp [delivery, protocol, edge, front]

/-- A finite prefix has paid exactly for the outgoing edges of marked vertices
whose broadcast round has passed. -/
theorem messages_eq_spent_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (t : Nat) :
    messages (protocol e r) (fun _ => ()) t =
      edgesFrom e (fun v => let s := run (protocol e r) (fun _ => ()) t v; s.marked && !s.active) := by
  induction t with
  | zero =>
    simp [messages, edgesFrom, occupied, run, protocol, List.filter_eq_nil_iff.mpr]
  | succ t ih =>
    rw [messages, ih]
    let s := run (protocol e r) (fun _ => ()) t
    apply count_split
    rintro ⟨u,v⟩
    change (e u v && ((s u).marked && !(s u).active)).toNat +
      (delivery (protocol e r) s u v).isSome.toNat =
      (e u v && ((step (protocol e r) s u).marked && !(step (protocol e r) s u).active)).toNat
    rw [spent_step, delivered_active]
    have h : (s u).active = true → (s u).marked = true := active_marked e r u t
    cases he : e u v <;> cases hm : (s u).marked <;> cases ha : (s u).active <;> simp_all

theorem messages_le_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (t : Nat) :
    messages (protocol e r) (fun _ => ()) t ≤ edgesFrom e (fun _ => true) := by
  rw [messages_eq_spent_edges]
  apply count_mono
  rintro ⟨u,v⟩ h
  cases he : e u v <;> simp_all

theorem messages_succ_eq_marked_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (t : Nat) :
    messages (protocol e r) (fun _ => ()) (t+1) =
      edgesFrom e (fun v => (run (protocol e r) (fun _ => ()) t v).marked) := by
  rw [messages_eq_spent_edges]
  congr 1
  funext v
  exact spent_step e r _ v

/-- Every reachable vertex is within D hops of the root. -/
def CoversReachable {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) : Prop :=
  ∀ v : Fin n, (∃ k, Walk e (fun x => x == r) k v) → Walk e (fun x => x == r) D v

private theorem walk_by_later {n} {e : Fin n → Fin n → Bool} {seed : Fin n → Bool}
    {i j : Nat} {v} (h : Walk e seed i v) (le : i ≤ j) : Walk e seed j v := by
  induction le with
  | refl => exact h
  | step _ ih => exact .wait ih

/-- A finite directed graph has a common finite discovery horizon, including
when only part of the graph is reachable. -/
theorem exists_cover {n} (e : Fin n → Fin n → Bool) (r : Fin n) : ∃ D, CoversReachable e r D := by
  have cover (vs : List (Fin n)) : ∃ D, ∀ v ∈ vs,
      (∃ k, Walk e (fun x => x == r) k v) → Walk e (fun x => x == r) D v := by
    induction vs with
    | nil => exact ⟨0, by simp⟩
    | cons u us ih =>
      obtain ⟨d,hd⟩ := ih
      by_cases reachable : ∃ k, Walk e (fun x => x == r) k u
      · obtain ⟨k,hk⟩ := reachable
        refine ⟨max k d, fun v hv hr => ?_⟩
        rcases List.mem_cons.mp hv with rfl | hv
        · exact walk_by_later hk (Nat.le_max_left ..)
        · exact walk_by_later (hd v hv hr) (Nat.le_max_right ..)
      · exact ⟨d,fun v hv hr => by
          rcases List.mem_cons.mp hv with rfl | hv
          · exact False.elim (reachable hr)
          · exact hd v hv hr⟩
  obtain ⟨D,hd⟩ := cover (List.finRange n)
  exact ⟨D, fun v => hd v (List.mem_finRange v)⟩

/-- Count directed edges with a reachable tail, once per directed pair. -/
noncomputable def reachableEdges {n} (e : Fin n → Fin n → Bool) (r : Fin n) : Nat := by
  classical
  exact edgesFrom e (fun v => decide (∃ k, Walk e (fun x => x == r) k v))

/-- After one extra broadcast round, the total is exactly the number of edges
from reachable vertices and remains so at every later horizon. -/
theorem messages_eq_reachable_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n)
    (D t : Nat) (cover : CoversReachable e r D) (late : D+1 ≤ t) :
    messages (protocol e r) (fun _ => ()) t = reachableEdges e r := by
  classical
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  rw [messages_succ_eq_marked_edges]
  unfold reachableEdges
  congr 1
  funext v
  have eqv : (run (protocol e r) (fun _ => ()) k v).marked = true ↔
      ∃ j, Walk e (fun x => x == r) j v := by
    rw [marked_iff_walk]
    exact ⟨fun h => ⟨k,h⟩, fun h => walk_by_later (cover v h) (by omega)⟩
  cases hm : (run (protocol e r) (fun _ => ()) k v).marked <;> simp_all

/-- When all vertices are within D directed hops, every edge has carried one
search by D+1, and cumulative traffic is unchanged thereafter. -/
theorem messages_eq_all_edges {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (all : ∀ v, Walk e (fun x => x == r) D v) (late : D+1 ≤ t) :
    messages (protocol e r) (fun _ => ()) t = edgesFrom e (fun _ => true) := by
  classical
  rw [messages_eq_reachable_edges e r D t (fun v _ => all v) late]
  unfold reachableEdges
  congr 1
  funext v
  simp [show ∃ k, Walk e (fun x => x == r) k v from ⟨D,all v⟩]

/-- Number of occupied slots on one ordered edge during a prefix. -/
def edgeSends {n} (e : Fin n → Fin n → Bool) (r u v : Fin n) : Nat → Nat
  | 0 => 0
  | t+1 => edgeSends e r u v t +
      (delivery (protocol e r) (run (protocol e r) (fun _ => ()) t) u v).isSome.toNat

/-- At t+1 an edge has carried precisely one search iff its tail was reached by t. -/
theorem edgeSends_succ {n} (e : Fin n → Fin n → Bool) (r u v : Fin n) (t : Nat) :
    edgeSends e r u v (t+1) =
      (e u v && (run (protocol e r) (fun _ => ()) t u).marked).toNat := by
  have slotCount (k : Nat) : edgeSends e r u v k =
      (e u v && ((run (protocol e r) (fun _ => ()) k u).marked &&
        !(run (protocol e r) (fun _ => ()) k u).active)).toNat := by
    induction k with
    | zero => simp [edgeSends, run, protocol]
    | succ k ih =>
      let s := run (protocol e r) (fun _ => ()) k
      rw [edgeSends, ih, delivered_active]
      change (e u v && ((s u).marked && !(s u).active)).toNat + (e u v && (s u).active).toNat =
        (e u v && ((step (protocol e r) s u).marked && !(step (protocol e r) s u).active)).toNat
      rw [spent_step]
      have inv : (s u).active = true → (s u).marked = true := active_marked e r u k
      cases he : e u v <;> cases hm : (s u).marked <;> cases ha : (s u).active <;> simp_all
  exact (slotCount (t+1)).trans (congrArg (fun b => (e u v && b).toNat) (spent_step e r _ u))

/-- After the last reachable broadcast, every further round costs zero messages. -/
theorem quiet_after_cover {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D t : Nat)
    (cover : CoversReachable e r D) (late : D+1 ≤ t) :
    roundMessages (protocol e r) (run (protocol e r) (fun _ => ()) t) = 0 := by
  have now := messages_eq_reachable_edges e r D t cover late
  have next := messages_eq_reachable_edges e r D (t+1) cover (by omega)
  rw [messages, now] at next
  omega

end DistributedAlgorithms.BFS
