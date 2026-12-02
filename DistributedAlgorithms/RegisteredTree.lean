import DistributedAlgorithms.TreeBroadcast
import DistributedAlgorithms.BFSTraffic

namespace DistributedAlgorithms.TreeBroadcast
open Synchronous

/-- Ports cached at the end of the one registration round. -/
def childPort {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat) (u v : Fin n) : Bool :=
  (run (registration e) (registrationInput e r D) 1 u).children v

theorem cached_edge {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) {u v}
    (h : childPort e r D u v = true) : e u v = true :=
  BFS.parent_edge e r D u v ((registration_iff_parent e r D symm v u).mp h)

theorem walk_later {n} {g : Fin n → Fin n → Bool} {s v t k}
    (h : Walk g s t v) (le : t ≤ k) : Walk g s k v := by
  induction le with
  | refl => exact h
  | step _ ih => exact .wait ih

/-- Every bounded-time walk has a tree path within the same hop budget. -/
theorem cached_walk_iff {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) (t : Nat) (v : Fin n) :
    Walk (childPort e r D) (fun x => x == r) t v ↔ Walk e (fun x => x == r) t v := by
  constructor
  · intro h
    induction h with
    | seed x hx => exact .seed x hx
    | wait _ ih => exact .wait ih
    | hop _ edge ih => exact .hop ih (cached_edge e r D symm edge)
  · intro w
    obtain ⟨d,_,shortest,chain⟩ := BFS.marked_parent_chain e r v D
      ((BFS.marked_iff_walk e r D v).mpr (cover v ⟨t,w⟩))
    have within : d ≤ t := Nat.le_of_not_gt fun lt => shortest.2 t lt w
    apply walk_later (t := d) _ within
    clear w shortest within
    clear ‹d ≤ D›
    induction chain with
    | root => exact .seed _ (by simp)
    | child ptr _ _ ih =>
      apply Walk.hop _ ((registration_iff_parent e r D symm _ _).mpr ptr)
      exact ih

/-- Sum over all possible senders or receivers. -/
private def total {n} (f : Fin n → Nat) := ((List.finRange n).map f).sum

private theorem sum_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [ih]; omega

private theorem sum_zero (xs : List α) : (xs.map (fun _ => 0 : α → Nat)).sum = 0 := by
  induction xs <;> simp_all

private theorem swap_totals {n} (f : Fin n → Fin n → Nat) :
    total (fun u => total (f u)) = total (fun v => total (fun u => f u v)) := by
  have swap (xs : List (Fin n)) :
      (xs.map (fun u => total (f u))).sum = total (fun v => (xs.map (fun u => f u v)).sum) := by
    induction xs with
    | nil => simp [total,sum_zero]
    | cons u xs ih => simp only [List.map_cons,List.sum_cons,ih]; exact (sum_add _ _ _).symm
  exact swap _

private theorem sum_occupancy (xs : List α) (p : α → Bool) :
    (xs.map (fun x => (p x).toNat)).sum = occupied xs p := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp_all [occupied] <;> omega

private theorem slots_total {n} (p : Fin n → Fin n → Bool) :
    occupied ((List.finRange n).flatMap fun u => (List.finRange n).map fun v => (u,v))
      (fun (u,v) => p u v) = total (fun u => total (fun v => (p u v).toNat)) := by
  unfold occupied
  rw [← List.countP_eq_length_filter, List.countP_flatMap]
  apply congrArg List.sum
  apply List.map_congr_left
  intro u _
  simp only [Function.comp_apply,List.countP_map]
  rw [List.countP_eq_length_filter]
  exact (sum_occupancy _ (p u)).symm

private theorem total_parent {n} (par : Option (Fin n)) :
    total (fun p : Fin n => (par == some p).toNat) = par.isSome.toNat := by
  cases par with
  | none => simp [total,sum_zero]
  | some u =>
    have h := (List.nodup_finRange n).count (a := u)
    simp only [List.mem_finRange,ite_true] at h
    rw [List.count_eq_countP] at h
    simp only [total]
    rw [sum_occupancy]
    unfold occupied
    rw [← List.countP_eq_length_filter]
    have eq : (fun p => (some u : Option (Fin n)) == some p) = (fun p => p == u) := by
      funext p; simp [BEq.comm]
    rw [eq]; exact h

/-- Size of the reachable component, defined by walks in the original graph. -/
noncomputable def reachableCount {n} (e : Fin n → Fin n → Bool) (r : Fin n) : Nat := by
  classical
  exact total fun v => (decide (∃ k, Walk e (fun u => u == r) k v)).toNat

private theorem has_parent_iff {n} (e : Fin n → Fin n → Bool) (r v : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) :
    (registrationInput e r D v).isSome = true ↔ (∃ k, Walk e (fun u => u == r) k v) ∧ v ≠ r := by
  constructor
  · intro hp
    refine ⟨⟨D,(BFS.marked_iff_walk e r D v).mp (parent_some_marked e r v D hp)⟩,?_⟩
    rintro rfl
    simp [root_parent_none] at hp
  · rintro ⟨reach,ne⟩
    obtain ⟨_,_,_,chain⟩ := BFS.marked_parent_chain e r v D ((BFS.marked_iff_walk e r D v).mpr (cover v reach))
    cases chain with
    | root => contradiction
    | child ptr _ _ => simp [registrationInput,ptr]

private theorem count_parents {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (cover : BFS.CoversReachable e r D) :
    total (fun v => (registrationInput e r D v).isSome.toNat) = reachableCount e r - 1 := by
  classical
  have eqv : reachableCount e r = total (fun v => (registrationInput e r D v).isSome.toNat) + 1 := by
    have rootOnly := total_parent (some r)
    have split (v : Fin n) : (decide (∃ k, Walk e (fun u => u == r) k v)).toNat =
        (registrationInput e r D v).isSome.toNat + ((some r : Option (Fin n)) == some v).toNat := by
      by_cases same : v = r
      · subst v
        simp [root_parent_none, show ∃ k, Walk e (fun u => u == r) k r from ⟨0,.seed _ (by simp)⟩]
      · have hp := has_parent_iff e r v D cover
        have neq : r ≠ v := Ne.symm same
        have z : ((some r : Option (Fin n)) == some v) = false := by simp [neq]
        rw [z]
        by_cases reach : ∃ k, Walk e (fun u => u == r) k v
        · simp [reach,hp.mpr ⟨reach,same⟩]
        · have no := Bool.eq_false_iff.mpr (fun yes => reach (hp.mp yes).1)
          simp [no,reach]
    unfold reachableCount
    simp only [split]
    rw [total, sum_add]
    change _ + total _ = _ + 1
    rw [rootOnly]
    rfl
  omega

private theorem child_bool {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (p v : Fin n) :
    childPort e r D p v = (registrationInput e r D v == some p) := by
  have h := registration_iff_parent e r D symm v p
  change (childPort e r D p v = true ↔ registrationInput e r D v = some p) at h
  cases hb : childPort e r D p v <;> simp_all

/-- The actual one-round setup spends one slot per reachable nonroot vertex. -/
theorem registration_messages {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) :
    messages (registration e) (registrationInput e r D) 1 = reachableCount e r - 1 := by
  change 0 + occupied _ _ = _
  rw [Nat.zero_add, slots_total (fun u v => (delivery (registration e) (run (registration e) (registrationInput e r D) 0) u v).isSome)]
  have eqv (u v : Fin n) : (delivery (registration e)
      (run (registration e) (registrationInput e r D) 0) u v).isSome =
        (registrationInput e r D u == some v) := child_bool e r D symm v u
  simp only [eqv,total_parent]
  exact count_parents e r D cover

/-- Counting the learned parent-to-child ports produces the same number, even
though setup packets traversed the edges in the reverse direction. -/
theorem cached_edges_count {n} (e : Fin n → Fin n → Bool) (r : Fin n) (D : Nat)
    (symm : ∀ u v, e u v = e v u) (cover : BFS.CoversReachable e r D) :
    BFS.edgesFrom (childPort e r D) (fun _ => true) = reachableCount e r - 1 := by
  unfold BFS.edgesFrom
  rw [slots_total (fun u v => childPort e r D u v && true), swap_totals]
  simp only [Bool.and_true,child_bool e r D symm,total_parent]
  exact count_parents e r D cover

end DistributedAlgorithms.TreeBroadcast
