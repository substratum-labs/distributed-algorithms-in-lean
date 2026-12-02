import DistributedAlgorithms.Synchronous

namespace DistributedAlgorithms.BFS

open DistributedAlgorithms.Synchronous

/-- `active` is the one-round broadcast frontier; `parent` is fixed on receipt. -/
structure State (n : Nat) where
  marked : Bool
  active : Bool
  parent : Option (Fin n)
  deriving DecidableEq, Repr

/-- The first occupied incoming port in the fixed local port order. -/
def firstSender {n : Nat} (inbox : Fin n → Option Unit) : Option (Fin n) :=
  (List.finRange n).find? (fun u => (inbox u).isSome)

/-- A single-shot search. The root starts in the broadcast frontier. -/
def protocol {n : Nat} (edge : Fin n → Fin n → Bool) (root : Fin n) :
    Protocol n Unit (State n) Unit where
  edge := edge
  init := fun v _ => ⟨v == root, v == root, none⟩
  send := fun _ s _ => if s.active then some () else none
  update := fun _ s inbox =>
    if s.marked then { s with active := false }
    else match firstSender inbox with
      | none => s
      | some u => ⟨true, true, some u⟩

theorem marked_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) (t : Nat)
    (h : (run (protocol edge root) (fun _ => ()) t v).marked = true) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).marked = true := by
  simp only [run_succ, round, step]
  change (if (run (protocol edge root) (fun _ => ()) t v).marked then
    { (run (protocol edge root) (fun _ => ()) t v) with active := false }
    else match firstSender (fun u => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v) with
    | none => (run (protocol edge root) (fun _ => ()) t v)
    | some u => ⟨true, true, some u⟩).marked = true
  simp [h]

theorem parent_persistent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) (t : Nat)
    (h : (run (protocol edge root) (fun _ => ()) t v).marked = true) :
    (run (protocol edge root) (fun _ => ()) (t + 1) v).parent =
      (run (protocol edge root) (fun _ => ()) t v).parent := by
  simp only [run_succ, round, step]
  change (if (run (protocol edge root) (fun _ => ()) t v).marked then
    { (run (protocol edge root) (fun _ => ()) t v) with active := false }
    else match firstSender (fun u => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v) with
    | none => (run (protocol edge root) (fun _ => ()) t v)
    | some u => ⟨true, true, some u⟩).parent = _
  simp [h]

theorem root_marked {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) :
    (run (protocol edge root) (fun _ => ()) t root).marked = true := by
  induction t with
  | zero => simp [run, protocol]
  | succ t ih => exact marked_persistent edge root root t ih

theorem root_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) :
    (run (protocol edge root) (fun _ => ()) t root).parent = none := by
  induction t with
  | zero => rfl
  | succ t ih => rw [parent_persistent edge root root t (root_marked edge root t), ih]

theorem step_marked_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (s : Fin n → State n) (v : Fin n) :
    (round (protocol edge root) s v).marked = true ↔
      (s v).marked = true ∨ ∃ u, edge u v = true ∧ (s u).active = true := by
  have find_some : (firstSender (fun u => delivery (protocol edge root) s u v)).isSome = true ↔
      ∃ u, edge u v = true ∧ (s u).active = true := by
    simp only [firstSender, List.find?_isSome, List.mem_finRange, true_and]
    apply exists_congr
    intro u
    cases he : edge u v <;> cases ha : (s u).active <;>
      simp [delivery, protocol, he, ha]
  change (if (s v).marked then { (s v) with active := false }
    else match firstSender (fun u => delivery (protocol edge root) s u v) with
      | none => s v
      | some u => ⟨true, true, some u⟩).marked = true ↔ _
  cases hm : (s v).marked <;>
    cases hf : firstSender (fun u => delivery (protocol edge root) s u v) <;>
    simp_all

theorem newly_marked_active {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (s : Fin n → State n) (v : Fin n)
    (old : (s v).marked = false)
    (new : (round (protocol edge root) s v).marked = true) :
    (round (protocol edge root) s v).active = true := by
  change (if (s v).marked then { (s v) with active := false }
    else match firstSender (fun u => delivery (protocol edge root) s u v) with
      | none => s v
      | some u => ⟨true, true, some u⟩).marked = true at new
  change (if (s v).marked then { (s v) with active := false }
    else match firstSender (fun u => delivery (protocol edge root) s u v) with
      | none => s v
      | some u => ⟨true, true, some u⟩).active = true
  cases hf : firstSender (fun u => delivery (protocol edge root) s u v) <;>
    simp_all

theorem marked_edge_next {n : Nat} (edge : Fin n → Fin n → Bool)
    (root u v : Fin n) (t : Nat)
    (hu : (run (protocol edge root) (fun _ => ()) t u).marked = true)
    (e : edge u v = true) :
    (run (protocol edge root) (fun _ => ()) (t+1) v).marked = true := by
  induction t with
  | zero =>
    have active : (run (protocol edge root) (fun _ => ()) 0 u).active = true := by
      simpa [run, protocol] using hu
    exact (step_marked_iff edge root _ v).mpr (Or.inr ⟨u, e, active⟩)
  | succ t ih =>
    cases hm : (run (protocol edge root) (fun _ => ()) t u).marked with
    | true =>
      exact marked_persistent edge root v (t+1) (ih hm)
    | false =>
      have active : (run (protocol edge root) (fun _ => ()) (t+1) u).active = true :=
        newly_marked_active edge root _ u hm hu
      exact (step_marked_iff edge root _ v).mpr (Or.inr ⟨u, e, active⟩)

theorem active_marked {n : Nat} (edge : Fin n → Fin n → Bool)
    (root v : Fin n) (t : Nat)
    (h : (run (protocol edge root) (fun _ => ()) t v).active = true) :
    (run (protocol edge root) (fun _ => ()) t v).marked = true := by
  induction t with
  | zero => simpa [run, protocol] using h
  | succ t ih =>
    change (if (run (protocol edge root) (fun _ => ()) t v).marked then
      { (run (protocol edge root) (fun _ => ()) t v) with active := false }
      else match firstSender (fun u => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).active = true at h
    change (if (run (protocol edge root) (fun _ => ()) t v).marked then
      { (run (protocol edge root) (fun _ => ()) t v) with active := false }
      else match firstSender (fun u => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v) with
      | none => (run (protocol edge root) (fun _ => ()) t v)
      | some u => ⟨true, true, some u⟩).marked = true
    cases hm : (run (protocol edge root) (fun _ => ()) t v).marked <;>
      cases hf : firstSender (fun u => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) u v) <;>
      simp_all

theorem marked_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n) :
    (run (protocol edge root) (fun _ => ()) t v).marked = true ↔
      Walk edge (fun u => u == root) t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, protocol]
    constructor
    · intro h; exact Walk.seed v h
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    change (round (protocol edge root) (run (protocol edge root) (fun _ => ()) t) v).marked = true ↔ _
    rw [step_marked_iff]
    constructor
    · intro h
      rcases h with h | ⟨u, e, h⟩
      · exact Walk.wait ((ih v).mp h)
      · exact Walk.hop ((ih u).mp (active_marked edge root u t h)) e
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e =>
        have := marked_edge_next edge root u v t ((ih u).mpr h) e
        exact (step_marked_iff edge root _ v).mp this

/-- First marking is exactly the least bounded-walk round. -/
theorem first_marked_iff {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n) :
    ((run (protocol edge root) (fun _ => ()) t v).marked = true ∧
      ∀ k, k < t → (run (protocol edge root) (fun _ => ()) k v).marked = false) ↔
    (Walk edge (fun u => u == root) t v ∧
      ∀ k, k < t → ¬ Walk edge (fun u => u == root) k v) := by
  rw [marked_iff_walk]
  constructor
  · rintro ⟨h, earlier⟩
    refine ⟨h, ?_⟩
    intro k hk walk
    have marked := (marked_iff_walk edge root k v).mpr walk
    rw [earlier k hk] at marked
    contradiction
  · rintro ⟨h, earlier⟩
    refine ⟨h, ?_⟩
    intro k hk
    cases hm : (run (protocol edge root) (fun _ => ()) k v).marked with
    | false => rfl
    | true => exact False.elim (earlier k hk ((marked_iff_walk edge root k v).mp hm))

/-- A selected parent port really carried a message on an existing edge. -/
theorem firstSender_edge {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (s : Fin n → State n) (u v : Fin n)
    (h : firstSender (fun w => delivery (protocol edge root) s w v) = some u) :
    edge u v = true ∧ (s u).active = true := by
  have msg := List.find?_some h
  cases he : edge u v <;> cases ha : (s u).active <;>
    simp_all [firstSender, delivery, protocol]

/-- Every stored parent is an actual incoming neighbor. -/
theorem parent_edge {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (u v : Fin n)
    (h : (run (protocol edge root) (fun _ => ()) t v).parent = some u) :
    edge u v = true := by
  induction t with
  | zero => simp [run, protocol] at h
  | succ t ih =>
    change (if (run (protocol edge root) (fun _ => ()) t v).marked then
      { (run (protocol edge root) (fun _ => ()) t v) with active := false }
      else match firstSender (fun w => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) w v) with
      | none => (run (protocol edge root) (fun _ => ()) t v)
      | some w => ⟨true, true, some w⟩).parent = some u at h
    cases hm : (run (protocol edge root) (fun _ => ()) t v).marked with
    | true =>
      simp [hm] at h
      exact ih h
    | false =>
      cases hf : firstSender (fun w => delivery (protocol edge root) (run (protocol edge root) (fun _ => ()) t) w v) with
      | none =>
        simp [hm, hf] at h
        exact ih h
      | some w =>
        simp [hm, hf] at h
        subst w
        exact (firstSender_edge edge root _ u v hf).1

/-- A first discovery stores a sender that actually transmitted in that round. -/
theorem first_discovery_parent {n : Nat} (edge : Fin n → Fin n → Bool)
    (root : Fin n) (t : Nat) (v : Fin n)
    (old : (run (protocol edge root) (fun _ => ()) t v).marked = false)
    (new : (run (protocol edge root) (fun _ => ()) (t+1) v).marked = true) :
    ∃ u, (run (protocol edge root) (fun _ => ()) (t+1) v).parent = some u ∧
      edge u v = true ∧ (run (protocol edge root) (fun _ => ()) t u).active = true := by
  let s := run (protocol edge root) (fun _ => ()) t
  change (s v).marked = false at old
  have new' : (round (protocol edge root) s v).marked = true := new
  change (if (s v).marked then { (s v) with active := false }
    else match firstSender (fun w => delivery (protocol edge root) s w v) with
    | none => s v
    | some w => ⟨true, true, some w⟩).marked = true at new'
  cases hf : firstSender (fun w => delivery (protocol edge root) s w v) with
  | none => simp [old, hf] at new'
  | some u =>
    refine ⟨u, ?_, (firstSender_edge edge root s u v hf).1, (firstSender_edge edge root s u v hf).2⟩
    change (if (s v).marked then { (s v) with active := false }
      else match firstSender (fun w => delivery (protocol edge root) s w v) with
      | none => s v
      | some w => ⟨true, true, some w⟩).parent = some u
    simp [old, hf]

end DistributedAlgorithms.BFS
