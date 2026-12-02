import DistributedAlgorithms.Omission

namespace DistributedAlgorithms.RandomCoordination
open DistributedAlgorithms.Synchronous

/-- State contains only a process's own input and information actually received. -/
structure LocalState where
  own : Bool
  peer : Option Bool
  level : Nat
  key : Option Nat
  deriving DecidableEq, Repr

structure Packet where
  bit : Bool
  level : Nat
  key : Option Nat
  deriving DecidableEq, Repr

def peer (v : Fin 2) : Fin 2 := if v = 0 then 1 else 0

/-- The key parameter affects the root's initialization only; sends are unconditional. -/
def machine (k : Nat) : Protocol 2 Bool LocalState Packet where
  edge := fun u v => u != v
  init := fun v b => ⟨b, none, 0, if v = 0 then some k else none⟩
  send := fun _ s _ => some ⟨s.own, s.level, s.key⟩
  update := fun v s inbox =>
    match inbox (peer v) with
    | none => s
    | some p => ⟨s.own, some p.bit, max s.level (p.level + 1),
        match s.key with | some k => some k | none => p.key⟩

/-- Key-free arithmetic simulation of the two level registers. -/
def levels (mask : Omission.Mask 2) : Nat → Nat × Nat
  | 0 => (0, 0)
  | t + 1 =>
    let p := levels mask t
    (if mask t 1 0 then max p.1 (p.2 + 1) else p.1,
     if mask t 0 1 then max p.2 (p.1 + 1) else p.2)

theorem level_simulation (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) :
    (Omission.run (machine k) input mask t 0).level = (levels mask t).1 ∧
    (Omission.run (machine k) input mask t 1).level = (levels mask t).2 := by
  induction t with
  | zero => simp [Omission.run, machine, levels]
  | succ t ih =>
    rcases ih with ⟨h0, h1⟩
    simp only [machine, peer] at h0 h1
    cases h10 : mask t 1 0 <;> cases h01 : mask t 0 1 <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery,
        machine, peer, levels, h10, h01, h0, h1]

theorem levels_bounds (mask : Omission.Mask 2) (t : Nat) :
    (levels mask t).1 ≤ t ∧ (levels mask t).2 ≤ t ∧
    (levels mask t).1 ≤ (levels mask t).2 + 1 ∧
    (levels mask t).2 ≤ (levels mask t).1 + 1 := by
  induction t with
  | zero => simp [levels]
  | succ t ih =>
    cases h10 : mask t 1 0 <;> cases h01 : mask t 0 1 <;>
      simp only [levels, h10, h01, Bool.false_eq_true, ↓reduceIte] <;>
      omega

theorem level_independent (k k' : Nat) (input input' : Fin 2 → Bool)
    (mask : Omission.Mask 2) (t : Nat) (v : Fin 2) :
    (Omission.run (machine k) input mask t v).level =
      (Omission.run (machine k') input' mask t v).level := by
  have hv : v = 0 ∨ v = 1 := by omega
  rcases hv with rfl | rfl
  · exact (level_simulation k input mask t).1.trans (level_simulation k' input' mask t).1.symm
  · exact (level_simulation k input mask t).2.trans (level_simulation k' input' mask t).2.symm

theorem actual_level_bounds (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) :
    (Omission.run (machine k) input mask t 0).level ≤ t ∧
    (Omission.run (machine k) input mask t 1).level ≤ t ∧
    (Omission.run (machine k) input mask t 0).level ≤
      (Omission.run (machine k) input mask t 1).level + 1 ∧
    (Omission.run (machine k) input mask t 1).level ≤
      (Omission.run (machine k) input mask t 0).level + 1 := by
  rcases level_simulation k input mask t with ⟨h0, h1⟩
  rw [h0, h1]
  exact levels_bounds mask t

theorem root_key (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) : (Omission.run (machine k) input mask t 0).key = some k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [machine, peer] at ih
    cases h : mask t 1 0 <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery,
        machine, peer, h, ih]

theorem own_input (k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) : (Omission.run (machine k) input mask t v).own = input v := by
  induction t generalizing v with
  | zero => rfl
  | succ t ih =>
    have hv : v = 0 ∨ v = 1 := by omega
    rcases hv with rfl | rfl <;>
      simp only [machine, peer] at ih ⊢ <;>
      simp [Omission.run, Omission.round, Omission.delivery, Synchronous.delivery] <;>
      split <;> simp_all

/-- The key is compared with the local level, never with a global schedule. -/
def decision (s : LocalState) : Bool :=
  s.own && (s.peer == some true) && (match s.key with
    | none => false
    | some k => decide (k ≤ s.level))

/-- Observe the terminal snapshot at every time after the deadline. -/
def observe (r k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) : Option Bool :=
  if t < r then none else some (decision (Omission.run (machine k) input mask r v))

/-- A finite uniform experiment, represented by the number of real runs. -/
def disagreementCount (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) : Nat :=
  ((List.finRange r).filter fun c =>
    decision (Omission.run (machine (c.val + 1)) input mask r 0) !=
    decision (Omission.run (machine (c.val + 1)) input mask r 1)).length

def jointCount (r : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2) : Nat :=
  ((List.finRange r).filter fun c =>
    decision (Omission.run (machine (c.val + 1)) input mask r 0) &&
    decision (Omission.run (machine (c.val + 1)) input mask r 1)).length

theorem observation_before (r k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t : Nat) (v : Fin 2) (h : t < r) : observe r k input mask t v = none := by
  simp [observe, h]

theorem observation_irrevocable (r k : Nat) (input : Fin 2 → Bool) (mask : Omission.Mask 2)
    (t u : Nat) (v : Fin 2) (h : r ≤ t) (h' : t ≤ u) :
    observe r k input mask t v = observe r k input mask u v := by
  simp [observe, Nat.not_lt.mpr h, Nat.not_lt.mpr (Nat.le_trans h h')]

end DistributedAlgorithms.RandomCoordination
