import DistributedAlgorithms.Omission

namespace DistributedAlgorithms.NetworkRandomCoordination
open DistributedAlgorithms.Synchronous

/-- Height zero means absent; a positive height encodes the reported level plus one.
The bit travels with its evidence, so selecting an entry cannot invent a bit. -/
structure Evidence where
  height : Nat
  bit : Bool
  deriving DecidableEq, Repr

structure LocalState (n : Nat) where
  table : Fin n → Evidence
  level : Nat
  key : Option Nat

/-- Ties retain the first entry. In reachable states all evidence for a subject
has the same bit; the tie rule also makes behavior deterministic elsewhere. -/
def best (a b : Evidence) : Evidence :=
  if a.height < b.height then b else a

def aggregate {n : Nat} (v : Fin n) (s : LocalState n)
    (inbox : Fin n → Option (LocalState n)) (subject : Fin n) : Evidence :=
  (List.finRange n).foldl (fun acc sender =>
    if sender = v then acc else
      match inbox sender with
      | none => acc
      | some p => best acc (p.table subject)) (s.table subject)

def receiveKey {n : Nat} (v : Fin n) (s : LocalState n)
    (inbox : Fin n → Option (LocalState n)) : Option Nat :=
  (List.finRange n).foldl (fun acc sender =>
    if sender = v then acc else
      match acc, inbox sender with
      | some k, _ => some k
      | none, some p => p.key
      | none, none => none) s.key

/-- Minimum height known for any other process. Unknown evidence contributes zero.
The empty peer set also contributes zero. -/
def remoteMinimum {n : Nat} (v : Fin n) (table : Fin n → Evidence) : Nat :=
  (((List.finRange n).filter (fun j => j != v)).map (fun j => (table j).height)).min?.getD 0

def machine (n k : Nat) : Protocol n Bool (LocalState n) (LocalState n) where
  edge := fun u v => u != v
  init := fun v b => ⟨fun j => if j = v then ⟨1, b⟩ else ⟨0, false⟩,
    0, if v.val = 0 then some k else none⟩
  send := fun _ s _ => some s
  update := fun v s inbox =>
    let table := aggregate v s inbox
    let level := max s.level (remoteMinimum v table)
    ⟨fun j => if j = v then ⟨level + 1, (s.table v).bit⟩ else table j,
      level, receiveKey v s inbox⟩

theorem level_step_monotone {n : Nat} (k : Nat) (v : Fin n) (s : LocalState n)
    (inbox : Fin n → Option (LocalState n)) :
    s.level ≤ ((machine n k).update v s inbox).level := by
  exact Nat.le_max_left ..

theorem own_bit (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    ((Omission.run (machine n k) input mask t v).table v).bit = input v := by
  induction t with
  | zero => simp [Omission.run, machine]
  | succ t ih =>
    simpa [Omission.run, Omission.round, machine] using ih

theorem own_height (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    ((Omission.run (machine n k) input mask t v).table v).height =
      (Omission.run (machine n k) input mask t v).level + 1 := by
  cases t with
  | zero => simp [Omission.run, machine]
  | succ t => simp [Omission.run, Omission.round, machine]

theorem level_monotone_step (n k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) :
    (Omission.run (machine n k) input mask t v).level ≤
      (Omission.run (machine n k) input mask (t+1) v).level := by
  exact level_step_monotone k v _ _

def decision {n : Nat} (s : LocalState n) : Bool :=
  (List.finRange n).all (fun v => (s.table v).height > 0 && (s.table v).bit) &&
    match s.key with
    | none => false
    | some k => decide (k ≤ s.level)

def observe {n : Nat} (r k : Nat) (input : Fin n → Bool) (mask : Omission.Mask n)
    (t : Nat) (v : Fin n) : Option Bool :=
  if t < r then none else some (decision (Omission.run (machine n k) input mask r v))

theorem observation_irrevocable {n : Nat} (r k : Nat) (input : Fin n → Bool)
    (mask : Omission.Mask n) (t u : Nat) (v : Fin n) (h : r ≤ t) (h' : t ≤ u) :
    observe r k input mask t v = observe r k input mask u v := by
  simp [observe, Nat.not_lt.mpr h, Nat.not_lt.mpr (Nat.le_trans h h')]

end DistributedAlgorithms.NetworkRandomCoordination
