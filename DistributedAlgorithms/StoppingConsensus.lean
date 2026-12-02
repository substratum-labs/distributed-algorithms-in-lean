import Std

namespace DistributedAlgorithms.StoppingConsensus

/-- A crash at round t permits only the chosen subset of sends in that round.
    A missing time denotes a process that never crashes. -/
abbrev Schedule (n : Nat) := Fin n → Option Nat
abbrev PartialSends (n : Nat) := Nat → Fin n → Fin n → Bool

def live {n : Nat} (stop : Schedule n) (t : Nat) (v : Fin n) : Bool :=
  match stop v with
  | none => true
  | some k => t ≤ k

def emitted {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (u v : Fin n) : Bool :=
  u != v && match stop u with
    | none => true
    | some k => if t < k then true else if t = k then fragment t u v else false

/-- Packets are copies of the sender's old state. Emission counts even when the
    recipient has already stopped; such packets are ignored by its frozen state. -/
def packet {n : Nat} {V : Type} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (old : Fin n → List V) (u v : Fin n) : Option (List V) :=
  if emitted stop fragment t u v then some (old u) else none

/-- Local union retains old values, adds arrivals and removes repetitions. -/
def update {n : Nat} {V : Type} [DecidableEq V] (own : List V) (inbox : Fin n → Option (List V)) : List V :=
  (own ++ (List.finRange n).flatMap (fun u => (inbox u).getD [])).eraseDups

def run {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V) (stop : Schedule n)
    (fragment : PartialSends n) : Nat → Fin n → List V
  | 0 => fun v => [input v]
  | t + 1 => fun v =>
    let old := run input stop fragment t
    if live stop (t + 1) v then update (old v) (fun u => packet stop fragment t old u v)
    else old v

/-- Duplicates and order have no effect on the singleton/default rule. -/
def decideValue {V : Type} [DecidableEq V] (default : V) (values : List V) : V :=
  match values with
  | [] => default
  | v :: rest => if rest.all (· == v) then v else default

def decision {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (default : V) (f : Nat)
    (v : Fin n) : Option V :=
  if live stop (f + 1) v then some (decideValue default (run input stop fragment (f + 1) v))
  else none

theorem silent_after_crash {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (u v : Fin n) (k t : Nat) (h : stop u = some k) (hkt : k < t) :
    emitted stop fragment t u v = false := by
  simp [emitted, h, Nat.not_lt_of_ge (Nat.le_of_lt hkt), Nat.ne_of_gt hkt]

theorem no_self_send {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (v : Fin n) : emitted stop fragment t v v = false := by
  simp [emitted]

theorem never_crashing_sends {n : Nat} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (u v : Fin n) (h : stop u = none) (hne : u ≠ v) :
    emitted stop fragment t u v = true := by
  simp [emitted, h, hne]

theorem no_decision_after_crash {n : Nat} {V : Type} [DecidableEq V]
    (input : Fin n → V) (stop : Schedule n) (fragment : PartialSends n)
    (default : V) (f : Nat) (v : Fin n) (k : Nat)
    (h : stop v = some k) (hk : k < f + 1) :
    decision input stop fragment default f v = none := by
  simp [decision, live, h, Nat.not_le_of_gt hk]

theorem stopped_state_frozen {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n)
    (h : live stop (t + 1) v = false) :
    run input stop fragment (t + 1) v = run input stop fragment t v := by
  simp [run, h]

/-- Every process retains every value, even when its state is frozen. -/
theorem retains {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n)
    (x : V) (h : x ∈ run input stop fragment t v) :
    x ∈ run input stop fragment (t + 1) v := by
  simp only [run]
  split
  · exact List.mem_eraseDups.mpr (List.mem_append_left _ h)
  · exact h

theorem retains_input {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n) :
    input v ∈ run input stop fragment t v := by
  induction t with
  | zero => simp [run]
  | succ t ih => exact retains input stop fragment t v (input v) ih

/-- No process invents a value: each stored element is some private input. -/
theorem learned_origin {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (t : Nat) (v : Fin n)
    (x : V) (h : x ∈ run input stop fragment t v) : ∃ u, input u = x := by
  induction t generalizing v with
  | zero =>
    simp only [run, List.mem_singleton] at h
    exact ⟨v, h.symm⟩
  | succ t ih =>
    simp only [run] at h
    split at h
    · simp only [update, List.mem_eraseDups,List.mem_append, List.mem_flatMap] at h
      rcases h with h | ⟨u, _, hu⟩
      · exact ih v h
      · simp only [packet] at hu
        split at hu
        · exact ih u hu
        · simp at hu
    · exact ih v h

/-- Each emitted directed slot is counted, including sends to stopped receivers. -/
def roundMessages {n : Nat} (stop : Schedule n) (fragment : PartialSends n) (t : Nat) : Nat :=
  ((List.finRange n).flatMap (fun u =>
    (List.finRange n).filter (fun v => emitted stop fragment t u v))).length

def messages {n : Nat} (stop : Schedule n) (fragment : PartialSends n) : Nat → Nat
  | 0 => 0
  | t + 1 => messages stop fragment t + roundMessages stop fragment t

end DistributedAlgorithms.StoppingConsensus
