import DistributedAlgorithms.StoppingAgreement

namespace DistributedAlgorithms.SparseStopping
open StoppingConsensus

/-- A witness is installed once, together with the round in which it arrived. -/
structure State (V : Type) where
  witness : Option V := none
  arrival : Option Nat := none
  deriving Repr, DecidableEq

/-- First different payload in increasing sender-port order. -/
def firstDifferent {n : Nat} {V : Type} [DecidableEq V]
    (own : V) (inbox : Fin n → Option V) : Option V :=
  ((List.finRange n).filterMap inbox).find? (fun a => a != own)

def install {n : Nat} {V : Type} [DecidableEq V] (own : V) (t : Nat)
    (state : State V) (inbox : Fin n → Option V) : State V :=
  match state.witness with
  | some _ => state
  | none => match firstDifferent own inbox with
    | none => state
    | some a => ⟨some a, some t⟩

def localPayload {V : Type} (own : V) (deadline t : Nat) (state : State V) : Option V :=
  if t < deadline then
    if t = 0 then some own
    else if state.arrival.map (· + 1) = some t then state.witness else none
  else none

def packet {n : Nat} {V : Type} (stop : Schedule n) (fragment : PartialSends n)
    (t : Nat) (payload : Fin n → Option V) (u v : Fin n) : Option V :=
  if emitted stop fragment t u v then payload u else none

def run {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (f : Nat) : Nat → Fin n → State V
  | 0 => fun _ => ⟨none, none⟩
  | t + 1 => fun v =>
    let old := run input stop fragment f t
    if live stop (t + 1) v then
      install (input v) t (old v)
        (fun u => packet stop fragment t (fun p => localPayload (input p) (f+1) t (old p)) u v)
    else old v

def payload {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (f t : Nat) (v : Fin n) : Option V :=
  localPayload (input v) (f+1) t (run input stop fragment f t v)

def decision {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (default : V) (f : Nat) (v : Fin n) : Option V :=
  if live stop (f+1) v then
    some (if (run input stop fragment f (f+1) v).witness.isSome then default else input v)
  else none

def roundMessages {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (f t : Nat) : Nat :=
  ((List.finRange n).flatMap fun u => (List.finRange n).filter fun v =>
    (packet stop fragment t (payload input stop fragment f t) u v).isSome).length

def messages {n : Nat} {V : Type} [DecidableEq V] (input : Fin n → V)
    (stop : Schedule n) (fragment : PartialSends n) (f : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => messages input stop fragment f t + roundMessages input stop fragment f t

/-- A selected witness is different from the local input. -/
theorem firstDifferent_ne {n : Nat} {V : Type} [DecidableEq V] (own : V)
    (inbox : Fin n → Option V) (a : V) (h : firstDifferent own inbox = some a) : a ≠ own := by
  have hp := List.find?_some h
  simpa using hp

/-- A different received payload installs a witness if none was retained. -/
theorem install_receipt_conflict {n : Nat} {V : Type} [DecidableEq V]
    (own : V) (t : Nat) (st : State V) (inbox : Fin n → Option V)
    (u : Fin n) (a : V) (received : inbox u = some a) (different : a ≠ own) :
    (install own t st inbox).witness.isSome = true := by
  cases hw : st.witness with
  | some w => simp [install, hw]
  | none =>
    have found : (firstDifferent own inbox).isSome = true := by
      apply List.find?_isSome.mpr
      exact ⟨a, List.mem_filterMap.mpr ⟨u, List.mem_finRange u, received⟩, by simpa using different⟩
    cases hd : firstDifferent own inbox with
    | none => simp [hd] at found
    | some w => simp [install, hw, hd]

/-- The shared crash gate decides whether the local payload occupies a port. -/
theorem packet_eq_payload_of_emitted {n : Nat} {V : Type} (s : Schedule n)
    (g : PartialSends n) (t : Nat) (ps : Fin n → Option V) (u v : Fin n)
    (h : emitted s g t u v = true) : packet s g t ps u v = ps u := by
  simp [packet, h]

/-- Crash-round delivery is exactly the shared fragment gate on distinct ports. -/
theorem packet_crash_round {n : Nat} {V : Type} (s : Schedule n)
    (g : PartialSends n) (t : Nat) (ps : Fin n → Option V) (u v : Fin n)
    (h : s u = some t) (hne : u ≠ v) :
    packet s g t ps u v = if g t u v then ps u else none := by
  simp [packet, emitted, h, hne]

/-- A sender surviving a round transmits on every distinct port. -/
theorem emitted_of_survives {n : Nat} (s : Schedule n) (g : PartialSends n)
    (t : Nat) (u v : Fin n) (alive : live s (t+1) u = true) (hne : u ≠ v) :
    emitted s g t u v = true := by
  cases hs : s u with
  | none => simp [emitted, hs, hne]
  | some k =>
    have hk : t + 1 ≤ k := by simpa [live, hs] using alive
    simp [emitted, hs, hne, show t < k by omega]

/-- A surviving initial sender's own input is actually delivered on every distinct port. -/
theorem own_delivery {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f : Nat) (u v : Fin n)
    (alive : live s 1 u = true) (hne : u ≠ v) :
    packet s g 0 (payload x s g f 0) u v = some (x u) := by
  rw [packet_eq_payload_of_emitted _ _ _ _ _ _ (emitted_of_survives s g 0 u v alive hne)]
  simp [payload, localPayload]

/-- A surviving armed sender delivers exactly its witness in its eligible round. -/
theorem witness_delivery {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) (u v : Fin n) (a : V)
    (alive : live s (t+1) u = true) (hne : u ≠ v) (positive : t ≠ 0)
    (before : t < f+1) (armed : (run x s g f t u).arrival.map (· + 1) = some t)
    (witness : (run x s g f t u).witness = some a) :
    packet s g t (payload x s g f t) u v = some a := by
  rw [packet_eq_payload_of_emitted _ _ _ _ _ _ (emitted_of_survives s g t u v alive hne)]
  simp [payload, localPayload, before, positive, armed, witness]

/-- A crashed process cannot send any later payload. -/
theorem packet_after_crash {n : Nat} {V : Type} (s : Schedule n)
    (g : PartialSends n) (t k : Nat) (ps : Fin n → Option V) (u v : Fin n)
    (h : s u = some k) (later : k < t) : packet s g t ps u v = none := by
  simp [packet, silent_after_crash s g u v k t h later]

/-- Installed evidence is never replaced. -/
theorem install_retains {n : Nat} {V : Type} [DecidableEq V] (own : V) (t : Nat)
    (st : State V) (inbox : Fin n → Option V) (a : V) (h : st.witness = some a) :
    install own t st inbox = st := by
  simp [install, h]

theorem run_retains {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) (v : Fin n) (a : V)
    (h : (run x s g f t v).witness = some a) :
    run x s g f (t+1) v = run x s g f t v := by
  simp only [run]
  split
  · exact install_retains _ _ _ _ _ h
  · rfl

/-- The deadline suppresses all later payloads, independently of the schedule. -/
theorem payload_after_deadline {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f t : Nat) (v : Fin n) (h : f+1 ≤ t) :
    payload x s g f t v = none := by
  simp [payload, localPayload, Nat.not_lt_of_ge h]

/-- In round zero every process offers its own input. -/
theorem initial_payload {n : Nat} {V : Type} [DecidableEq V] (x : Fin n → V)
    (s : Schedule n) (g : PartialSends n) (f : Nat) (v : Fin n) :
    payload x s g f 0 v = some (x v) := by
  simp [payload, localPayload]

end DistributedAlgorithms.SparseStopping
