import DistributedAlgorithms.Synchronous

namespace DistributedAlgorithms.Omission
open DistributedAlgorithms.Synchronous

/-- The first index is the zero-based sending round. -/
abbrev Mask (n : Nat) := Nat → Fin n → Fin n → Bool

def delivery {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) (u v : Fin n) : Option M :=
  if mask t u v then Synchronous.delivery p s u v else none

def round {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) : Fin n → S :=
  fun v => p.update v (s v) (fun u => delivery p mask t s u v)

def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p mask t (run p input mask t)

def ports (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v)))

/-- Attempted messages are nonempty outputs on original edges. -/
def roundAttempted {n : Nat} {I S M : Type} (p : Protocol n I S M) (s : Fin n → S) : Nat :=
  roundMessages p s

/-- Delivered messages are attempted messages whose mask is open. -/
def roundDelivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) : Nat :=
  (((ports n).filter (fun uv => (Synchronous.delivery p s uv.1 uv.2).isSome)).filter
    (fun uv => mask t uv.1 uv.2)).length

/-- The filtered count is exactly the number of nonempty delivered inbox slots. -/
theorem roundDelivered_eq_occupied {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (mask : Mask n) (t : Nat) (s : Fin n → S) :
    roundDelivered p mask t s = occupied (ports n)
      (fun uv => (delivery p mask t s uv.1 uv.2).isSome) := by
  simp only [roundDelivered, occupied, List.filter_filter]
  congr 1
  congr 1
  funext uv
  cases h : mask t uv.1 uv.2 <;> simp [delivery, h]

def attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Nat
  | 0 => 0
  | t + 1 => attempted p input mask t + roundAttempted p (run p input mask t)

def delivered {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) : Nat → Nat
  | 0 => 0
  | t + 1 => delivered p input mask t + roundDelivered p mask t (run p input mask t)

theorem delivered_le_attempted {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (mask : Mask n) (t : Nat) :
    delivered p input mask t ≤ attempted p input mask t := by
  induction t with
  | zero => simp [delivered, attempted]
  | succ t ih =>
    apply Nat.add_le_add ih
    exact List.length_filter_le _ _

def allOpen {n : Nat} : Mask n := fun _ _ _ => true
def allBlocked {n : Nat} : Mask n := fun _ _ _ => false

theorem run_all_open {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) : run p input allOpen t = Synchronous.run p input t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change round p allOpen t (run p input allOpen t) = Synchronous.round p (Synchronous.run p input t)
    rw [ih]
    rfl

theorem costs_all_open {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    attempted p input allOpen t = messages p input t ∧
    delivered p input allOpen t = messages p input t := by
  induction t with
  | zero => simp [attempted, delivered, messages]
  | succ t ih =>
    simp [attempted, delivered, messages, ih.1, ih.2, run_all_open,
      roundAttempted, roundDelivered, roundMessages, occupied, ports, allOpen]

/-- Independent time-respecting walk: a hop at time t uses the mask for round t. -/
inductive TemporalWalk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (mask : Mask n) : Nat → Fin n → Prop
  | seed (v) : seed v = true → TemporalWalk edge seed mask 0 v
  | wait {t v} : TemporalWalk edge seed mask t v → TemporalWalk edge seed mask (t+1) v
  | hop {t u v} : TemporalWalk edge seed mask t u → edge u v = true →
      mask t u v = true → TemporalWalk edge seed mask (t+1) v

theorem flood_iff_temporal_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (mask : Mask n) (t : Nat) (v : Fin n) :
    run (flood edge) seed mask t v = true ↔ TemporalWalk edge seed mask t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, flood]
    constructor
    · exact TemporalWalk.seed v
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    have received (u v : Fin n) :
        (delivery (flood edge) mask t (run (flood edge) seed mask t) u v).isSome = true ↔
          edge u v = true ∧ mask t u v = true ∧ run (flood edge) seed mask t u = true := by
      cases he : edge u v <;> cases hm : mask t u v <;>
        cases hs : run (flood edge) seed mask t u <;>
        simp only [flood] at hs ⊢ <;> simp [delivery, Synchronous.delivery, he, hm, hs]
    change (run (flood edge) seed mask t v || (List.finRange n).any
      (fun u => (delivery (flood edge) mask t (run (flood edge) seed mask t) u v).isSome)) = true ↔ _
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, received]
    constructor
    · intro h
      rcases h with h | ⟨u, e, m, h⟩
      · exact TemporalWalk.wait ((ih v).mp h)
      · exact TemporalWalk.hop ((ih u).mp h) e m
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e m => exact Or.inr ⟨u, e, m, (ih u).mpr h⟩

theorem all_blocked_nonseed {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (v : Fin n) (h : seed v = false) (t : Nat) :
    run (flood edge) seed allBlocked t v = false := by
  induction t with
  | zero => exact h
  | succ t ih => simpa [run, round, delivery, allBlocked, flood, ih]

end DistributedAlgorithms.Omission
