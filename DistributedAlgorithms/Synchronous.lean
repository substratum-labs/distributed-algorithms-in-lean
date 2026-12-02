import Std

namespace DistributedAlgorithms.Synchronous

/-- A common deterministic machine. The recipient is an output port; inboxes are indexed
by actual senders. Inputs are explicit and may differ at each node. -/
structure Protocol (n : Nat) (Input State Message : Type) where
  edge : Fin n → Fin n → Bool
  init : Fin n → Input → State
  send : Fin n → State → Fin n → Option Message
  update : Fin n → State → (Fin n → Option Message) → State

def delivery {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) (sender recipient : Fin n) : Option M :=
  if p.edge sender recipient then p.send sender (s sender) recipient else none

def step {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) (v : Fin n) : S :=
  p.update v (s v) (fun u => delivery p s u v)

/-- Apply all local steps to the same previous configuration. -/
def round {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) : Fin n → S :=
  fun v => step p s v

/-- The execution is defined for every natural number of rounds. -/
def run {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : Nat → Fin n → S
  | 0 => fun v => p.init v (input v)
  | t + 1 => round p (run p input t)

@[simp] theorem run_zero {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : run p input 0 = fun v => p.init v (input v) := rfl

@[simp] theorem run_succ {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) :
    run p input (t + 1) = round p (run p input t) := rfl

theorem run_invariant {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (P : (Fin n → S) → Prop)
    (initial : P (fun v => p.init v (input v)))
    (preserved : ∀ s, P s → P (round p s)) (t : Nat) : P (run p input t) := by
  induction t with
  | zero => exact initial
  | succ t ih => exact preserved _ ih

/-- Count occupied slots, not available ports. -/
def occupied {α : Type} (xs : List α) (f : α → Bool) : Nat :=
  (xs.filter f).length

theorem occupied_le {α : Type} (xs : List α) (f : α → Bool) :
    occupied xs f ≤ xs.length := by
  simp [occupied, List.length_filter_le]

def roundMessages {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (s : Fin n → S) : Nat :=
  occupied ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))))
    (fun uv => (delivery p s uv.1 uv.2).isSome)

def messages {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) : Nat → Nat
  | 0 => 0
  | t + 1 => messages p input t + roundMessages p (run p input t)

theorem messages_le_rounds {n : Nat} {I S M : Type} (p : Protocol n I S M)
    (input : Fin n → I) (t : Nat) : messages p input t ≤ t * n * n := by
  have bound (s : Fin n → S) : roundMessages p s ≤ n * n := by
    have h := occupied_le ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))))
      (fun uv => (delivery p s uv.1 uv.2).isSome)
    simpa [roundMessages, List.length_flatMap, List.map_const', List.sum_replicate_nat, Nat.mul_comm] using h
  induction t with
  | zero => simp [messages]
  | succ t ih =>
    simp only [messages, Nat.succ_mul, Nat.add_mul]
    exact Nat.add_le_add ih (bound _)

/-- A directed walk of at most the indexed number of hops, starting at a seed. -/
inductive Walk {n : Nat} (edge : Fin n → Fin n → Bool) (seed : Fin n → Bool) : Nat → Fin n → Prop
  | seed (v) : seed v = true → Walk edge seed 0 v
  | wait {t v} : Walk edge seed t v → Walk edge seed (t+1) v
  | hop {t u v} : Walk edge seed t u → edge u v = true → Walk edge seed (t+1) v

/-- Every informed sender sends a unit message on each allowed outgoing port. -/
def flood {n : Nat} (edge : Fin n → Fin n → Bool) : Protocol n Bool Bool Unit where
  edge := edge
  init := fun _ input => input
  send := fun _ s _ => if s then some () else none
  update := fun _ s inbox => s || (List.finRange n).any (fun u => (inbox u).isSome)

theorem flood_iff_walk {n : Nat} (edge : Fin n → Fin n → Bool)
    (seed : Fin n → Bool) (t : Nat) (v : Fin n) :
    run (flood edge) seed t v = true ↔ Walk edge seed t v := by
  induction t generalizing v with
  | zero =>
    simp only [run, flood]
    constructor
    · exact Walk.seed v
    · intro h; cases h with | seed _ h => exact h
  | succ t ih =>
    have received (u v : Fin n) :
        (delivery (flood edge) (run (flood edge) seed t) u v).isSome = true ↔
          edge u v = true ∧ run (flood edge) seed t u = true := by
      cases he : edge u v <;> cases hs : run (flood edge) seed t u <;>
        simp only [flood] at hs ⊢ <;> simp [delivery, he, hs]
    change (run (flood edge) seed t v || (List.finRange n).any
      (fun u => (delivery (flood edge) (run (flood edge) seed t) u v).isSome)) = true ↔ _
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, received]
    constructor
    · intro h
      rcases h with h | ⟨u, e, h⟩
      · exact Walk.wait ((ih v).mp h)
      · exact Walk.hop ((ih u).mp h) e
    · intro h
      cases h with
      | wait h => exact Or.inl ((ih v).mpr h)
      | @hop _ u _ h e => exact Or.inr ⟨u, e, (ih u).mpr h⟩

end DistributedAlgorithms.Synchronous
