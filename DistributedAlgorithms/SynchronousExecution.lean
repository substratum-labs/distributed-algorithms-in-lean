import DistributedAlgorithms.Synchronous

namespace DistributedAlgorithms.Synchronous.Execution

variable {n : Nat} {I S M : Type}

/-- Round t uses boundary t and delivers its slots before boundary t + 1. -/
structure Trace (n : Nat) (S M : Type) where
  boundary : Nat → Fin n → S
  slot : Nat → Fin n → Fin n → Option M

def Trace.inbox (e : Trace n S M) (t : Nat) (v : Fin n) : Fin n → Option M :=
  fun u => e.slot t u v

def trace (p : Protocol n I S M) (input : Fin n → I) : Trace n S M where
  boundary := run p input
  slot t := delivery p (run p input t)

structure Legal (p : Protocol n I S M) (input : Fin n → I) (e : Trace n S M) : Prop where
  initial : e.boundary 0 = fun v => p.init v (input v)
  delivers : ∀ t u v, e.slot t u v = delivery p (e.boundary t) u v
  updates : ∀ t v, e.boundary (t + 1) v = p.update v (e.boundary t v) (e.inbox t v)

theorem trace_legal (p : Protocol n I S M) (input : Fin n → I) : Legal p input (trace p input) :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem legal_boundary_eq {p : Protocol n I S M} {input : Fin n → I} {e : Trace n S M}
    (h : Legal p input e) (t : Nat) : e.boundary t = run p input t := by
  induction t with
  | zero => exact h.initial
  | succ t ih =>
    funext v
    rw [h.updates, run_succ]
    have inbox : e.inbox t v = fun u => delivery p (run p input t) u v := by
      funext u
      change e.slot t u v = _
      rw [h.delivers, ih]
    rw [inbox, ih]
    rfl

theorem legal_slot_eq {p : Protocol n I S M} {input : Fin n → I} {e : Trace n S M}
    (h : Legal p input e) (t : Nat) (u v : Fin n) : e.slot t u v = (trace p input).slot t u v := by
  rw [h.delivers, legal_boundary_eq h t]
  rfl

/-- A group's finite local view contains its starting states and all inboxes
through the last completed round. Outgoing messages are determined by the local states. -/
def ViewEq (group : Fin n → Prop) (a b : Trace n S M) (endRound : Nat) : Prop :=
  (∀ v, group v → a.boundary 0 v = b.boundary 0 v) ∧
  (∀ t, t < endRound → ∀ v, group v → a.inbox t v = b.inbox t v)

theorem ViewEq.boundary_eq {p : Protocol n I S M} {x y : Fin n → I}
    {group : Fin n → Prop} {a b : Trace n S M} {endRound : Nat}
    (h : ViewEq group a b endRound) (ha : Legal p x a) (hb : Legal p y b)
    (t : Nat) (ht : t ≤ endRound) (v : Fin n) (hv : group v) :
    a.boundary t v = b.boundary t v := by
  induction t with
  | zero => exact h.1 v hv
  | succ t ih =>
    rw [ha.updates, hb.updates, ih (Nat.le_of_succ_le ht), h.2 t (Nat.lt_of_succ_le ht) v hv]

theorem ViewEq.outgoing_eq {p : Protocol n I S M} {x y : Fin n → I}
    {group : Fin n → Prop} {a b : Trace n S M} {endRound : Nat}
    (h : ViewEq group a b endRound) (ha : Legal p x a) (hb : Legal p y b)
    (t : Nat) (ht : t ≤ endRound) (u v : Fin n) (hu : group u) :
    a.slot t u v = b.slot t u v := by
  rw [ha.delivers, hb.delivers]
  simp only [delivery, h.boundary_eq ha hb t ht u hu]

/-- Count the deliveries before the indicated boundary, one per occupied directed slot. -/
def messageCost (e : Trace n S M) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    messageCost e t +
      occupied ((List.finRange n).flatMap (fun u => (List.finRange n).map (fun v => (u, v))))
        (fun uv => (e.slot t uv.1 uv.2).isSome)

theorem messageCost_trace (p : Protocol n I S M) (input : Fin n → I) (t : Nat) :
    messageCost (trace p input) t = messages p input t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [messageCost, messages, ih]; rfl

/-- A completion predicate is first satisfied at this configuration boundary.
The execution itself is still indexed by all rounds. -/
def FirstCompletion (e : Trace n S M) (done : (Fin n → S) → Prop) (t : Nat) : Prop :=
  done (e.boundary t) ∧ ∀ k, k < t → ¬ done (e.boundary k)

theorem FirstCompletion.unique {e : Trace n S M} {done : (Fin n → S) → Prop} {t u : Nat}
    (ht : FirstCompletion e done t) (hu : FirstCompletion e done u) : t = u := by
  rcases Nat.lt_trichotomy t u with h | h | h
  · exact (hu.2 t h ht.1).elim
  · exact h
  · exact (ht.2 u h hu.1).elim

end DistributedAlgorithms.Synchronous.Execution
