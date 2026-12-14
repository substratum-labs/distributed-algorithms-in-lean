import Mathlib.Data.List.Basic

/-! A two-node link uses two independent physical channels. Each may lose,
duplicate, or reorder packets, while packet reception requires a real send. -/

namespace DistributedAlgorithms.IOA.DataLink

variable {M : Type}

/-- Receive an arbitrary in-flight packet, either consuming the copy or
retaining it for another delivery. Loss can consume the same occurrence
without a receive event. -/
inductive Take (m : M) : List M → List M → Prop
  | remove (before after : List M) :
      Take m (before ++ m :: after) (before ++ after)
  | retain (before after : List M) :
      Take m (before ++ m :: after) (before ++ m :: after)

theorem Take.mem {m : M} {before after : List M} (step : Take m before after) :
    m ∈ before := by
  cases step <;> simp

theorem Take.subset {m : M} {before after : List M} (step : Take m before after) :
    after ⊆ before := by
  cases step with
  | remove before after =>
      intro x hx
      simp only [List.mem_append, List.mem_cons] at *
      exact hx.elim Or.inl (fun h => Or.inr (Or.inr h))
  | retain before after => exact List.Subset.refl _

/-- An event occurs at arbitrarily late indices. -/
def Cofinal (event : Nat → Prop) : Prop :=
  ∀ start, ∃ t, start ≤ t ∧ event t

/-- The channel remembers which physical send produced a copy. This index is
not part of the packet header examined by the endpoint. -/
structure Occurrence (M : Type) where
  sentAt : Nat
  body : M

/-- Infinitely many physical sends imply deliveries caused by arbitrarily
late sends. Replaying one old copy forever cannot fulfill this condition. -/
def FairLoss (sent : Nat → Prop) (received : Nat → Occurrence M → Prop) : Prop :=
  Cofinal sent → ∀ start, ∃ t p, start ≤ t ∧ start ≤ p.sentAt ∧ received t p

/-- Sends and deliveries are histories up to each cut. Prefix safety matches
occurrences positionally, even when several sends carry equal payloads.
Progress quantifies over all inputs already submitted at a cut. -/
structure ReliableFIFO (inputs outputs : Nat → List M) : Prop where
  safety : ∀ t, outputs t <+: inputs t
  progress : ∀ start i, i < (inputs start).length →
    ∃ t, start ≤ t ∧ i < (outputs t).length

/-- The abstract message queue sees only submissions and deliveries. -/
inductive QueueAction (M : Type)
  | submit (msg : M)
  | deliver (msg : M)
  | internal

inductive QueueStep : List M → QueueAction M → List M → Prop
  | submit (queue : List M) (m : M) : QueueStep queue (.submit m) (queue ++ [m])
  | deliver (queue : List M) (m : M) : QueueStep (m :: queue) (.deliver m) queue
  | internal (queue : List M) : QueueStep queue .internal queue

end DistributedAlgorithms.IOA.DataLink
