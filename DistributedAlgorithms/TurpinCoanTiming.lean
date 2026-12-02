import DistributedAlgorithms.TurpinCoan

namespace DistributedAlgorithms.TurpinCoan

variable {n : Nat} {V : Type} [DecidableEq V]

/-- The binary protocol starts after the two preliminary exchanges. -/
def timed_decision (e : Execution n V) (f : Nat)
    (binaryObs : Nat → Fin n → Option Bool) (t : Nat) (q : Fin n) : Option V :=
  if t < 2 then none else
    (binaryObs (t - 2) q).map (fun b => decision e f (fun _ => b) q)

theorem timed_before (e : Execution n V) (f : Nat) (obs : Nat → Fin n → Option Bool)
    (t : Nat) (q : Fin n) (h : t < 2) : timed_decision e f obs t q = none := by
  simp [timed_decision, h]

theorem timed_composition (e : Execution n V) (f R : Nat)
    (obs : Nat → Fin n → Option Bool) (out : Fin n → Bool)
    (q : Fin n) (early : ∀ t < R, obs t q = none)
    (stable : ∀ t ≥ R, obs t q = some (out q)) :
    (∀ t < R + 2, timed_decision e f obs t q = none) ∧
    (∀ t ≥ R + 2, timed_decision e f obs t q = some (decision e f out q)) := by
  constructor
  · intro t ht
    by_cases h : t < 2
    · exact timed_before e f obs t q h
    · have h' : t - 2 < R := by omega
      simp [timed_decision, h, early _ h']
  · intro t ht
    have h : ¬ t < 2 := by omega
    have h' : R ≤ t - 2 := by omega
    simp [timed_decision, h, stable _ h', decision]

theorem timed_eig (e : Execution n V) (f : Nat)
    (wire : Nat → Fin n → Fin n → List (Fin n) → List (Option Bool))
    (q : Fin n) :
    (∀ t < f + 3, timed_decision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = none) ∧
    (∀ t ≥ f + 3, timed_decision e f (ByzantineTree.observe (eigExecution e f wire) f) t q = some (eig_decision e f wire q)) := by
  have h := timed_composition e f (f+1) (ByzantineTree.observe (eigExecution e f wire) f)
    (ByzantineTree.decision (eigExecution e f wire) f) q
    (by intro t ht; simp [ByzantineTree.observe, Nat.not_le_of_gt ht])
    (by intro t ht; simp [ByzantineTree.observe, ht])
  simpa [eig_decision, Nat.add_assoc] using h

/-- A value packet carries one element of V. This is a packet count, not a bit
count: no finite encoding or bounded size for V is assumed. Faulty traffic is
outside the model. The first argument is the sender, the second the receiver. -/
def valuePacket (e : Execution n V) (p q : Fin n) : Option V :=
  if p ≠ q ∧ e.good p then some (e.input p) else none

/-- The flag channel sends a unit packet precisely for a true honest flag. -/
def flagPacket (e : Execution n V) (f : Nat) (p q : Fin n) : Option Unit :=
  if p ≠ q ∧ e.good p ∧ perplexed e f p then some () else none

omit [DecidableEq V] in
/-- Faulty value ports are normalized by `getD`; self is a local copy. -/
theorem valueRow_packets (e : Execution n V) (q p : Fin n) :
    valueRow e q p = if p = q then e.input p else
      if e.good p then (valuePacket e p q).getD e.absent
      else (e.valueWire q p).getD e.absent := by
  by_cases h : p = q <;> cases hp : e.good p <;> simp [valueRow, valuePacket, h, hp]

/-- A missing honest flag packet is false; faulty ports retain their wire value. -/
theorem flagRow_packets (e : Execution n V) (f : Nat) (q p : Fin n) :
    flagRow e f q p = if p = q then perplexed e f p else
      if e.good p then (flagPacket e f p q).isSome else e.flagWire q p := by
  by_cases h : p = q
  · subst p; simp [flagRow]
  · cases hp : e.good p <;> cases hf : perplexed e f p <;>
      simp [flagRow, flagPacket, h, hp, hf]

/-- Physical packet counts enumerate all sender–receiver pairs. -/
def valueTraffic (e : Execution n V) : Nat :=
  ((List.finRange n).flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
    (fun pq => (valuePacket e pq.1 pq.2).isSome)

def flagTraffic (e : Execution n V) (f : Nat) : Nat :=
  ((List.finRange n).flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
    (fun pq => (flagPacket e f pq.1 pq.2).isSome)

private theorem other_count (p : Fin n) :
    (List.finRange n).countP (fun q => decide (p ≠ q)) = n - 1 := by
  have one : (List.finRange n).countP (fun q => decide (p = q)) = 1 := by
    have h := (List.nodup_finRange n).count_of_mem (List.mem_finRange p)
    rw [List.count_eq_countP] at h
    calc
      _ = (List.finRange n).countP (fun q => q == p) := by
        apply List.countP_congr
        intro q _
        simp only [decide_eq_true_eq, beq_iff_eq]
        exact eq_comm
      _ = 1 := h
  have h := List.length_eq_countP_add_countP (fun q : Fin n => decide (p = q))
    (l := List.finRange n)
  simp only [List.length_finRange] at h
  have eq : (List.finRange n).countP (fun q => decide (¬ (decide (p = q) = true))) =
      (List.finRange n).countP (fun q => decide (p ≠ q)) := by
    apply List.countP_congr
    intro q _
    simp
  rw [one, eq] at h
  omega

private theorem sum_counts (xs : List (Fin n)) (enabled : Fin n → Bool)
    (packet : Fin n → Fin n → Bool)
    (h : ∀ p q, packet p q = (enabled p && decide (p ≠ q))) :
    ((xs.flatMap fun p => (List.finRange n).map fun q => (p,q)).countP
      (fun pq => packet pq.1 pq.2)) = xs.countP enabled * (n - 1) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_map,
      List.countP_cons, Nat.add_mul]
    rw [ih]
    cases hp : enabled p with
    | false => simp [h, hp]
    | true =>
      have hc : (List.finRange n).countP (fun q => packet p q) = n - 1 := by
        rw [show (fun q => packet p q) = (fun q => decide (p ≠ q)) by
          funext q; simp [h, hp]]
        exact other_count p
      change (List.finRange n).countP (fun q => packet p q) + _ = _
      simp [hc, Nat.add_comm]

omit [DecidableEq V] in
theorem valueTraffic_exact (e : Execution n V) :
    valueTraffic e = (List.finRange n).countP e.good * (n - 1) := by
  apply sum_counts _ e.good (fun p q => (valuePacket e p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> simp [valuePacket, h, hp]

theorem flagTraffic_exact (e : Execution n V) (f : Nat) :
    flagTraffic e f = (List.finRange n).countP (fun p => e.good p && perplexed e f p) * (n - 1) := by
  apply sum_counts _ (fun p => e.good p && perplexed e f p)
    (fun p q => (flagPacket e f p q).isSome)
  intro p q
  by_cases h : p = q <;> cases hp : e.good p <;> cases hf : perplexed e f p <;>
    simp [flagPacket, h, hp, hf]

omit [DecidableEq V] in
theorem valueTraffic_bound (e : Execution n V) : valueTraffic e ≤ n * (n - 1) := by
  rw [valueTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := e.good) (l := List.finRange n))

theorem flagTraffic_bound (e : Execution n V) (f : Nat) : flagTraffic e f ≤ n * (n - 1) := by
  rw [flagTraffic_exact]
  apply Nat.mul_le_mul_right
  simpa using (List.countP_le_length (p := fun p => e.good p && perplexed e f p) (l := List.finRange n))

end DistributedAlgorithms.TurpinCoan
