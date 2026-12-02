import DistributedAlgorithms.ConvergeApproxAgreementBounds

/-! # Nonterminating approximate agreement

Lynch, *Distributed Algorithms* (1996), §7.2, Lemmas 7.16–7.17.
At every boundary each honest process broadcasts its current estimate and
updates from one slot per sender. Only an estimate is a message of this
protocol. Silence, malformed traffic and a Byzantine halt tag each supply
the recipient's default for this round. There is no saved tag or local clock.
-/

namespace DistributedAlgorithms.ConvergeApproxAgreement.Iteration

variable {n f : ℕ} {V : Type*}
variable [Field V] [LinearOrder V]
variable (e : Execution n f V)

def transmit (t : ℕ) (x : Fin n → V) (q p : Fin n) : Wire V :=
  if p ∈ e.bad then e.faulty (t+1) q p else .estimate (x p)

def slots (t : ℕ) (x : Fin n → V) (q p : Fin n) : V :=
  match transmit e t x q p with
  | .estimate v => v
  | _ => e.fallback (t+1) q p

/-- Boundary zero contains the inputs. Only honest coordinates of the
resulting vector are broadcast by the protocol. -/
def run : ℕ → Fin n → V
  | 0 => e.input
  | t+1 => fun q => update (slots e t (run t) q) e.size

theorem honest_slot (t : ℕ) (x : Fin n → V) (q p : Fin n) (hp : p ∉ e.bad) :
    slots e t x q p = x p := by
  simp [slots, transmit, hp]

variable [IsStrictOrderedRing V]

/-- Lemma 7.16, from any boundary. In particular the honest input hull
contains every later honest estimate. -/
theorem range_preserved {r t : ℕ} (h : r ≤ t) {a b : V}
    (bounds : ∀ p ∉ e.bad, a ≤ run e r p ∧ run e r p ≤ b) :
    ∀ q ∉ e.bad, a ≤ run e t q ∧ run e t q ≤ b := by
  induction t, h using Nat.le_induction with
  | base => exact bounds
  | succ t _ ih =>
    intro q _
    apply update_mem _ e.size e.bad e.budget
    intro p hp
    rw [honest_slot e t _ q p hp]
    exact ih p hp

/-- Lemma 7.17 on the two delivered vectors at the next honest extremes. -/
theorem diameter_succ_le (hf : 0 < f) (t : ℕ) :
    diameter e (run e (t+1)) ≤ diameter e (run e t) / count n f := by
  obtain ⟨a, _, low⟩ := lower_attained e (run e (t+1))
  obtain ⟨b, _, high⟩ := upper_attained e (run e (t+1))
  rw [diameter, low, high]
  apply update_sub_le _ _ e.size hf e.bad e.budget
  · intro p hp
    rw [honest_slot e t _ b p hp, honest_slot e t _ a p hp]
  · intro p hp
    rw [honest_slot e t _ b p hp]
    exact honest_bounds e _ hp

theorem iterated_diameter (hf : 0 < f) (r k : ℕ) :
    diameter e (run e (r+k)) ≤ diameter e (run e r) / (count n f : V)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← div_div]
    exact (diameter_succ_le e hf (r+k)).trans
      (div_le_div_of_nonneg_right ih (Nat.cast_nonneg _))

/-- With zero fault allowance, the full-input mean persists from round one. -/
theorem no_fault_mean (e : Execution n 0 V) (t : ℕ) (q : Fin n) :
    run e (t+1) q = mean e.input := by
  have clean : e.bad = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e.budget)
  have one (p : Fin n) : run e 1 p = mean e.input := by
    have delivered : slots e 0 e.input p = e.input :=
      funext fun i => honest_slot e 0 e.input p i (by simp [clean])
    change update (slots e 0 e.input p) e.size = _
    simp [delivered, update]
  have h := range_preserved e (Nat.succ_le_succ (Nat.zero_le t))
    (a := mean e.input) (b := mean e.input) (fun p _ => ⟨(one p).ge, (one p).le⟩)
    q (by simp [clean])
  exact le_antisymm h.2 h.1

end DistributedAlgorithms.ConvergeApproxAgreement.Iteration
