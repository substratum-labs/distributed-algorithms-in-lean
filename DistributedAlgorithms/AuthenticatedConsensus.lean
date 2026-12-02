import DistributedAlgorithms.AuthenticatedAgreement
namespace DistributedAlgorithms.AuthenticatedConsensus

private theorem count_mono {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = true → q x = true) : xs.countP p ≤ xs.countP q := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have ht : ∀ x ∈ xs, p x = true → q x = true := by
      intro x hx; exact h x (by simp [hx])
    have ha := h a (by simp)
    simp only [List.countP_cons]
    specialize ih ht
    cases hp : p a <;> cases hq : q a <;> simp_all <;> omega

def count {n : Nat} {V : Type} [DecidableEq V] (xs : Fin n → V) (v : V) : Nat :=
  (List.finRange n).countP (fun i => decide (xs i = v))

def select {n : Nat} {V : Type} [DecidableEq V] (xs : Fin n → V) (fallback : V) : V :=
  match (List.finRange n).find? (fun i => decide (n < 2 * count xs (xs i))) with
  | some i => xs i
  | none => fallback

private theorem unique_majority {n : Nat} {V : Type} [DecidableEq V] (xs : Fin n → V)
    (v w : V) (hv : n < 2 * count xs v) (hw : n < 2 * count xs w) : v = w := by
  by_cases h : v = w
  · exact h
  · exfalso
    have hm := count_mono (fun i => decide (xs i = w))
      (fun i => decide (¬ decide (xs i = v) = true)) (List.finRange n) (by
        intro i _ hi
        simp only [decide_eq_true_eq] at *
        intro hiv; apply h; exact hiv.symm.trans hi)
    have hp := List.length_eq_countP_add_countP (fun i => decide (xs i = v)) (l := List.finRange n)
    simp only [List.length_finRange] at hp
    unfold count at hv hw
    omega

theorem select_of_majority {n : Nat} {V : Type} [DecidableEq V] (xs : Fin n → V)
    (fallback v : V) (h : n < 2 * count xs v) : select xs fallback = v := by
  have hpos : 0 < count xs v := by omega
  have hex : ∃ i ∈ List.finRange n, xs i = v := by
    simpa [count, List.countP_pos_iff] using hpos
  obtain ⟨i, hi, hiv⟩ := hex
  have hs : ((List.finRange n).find? (fun j => decide (n < 2 * count xs (xs j)))).isSome := by
    apply List.find?_isSome.mpr
    exact ⟨i, hi, by simpa [hiv] using h⟩
  unfold select
  split
  next j hj =>
    have hj' := List.find?_some hj
    simp only [decide_eq_true_eq] at hj'
    exact unique_majority xs (xs j) v hj' h
  next hj => simp [hj] at hs


open DistributedAlgorithms.AuthenticatedBroadcast

/-- One independently verified broadcast for each origin, with common parameters. -/
structure Configuration (n : Nat) (V : Type) where
  session : Nat
  f : Nat
  input : Fin n → V
  good : Fin n → Bool
  verify : Fin n → Certificate n V → Bool
  adversarial : Fin n → Nat → Fin n → Fin n → List (Certificate n V)

def instanceFor {n : Nat} {V : Type} (c : Configuration n V) (origin : Fin n) : Execution n V :=
  ⟨c.session, origin, c.f, c.input, c.good, c.verify origin, c.adversarial origin⟩

def faultyOrigins {n : Nat} {V : Type} (c : Configuration n V) : List (Fin n) :=
  (List.finRange n).filter fun p => !(c.good p)

/-- Each entry is computed from the corresponding broadcast execution at f+1. -/
def observations {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (fallback : V) (receiver : Fin n) : Fin n → V :=
  fun origin => AuthenticatedBroadcast.decision (instanceFor c origin) fallback receiver

def decision {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (fallback : V) (receiver : Fin n) : V :=
  select (observations c fallback receiver) fallback

theorem observations_agree {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (auth : ∀ i, Authentic (instanceFor c i))
    (keys : ∀ i, HonestOutputsVerify (instanceFor c i))
    (budget : (faultyOrigins c).length ≤ c.f) (fallback : V) (q r : Fin n)
    (hq : c.good q = true) (hr : c.good r = true) :
    observations c fallback q = observations c fallback r := by
  funext i
  exact AuthenticatedBroadcast.decision_agrees (instanceFor c i) (auth i) (keys i)
    budget fallback q r hq hr

theorem decision_agrees {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (auth : ∀ i, Authentic (instanceFor c i))
    (keys : ∀ i, HonestOutputsVerify (instanceFor c i))
    (budget : (faultyOrigins c).length ≤ c.f) (fallback : V) (q r : Fin n)
    (hq : c.good q = true) (hr : c.good r = true) :
    decision c fallback q = decision c fallback r := by
  simp only [decision, observations_agree c auth keys budget fallback q r hq hr]

theorem honest_unanimity {n : Nat} {V : Type} [DecidableEq V]
    (c : Configuration n V) (auth : ∀ i, Authentic (instanceFor c i))
    (keys : ∀ i, HonestOutputsVerify (instanceFor c i))
    (budget : (faultyOrigins c).length ≤ c.f) (size : 2 * c.f < n)
    (v fallback : V) (q : Fin n) (inputs : ∀ i, c.good i = true → c.input i = v) :
    decision c fallback q = v := by
  have observed : ∀ i, c.good i = true → observations c fallback q i = v := by
    intro i hi
    exact (AuthenticatedBroadcast.honest_origin (instanceFor c i) (auth i) (keys i) hi fallback q).trans (inputs i hi)
  have hm := count_mono
    (fun i => decide (¬ decide (observations c fallback q i = v) = true))
    (fun i => !(c.good i)) (List.finRange n) (by
      intro i _ hi
      simp only [decide_eq_true_eq] at hi
      cases hg : c.good i with
      | false => simp
      | true => exact False.elim (hi (by simp [observed i hg])))
  have hp := List.length_eq_countP_add_countP
    (fun i => decide (observations c fallback q i = v)) (l := List.finRange n)
  simp only [List.length_finRange] at hp
  have hb : (List.finRange n).countP (fun i => !(c.good i)) ≤ c.f := by
    simpa [faultyOrigins, List.countP_eq_length_filter] using budget
  apply select_of_majority
  unfold count
  omega

/-- Both observation and selection complete at this synchronous boundary. -/
def terminationRound {n : Nat} {V : Type} (c : Configuration n V) : Nat := c.f + 1

def observe {n : Nat} {V : Type} [DecidableEq V] (c : Configuration n V)
    (fallback : V) (t : Nat) (q : Fin n) : Option V :=
  if c.f+1 ≤ t then some (decision c fallback q) else none

theorem termination {n : Nat} {V : Type} [DecidableEq V] (c : Configuration n V)
    (fallback : V) (q : Fin n) : ∃ v, ∀ t ≥ c.f+1, observe c fallback t q = some v :=
  ⟨decision c fallback q,fun _ ht => by simp [observe,ht]⟩

/-- A single process with no faults selects its observed value. -/
example : select (n := 1) (fun _ => true) false = true := by decide

/-- At n = 2f, one occurrence of each value leaves no strict majority;
    the fallback can differ from the honest process's value. -/
example : select (n := 2) (fun i => i.val == 0) false = false := by decide

end DistributedAlgorithms.AuthenticatedConsensus
