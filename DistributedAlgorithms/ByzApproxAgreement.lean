import DistributedAlgorithms.ByzantineAgreement
import Mathlib.Data.List.Sort
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-! # Approximate agreement by parallel Byzantine consensus

In §7.2, Theorem 7.15, the first round supplies one input to each consensus
instance at each recipient. After the parallel instances finish, every honest
recipient selects the same order statistic of their common decision vector.
-/

namespace DistributedAlgorithms.ByzApproxAgreement

/-- A static fault set governs the initial broadcasts and every EIG instance.
The faulty EIG traffic is indexed by origin, local round, recipient, sender,
and path stem. -/
structure Execution (n : Nat) (V : Type) where
  input : Fin n → V
  good : Fin n → Bool
  fallback : V
  faultyInitial : Fin n → Fin n → List (Option V)
  faultyWire : Fin n → Nat → Fin n → Fin n → List (Fin n) → List (Option V)

variable {n f : Nat} {V : Type}

/-- Each named port contributes one value, including the recipient's self-copy. -/
def initialValue (e : Execution n V) (origin recipient : Fin n) : V :=
  let received := if e.good origin then [some (e.input origin)] else e.faultyInitial origin recipient
  (ByzantineTree.normalizeSlot received).getD e.fallback

theorem initialValue_honest (e : Execution n V) (origin recipient : Fin n)
    (honest : e.good origin = true) : initialValue e origin recipient = e.input origin := by
  simp [initialValue, honest, ByzantineTree.normalizeSlot]

/-- The recipients' first-round slots for one origin are the inputs to its EIG instance. -/
def slotExecution (e : Execution n V) (origin : Fin n) : ByzantineTree.Execution n V where
  input := initialValue e origin
  good := e.good
  fallback := e.fallback
  faultyWire := e.faultyWire origin

def slotDecision [DecidableEq V] (e : Execution n V) (f : Nat) (origin recipient : Fin n) : V :=
  ByzantineTree.decision (slotExecution e origin) f recipient

def decisionVector [DecidableEq V] (e : Execution n V) (f : Nat) (recipient : Fin n) : Fin n → V :=
  fun origin => slotDecision e f origin recipient

/-- At honest recipients every coordinate agrees, including coordinates of faulty origins. -/
theorem decisionVector_agreement [DecidableEq V] (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (p q : Fin n) (hp : e.good p = true) (hq : e.good q = true) :
    decisionVector e f p = decisionVector e f q := by
  funext origin
  exact ByzantineTree.agreement (slotExecution e origin) f size budget p q hp hq

/-- Honest unanimity in an honest origin's instance preserves that origin's input. -/
theorem slotDecision_honest [DecidableEq V] (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (origin q : Fin n) (ho : e.good origin = true) (hq : e.good q = true) :
    slotDecision e f origin q = e.input origin :=
  ByzantineTree.honest_unanimity (slotExecution e origin) f size budget (e.input origin)
    (fun p _ => initialValue_honest e origin p ho) q hq

/-- One-based descending rank. For a singleton the sole value has rank one. -/
def rank (n : Nat) : Nat := max 1 (n / 2)

theorem rank_bounds (size : 3 * f < n) : f < rank n ∧ rank n ≤ n - f := by
  unfold rank
  omega

section OrderStatistic

variable [LinearOrder V]

/-- Sorting the list of all named entries preserves the multiplicity of each value. -/
def sortedValues (values : Fin n → V) : List V :=
  ((List.finRange n).map values).mergeSort (· ≥ ·)

theorem sortedValues_perm (values : Fin n → V) :
    (sortedValues values).Perm ((List.finRange n).map values) :=
  List.mergeSort_perm _ _

theorem sortedValues_descending (values : Fin n → V) : (sortedValues values).SortedGE :=
  List.sortedGE_mergeSort ..

@[simp] theorem length_sortedValues (values : Fin n → V) : (sortedValues values).length = n := by
  simp [sortedValues]

def rankedValue (values : Fin n → V) (positive : 0 < n) : V :=
  (sortedValues values)[rank n - 1]'(by rw [length_sortedValues]; unfold rank; omega)

def decision (e : Execution n V) (f : Nat) (recipient : Fin n) : V :=
  rankedValue (decisionVector e f recipient) recipient.pos

theorem agreement (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (p q : Fin n) (hp : e.good p = true) (hq : e.good q = true) :
    decision e f p = decision e f q := by
  unfold decision
  rw [decisionVector_agreement e size budget p q hp hq]

private theorem honest_among (good : Fin n → Bool)
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (names : List (Fin n)) (unique : names.Nodup) (many : f < names.length) :
    ∃ p ∈ names, good p = true := by
  by_contra none
  have sub : names ⊆ (List.finRange n).filter (fun p => !(good p)) := by
    intro p hp
    refine List.mem_filter.mpr ⟨List.mem_finRange p, ?_⟩
    cases h : good p with
    | false => rfl
    | true => exact (none ⟨p, hp, h⟩).elim
  have := unique.length_le_of_subset sub
  omega

/-- A block of more than f entries all satisfying P supplies an honest name satisfying P. -/
private theorem honest_in_block (values : Fin n → V) (good : Fin n → Bool)
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f)
    (block : List V) (sub : block.Sublist (sortedValues values)) (many : f < block.length)
    (P : V → Prop) [DecidablePred P] (all : ∀ v ∈ block, P v) :
    ∃ p, good p = true ∧ P (values p) := by
  let test := fun v => decide (P v)
  let names := (List.finRange n).filter (test ∘ values)
  have counted : ((sortedValues values).filter test).length = names.length := by
    rw [((sortedValues_perm values).filter test).length_eq, List.filter_map, List.length_map]
  have fits := (sub.filter test).length_le
  rw [List.filter_eq_self.mpr (fun v hv => decide_eq_true (all v hv))] at fits
  obtain ⟨p, mem, hp⟩ := honest_among good budget names ((List.nodup_finRange n).filter _)
    (by omega)
  exact ⟨p, hp, of_decide_eq_true (List.mem_filter.mp mem).2⟩

/-- Both the prefix ending at the rank and the suffix starting there contain honest entries. -/
theorem rankedValue_hull (values : Fin n → V) (good : Fin n → Bool) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(good p)).length ≤ f) :
    ∃ lo hi, good lo = true ∧ good hi = true ∧
      values lo ≤ rankedValue values (by omega) ∧ rankedValue values (by omega) ≤ values hi := by
  let xs := sortedValues values
  let k := rank n - 1
  have length : xs.length = n := length_sortedValues values
  obtain ⟨left, right⟩ := rank_bounds size
  have hk : k < xs.length := by dsimp [k]; omega
  have sorted : xs.SortedGE := sortedValues_descending values
  obtain ⟨hi, hhi, above⟩ := honest_in_block values good budget (xs.take (k + 1))
    (List.take_sublist ..) (by rw [List.length_take]; dsimp [k]; omega)
    (fun v => xs[k] ≤ v) (by
      intro v hv
      obtain ⟨i, bound, rfl⟩ := List.mem_take_iff_getElem.mp hv
      exact sorted.getElem_ge_getElem_of_le (by omega))
  obtain ⟨lo, hlo, below⟩ := honest_in_block values good budget (xs.drop k)
    (List.drop_sublist ..) (by rw [List.length_drop]; dsimp [k]; omega)
    (fun v => v ≤ xs[k]) (by
      intro v hv
      obtain ⟨i, _, rfl⟩ := List.mem_drop_iff_getElem.mp hv
      exact sorted.getElem_ge_getElem_of_le (by omega))
  exact ⟨lo, hi, hlo, hhi, below, above⟩

/-- The chosen value lies between two actual honest inputs. -/
theorem decision_hull (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (q : Fin n) (hq : e.good q = true) :
    ∃ lo hi, e.good lo = true ∧ e.good hi = true ∧
      e.input lo ≤ decision e f q ∧ decision e f q ≤ e.input hi := by
  obtain ⟨lo, hi, hlo, hhi, below, above⟩ :=
    rankedValue_hull (decisionVector e f q) e.good size budget
  refine ⟨lo, hi, hlo, hhi, ?_, ?_⟩
  · rw [← slotDecision_honest e size budget lo q hlo hq]
    exact below
  · rw [← slotDecision_honest e size budget hi q hhi hq]
    exact above

theorem interval_validity (e : Execution n V) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (a b : V) (bounds : ∀ p, e.good p = true → a ≤ e.input p ∧ e.input p ≤ b)
    (q : Fin n) (hq : e.good q = true) : a ≤ decision e f q ∧ decision e f q ≤ b := by
  obtain ⟨lo, hi, hlo, hhi, below, above⟩ := decision_hull e size budget q hq
  exact ⟨(bounds lo hlo).1.trans below, above.trans (bounds hi hhi).2⟩

/-- The initial broadcast takes one round and the parallel EIG executions take f + 1 more. -/
def observe (e : Execution n V) (f t : Nat) (recipient : Fin n) : Option V :=
  if f + 2 ≤ t then some (decision e f recipient) else none

theorem termination (e : Execution n V) (f : Nat) (q : Fin n) :
    (∀ t < f + 2, observe e f t q = none) ∧
    (∀ t ≥ f + 2, observe e f t q = some (decision e f q)) :=
  ⟨fun _ h => by simp [observe, Nat.not_le_of_gt h], fun _ h => by simp [observe, h]⟩

end OrderStatistic

/-- Theorem 7.15. A common real decision in the honest input interval is fixed
from boundary f + 2 and satisfies every positive agreement tolerance. -/
theorem solves_approximate_agreement (e : Execution n ℝ) (size : 3 * f < n)
    (budget : ((List.finRange n).filter fun p => !(e.good p)).length ≤ f)
    (ε : ℝ) (positive : 0 < ε) :
    ∃ d lo hi, e.good lo = true ∧ e.good hi = true ∧ e.input lo ≤ d ∧ d ≤ e.input hi ∧
      (∀ q, e.good q = true → decision e f q = d ∧
        (∀ t < f + 2, observe e f t q = none) ∧ (∀ t ≥ f + 2, observe e f t q = some d)) ∧
      ∀ p q, e.good p = true → e.good q = true → dist (decision e f p) (decision e f q) ≤ ε := by
  obtain ⟨p, _, hp⟩ := honest_among e.good budget (List.finRange n) (List.nodup_finRange n)
    (by rw [List.length_finRange]; omega)
  obtain ⟨lo, hi, hlo, hhi, below, above⟩ := decision_hull e size budget p hp
  refine ⟨decision e f p, lo, hi, hlo, hhi, below, above, ?_, ?_⟩
  · intro q hq
    have eq := agreement e size budget q p hq hp
    exact ⟨eq, (termination e f q).1, fun t ht => eq ▸ (termination e f q).2 t ht⟩
  · intro q r hq hr
    simpa only [agreement e size budget q r hq hr, dist_self] using positive.le

/-- Origin 3 equivocates. The honest inputs are 1, 7, and 19, and the default is 11. -/
def fourProcessExample : Execution 4 Int where
  input p := ([1, 7, 19, -50] : List Int)[p.val]'p.isLt
  good p := p != 3
  fallback := 11
  faultyInitial _ q := match q.val with
    | 0 => [some 99]
    | 1 => [none]
    | 2 => []
    | _ => [some (-50), some (-50)]
  faultyWire _ t q _ stem :=
    if t = 0 then [some (if q = 0 then -100 else 99)]
    else if stem = [1] then [none] else []

/-- The second-largest resolved entry lies strictly between honest inputs. -/
theorem fourProcessExample_decision : decision fourProcessExample 1 0 = 11 := by
  simp only [decision, rankedValue, sortedValues, List.mergeSort_eq_insertionSort]
  decide

end DistributedAlgorithms.ByzApproxAgreement
