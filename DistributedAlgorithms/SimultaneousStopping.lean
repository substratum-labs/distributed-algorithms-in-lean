import DistributedAlgorithms.GraphStopping

/-! # Exercise 6.2: simultaneous first decisions on a fixed synchronous graph

Lynch (1996), §6.1, pp. 100–102 and Exercise 6.2, p. 153. Each admissible
Byzantine run supplies its own first boundary for the good processes. Cutting
a stopping execution at the earlier of two first decisions lets both deciders
use that timing property as permanent survivors of the same extension.
-/

namespace DistributedAlgorithms.SimultaneousStopping

open ByzantineConnectivity (Adjacency)
open GraphStopping
open StoppingConsensus (live)
open StoppingRounds (stopped)

universe w u v
variable {n f : Nat} {V : Type w} {S : Type u} {M : Type v}
variable (E : Adjacency n) (P : Protocol n V S M)

def FirstObserve (r : Run n V M) (q : Fin n) (t : Nat) (b : V) : Prop :=
  observe E P r t q = some b ∧ ∀ j < t, observe E P r j q = none

def FirstEvent (e : Execution n V) (q : Fin n) (t : Nat) (b : V) : Prop :=
  event E P e t q = some b ∧ ∀ j < t, event E P e j q = none

def HonestSimultaneous (f : Nat) : Prop :=
  ∀ r : Run n V M, faultCount r ≤ f →
    ∃ t, ∀ q, r.good q = true → ∃ b, FirstObserve E P r q t b

def SurvivorSimultaneous (f : Nat) : Prop :=
  ∀ e : Execution n V, (stopped e.stop).length ≤ f →
    ∃ t, ∀ q, e.stop q = none → ∃ b, FirstEvent E P e q t b

/-- Emit the event at this boundary only if the strict prefix was silent. -/
def firstEvent? (e : Execution n V) (t : Nat) (q : Fin n) : Option V :=
  if ((List.range t).findSome? (fun j => event E P e j q)).isNone then event E P e t q
  else none

theorem firstEvent?_eq_some_iff (e : Execution n V) (t : Nat) (q : Fin n) (b : V) :
    firstEvent? E P e t q = some b ↔ FirstEvent E P e q t b := by
  have silent : (List.range t).findSome? (fun j => event E P e j q) = none ↔
      ∀ j < t, event E P e j q = none := by
    simp only [List.findSome?_eq_none_iff, List.mem_range]
  rw [FirstEvent, ← silent]
  cases h : (List.range t).findSome? (fun j => event E P e j q) <;> simp [firstEvent?, h]

theorem seen_eq_none_iff (e : Execution n V) (m : Nat) (q : Fin n) :
    seen E P e m q = none ↔ ∀ j ≤ m, event E P e j q = none := by
  simp only [seen, List.findSome?_eq_none_iff, List.mem_range, Nat.lt_succ_iff]

/-- The record inspected at `m` contains exactly the first value in the inclusive prefix. -/
theorem seen_eq_some_iff (e : Execution n V) (m : Nat) (q : Fin n) (b : V) :
    seen E P e m q = some b ↔ ∃ k ≤ m, FirstEvent E P e q k b := by
  induction m with
  | zero => simp [seen, List.range_succ, FirstEvent]
  | succ m ih =>
    have step : seen E P e (m+1) q = (seen E P e m q).or (event E P e (m+1) q) := by
      simp only [seen, List.range_succ (n := m+1), List.findSome?_append, List.findSome?_singleton]
    rw [step]
    constructor
    · intro found
      cases prev : seen E P e m q with
      | none =>
        exact ⟨m+1, Nat.le_refl _, by simpa [prev] using found,
          fun j hj => (seen_eq_none_iff E P e m q).mp prev j (Nat.le_of_lt_succ hj)⟩
      | some a =>
        have prior : seen E P e m q = some b := by simpa [prev] using found
        obtain ⟨k, hk, first⟩ := ih.mp prior
        exact ⟨k, Nat.le_succ_of_le hk, first⟩
    · rintro ⟨k, hk, first⟩
      rcases Nat.lt_or_eq_of_le hk with earlier | rfl
      · rw [ih.mpr ⟨k, Nat.le_of_lt_succ earlier, first⟩]
        rfl
      · rw [(seen_eq_none_iff E P e m q).2 (fun j hj => first.2 j (Nat.lt_succ_of_le hj))]
        exact first.1

theorem exists_firstEvent_le (e : Execution n V) {q : Fin n} {m : Nat} {b : V}
    (hit : event E P e m q = some b) : ∃ k ≤ m, ∃ a, FirstEvent E P e q k a := by
  cases found : seen E P e m q with
  | none => cases hit.symm.trans ((seen_eq_none_iff E P e m q).mp found m (Nat.le_refl _))
  | some a =>
    obtain ⟨k, hk, first⟩ := (seen_eq_some_iff E P e m q a).mp found
    exact ⟨k, hk, a, first⟩

theorem firstEvent_unique (e : Execution n V) {q : Fin n} {k l : Nat} {a b : V}
    (hk : FirstEvent E P e q k a) (hl : FirstEvent E P e q l b) : k = l ∧ a = b := by
  rcases Nat.lt_trichotomy k l with before | rfl | after
  · cases hk.1.symm.trans (hl.2 k before)
  · exact ⟨rfl, Option.some.inj (hk.1.symm.trans hl.1)⟩
  · cases hl.1.symm.trans (hk.2 l after)

theorem firstObserve_replay_iff (e : Execution n V) (q : Fin n) (hq : e.stop q = none)
    (t : Nat) (b : V) :
    FirstObserve E P (replay E P e) q t b ↔ FirstEvent E P e q t b := by
  simp only [FirstObserve, FirstEvent, replay_observe E P e _ q hq]

theorem survivorSimultaneous_of_honest (timing : HonestSimultaneous E P f) :
    SurvivorSimultaneous E P f := by
  intro e budget
  obtain ⟨t, common⟩ := timing (replay E P e) ((replay_faultCount E P e).symm ▸ budget)
  refine ⟨t, fun q hq => ?_⟩
  obtain ⟨b, first⟩ := common q ((replay_good_iff E P e q).2 hq)
  exact ⟨b, (firstObserve_replay_iff E P e q hq t b).mp first⟩

theorem firstEvent_extend_iff (e : Execution n V) (h t : Nat) (ht : t ≤ h) (q : Fin n) (b : V) :
    FirstEvent E P (extend e h) q t b ↔ FirstEvent E P e q t b := by
  unfold FirstEvent
  rw [event_extend E P e h t ht q]
  apply and_congr_right'
  exact forall_congr' fun j => forall_congr' fun hj => by
    rw [event_extend E P e h j (Nat.le_trans (Nat.le_of_lt hj) ht) q]

private theorem extend_budget (e : Execution n V) (h : Nat) (budget : (stopped e.stop).length ≤ f) :
    (stopped (extend e h).stop).length ≤ f :=
  Nat.le_trans (StoppingPrefix.extend_fault_count_le ⟨fun _ => false, e.stop, e.fragment⟩ h) budget

/-- A decision at `m` witnesses liveness at every earlier cutoff, including `m` itself. -/
private theorem survives_extend_of_event (e : Execution n V) {q : Fin n} {k m : Nat} {b : V}
    (order : k ≤ m) (hit : event E P e m q = some b) : (extend e k).stop q = none := by
  apply (StoppingPrefix.extend_survivor_iff ⟨fun _ => false, e.stop, e.fragment⟩ k q).2
  change live e.stop k q = true
  cases hs : e.stop q with
  | none => simp [live, hs]
  | some c =>
    by_cases hm : m ≤ c
    · simp [live, hs, Nat.le_trans order hm]
    · simp [event, live, hs, hm] at hit

/-- Cancel crashes starting at the earlier decision boundary and compare both deciders there. -/
theorem firstEvent_agreement_of_le (weak : Exercise61 E P f)
    (timing : SurvivorSimultaneous E P f) (e : Execution n V) (budget : (stopped e.stop).length ≤ f)
    {p q : Fin n} {k l : Nat} {a b : V} (order : k ≤ l)
    (fp : FirstEvent E P e p k a) (fq : FirstEvent E P e q l b) : k = l ∧ a = b := by
  have budget' := extend_budget e k budget
  have hp := survives_extend_of_event E P e (Nat.le_refl k) fp.1
  have hq := survives_extend_of_event E P e order fq.1
  have fp' := (firstEvent_extend_iff E P e k k (Nat.le_refl _) p a).2 fp
  obtain ⟨t, common⟩ := timing (extend e k) budget'
  obtain ⟨c, pAt⟩ := common p hp
  obtain ⟨d, qAt⟩ := common q hq
  obtain ⟨rfl, _⟩ := firstEvent_unique E P _ fp' pAt
  have qAtK := (firstEvent_extend_iff E P e k k (Nat.le_refl _) q d).1 qAt
  obtain ⟨time, value⟩ := firstEvent_unique E P e qAtK fq
  exact ⟨time, (weak.survivorAgreement (extend e k) budget' p q hp hq k k a d fp'.1 qAt.1).trans
    value⟩

/-- First decisions agree in time and value, even for two later-crashing deciders. -/
theorem firstEvent_agreement (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (fp : FirstEvent E P e p k a) (fq : FirstEvent E P e q l b) : k = l ∧ a = b := by
  rcases Nat.le_total k l with order | order
  · exact firstEvent_agreement_of_le E P weak timing e budget order fp fq
  · obtain ⟨time, value⟩ := firstEvent_agreement_of_le E P weak timing e budget order fq fp
    exact ⟨time.symm, value.symm⟩

/-- Cut at the raw event itself so its observer survives to compare both observations. -/
theorem firstEvent_same_value (weak : Exercise61 E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) {q : Fin n} {m : Nat} {b : V}
    (hit : event E P e m q = some b) : ∃ k ≤ m, FirstEvent E P e q k b := by
  obtain ⟨k, hk, a, first⟩ := exists_firstEvent_le E P e hit
  have hq := survives_extend_of_event E P e (Nat.le_refl m) hit
  have same := weak.survivorAgreement (extend e m) (extend_budget e m budget) q q hq hq k m a b
    ((event_extend E P e m k hk q).trans first.1)
    ((event_extend E P e m m (Nat.le_refl _) q).trans hit)
  exact ⟨k, hk, same ▸ first⟩

theorem all_event_agreement (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (ha : event E P e k p = some a) (hb : event E P e l q = some b) : a = b := by
  obtain ⟨_, _, fp⟩ := firstEvent_same_value E P weak e budget ha
  obtain ⟨_, _, fq⟩ := firstEvent_same_value E P weak e budget hb
  exact (firstEvent_agreement E P weak timing e budget fp fq).2

/-- Every actual decider has the run's common first boundary. If no process decides,
boundary zero witnesses the vacuous conclusion. -/
theorem all_deciders_simultaneous (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f)
    (e : Execution n V) (budget : (stopped e.stop).length ≤ f) :
    ∃ t, ∀ q m b, event E P e m q = some b → FirstEvent E P e q t b := by
  by_cases has : ∃ p k a, FirstEvent E P e p k a
  · obtain ⟨p, k, a, fp⟩ := has
    refine ⟨k, fun q m b hit => ?_⟩
    obtain ⟨l, _, fq⟩ := firstEvent_same_value E P weak e budget hit
    exact (firstEvent_agreement E P weak timing e budget fp fq).1.symm ▸ fq
  · refine ⟨0, fun q m b hit => ?_⟩
    obtain ⟨k, _, a, first⟩ := exists_firstEvent_le E P e hit
    exact (has ⟨q, k, a, first⟩).elim

structure Exercise62 (f : Nat) : Prop where
  survivorTermination : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ q, e.stop q = none → ∃ t b, event E P e t q = some b
  unanimousValidity : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ a, (∀ p, e.input p = a) → ∀ q t b, event E P e t q = some b → b = a
  agreement : ∀ (e : Execution n V), (stopped e.stop).length ≤ f →
    ∀ p q k l a b, event E P e k p = some a → event E P e l q = some b → a = b

theorem recorded_agreement (result : Exercise62 E P f) (e : Execution n V)
    (budget : (stopped e.stop).length ≤ f) {p q : Fin n} {k l : Nat} {a b : V}
    (ha : seen E P e k p = some a) (hb : seen E P e l q = some b) : a = b := by
  obtain ⟨i, _, ea⟩ := seen_witness E P e k p ha
  obtain ⟨j, _, eb⟩ := seen_witness E P e l q hb
  exact result.agreement e budget p q i j a b ea eb

theorem exercise_6_2_of_stopping (weak : Exercise61 E P f) (timing : SurvivorSimultaneous E P f) :
    Exercise62 E P f where
  survivorTermination := weak.survivorTermination
  unanimousValidity := weak.unanimousValidity
  agreement e budget _ _ _ _ _ _ := all_event_agreement E P weak timing e budget

theorem exercise_6_2 (solves : Solves E P f) (timing : HonestSimultaneous E P f) :
    Exercise62 E P f :=
  exercise_6_2_of_stopping E P (exercise_6_1 E P solves) (survivorSimultaneous_of_honest E P timing)

end DistributedAlgorithms.SimultaneousStopping
