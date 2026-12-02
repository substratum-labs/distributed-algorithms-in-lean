import DistributedAlgorithms.SparseStopping
import DistributedAlgorithms.StoppingBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic

/-! FloodMin on a complete synchronous network (Lynch, *Distributed Algorithms*,
§§7.1.1–7.1.2). Boundary t follows t wire rounds. The stopping transition may
emit a fragment but skips the receiver's update. All wires close at the deadline. -/
namespace DistributedAlgorithms.FloodMin

open StoppingConsensus (Schedule PartialSends live emitted events)

variable {n : Nat} {V : Type*} [LinearOrder V]
variable (x : Fin n → V) (s : Schedule n) (g : PartialSends n)

/-- Number of wire rounds for a positive agreement parameter k. -/
def rounds (f k : Nat) : Nat := f / k + 1

/-- Each occupied directed port carries exactly one old minimum. The receiver's
liveness affects its update, never the sender's traffic. -/
def packet (R t : Nat) (old : Vector V n) (u v : Fin n) : Option V :=
  if t < R ∧ emitted s g t u v then some old[u] else none

/-- Local memory supplies the first candidate. All other candidates are
payloads read from the incoming ports of this receiver. -/
def candidates (R t : Nat) (old : Vector V n) (v : Fin n) : List V :=
  old[v] :: (List.finRange n).filterMap (fun u => packet s g R t old u v)

/-- Snapshot the previous boundary before evaluating any of the new minima. -/
def run (R : Nat) : Nat → Vector V n
  | 0 => Vector.ofFn x
  | t + 1 =>
    let old := run R t
    Vector.ofFn fun v => if live s (t + 1) v then
      (candidates s g R t old v).min (List.cons_ne_nil _ _)
    else old[v]

theorem frozen (R t : Nat) (v : Fin n) (dead : live s (t+1) v = false) :
    (run x s g R (t+1))[v] = (run x s g R t)[v] := by
  simp [run, dead]

private theorem updated (R t : Nat) (v : Fin n) (alive : live s (t+1) v = true) :
    (run x s g R (t+1))[v] =
      (candidates s g R t (run x s g R t) v).min (List.cons_ne_nil _ _) := by
  simp [run, alive]

private theorem live_before {t : Nat} {u : Fin n} (h : live s (t+1) u = true) :
    live s t u = true := by
  cases hs : s u <;> simp_all [live]
  omega

private theorem sender_live {t : Nat} {u v : Fin n} (send : emitted s g t u v = true) :
    live s t u = true := by
  cases hs : s u with
  | none => simp [live, hs]
  | some r =>
    by_contra dead
    have past : r < t := by simpa [live, hs] using dead
    rw [StoppingConsensus.silent_after_crash s g u v r t hs past] at send
    contradiction

/-- A survivor either retains its own old value or takes an old value from
an occupied incoming port. In both cases its old holder was live. -/
theorem old_holder (R t : Nat) (v : Fin n) (alive : live s (t+1) v = true) :
    ∃ u, live s t u = true ∧ (run x s g R t)[u] = (run x s g R (t+1))[v] := by
  let old := run x s g R t
  have mem := List.min_mem (l := candidates s g R t old v) (List.cons_ne_nil _ _)
  rw [← updated x s g R t v alive] at mem
  rcases List.mem_cons.mp mem with own | received
  · exact ⟨v, live_before s alive, own.symm⟩
  · obtain ⟨u, _, wire⟩ := List.mem_filterMap.mp received
    unfold packet at wire
    split at wire
    · next h => exact ⟨u, sender_live s g h.2, Option.some.inj wire⟩
    · contradiction

/-- Distinct values at live processes; several holders of one value count once. -/
def liveValues (R t : Nat) : Finset V :=
  (Finset.univ.filter fun u => live s t u).image fun u => (run x s g R t)[u]

theorem mem_liveValues {R t : Nat} {a : V} :
    a ∈ liveValues x s g R t ↔ ∃ u, live s t u = true ∧ (run x s g R t)[u] = a := by
  simp [liveValues]

/-- Every later live value occurs at every earlier boundary. -/
theorem liveValues_nested (R : Nat) {i j : Nat} (h : i ≤ j) :
    liveValues x s g R j ⊆ liveValues x s g R i := by
  induction h with
  | refl => exact fun _ ha => ha
  | step h ih =>
    intro a ha
    obtain ⟨v, hv, rfl⟩ := (mem_liveValues x s g).mp ha
    exact ih ((mem_liveValues x s g).mpr (old_holder x s g R _ v hv))

/-- Every survivor receives each other survivor's old value. Its own old
value enters the same minimum through local memory. -/
theorem le_old_of_survivor {R t : Nat} (before : t < R) (u v : Fin n)
    (hu : live s (t+1) u = true) (hv : live s (t+1) v = true) :
    (run x s g R (t+1))[v] ≤ (run x s g R t)[u] := by
  rw [updated x s g R t v hv]
  apply List.min_le_of_mem
  by_cases self : u = v
  · subst u
    exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply List.mem_filterMap.mpr
    exact ⟨u, List.mem_finRange u, by
      simp [packet, before, SparseStopping.emitted_of_survives s g t u v hu self]⟩

/-- Identities whose unique stopping transition has index t. -/
def crashes (t : Nat) : Finset (Fin n) := Finset.univ.filter fun u => s u = some t

/-- Compare two new live minima. An old holder of the smaller one had to
crash in this round: otherwise the larger receiver would have seen it too. -/
theorem smaller_from_crash {R t : Nat} (before : t < R) {a b : V}
    (ha : a ∈ liveValues x s g R (t+1)) (hb : b ∈ liveValues x s g R (t+1)) (lt : a < b) :
    ∃ u ∈ crashes s t, (run x s g R t)[u] = a := by
  obtain ⟨v, hv, rfl⟩ := (mem_liveValues x s g).mp ha
  obtain ⟨w, hw, rfl⟩ := (mem_liveValues x s g).mp hb
  obtain ⟨u, oldLive, holds⟩ := old_holder x s g R t v hv
  have dead : ¬ live s (t+1) u = true := fun hu =>
    (not_le_of_gt lt) ((le_old_of_survivor x s g before u w hu hw).trans_eq holds)
  refine ⟨u, ?_, holds⟩
  cases hs : s u <;> simp_all [crashes, live]
  omega

/-- The maximum new minimum accounts for one value. All smaller ones lie
in the image of the d newly crashed senders under their old scalar state. -/
theorem one_round_bound {R t : Nat} (before : t < R) :
    (liveValues x s g R (t+1)).card ≤ (crashes s t).card + 1 := by
  let A := liveValues x s g R (t+1)
  change A.card ≤ _
  by_cases h : A.Nonempty
  · let m := A.max' h
    let old := fun u : Fin n => (run x s g R t)[u]
    have sub : A ⊆ insert m ((crashes s t).image old) := by
      intro a ha
      by_cases eq : a = m
      · simp [eq]
      · have lt : a < m := lt_of_le_of_ne (A.le_max' a ha) eq
        obtain ⟨u, hu, holds⟩ := smaller_from_crash x s g before ha (A.max'_mem h) lt
        exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu, holds⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right Finset.card_image_le 1))
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

/-- Counting disjoint sets of crashing identities charges each failed process
at most once, even if several processes share a stop time. -/
theorem crashes_sum_le (R : Nat) :
    ∑ t ∈ Finset.range R, (crashes s t).card ≤ (events s).length := by
  let failed := (List.finRange n).filter fun u => (s u).isSome
  have disj : ((Finset.range R : Finset Nat) : Set Nat).PairwiseDisjoint (crashes s) := by
    intro t _ r _ ne
    apply Finset.disjoint_left.mpr
    intro u ht hr
    simp only [crashes, Finset.mem_filter, Finset.mem_univ, true_and] at ht hr
    exact ne (Option.some.inj (ht.symm.trans hr))
  rw [← Finset.card_biUnion disj]
  calc
    _ ≤ failed.toFinset.card := by
      apply Finset.card_le_card
      intro u hu
      obtain ⟨t, _, ht⟩ := Finset.mem_biUnion.mp hu
      have stop := (Finset.mem_filter.mp ht).2
      simp [failed, stop]
    _ = (events s).length := by
      rw [List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _)]
      simp [events, List.length_filterMap_eq_countP, List.countP_eq_length_filter]

/-- If every one of the R rounds lost at least k processes, the total would
exceed f. This uses the schedule budget over all failures, including later ones. -/
theorem exists_light_round {f k : Nat} (pos : 0 < k) (budget : (events s).length ≤ f) :
    ∃ t < rounds f k, (crashes s t).card < k := by
  by_contra! heavy
  have lower : (rounds f k) * k ≤ ∑ t ∈ Finset.range (rounds f k), (crashes s t).card := by
    simpa using (Finset.sum_le_sum (s := Finset.range (rounds f k)) (f := fun _ => k)
      (g := fun t => (crashes s t).card) fun t ht => heavy t (Finset.mem_range.mp ht))
  have tooMany : f < rounds f k * k :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self (f/k))
  exact (Nat.not_le_of_gt tooMany) (lower.trans ((crashes_sum_le s _).trans budget))

/-- At R every live process records its local minimum once. The decision
remains observable after a later crash. Earlier stops leave no record. -/
def decision (R t : Nat) (v : Fin n) : Option V :=
  if R ≤ t ∧ live s R v then some (run x s g R R)[v] else none

theorem decision_iff {R t : Nat} {v : Fin n} {a : V} :
    decision x s g R t v = some a ↔ R ≤ t ∧ live s R v = true ∧ (run x s g R R)[v] = a := by
  by_cases ht : R ≤ t <;> cases h : live s R v <;> simp [decision, ht, h]

theorem termination (R : Nat) (v : Fin n) (alive : live s R v = true) :
    ∀ t ≥ R, decision x s g R t v = some (run x s g R R)[v] := by
  intro t ht
  exact (decision_iff x s g).mpr ⟨ht, alive, rfl⟩

theorem stopped_no_decision (R t : Nat) (v : Fin n) (dead : live s R v = false) :
    decision x s g R t v = none := by simp [decision, dead]

theorem validity {R t : Nat} {v : Fin n} {a : V} (h : decision x s g R t v = some a) :
    ∃ u, x u = a := by
  obtain ⟨_, alive, holds⟩ := (decision_iff x s g).mp h
  have ha := liveValues_nested x s g R (Nat.zero_le R) ((mem_liveValues x s g).mpr ⟨v, alive, holds⟩)
  obtain ⟨u, _, origin⟩ := (mem_liveValues x s g).mp ha
  exact ⟨u, by simpa [run] using origin⟩

/-- Collect the actual nonempty decision records at a boundary and deduplicate. -/
def decisionValues (R t : Nat) : Finset V :=
  ((List.finRange n).filterMap (decision x s g R t)).toFinset

theorem decisionValues_eq {R t : Nat} (later : R ≤ t) :
    decisionValues x s g R t = liveValues x s g R R := by
  ext a
  simp [decisionValues, List.mem_filterMap, decision_iff, later, mem_liveValues]

/-- Uniform k-agreement counts all recorded values, including a decision at R
whose owner subsequently stops. -/
theorem k_agreement {f k t : Nat} (pos : 0 < k) (budget : (events s).length ≤ f)
    (later : rounds f k ≤ t) : (decisionValues x s g (rounds f k) t).card ≤ k := by
  obtain ⟨i, hi, small⟩ := exists_light_round s pos budget
  rw [decisionValues_eq x s g later]
  exact (Finset.card_le_card (liveValues_nested x s g _ (Nat.succ_le_of_lt hi))).trans
    ((one_round_bound x s g hi).trans small)

/-- Enumerate one scalar per occupied nonself port, retaining duplicate values
and sends to stopped recipients. -/
def roundPayloads (R t : Nat) : List V :=
  let old := run x s g R t
  (List.finRange n).flatMap fun u =>
    (List.finRange n).filterMap fun v => packet s g R t old u v

theorem roundPayloads_length {R t : Nat} (before : t < R) :
    (roundPayloads x s g R t).length = StoppingConsensus.roundMessages s g t := by
  have occupied (u v : Fin n) :
      (packet s g R t (run x s g R t) u v).isSome = emitted s g t u v := by
    cases h : emitted s g t u v <;> simp [packet, h, before]
  simp only [roundPayloads, StoppingConsensus.roundMessages, List.length_flatMap,
    List.length_filterMap_eq_countP, List.countP_eq_length_filter, occupied]

theorem roundPayloads_after {R t : Nat} (done : R ≤ t) : roundPayloads x s g R t = [] := by
  simp [roundPayloads, packet, Nat.not_lt_of_ge done]

/-- Cumulative number of actual scalar packets through a boundary. -/
def messages (R : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => messages R t + (roundPayloads x s g R t).length

theorem messages_eq_emissions (R t : Nat) :
    messages x s g R t = StoppingConsensus.messages s g (min t R) := by
  induction t with
  | zero => simp [messages, StoppingConsensus.messages]
  | succ t ih =>
    rw [messages, ih]
    by_cases before : t < R
    · rw [roundPayloads_length x s g before, min_eq_left (Nat.le_of_lt before),
        min_eq_left (Nat.succ_le_of_lt before), StoppingConsensus.messages]
    · have done := Nat.le_of_not_gt before
      simp [roundPayloads_after x s g done, min_eq_right done,
        min_eq_right (Nat.le_trans done (Nat.le_succ t))]

/-- The total is bounded even when read after the last wire round. -/
theorem messages_bound (R t : Nat) : messages x s g R t ≤ R * (n * (n-1)) := by
  rw [messages_eq_emissions]
  exact (StoppingConsensus.messages_bound s g _).trans (Nat.mul_le_mul_right _ (min_le_right t R))

/-- Serialize the scalar on each occupied port using an injective b-bit code.
Only payload bits enter the sum; the directed ports supply sender and receiver. -/
def payloadBits {b : Nat} (code : V ↪ BitVec b) (R : Nat) : Nat → Nat
  | 0 => 0
  | t + 1 => payloadBits code R t +
      ((roundPayloads x s g R t).flatMap fun a => List.ofFn (code a).getLsb).length

theorem payloadBits_eq {b : Nat} (code : V ↪ BitVec b) (R t : Nat) :
    payloadBits x s g code R t = messages x s g R t * b := by
  induction t with
  | zero => simp [payloadBits, messages]
  | succ t ih =>
    simp [payloadBits, messages, ih, List.length_flatMap, List.map_const',
      Nat.add_mul]

theorem payloadBits_bound {b : Nat} (code : V ↪ BitVec b) (R t : Nat) :
    payloadBits x s g code R t ≤ R * (n * (n-1)) * b := by
  rw [payloadBits_eq]
  exact Nat.mul_le_mul_right b (messages_bound x s g R t)

end DistributedAlgorithms.FloodMin
