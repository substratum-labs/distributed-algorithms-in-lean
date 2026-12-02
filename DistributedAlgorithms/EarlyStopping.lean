import DistributedAlgorithms.StoppingAgreement

/-!
# Early decisions in stopping agreement

Problem statement: Lynch, *Distributed Algorithms*, Exercise 6.30 (stopping part),
with the additive deadline and uniform agreement specified in
[MIT 6.852 (2005), handout 8, problem 2](https://courses.csail.mit.edu/6.852/05/handouts/handout8.pdf).

At boundary `t + 1`, a process has completed round `t`. FloodSet continues
sending its accumulated values after a decision. Only the decision register
latches. The proofs count even processes scheduled to crash in the future.
-/

namespace DistributedAlgorithms.EarlyStopping

open StoppingConsensus (Schedule PartialSends live emitted packet update run decideValue events)

variable {n : Nat} {V : Type} [DecidableEq V]

/-- Identified incoming slots for round index `t`, carrying the senders' old sets. -/
def inbox (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (t : Nat) (q : Fin n) :
    Fin n → Option (List V) := fun p => packet s g t (run x s g t) p q

def missingSenders {M : Type} (q : Fin n) (received : Fin n → Option M) : List (Fin n) :=
  (List.finRange n).filter fun p => p != q && (received p).isNone

def missingCount {M : Type} (q : Fin n) (received : Fin n → Option M) : Nat :=
  (missingSenders q received).length

/-- The local update can decide using the clock, its failure bound and its inbox.
It applies FloodSet's singleton/default rule to the updated local set. -/
def localCandidate (default : V) (f r : Nat) (q : Fin n) (own : List V)
    (received : Fin n → Option (List V)) : Option V :=
  if missingCount q received + 2 ≤ r ∨ r = f + 1 then
    some (decideValue default (update own received))
  else none

/-- Candidate at a completed boundary. A process that stops during a round
does not perform its local update at the end of that round. -/
def event (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (default : V) (f : Nat) :
    (r : Nat) → (q : Fin n) → Option V
  | 0, _ => none
  | t + 1, q =>
    if live s (t + 1) q then
      localCandidate default f (t + 1) q (run x s g t q) (inbox x s g t q)
    else none

/-- Latch the first candidate, including when the process subsequently stops. -/
def observe (x : Fin n → V) (s : Schedule n) (g : PartialSends n) (default : V) (f : Nat) :
    (r : Nat) → (q : Fin n) → Option V
  | 0, _ => none
  | t + 1, q => (observe x s g default f t q).or (event x s g default f (t + 1) q)

theorem event_succ_iff (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f t : Nat) (q : Fin n) (a : V) :
    event x s g default f (t + 1) q = some a ↔
      live s (t + 1) q = true ∧
      (missingCount q (inbox x s g t q) + 2 ≤ t + 1 ∨ t + 1 = f + 1) ∧
      decideValue default (run x s g (t + 1) q) = a := by
  cases hl : live s (t + 1) q with
  | false => simp [event, hl]
  | true =>
    by_cases ready : missingCount q (inbox x s g t q) + 2 ≤ t + 1 ∨ t + 1 = f + 1
    · simp only [event, localCandidate, hl, ready, ↓reduceIte, true_and, Option.some.injEq, run]
      rfl
    · simp only [event, localCandidate, hl, ready, ↓reduceIte, false_and, and_false, reduceCtorEq]

theorem mem_missingSenders {M : Type} (q p : Fin n) (received : Fin n → Option M) :
    p ∈ missingSenders q received ↔ p ≠ q ∧ received p = none := by
  simp [missingSenders]

/-- Every missing peer accounts for a distinct scheduled process. Simultaneous
crashes occupy separate entries in `events`. -/
theorem missingCount_le_failures (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (q : Fin n) : missingCount q (inbox x s g t q) ≤ (events s).length := by
  have sub : missingSenders q (inbox x s g t q) ⊆ (List.finRange n).filter (fun p => (s p).isSome) := by
    intro p hp
    obtain ⟨ne, absent⟩ := (mem_missingSenders q p _).mp hp
    apply List.mem_filter.mpr
    refine ⟨List.mem_finRange p, ?_⟩
    cases hs : s p with
    | some k => rfl
    | none =>
      have sends := StoppingConsensus.never_crashing_sends s g t p q hs ne
      simp [inbox, packet, sends] at absent
  have distinct : (missingSenders q (inbox x s g t q)).Nodup := (List.nodup_finRange n).filter _
  simpa only [missingCount, events, List.length_filterMap_eq_countP, List.countP_eq_length_filter]
    using distinct.length_le_of_subset sub

/-- A process that crashed in any strictly earlier round occupies a missing
peer slot on this live update. -/
theorem earlier_crash_missing (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    {t k : Nat} {p q : Fin n} (alive : live s (t + 1) q = true) (crash : s p = some k)
    (earlier : k < t) : p ∈ missingSenders q (inbox x s g t q) := by
  apply (mem_missingSenders q p _).mpr
  constructor
  · intro eq
    subst p
    have le : t + 1 ≤ k := by simpa [live, crash] using alive
    omega
  · simp [inbox, packet, StoppingConsensus.silent_after_crash s g p q k t crash earlier]

/-- If all `t` previous rounds had crashes, their distinct round numbers would
all occur among the crash times of the missing peers on this update. -/
theorem clean_before_of_missing (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (q : Fin n) (alive : live s (t + 1) q = true)
    (ready : missingCount q (inbox x s g t q) + 2 ≤ t + 1) :
    ∃ c < t, ∀ p, s p ≠ some c := by
  apply Classical.byContradiction
  intro noClean
  let peers := missingSenders q (inbox x s g t q)
  have covered : List.range t ⊆ peers.filterMap s := by
    intro k hk
    have earlier := List.mem_range.mp hk
    by_cases hit : ∃ p, s p = some k
    · obtain ⟨p, crash⟩ := hit
      exact List.mem_filterMap.mpr ⟨p, earlier_crash_missing x s g alive crash earlier, crash⟩
    · exact False.elim (noClean ⟨k, earlier, fun p hp => hit ⟨p, hp⟩⟩)
  have lower := List.nodup_range.length_le_of_subset covered
  simp only [List.length_range] at lower
  have upper := List.length_filterMap_le s peers
  change peers.length + 2 ≤ t + 1 at ready
  omega

private theorem live_at_start {s : Schedule n} {t q} (alive : live s (t + 1) q = true) :
    live s t q = true := by
  cases hs : s q with
  | none => simp [live, hs]
  | some k =>
    have le : t + 1 ≤ k := by simpa [live, hs] using alive
    simp [live, hs, show t ≤ k by omega]

private theorem sender_live {s : Schedule n} {g : PartialSends n} {t p q}
    (sends : emitted s g t p q = true) : live s t p = true := by
  cases hs : s p with
  | none => simp [live, hs]
  | some k =>
    by_cases le : t ≤ k
    · simp [live, hs, le]
    · rw [StoppingConsensus.silent_after_crash s g p q k t hs (by omega)] at sends
      contradiction

/-- At every subsequent live boundary the possible members are exactly the
values held by some live sender at the start of the clean round. -/
theorem after_clean_union (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    {c : Nat} (clean : ∀ p, s p ≠ some c) {r : Nat} (afterClean : c + 1 ≤ r)
    (q : Fin n) (alive : live s r q = true) (a : V) :
    a ∈ run x s g r q ↔ ∃ p, live s c p = true ∧ a ∈ run x s g c p := by
  induction afterClean generalizing q with
  | refl => exact StoppingConsensus.clean_round_union x s g c clean q alive a
  | step h ih =>
    rw [StoppingConsensus.received_iff x s g _ q alive a]
    constructor
    · rintro (own | ⟨p, sends, mem⟩)
      · exact (ih q (live_at_start alive)).mp own
      · exact (ih p (sender_live sends)).mp mem
    · intro mem
      exact Or.inl ((ih q (live_at_start alive)).mpr mem)

/-- Each holder need only be alive at its own observation. The two boundaries
can occur in either order, with further crashes between them. -/
theorem membership_across_times (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    {c : Nat} (clean : ∀ p, s p ≠ some c) {r z : Nat} (hr : c < r) (hz : c < z)
    (p q : Fin n) (hp : live s r p = true) (hq : live s z q = true) (a : V) :
    a ∈ run x s g r p ↔ a ∈ run x s g z q :=
  (after_clean_union x s g clean hr p hp a).trans (after_clean_union x s g clean hz q hq a).symm

/-- A live candidate has a clean round in its completed prefix. The fallback
may use the very round whose update produced this candidate. -/
theorem event_after_clean (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f r : Nat} (budget : (events s).length ≤ f) {q : Fin n} {a : V}
    (candidate : event x s g default f r q = some a) :
    live s r q = true ∧ decideValue default (run x s g r q) = a ∧
      ∃ c < r, ∀ p, s p ≠ some c := by
  cases r with
  | zero => simp [event] at candidate
  | succ t =>
    obtain ⟨alive, ready, value⟩ := (event_succ_iff x s g default f t q a).mp candidate
    refine ⟨alive, value, ?_⟩
    rcases ready with early | deadline
    · obtain ⟨c, hc, clean⟩ := clean_before_of_missing x s g t q alive early
      exact ⟨c, Nat.lt_succ_of_lt hc, clean⟩
    · rw [deadline]
      exact StoppingConsensus.exists_clean_round s f budget

/-- The earlier of the two candidates already has a clean round in its past.
Both sets therefore contain exactly the same values. -/
theorem event_agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f : Nat} (budget : (events s).length ≤ f) {p q : Fin n} {r z : Nat} {a b : V}
    (first : event x s g default f r p = some a) (second : event x s g default f z q = some b) :
    a = b := by
  obtain ⟨hp, va, c, hc, cleanC⟩ := event_after_clean x s g default budget first
  obtain ⟨hq, vb, k, hk, cleanK⟩ := event_after_clean x s g default budget second
  have sets (v : V) : v ∈ run x s g r p ↔ v ∈ run x s g z q := by
    by_cases order : r ≤ z
    · exact membership_across_times x s g cleanC hc (Nat.lt_of_lt_of_le hc order) p q hp hq v
    · exact membership_across_times x s g cleanK (by omega) hk p q hp hq v
  exact va.symm.trans ((StoppingConsensus.decideValue_ext default sets).trans vb)

theorem observation_none_iff (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f r : Nat) (q : Fin n) :
    observe x s g default f r q = none ↔ ∀ k ≤ r, event x s g default f k q = none := by
  induction r with
  | zero => simp [observe, event]
  | succ t ih =>
    rw [observe, Option.or_eq_none_iff, ih]
    constructor
    · rintro ⟨earlier, last⟩ k hk
      rcases Nat.lt_or_eq_of_le hk with before | rfl
      · exact earlier k (by omega)
      · exact last
    · intro noEvent
      exact ⟨fun k hk => noEvent k (Nat.le_succ_of_le hk), noEvent _ (Nat.le_refl _)⟩

/-- A latched value comes from the first actual candidate at this process. -/
theorem first_event_of_observe (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f r : Nat} {q : Fin n} {a : V} (decided : observe x s g default f r q = some a) :
    ∃ k ≤ r, event x s g default f k q = some a ∧ ∀ j < k, event x s g default f j q = none := by
  induction r with
  | zero => simp [observe] at decided
  | succ t ih =>
    rw [observe] at decided
    cases old : observe x s g default f t q with
    | none =>
      refine ⟨t + 1, Nat.le_refl _, by simpa [old] using decided, ?_⟩
      exact fun j hj => (observation_none_iff x s g default f t q).mp old j (by omega)
    | some b =>
      have eq : b = a := by simpa [old] using decided
      obtain ⟨k, hk, emittedValue, before⟩ := ih (eq ▸ old)
      exact ⟨k, Nat.le_succ_of_le hk, emittedValue, before⟩

theorem observation_irrevocable (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f r z : Nat} {q : Fin n} {a : V} (later : r ≤ z)
    (decided : observe x s g default f r q = some a) : observe x s g default f z q = some a := by
  induction later with
  | refl => exact decided
  | step _ ih => simp only [observe, ih, Option.some_or]

/-- Uniform agreement for observations at unrelated times, including observations
of a frozen decision register. Neither decider needs to be a permanent survivor. -/
theorem agreement (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) {f : Nat} (budget : (events s).length ≤ f) {p q : Fin n} {r z : Nat} {a b : V}
    (first : observe x s g default f r p = some a) (second : observe x s g default f z q = some b) :
    a = b := by
  obtain ⟨_, _, ha, _⟩ := first_event_of_observe x s g default first
  obtain ⟨_, _, hb, _⟩ := first_event_of_observe x s g default second
  exact event_agreement x s g default budget ha hb

theorem unanimous_validity (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default val : V) (uniform : ∀ p, x p = val) {f r : Nat} {q : Fin n} {a : V}
    (decided : observe x s g default f r q = some a) : a = val := by
  obtain ⟨k, _, candidate, _⟩ := first_event_of_observe x s g default decided
  cases k with
  | zero => simp [event] at candidate
  | succ t =>
    obtain ⟨alive, _, value⟩ := (event_succ_iff x s g default f t q a).mp candidate
    have valid := StoppingConsensus.unanimous_validity x s g default val uniform t q alive
    exact value.symm.trans (by simpa [StoppingConsensus.decision, alive] using valid)

/-- The count of all scheduled processes is used to state the deadline. At that
boundary the observed count suffices, or the local clock reaches the fallback. -/
theorem event_at_deadline (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (q : Fin n)
    (alive : live s (min ((events s).length + 2) (f + 1)) q = true) :
    event x s g default f (min ((events s).length + 2) (f + 1)) q =
      some (decideValue default (run x s g (min ((events s).length + 2) (f + 1)) q)) := by
  generalize hr : min ((events s).length + 2) (f + 1) = r at alive ⊢
  cases r with
  | zero => omega
  | succ t =>
    apply (event_succ_iff x s g default f t q _).mpr
    have count := missingCount_le_failures x s g t q
    exact ⟨alive, by omega, rfl⟩

theorem termination (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (q : Fin n) (survives : s q = none) :
    ∃ a, ∀ r ≥ min ((events s).length + 2) (f + 1), observe x s g default f r q = some a := by
  let limit := min ((events s).length + 2) (f + 1)
  have atLimit := event_at_deadline x s g default f q (by simp [live, survives])
  cases seen : observe x s g default f limit q with
  | none =>
    have absent := (observation_none_iff x s g default f limit q).mp seen limit (Nat.le_refl _)
    rw [atLimit] at absent
    contradiction
  | some val => exact ⟨val, fun _ later => observation_irrevocable x s g default later seen⟩

/-- With a positive number of crashes, the additive deadline is at most three
rounds per scheduled process. -/
theorem termination_positive (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (positive : 0 < (events s).length) (q : Fin n) (survives : s q = none) :
    ∃ a, ∀ r ≥ 3 * (events s).length, observe x s g default f r q = some a := by
  obtain ⟨a, done⟩ := termination x s g default f q survives
  exact ⟨a, fun r hr => done r (by omega)⟩

/-- With zero crashes the first decision is exactly at boundary 1 for `f = 0`
and exactly at boundary 2 for positive `f`. -/
theorem zero_crash_decision (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (zero : (events s).length = 0) (q : Fin n) :
    (∀ r < min 2 (f + 1), observe x s g default f r q = none) ∧
    ∃ a, ∀ r ≥ min 2 (f + 1), observe x s g default f r q = some a := by
  constructor
  · intro r hr
    apply (observation_none_iff x s g default f r q).mpr
    intro k hk
    cases k with
    | zero => rfl
    | succ t =>
      cases he : event x s g default f (t + 1) q with
      | none => rfl
      | some a =>
        obtain ⟨_, ready, _⟩ := (event_succ_iff x s g default f t q a).mp he
        omega
  · have survives : s q = none := by
      cases hs : s q with
      | none => rfl
      | some k =>
        have mem : k ∈ events s := List.mem_filterMap.mpr ⟨q, List.mem_finRange q, hs⟩
        simp [List.length_eq_zero_iff.mp zero] at mem
    simpa only [zero, Nat.zero_add] using termination x s g default f q survives

/-- Under `d ≤ f < n` a permanent survivor witnesses the common value. Every
survivor has it by the additive deadline, and every latched value agrees with it. -/
theorem early_stopping_consensus (x : Fin n → V) (s : Schedule n) (g : PartialSends n)
    (default : V) (f : Nat) (budget : (events s).length ≤ f) (lt : f < n) :
    ∃ a, (∃ q, s q = none) ∧
      (∀ q, s q = none → ∀ r ≥ min ((events s).length + 2) (f + 1),
        observe x s g default f r q = some a) ∧
      (∀ q r b, observe x s g default f r q = some b → b = a) := by
  obtain ⟨p, hp⟩ := StoppingConsensus.exists_nonfaulty s budget lt
  obtain ⟨a, done⟩ := termination x s g default f p hp
  have reference := done _ (Nat.le_refl _)
  have uniform {q r b} (seen : observe x s g default f r q = some b) : b = a :=
    agreement x s g default budget seen reference
  refine ⟨a, ⟨p, hp⟩, ?_, fun _ _ _ => uniform⟩
  intro q hq r hr
  obtain ⟨b, atTime⟩ := termination x s g default f q hq
  have seen := atTime r hr
  exact seen.trans (congrArg some (uniform seen))

end DistributedAlgorithms.EarlyStopping
