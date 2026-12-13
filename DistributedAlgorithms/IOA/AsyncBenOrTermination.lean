import DistributedAlgorithms.IOA.AsyncBenOr
import DistributedAlgorithms.IOA.AsyncBenOrProbability

namespace DistributedAlgorithms.IOA.AsyncBenOr

open Finset Set MeasureTheory
open scoped Classical

variable {n f : Nat}

/-- The scheduler may use the observed past, including all previously exposed
coins. Choosing a local random update and its receipt quorum precedes seeing
the coin at the current tick. No restriction couples clocks of distinct actors. -/
structure Scheduler (n f : Nat) (input : Actor n → Bool) where
  trace : Tape → Trace n
  coin : Tape → Nat → Actor n → Bool
  correct : Tape → Finset (Actor n)
  request : List Bool → Option (Nat × Actor n)
  valid : ∀ ω, Valid (trace ω) f input (coin ω)
  fair : ∀ ω, Fair (trace ω) f (correct ω)
  observes : ∀ ω ω' t, history ω t = history ω' t →
    (trace ω).ObservesSame (trace ω') t
  requests : ∀ ω t r p, request (history ω t) = some (r, p) ↔
    ∃ w, (trace ω).Toss r p w ∧ w.time = t
  reveal : ∀ ω t r p, request (history ω t) = some (r, p) → coin ω r p = ω t

variable {input : Actor n → Bool} (P : Scheduler n f input)

noncomputable def Scheduler.first (hf : 2 * f < n) (ω : Tape) (r : Nat) : Nat :=
  (first_finish_exists (P.valid ω) hf (P.fair ω) r).choose

theorem Scheduler.first_spec (hf : 2 * f < n) (ω : Tape) (r : Nat) :
    (P.trace ω).FirstFinish r (P.first hf ω r) :=
  (first_finish_exists (P.valid ω) hf (P.fair ω) r).choose_spec

noncomputable def representative (h : List Bool) : Tape :=
  if he : ∃ ω, history ω h.length = h then he.choose else fun _ => false

theorem history_representative (ω : Tape) (t : Nat) :
    history (representative (history ω t)) t = history ω t := by
  let h := history ω t
  have he : ∃ ω', history ω' h.length = h := ⟨ω, by simp [h]⟩
  have ht : h.length = t := history_length ω t
  change history (representative h) t = h
  rw [← ht, representative, dite_eq_left he]
  exact he.choose_spec

/-- Start a trial at a time stamp. Rounds `start + 1` and `start + 2`
cannot already have completed a wait when the trial begins. -/
noncomputable def Scheduler.trialTarget (hf : 2 * f < n) (h : List Bool)
    (start : Nat) : Option Bool :=
  match P.request h with
  | none => none
  | some (r, _) =>
    if r = start + 1 ∨ r = start + 2 then
      let ω := representative h
      some ((P.trace ω).Target (start + 1) (P.first hf ω (start + 1))
        (P.first hf ω (start + 2)) h.length)
    else none

theorem Scheduler.target_eq (hf : 2 * f < n) (ω : Tape) {t start r p}
    (h : P.request (history ω t) = some (r, p)) (hr : r = start + 1 ∨ r = start + 2) :
    P.trialTarget hf (history ω t) start =
      some ((P.trace ω).Target (start + 1) (P.first hf ω (start + 1))
        (P.first hf ω (start + 2)) t) := by
  let ω' := representative (history ω t)
  have same := P.observes ω ω' t (history_representative ω t).symm
  obtain ⟨w, ⟨b, d, hw, _⟩, he⟩ := (P.requests ω t r p).mp h
  have applyFirst : P.first hf ω (start + 1) ≤ t := by
    rcases hr with rfl | rfl
    · exact (P.first_spec hf ω _).2 t ⟨p, w, b, d, hw, he⟩
    · have before := first_finish_order (P.valid ω) (P.first_spec hf ω (start + 1))
        (P.first_spec hf ω (start + 2))
      exact before.le.trans ((P.first_spec hf ω _).2 t ⟨p, w, b, d, hw, he⟩)
  have order := target_observed same (P.first_spec hf ω (start + 1))
    (P.first_spec hf ω' (start + 1)) (P.first_spec hf ω (start + 2))
    (P.first_spec hf ω' (start + 2)) applyFirst
  simpa [Scheduler.trialTarget, h, hr, ω'] using order.symm

theorem Scheduler.target_isSome (hf : 2 * f < n) (h : List Bool) (start : Nat) :
    (P.trialTarget hf h start).isSome ↔
      ∃ r p, P.request h = some (r, p) ∧ (r = start + 1 ∨ r = start + 2) := by
  cases he : P.request h with
  | none => simp [Scheduler.trialTarget, he]
  | some pair =>
    obtain ⟨r, p⟩ := pair
    by_cases hr : r = start + 1 ∨ r = start + 2 <;> simp [Scheduler.trialTarget, he, hr]

noncomputable def Scheduler.offers (hf : 2 * f < n) (ω : Tape) (start bound : Nat) :
    Finset Nat :=
  (range bound).filter (fun t => (P.trialTarget hf (history ω t) start).isSome)

theorem Scheduler.offers_start_empty (hf : 2 * f < n) (ω : Tape) (start : Nat) :
    P.offers hf ω start start = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨before, existsOffer⟩ := mem_filter.mp ht
  obtain ⟨r, p, hr, phase⟩ := (P.target_isSome hf _ _).mp existsOffer
  obtain ⟨w, ⟨b, d, hw, _⟩, rfl⟩ := (P.requests ω t r p).mp hr
  have hlt := round_lt_finishTime (P.valid ω) hw
  have hb := mem_range.mp before
  omega

theorem Scheduler.offers_bound (hf : 2 * f < n) (ω : Tape) (start bound : Nat) :
    (P.offers hf ω start bound).card ≤ 2 * n := by
  let epoch : Finset (Nat × Actor n) :=
    ({start + 1, start + 2} : Finset Nat).product Finset.univ
  let idOf (t : Nat) := (P.request (history ω t)).getD (start, ⟨0, by omega⟩)
  have belongs {t} (h : t ∈ P.offers hf ω start bound) :
      P.request (history ω t) = some (idOf t) ∧ idOf t ∈ epoch := by
    obtain ⟨r, p, hr, phase⟩ := (P.target_isSome hf _ _).mp (mem_filter.mp h).2
    exact ⟨by simp [idOf, hr], by simpa [idOf, hr, epoch] using phase⟩
  have size : epoch.card = 2 * n := by simp [epoch, Finset.card_product]
  rw [← size]
  apply card_le_card_of_injOn idOf (fun _ ht => (belongs ht).2)
  intro s hs t ht he
  have hs' := (belongs hs).1
  have ht' := (belongs ht).1
  rw [← he] at ht'
  obtain ⟨r, p, hid⟩ : ∃ r p, idOf s = (r, p) := ⟨_, _, (Prod.eta _).symm⟩
  rw [hid] at hs' ht'
  obtain ⟨w, ⟨b, d, hw, _⟩, time⟩ := (P.requests ω s r p).mp hs'
  obtain ⟨w', ⟨b', d', hw', _⟩, time'⟩ := (P.requests ω t r p).mp ht'
  have hwait := congrArg Prod.fst (Option.some.inj (hw.symm.trans hw'))
  exact time.symm.trans ((congrArg Wait.time hwait).trans time')

theorem Scheduler.offers_succ (hf : 2 * f < n) (ω : Tape) (start t : Nat) :
    (P.offers hf ω start (t + 1)).card =
      (P.offers hf ω start t).card +
        if (P.trialTarget hf (history ω t) start).isSome then 1 else 0 := by
  unfold Scheduler.offers
  rw [Finset.range_add_one, filter_insert]
  by_cases h : (P.trialTarget hf (history ω t) start).isSome
  · simp [h, card_insert_of_notMem (fun hm => Nat.lt_irrefl _ (mem_range.mp (mem_filter.mp hm).1))]
  · simp [h]

noncomputable def Scheduler.state (hf : 2 * f < n) (ω : Tape) (t : Nat) : Trial :=
  trial (2 * n) (P.trialTarget hf) (history ω t)

theorem Scheduler.reset_on_miss (hf : 2 * f < n) (ω : Tape) {t}
    (h : (P.state hf ω t).missed < (P.state hf ω (t + 1)).missed) :
    P.state hf ω (t + 1) = ⟨t + 1, 2 * n, (P.state hf ω t).missed + 1⟩ := by
  let prev := P.state hf ω t
  have step : P.state hf ω (t + 1) =
      match prev.remaining, P.trialTarget hf (history ω t) prev.started with
      | j + 1, some a => if ω t = a then { prev with remaining := j }
          else ⟨t + 1, 2 * n, prev.missed + 1⟩
      | _, _ => prev := by simp [Scheduler.state, history, trial, prev]; rfl
  change prev.missed < _ at h
  change P.state hf ω (t + 1) = Trial.mk (t + 1) (2 * n) (prev.missed + 1)
  rw [step] at h ⊢
  cases hm : prev.remaining with
  | zero => simp [hm] at h
  | succ m =>
    cases ha : P.trialTarget hf (history ω t) prev.started with
    | none => simp [hm, ha] at h
    | some a =>
      by_cases eq : ω t = a
      · simp [hm, ha, eq] at h
      · simp [eq]

theorem Scheduler.stable_trial (hf : 2 * f < n) (ω : Tape) {start k}
    (launch : P.state hf ω start = ⟨start, 2 * n, k⟩)
    (stable : ∀ t ≥ start, (P.state hf ω t).missed = k) :
    (P.trace ω).Lucky (P.coin ω) (start + 1)
      (P.first hf ω (start + 1)) (P.first hf ω (start + 2)) := by
  have invariant (t : Nat) (ht : start ≤ t) :
      P.state hf ω t = ⟨start, 2 * n - (P.offers hf ω start t).card, k⟩ := by
    induction t, ht using Nat.le_induction with
    | base => simp [launch, P.offers_start_empty hf ω start]
    | succ t ht ih =>
      have hcount := P.offers_succ hf ω start t
      cases h : P.trialTarget hf (history ω t) start with
      | none =>
        have hcard : (P.offers hf ω start (t + 1)).card = (P.offers hf ω start t).card := by
          simpa [h] using hcount
        simp only [Scheduler.state, history, trial] at ih ⊢
        rw [ih, hcard]
        cases 2 * n - (P.offers hf ω start t).card <;> simp [h]
      | some a =>
        simp [h] at hcount
        have hb := P.offers_bound hf ω start (t + 1)
        have hm : 2 * n - (P.offers hf ω start t).card =
            (2 * n - (P.offers hf ω start (t + 1)).card) + 1 := by omega
        have hnext := stable (t + 1) (by omega)
        simp only [Scheduler.state, history, trial] at ih hnext ⊢
        rw [ih, hm] at hnext ⊢
        have hmatch : ω t = a := by
          by_contra hno
          simp [h, hno] at hnext
        simp [h, hmatch]
  intro r p w phase hToss
  obtain ⟨b, d, hw, empty⟩ := hToss
  have phase' : r = start + 1 ∨ r = start + 2 := by omega
  have req := (P.requests ω w.time r p).mpr ⟨w, ⟨b, d, hw, empty⟩, rfl⟩
  let a := (P.trace ω).Target (start + 1) (P.first hf ω (start + 1))
    (P.first hf ω (start + 2)) w.time
  have offer : P.trialTarget hf (history ω w.time) start = some a := P.target_eq hf ω req phase'
  have time := round_lt_finishTime (P.valid ω) hw
  have hprior := invariant w.time (by omega)
  have hnext := stable (w.time + 1) (by omega)
  have hc := P.offers_succ hf ω start w.time
  simp [offer] at hc
  have hb := P.offers_bound hf ω start (w.time + 1)
  have hm : 2 * n - (P.offers hf ω start w.time).card =
      (2 * n - (P.offers hf ω start (w.time + 1)).card) + 1 := by omega
  simp only [Scheduler.state, history, trial] at hprior hnext
  rw [hprior, hm] at hnext
  have matched : ω w.time = a := by
    by_contra hno
    simp [offer, hno] at hnext
  exact (P.reveal ω w.time r p req).trans matched

/-- A run with no decision by a correct actor has another failed trial
after every trial start, though there is no bound in scheduler ticks. -/
theorem Scheduler.noDecision_many_misses (hf : 2 * f < n) (ω : Tape)
    (no : ¬ ∃ r p v, p ∈ P.correct ω ∧ (P.trace ω).Decided r p v) :
    ∀ k, ∃ t, P.state hf ω t = ⟨t, 2 * n, k⟩ := by
  intro k
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨start, launch⟩ := ih
    have mono : Monotone (fun t => (P.state hf ω t).missed) :=
      missed_monotone (2 * n) (P.trialTarget hf) ω
    have eventuallyMiss : ∃ t, start ≤ t ∧ k < (P.state hf ω t).missed := by
      by_contra! noMore
      have stable (t : Nat) (ht : start ≤ t) : (P.state hf ω t).missed = k := by
        apply le_antisymm (noMore t ht)
        simpa [launch] using mono ht
      have lucky := P.stable_trial hf ω launch stable
      have hsecond : (P.trace ω).FirstFinish (start + 1 + 1) (P.first hf ω (start + 2)) :=
        P.first_spec hf ω (start + 2)
      have lock := lucky_epoch_locks (P.valid ω) hf hsecond lucky
      have enough := (P.fair ω).enough
      obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < (P.correct ω).card)
      apply no
      rcases lock with ⟨v, hv⟩ | ⟨v, hv⟩
      · exact ⟨_, p, v, hp, locked_correct_decision (P.valid ω) hf (P.fair ω) hv p hp⟩
      · exact ⟨_, p, v, hp, locked_correct_decision (P.valid ω) hf (P.fair ω) hv p hp⟩
    obtain ⟨hge, hhit⟩ := Nat.find_spec eventuallyMiss
    have hgt : start < Nat.find eventuallyMiss := by
      by_contra hn
      have eq : Nat.find eventuallyMiss = start := by omega
      simp [eq, launch] at hhit
    let t := Nat.find eventuallyMiss - 1
    have he : t + 1 = Nat.find eventuallyMiss := by dsimp [t]; omega
    have previous : (P.state hf ω t).missed = k := by
      have ht : start ≤ t := by dsimp [t]; omega
      apply le_antisymm ?_ (by simpa [launch] using mono ht)
      by_contra! tooMany
      have least := Nat.find_min' eventuallyMiss (show start ≤ t ∧ k < _ from ⟨ht, tooMany⟩)
      omega
    refine ⟨t + 1, ?_⟩
    rw [P.reset_on_miss hf ω (t := t) (by rwa [previous, he]), previous]

/-- Under the explicit fresh-bit law and pre-coin scheduling interface,
the set of executions in which any correct actor never decides has probability
zero. Together with uniform safety this gives randomized crash consensus. -/
theorem almost_sure_termination (hf : 2 * f < n)
    (μ : Measure Tape) [IsProbabilityMeasure μ] (fresh : Fresh μ) :
    μ {ω | ¬ ∀ p ∈ P.correct ω, ∃ r v, (P.trace ω).Decided r p v} = 0 := by
  apply le_antisymm _ zero_le
  calc
    _ ≤ μ (⋂ k, everMiss (2 * n) (P.trialTarget hf) k) := by
      apply measure_mono
      intro ω bad
      apply Set.mem_iInter.mpr
      intro k
      have none : ¬ ∃ r p v, p ∈ P.correct ω ∧ (P.trace ω).Decided r p v := by
        rintro ⟨r, p, v, _, hd⟩
        apply bad
        intro q hq
        exact ⟨r + 1, v, locked_correct_decision (P.valid ω) hf (P.fair ω)
          (decision_locks (P.valid ω) hd) q hq⟩
      obtain ⟨t, ht⟩ := P.noDecision_many_misses hf ω none k
      apply Set.mem_iUnion.mpr
      exact ⟨t, by change k ≤ (P.state hf ω t).missed; simp [ht]⟩
    _ = 0 := probability_zero_infinitely_many_missed μ fresh _ _

/-- Ben-Or consensus with independent unbiased private coins. Uniform
agreement and validity hold on every tape; all correct actors decide outside
a set of measure zero. -/
theorem ben_or_consensus (hf : 2 * f < n) :
    (∀ ω r s p q a b, (P.trace ω).Decided r p a →
      (P.trace ω).Decided s q b → a = b) ∧
    (∀ ω r p v, (P.trace ω).Decided r p v → ∃ q, input q = v) ∧
    fairTape {ω | ¬ ∀ p ∈ P.correct ω, ∃ r v, (P.trace ω).Decided r p v} = 0 :=
  ⟨fun ω _ _ _ _ _ _ => uniform_agreement (P.valid ω) hf,
   fun ω _ _ _ => uniform_validity (P.valid ω) hf,
   almost_sure_termination P hf fairTape fairTape_fresh⟩

end DistributedAlgorithms.IOA.AsyncBenOr
