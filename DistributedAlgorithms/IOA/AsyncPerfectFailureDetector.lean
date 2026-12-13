import DistributedAlgorithms.IOA.AsyncFailureDetector
import Mathlib.Data.Finset.Max

/-!
# Lynch (1996), §21.4 `PerfectFDAgreement` (Theorem 21.8)

Standalone formalization of the crash-stop asynchronous consensus algorithm
`PerfectFDAgreement` using a perfect failure detector `P`, for an arbitrary
finite actor population `Fin n` and an arbitrary value type `V`, with no
majority or failure-threshold assumption.

Each actor's value vector is represented by a finite knowledge mask and a
one-shot input function. The origin invariant connects every known entry to
an actual input action. The algorithm combines authenticated broadcasts,
direct crash reports, and ratification of unchanged knowledge.

An observer registers each crash report once. Initializing a port adds its
self-ratification, which is kept when its knowledge changes. The broadcast
interface allows arbitrary message delays and order; safety also tolerates
duplicate deliveries of an authentic occurrence.
-/

namespace DistributedAlgorithms.IOA.AsyncPerfectFailureDetector

/-- Select the least process index among the known inputs. -/
def leastMem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) : Fin n :=
  s.min' hs

lemma leastMem_mem {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) :
    leastMem s hs ∈ s :=
  s.min'_mem hs

lemma leastMem_le {n : ℕ} (s : Finset (Fin n)) (hs : s.Nonempty) {j : Fin n} (hj : j ∈ s) :
    leastMem s hs ≤ j :=
  s.min'_le j hj

lemma leastMem_congr {n : ℕ} {s₁ s₂ : Finset (Fin n)} (h : s₁ = s₂)
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) :
    leastMem s₁ hs₁ = leastMem s₂ hs₂ := by
  subst h
  rfl

/-! ## Information pairs and local actor state -/

/-- The `(known, stopped)` knowledge pair broadcast by an actor. -/
structure InfoPair (n : ℕ) where
  known : Finset (Fin n)
  stopped : Finset (Fin n)
  deriving DecidableEq

namespace InfoPair

variable {n : ℕ}

/-- Componentwise inclusion order on `(known, stopped)` pairs. -/
def le (p q : InfoPair n) : Prop :=
  p.known ⊆ q.known ∧ p.stopped ⊆ q.stopped

instance : LE (InfoPair n) := ⟨InfoPair.le⟩

instance (p q : InfoPair n) : Decidable (p ≤ q) :=
  inferInstanceAs (Decidable (p.known ⊆ q.known ∧ p.stopped ⊆ q.stopped))

/-- Monotone finite rank bounded by `2 * n`. -/
def rank (p : InfoPair n) : ℕ :=
  p.known.card + p.stopped.card

lemma le_refl (p : InfoPair n) : p ≤ p :=
  ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

lemma le_trans {p q r : InfoPair n} (h₁ : p ≤ q) (h₂ : q ≤ r) : p ≤ r :=
  ⟨h₁.1.trans h₂.1, h₁.2.trans h₂.2⟩

lemma le_antisymm {p q : InfoPair n} (h₁ : p ≤ q) (h₂ : q ≤ p) : p = q := by
  cases p
  cases q
  congr 1
  · exact Finset.ext fun x => ⟨fun hx => h₁.1 hx, fun hx => h₂.1 hx⟩
  · exact Finset.ext fun x => ⟨fun hx => h₁.2 hx, fun hx => h₂.2 hx⟩

lemma rank_le_of_le {p q : InfoPair n} (h : p ≤ q) : p.rank ≤ q.rank := by
  have hk := Finset.card_le_card h.1
  have hs := Finset.card_le_card h.2
  unfold rank
  omega

lemma rank_le_bound (p : InfoPair n) :
    p.rank ≤ (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card := by
  have hk := Finset.card_le_card (Finset.subset_univ p.known)
  have hs := Finset.card_le_card (Finset.subset_univ p.stopped)
  unfold rank
  omega

lemma eq_of_le_of_rank_eq {p q : InfoPair n} (hle : p ≤ q) (hrank : p.rank = q.rank) :
    p = q := by
  have hk_le : p.known.card ≤ q.known.card := Finset.card_le_card hle.1
  have hs_le : p.stopped.card ≤ q.stopped.card := Finset.card_le_card hle.2
  have hk_eq : q.known.card ≤ p.known.card := by
    unfold rank at hrank
    omega
  have hs_eq : q.stopped.card ≤ p.stopped.card := by
    unfold rank at hrank
    omega
  cases p
  cases q
  congr 1
  · exact Finset.eq_of_subset_of_card_le hle.1 hk_eq
  · exact Finset.eq_of_subset_of_card_le hle.2 hs_eq

end InfoPair

/-- Local state of an actor in `PerfectFDAgreement`.
`informed` records which failed ports the local failure detector has already
reported to this port (one report per observer/target pair); `stopped` also
accumulates stopped ports learned transitively through `receive`. -/
structure ProcState (n : ℕ) (V : Type*) where
  alive : Bool
  inited : Bool
  known : Finset (Fin n)
  informed : Finset (Fin n)
  stopped : Finset (Fin n)
  ratified : Finset (Fin n)
  decided : Option V

namespace ProcState

variable {n : ℕ} {V : Type*}

/-- Initial state: live, uninitialized, empty knowledge/stopped/ratified sets,
and no decision. -/
def init : ProcState n V where
  alive := true
  inited := false
  known := ∅
  informed := ∅
  stopped := ∅
  ratified := ∅
  decided := none

/-- The actor's current `(known, stopped)` knowledge pair. -/
def pair (st : ProcState n V) : InfoPair n :=
  ⟨st.known, st.stopped⟩

/-- Vector view derived from the knowledge mask `st.known` and input function
`input`. -/
def vectorView (input : Fin n → V) (st : ProcState n V) (j : Fin n) : Option V :=
  if j ∈ st.known then some (input j) else none

end ProcState

/-- Single-actor state update helper. -/
def setProc {n : ℕ} {V : Type*} (s : Fin n → ProcState n V) (i : Fin n)
    (st : ProcState n V) : Fin n → ProcState n V :=
  fun k => if k = i then st else s k

@[simp] lemma setProc_self {n : ℕ} {V : Type*} (s : Fin n → ProcState n V)
    (i : Fin n) (st : ProcState n V) :
    setProc s i st i = st := by
  simp [setProc]

@[simp] lemma setProc_ne {n : ℕ} {V : Type*} (s : Fin n → ProcState n V)
    {i k : Fin n} (h : k ≠ i) (st : ProcState n V) :
    setProc s i st k = s k := by
  simp [setProc, h]

/-- Reset `ratified` to `{i}` once port `i` has received its own input, and to
`∅` prior to `init`. Thus self-ratification holds iff `inited = true`, ensuring
a live port cannot achieve full `stopped ∪ ratified` coverage before its own
`init` (preventing a late `init` from introducing entries after a decision). -/
def resetRatified {n : ℕ} (i : Fin n) (inited : Bool) : Finset (Fin n) :=
  if inited then {i} else ∅

lemma mem_resetRatified {n : ℕ} {i r : Fin n} {b : Bool} :
    r ∈ resetRatified i b ↔ r = i ∧ b = true := by
  cases b <;> simp [resetRatified]

/-- Local transition on receiving a broadcast `(j, m)` at live port `i`:
1. Ignored if `j ∈ st.stopped`.
2. If `m = st.pair`, add `j` to `st.ratified`.
3. If `m ≠ st.pair` and `m ≤ st.pair`, do nothing.
4. Otherwise merge `known` and `stopped`, and reset `ratified`. -/
def recvUpdate {n : ℕ} {V : Type*} (i j : Fin n) (m : InfoPair n)
    (st : ProcState n V) : ProcState n V :=
  if j ∈ st.stopped then
    st
  else if m = st.pair then
    { st with ratified := insert j st.ratified }
  else if m ≤ st.pair then
    st
  else
    { st with
      known := st.known ∪ m.known
      stopped := st.stopped ∪ m.stopped
      ratified := resetRatified i st.inited }

section RecvUpdateLemmas

variable {n : ℕ} {V : Type*} {i j : Fin n} {m : InfoPair n} {st : ProcState n V}

lemma recvUpdate_alive : (recvUpdate i j m st).alive = st.alive := by
  unfold recvUpdate; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

lemma recvUpdate_inited : (recvUpdate i j m st).inited = st.inited := by
  unfold recvUpdate; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

lemma recvUpdate_informed : (recvUpdate i j m st).informed = st.informed := by
  unfold recvUpdate; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

lemma recvUpdate_decided : (recvUpdate i j m st).decided = st.decided := by
  unfold recvUpdate; split <;> [rfl; (split <;> [rfl; (split <;> rfl)])]

lemma recvUpdate_of_mem_stopped (hj : j ∈ st.stopped) :
    recvUpdate i j m st = st := by
  simp [recvUpdate, hj]

lemma recvUpdate_of_eq (hj : j ∉ st.stopped) (heq : m = st.pair) :
    recvUpdate i j m st = { st with ratified := insert j st.ratified } := by
  simp [recvUpdate, hj, heq]

lemma recvUpdate_known_subset : st.known ⊆ (recvUpdate i j m st).known := by
  unfold recvUpdate
  split
  · exact Finset.Subset.rfl
  · split
    · exact Finset.Subset.rfl
    · split
      · exact Finset.Subset.rfl
      · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)

lemma recvUpdate_known_subset_union :
    (recvUpdate i j m st).known ⊆ st.known ∪ m.known := by
  unfold recvUpdate
  split
  · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
  · split
    · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
    · split
      · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.Subset.rfl

lemma recvUpdate_stopped_subset : st.stopped ⊆ (recvUpdate i j m st).stopped := by
  unfold recvUpdate
  split
  · exact Finset.Subset.rfl
  · split
    · exact Finset.Subset.rfl
    · split
      · exact Finset.Subset.rfl
      · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)

lemma recvUpdate_stopped_subset_union :
    (recvUpdate i j m st).stopped ⊆ st.stopped ∪ m.stopped := by
  unfold recvUpdate
  split
  · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
  · split
    · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
    · split
      · exact fun x hx => Finset.mem_union.mpr (Or.inl hx)
      · exact Finset.Subset.rfl

lemma le_recvUpdate_pair (hj : j ∉ st.stopped) :
    m ≤ (recvUpdate i j m st).pair := by
  unfold recvUpdate
  simp only [hj, ↓reduceIte]
  split
  · next heq =>
    rw [heq]
    exact InfoPair.le_refl _
  · split
    · next hle => exact hle
    · exact ⟨fun x hx => Finset.mem_union.mpr (Or.inr hx),
             fun x hx => Finset.mem_union.mpr (Or.inr hx)⟩

lemma recvUpdate_ratified_subset_of_pair_eq
    (heq : (recvUpdate i j m st).pair = st.pair) :
    st.ratified ⊆ (recvUpdate i j m st).ratified := by
  unfold recvUpdate at heq ⊢
  split
  · exact Finset.Subset.rfl
  · next hj =>
    simp only [hj, ↓reduceIte] at heq
    split
    · exact Finset.subset_insert _ _
    · next hne =>
      simp only [hne, ↓reduceIte] at heq
      split
      · exact Finset.Subset.rfl
      · next hnotle =>
        simp only [hnotle, ↓reduceIte] at heq
        exfalso
        apply hnotle
        have hk : st.known ∪ m.known = st.known := congrArg InfoPair.known heq
        have hs : st.stopped ∪ m.stopped = st.stopped := congrArg InfoPair.stopped heq
        refine ⟨fun x hx => ?_, fun x hx => ?_⟩
        · change x ∈ st.known; rw [← hk]; exact Finset.mem_union.mpr (Or.inr hx)
        · change x ∈ st.stopped; rw [← hs]; exact Finset.mem_union.mpr (Or.inr hx)

lemma recvUpdate_self_ratified_iff
    (hih : i ∈ st.ratified ↔ st.inited = true)
    (hself : j = i → st.inited = true) :
    i ∈ (recvUpdate i j m st).ratified ↔ st.inited = true := by
  unfold recvUpdate
  split
  · exact hih
  · split
    · constructor
      · intro hmem
        rcases Finset.mem_insert.mp hmem with rfl | hmem'
        · exact hself rfl
        · exact hih.mp hmem'
      · intro hin
        exact Finset.mem_insert.mpr (Or.inr (hih.mpr hin))
    · split
      · exact hih
      · exact (mem_resetRatified).trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩

lemma recvUpdate_ratified_cases {r : Fin n} (hr : r ∈ (recvUpdate i j m st).ratified) :
    ((recvUpdate i j m st).pair = st.pair ∧ r ∈ st.ratified) ∨
    (j ∉ st.stopped ∧ m = st.pair ∧ (recvUpdate i j m st).pair = st.pair ∧ r = j) ∨
    (r = i ∧ st.inited = true) := by
  unfold recvUpdate at hr ⊢
  split
  · next hj =>
    simp only [hj, ↓reduceIte] at hr
    exact Or.inl ⟨rfl, hr⟩
  · next hj =>
    simp only [hj, ↓reduceIte] at hr
    split
    · next heq =>
      simp only [heq, ↓reduceIte] at hr
      rcases Finset.mem_insert.mp hr with rfl | hmem
      · exact Or.inr (Or.inl ⟨hj, heq, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, hmem⟩
    · next hne =>
      simp only [hne, ↓reduceIte] at hr
      split
      · next hle =>
        simp only [hle, ↓reduceIte] at hr
        exact Or.inl ⟨rfl, hr⟩
      · next hnotle =>
        simp only [hnotle, ↓reduceIte] at hr
        exact Or.inr (Or.inr (mem_resetRatified.mp hr))

end RecvUpdateLemmas

/-! ## Discrete actions, transition relation, executions, and fairness -/

/-- Discrete interleaved actions of `PerfectFDAgreement`.
Each broadcast occurrence is uniquely identified by its sending time `sendTime`. -/
inductive Action (n : ℕ) where
  | init (i : Fin n)
  | informStopped (i j : Fin n)
  | broadcast (i : Fin n) (m : InfoPair n)
  | receive (i j : Fin n) (sendTime : ℕ) (m : InfoPair n)
  | decide (i : Fin n)
  | stop (i : Fin n)
  | stutter

/-- Exact allowed single-step transition relation at time `t`. -/
def ValidStep {n : ℕ} {V : Type*}
    (input : Fin n → V) (act : ℕ → Action n) (t : ℕ)
    (s : Fin n → ProcState n V) (a : Action n) (s' : Fin n → ProcState n V) : Prop :=
  match a with
  | Action.init i =>
      (s i).alive = true ∧
      (s i).inited = false ∧
      s' = setProc s i
        { s i with
          inited := true
          known := insert i (s i).known
          ratified := {i} }
  | Action.informStopped i j =>
      (s i).alive = true ∧
      (s j).alive = false ∧
      j ∉ (s i).informed ∧
      s' = setProc s i
        { s i with
          informed := insert j (s i).informed
          stopped := insert j (s i).stopped
          ratified := resetRatified i (s i).inited }
  | Action.broadcast i m =>
      (s i).alive = true ∧
      (s i).inited = true ∧
      m = (s i).pair ∧
      s' = s
  | Action.receive i j sendTime m =>
      (s i).alive = true ∧
      sendTime < t ∧
      act sendTime = Action.broadcast j m ∧
      s' = setProc s i (recvUpdate i j m (s i))
  | Action.decide i =>
      (s i).alive = true ∧
      (s i).decided = none ∧
      ∃ hne : (s i).known.Nonempty,
        (s i).stopped ∪ (s i).ratified = Finset.univ ∧
        s' = setProc s i
          { s i with decided := some (input (leastMem (s i).known hne)) }
  | Action.stop i =>
      (s i).alive = true ∧
      s' = setProc s i { s i with alive := false }
  | Action.stutter =>
      s' = s

/-- Enabledness predicate for `Action.decide` at a local state. -/
def DecideEnabled {n : ℕ} {V : Type*} (st : ProcState n V) : Prop :=
  st.alive = true ∧
  st.decided = none ∧
  st.known.Nonempty ∧
  st.stopped ∪ st.ratified = Finset.univ

/-- A discrete execution of `PerfectFDAgreement`. -/
structure Execution (n : ℕ) (V : Type*) where
  input : Fin n → V
  state : ℕ → Fin n → ProcState n V
  act : ℕ → Action n
  init_state : state 0 = fun _ => ProcState.init
  step : ∀ t, ValidStep input act t (state t) (act t) (state (t + 1))

namespace Execution

variable {n : ℕ} {V : Type*}

/-- Actor `p` is correct if it never stops. -/
def Correct (E : Execution n V) (p : Fin n) : Prop :=
  ∀ t, (E.state t p).alive = true

/-- Environment assumption for wait-free termination: every correct port is
eventually initialized. Not required for any safety theorem. -/
def AllCorrectInitialized (E : Execution n V) : Prop :=
  ∀ i, E.Correct i → ∃ t, E.act t = Action.init i

/-- Fairness conditions for `PerfectFDAgreement`:
- eventual broadcast of continually enabled broadcast work;
- reliable delivery of every broadcast occurrence to every correct port
  (including broadcasts sent by a port that later stops);
- eventual detector notification of every stopped port to every correct port;
- weak fairness for `decide` when continuously enabled. -/
structure Fair (E : Execution n V) : Prop where
  broadcast :
    ∀ i t₀, (∀ t ≥ t₀, (E.state t i).alive = true ∧ (E.state t i).inited = true) →
      ∃ t ≥ t₀, E.act t = Action.broadcast i (E.state t i).pair
  reliable_delivery :
    ∀ s j m, E.act s = Action.broadcast j m →
      ∀ i, E.Correct i → ∃ t > s, E.act t = Action.receive i j s m
  detector_completeness :
    ∀ j, ¬ E.Correct j → ∀ i, E.Correct i →
      ∃ t, E.act t = Action.informStopped i j
  decide_weak_fairness :
    ∀ i t₀, (∀ t ≥ t₀, DecideEnabled (E.state t i)) →
      ∃ t ≥ t₀, E.act t = Action.decide i

/-! ## Helper monotonicity utilities -/

private lemma mono_of_step {P : ℕ → Prop} (hstep : ∀ t, P t → P (t + 1))
    {s t : ℕ} (hst : s ≤ t) (hs : P s) : P t := by
  induction hst with
  | refl => exact hs
  | step _ ih => exact hstep _ ih

private lemma eventually_const_of_mono_bounded {f : ℕ → ℕ} {B : ℕ}
    (hmono : ∀ {s t}, s ≤ t → f s ≤ f t) (hbdd : ∀ t, f t ≤ B) :
    ∃ T, ∀ t ≥ T, f t = f T := by
  classical
  have hex : ∃ k, ∀ t, f t ≤ k := ⟨B, hbdd⟩
  have hspec : ∀ t, f t ≤ Nat.find hex := Nat.find_spec hex
  by_cases hzero : Nat.find hex = 0
  · refine ⟨0, fun t _ => ?_⟩
    have ht := hspec t
    have h0 := hspec 0
    omega
  · have hlt : Nat.find hex - 1 < Nat.find hex := by omega
    have hnot : ¬ ∀ t, f t ≤ Nat.find hex - 1 := Nat.find_min hex hlt
    obtain ⟨T, hT⟩ := not_forall.mp hnot
    refine ⟨T, fun t ht => ?_⟩
    have hle1 : f T ≤ f t := hmono ht
    have hle2 : f t ≤ Nat.find hex := hspec t
    have hle3 : f T ≤ Nat.find hex := hspec T
    omega

/-! ## Basic step-preservation and monotonicity invariants -/

lemma alive_false_step (E : Execution n V) (t : ℕ) (p : Fin n)
    (hdead : (E.state t p).alive = false) :
    (E.state (t + 1) p).alive = false := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdead
    · simpa [setProc_ne _ hpi] using hdead
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdead
    · simpa [setProc_ne _ hpi] using hdead
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact hdead
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self, recvUpdate_alive] using hdead
    · simpa [setProc_ne _ hpi] using hdead
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdead
    · simpa [setProc_ne _ hpi] using hdead
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp [setProc_self]
    · simpa [setProc_ne _ hpi] using hdead
  | stutter =>
    rw [hact] at hstep; rw [hstep]; exact hdead

lemma alive_false_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n)
    (hdead : (E.state s p).alive = false) :
    (E.state t p).alive = false :=
  mono_of_step (fun k hk => E.alive_false_step k p hk) hst hdead

lemma alive_anti (E : Execution n V) {s t : ℕ} (hst : s ≤ t) {p : Fin n}
    (halive : (E.state t p).alive = true) :
    (E.state s p).alive = true := by
  cases hs : (E.state s p).alive with
  | true => rfl
  | false =>
    have hdead := E.alive_false_mono hst p hs
    rw [hdead] at halive
    exact Bool.noConfusion halive

lemma inited_step (E : Execution n V) (t : ℕ) (p : Fin n)
    (hin : (E.state t p).inited = true) :
    (E.state (t + 1) p).inited = true := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp [setProc_self]
    · simpa [setProc_ne _ hpi] using hin
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hin
    · simpa [setProc_ne _ hpi] using hin
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact hin
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self, recvUpdate_inited] using hin
    · simpa [setProc_ne _ hpi] using hin
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hin
    · simpa [setProc_ne _ hpi] using hin
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hin
    · simpa [setProc_ne _ hpi] using hin
  | stutter =>
    rw [hact] at hstep; rw [hstep]; exact hin

lemma inited_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n)
    (hin : (E.state s p).inited = true) :
    (E.state t p).inited = true :=
  mono_of_step (fun k hk => E.inited_step k p hk) hst hin

lemma known_step (E : Execution n V) (t : ℕ) (p : Fin n) :
    (E.state t p).known ⊆ (E.state (t + 1) p).known := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.subset_insert _ _
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact recvUpdate_known_subset
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stutter =>
    rw [hact] at hstep; rw [hstep]

lemma known_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n) :
    (E.state s p).known ⊆ (E.state t p).known :=
  mono_of_step (P := fun u => (E.state s p).known ⊆ (E.state u p).known)
    (fun k hk => hk.trans (E.known_step k p)) hst Finset.Subset.rfl

lemma informed_step (E : Execution n V) (t : ℕ) (p : Fin n) :
    (E.state t p).informed ⊆ (E.state (t + 1) p).informed := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.subset_insert _ _
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self, recvUpdate_informed]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stutter =>
    rw [hact] at hstep; rw [hstep]

lemma informed_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n) :
    (E.state s p).informed ⊆ (E.state t p).informed :=
  mono_of_step (P := fun u => (E.state s p).informed ⊆ (E.state u p).informed)
    (fun k hk => hk.trans (E.informed_step k p)) hst Finset.Subset.rfl

lemma stopped_step (E : Execution n V) (t : ℕ) (p : Fin n) :
    (E.state t p).stopped ⊆ (E.state (t + 1) p).stopped := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.subset_insert _ _
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact recvUpdate_stopped_subset
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simp only [setProc_self]; exact Finset.Subset.rfl
    · simp only [setProc_ne _ hpi]; exact Finset.Subset.rfl
  | stutter =>
    rw [hact] at hstep; rw [hstep]

lemma stopped_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n) :
    (E.state s p).stopped ⊆ (E.state t p).stopped :=
  mono_of_step (P := fun u => (E.state s p).stopped ⊆ (E.state u p).stopped)
    (fun k hk => hk.trans (E.stopped_step k p)) hst Finset.Subset.rfl

lemma pair_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n) :
    (E.state s p).pair ≤ (E.state t p).pair :=
  ⟨E.known_mono hst p, E.stopped_mono hst p⟩

lemma decided_step (E : Execution n V) (t : ℕ) (p : Fin n) {v : V}
    (hdec : (E.state t p).decided = some v) :
    (E.state (t + 1) p).decided = some v := by
  have hstep := E.step t
  cases hact : E.act t with
  | init i =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdec
    · simpa [setProc_ne _ hpi] using hdec
  | informStopped i j =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdec
    · simpa [setProc_ne _ hpi] using hdec
  | broadcast i m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact hdec
  | receive i j sendTime m =>
    rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self, recvUpdate_decided] using hdec
    · simpa [setProc_ne _ hpi] using hdec
  | decide i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hundec, _, _, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi
      rw [hundec] at hdec
      contradiction
    · simpa [setProc_ne _ hpi] using hdec
  | stop i =>
    rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
    by_cases hpi : p = i
    · subst hpi; simpa [setProc_self] using hdec
    · simpa [setProc_ne _ hpi] using hdec
  | stutter =>
    rw [hact] at hstep; rw [hstep]; exact hdec

lemma decided_mono (E : Execution n V) {s t : ℕ} (hst : s ≤ t) (p : Fin n) {v : V}
    (hdec : (E.state s p).decided = some v) :
    (E.state t p).decided = some v :=
  mono_of_step (fun k hk => E.decided_step k p hk) hst hdec

lemma broadcast_spec (E : Execution n V) {s : ℕ} {j : Fin n} {m : InfoPair n}
    (h : E.act s = Action.broadcast j m) :
    (E.state s j).alive = true ∧ (E.state s j).inited = true ∧ m = (E.state s j).pair := by
  have hs := E.step s
  rw [h] at hs
  exact ⟨hs.1, hs.2.1, hs.2.2.1⟩

/-! ## Core safety invariants -/

/-- Once initialized, an actor always knows its own index. -/
lemma inited_imp_self_known (E : Execution n V) :
    ∀ {t : ℕ} {i : Fin n}, (E.state t i).inited = true → i ∈ (E.state t i).known := by
  intro t
  induction t with
  | zero =>
    intro i hin
    rw [E.init_state] at hin
    exact Bool.noConfusion hin
  | succ t ih =>
    intro i hin
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩
      rw [hs'] at hin ⊢
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact Finset.mem_insert.mpr (Or.inl rfl)
      · simp only [setProc_ne _ hik] at hin ⊢; exact ih hin
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hin ⊢
      by_cases hik : i = k
      · subst hik; simp only [setProc_self] at hin ⊢; exact ih hin
      · simp only [setProc_ne _ hik] at hin ⊢; exact ih hin
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hin ⊢; exact ih hin
    | receive k j sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hin ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self, recvUpdate_inited] at hin
        simp only [setProc_self]
        exact recvUpdate_known_subset (ih hin)
      · simp only [setProc_ne _ hik] at hin ⊢; exact ih hin
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩
      rw [hs'] at hin ⊢
      by_cases hik : i = k
      · subst hik; simp only [setProc_self] at hin ⊢; exact ih hin
      · simp only [setProc_ne _ hik] at hin ⊢; exact ih hin
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩
      rw [hs'] at hin ⊢
      by_cases hik : i = k
      · subst hik; simp only [setProc_self] at hin ⊢; exact ih hin
      · simp only [setProc_ne _ hik] at hin ⊢; exact ih hin
    | stutter =>
      rw [hact] at hstep
      rw [hstep] at hin ⊢; exact ih hin

/-- Self-ratification invariant: actor `i` is in its own `ratified` set if and
only if it has already been initialized. -/
lemma self_mem_ratified_iff_inited (E : Execution n V) :
    ∀ (t : ℕ) (i : Fin n), i ∈ (E.state t i).ratified ↔ (E.state t i).inited = true := by
  intro t
  induction t with
  | zero =>
    intro i
    rw [E.init_state]
    simp [ProcState.init]
  | succ t ih =>
    intro i
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp [setProc_self]
      · simp only [setProc_ne _ hik]; exact ih i
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self]
        exact mem_resetRatified.trans ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
      · simp only [setProc_ne _ hik]; exact ih i
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact ih i
    | receive k j sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self, recvUpdate_inited]
        refine recvUpdate_self_ratified_iff (ih i) ?_
        intro hji
        subst hji
        have hbi := (E.broadcast_spec hauth).2.1
        exact E.inited_mono (Nat.le_of_lt hprior) j hbi
      · simp only [setProc_ne _ hik]; exact ih i
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact ih i
      · simp only [setProc_ne _ hik]; exact ih i
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact ih i
      · simp only [setProc_ne _ hik]; exact ih i
    | stutter =>
      rw [hact] at hstep; rw [hstep]; exact ih i

/-- Soundness of `stopped`: every actor appearing in any actor's `stopped` set
at time `t` has genuinely stopped by time `t`. -/
lemma stopped_sound (E : Execution n V) :
    ∀ (t : ℕ) (i j : Fin n), j ∈ (E.state t i).stopped → (E.state t j).alive = false := by
  intro t
  refine Nat.strongRecOn t fun t ih i j hj => ?_
  cases t with
  | zero =>
    rw [E.init_state] at hj
    simp [ProcState.init] at hj
  | succ t =>
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩
      have hj' : j ∈ (E.state t i).stopped := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj')
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, hdead, _, hs'⟩
      by_cases hik : i = k
      · subst hik
        rw [hs', setProc_self] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact E.alive_false_step t j hdead
        · exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj')
      · rw [hs', setProc_ne _ hik] at hj
        exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj)
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hj
      exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj)
    | receive k q sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩
      by_cases hik : i = k
      · subst hik
        rw [hs', setProc_self] at hj
        have hj_union := recvUpdate_stopped_subset_union hj
        rcases Finset.mem_union.mp hj_union with hj_old | hj_msg
        · exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj_old)
        · have hms : m.stopped = (E.state sendTime q).stopped :=
            congrArg InfoPair.stopped (E.broadcast_spec hauth).2.2
          rw [hms] at hj_msg
          have hdead_s := ih sendTime (by omega) q j hj_msg
          exact E.alive_false_mono (by omega) j hdead_s
      · rw [hs', setProc_ne _ hik] at hj
        exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj)
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩
      have hj' : j ∈ (E.state t i).stopped := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj')
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩
      have hj' : j ∈ (E.state t i).stopped := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj')
    | stutter =>
      rw [hact] at hstep; rw [hstep] at hj
      exact E.alive_false_step t j (ih t (Nat.lt_succ_self t) i j hj)

/-- Origin-initialized evidence: every index appearing in any actor's `known`
mask at time `t` was genuinely initialized by an `init` event before time `t`. -/
theorem known_origin_initialized (E : Execution n V) :
    ∀ (t : ℕ) (i j : Fin n), j ∈ (E.state t i).known →
      ∃ s < t, E.act s = Action.init j := by
  intro t
  refine Nat.strongRecOn t fun t ih i j hj => ?_
  cases t with
  | zero =>
    rw [E.init_state] at hj
    simp [ProcState.init] at hj
  | succ t =>
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩
      by_cases hik : i = k
      · subst hik
        rw [hs', setProc_self] at hj
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · exact ⟨t, Nat.lt_succ_self t, hact⟩
        · rcases ih t (Nat.lt_succ_self t) i j hj' with ⟨s, hs, hinit⟩
          exact ⟨s, by omega, hinit⟩
      · rw [hs', setProc_ne _ hik] at hj
        rcases ih t (Nat.lt_succ_self t) i j hj with ⟨s, hs, hinit⟩
        exact ⟨s, by omega, hinit⟩
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      have hj' : j ∈ (E.state t i).known := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      rcases ih t (Nat.lt_succ_self t) i j hj' with ⟨s, hs, hinit⟩
      exact ⟨s, by omega, hinit⟩
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hj
      rcases ih t (Nat.lt_succ_self t) i j hj with ⟨s, hs, hinit⟩
      exact ⟨s, by omega, hinit⟩
    | receive k q sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩
      by_cases hik : i = k
      · subst hik
        rw [hs', setProc_self] at hj
        have hj_union := recvUpdate_known_subset_union hj
        rcases Finset.mem_union.mp hj_union with hj_old | hj_msg
        · rcases ih t (Nat.lt_succ_self t) i j hj_old with ⟨s, hs, hinit⟩
          exact ⟨s, by omega, hinit⟩
        · have hmk : m.known = (E.state sendTime q).known :=
            congrArg InfoPair.known (E.broadcast_spec hauth).2.2
          rw [hmk] at hj_msg
          rcases ih sendTime (by omega) q j hj_msg with ⟨s, hs, hinit⟩
          exact ⟨s, by omega, hinit⟩
      · rw [hs', setProc_ne _ hik] at hj
        rcases ih t (Nat.lt_succ_self t) i j hj with ⟨s, hs, hinit⟩
        exact ⟨s, by omega, hinit⟩
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩
      have hj' : j ∈ (E.state t i).known := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      rcases ih t (Nat.lt_succ_self t) i j hj' with ⟨s, hs, hinit⟩
      exact ⟨s, by omega, hinit⟩
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩
      have hj' : j ∈ (E.state t i).known := by
        rw [hs'] at hj
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hj
        · simpa [setProc_ne _ hik] using hj
      rcases ih t (Nat.lt_succ_self t) i j hj' with ⟨s, hs, hinit⟩
      exact ⟨s, by omega, hinit⟩
    | stutter =>
      rw [hact] at hstep; rw [hstep] at hj
      rcases ih t (Nat.lt_succ_self t) i j hj with ⟨s, hs, hinit⟩
      exact ⟨s, by omega, hinit⟩

/-- Ratifier witness invariant: every `r ∈ (E.state t i).ratified` is either
`i` itself (once initialized) or an actor that broadcast `i`'s exact current
pair at some earlier time `s < t`. -/
lemma ratified_witness (E : Execution n V) :
    ∀ (t : ℕ) (i r : Fin n), r ∈ (E.state t i).ratified →
      (r = i ∧ (E.state t i).inited = true) ∨
      (∃ s < t, E.act s = Action.broadcast r (E.state t i).pair) := by
  intro t
  induction t with
  | zero =>
    intro i r hr
    rw [E.init_state] at hr
    simp [ProcState.init] at hr
  | succ t ih =>
    intro i r hr
    have lift : ∀ {a : Fin n},
        ((r = a ∧ (E.state t a).inited = true) ∨
          ∃ s < t, E.act s = Action.broadcast r (E.state t a).pair) →
        (r = a ∧ (E.state t a).inited = true) ∨
          ∃ s < t + 1, E.act s = Action.broadcast r (E.state t a).pair := by
      intro a h
      rcases h with h | ⟨s, hs, hb⟩
      · exact Or.inl h
      · exact Or.inr ⟨s, by omega, hb⟩
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩
      rw [hs'] at hr ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self] at hr ⊢
        left
        refine ⟨?_, trivial⟩
        simpa using hr
      · simp only [setProc_ne _ hik] at hr ⊢
        exact lift (ih i r hr)
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hr ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self] at hr ⊢
        exact Or.inl (mem_resetRatified.mp hr)
      · simp only [setProc_ne _ hik] at hr ⊢
        exact lift (ih i r hr)
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hr ⊢
      exact lift (ih i r hr)
    | receive k q sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩
      rw [hs'] at hr ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self] at hr ⊢
        rcases recvUpdate_ratified_cases hr with
          ⟨hpair, hrold⟩ | ⟨_, hmeq, hpair, rfl⟩ | ⟨rfl, hin⟩
        · rw [hpair, recvUpdate_inited]
          exact lift (ih i r hrold)
        · right
          refine ⟨sendTime, by omega, ?_⟩
          rw [hpair, ← hmeq]
          exact hauth
        · left
          exact ⟨rfl, by rw [recvUpdate_inited]; exact hin⟩
      · simp only [setProc_ne _ hik] at hr ⊢
        exact lift (ih i r hr)
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩
      rw [hs'] at hr ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self] at hr ⊢
        exact lift (ih i r hr)
      · simp only [setProc_ne _ hik] at hr ⊢
        exact lift (ih i r hr)
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩
      rw [hs'] at hr ⊢
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self] at hr ⊢
        exact lift (ih i r hr)
      · simp only [setProc_ne _ hik] at hr ⊢
        exact lift (ih i r hr)
    | stutter =>
      rw [hact] at hstep
      rw [hstep] at hr ⊢
      exact lift (ih i r hr)

/-- Unified time witness for any ratifier `r ∈ (E.state t i).ratified`:
there is `w ≤ t` at which `r`'s pair equals `(E.state t i).pair`, `r` is
already initialized, and `r ∈ (E.state t i).known`. -/
lemma ratified_time_witness (E : Execution n V) {t : ℕ} {i r : Fin n}
    (hr : r ∈ (E.state t i).ratified) :
    ∃ w ≤ t, (E.state w r).pair = (E.state t i).pair ∧
      (E.state w r).inited = true ∧ r ∈ (E.state t i).known := by
  rcases E.ratified_witness t i r hr with ⟨rfl, hin⟩ | ⟨s, hs, hb⟩
  · exact ⟨t, le_refl t, rfl, hin, E.inited_imp_self_known hin⟩
  · have hspec := E.broadcast_spec hb
    have hpair : (E.state s r).pair = (E.state t i).pair := hspec.2.2.symm
    have hr_known : r ∈ (E.state t i).known := by
      have hsr : r ∈ (E.state s r).known := E.inited_imp_self_known hspec.2.1
      have hk : (E.state s r).known = (E.state t i).known :=
        congrArg InfoPair.known hpair
      rwa [hk] at hsr
    exact ⟨s, Nat.le_of_lt hs, hpair, hspec.2.1, hr_known⟩

/-! ## Decision integrity, validity, and unanimous validity -/

/-- Every recorded decision `some v` at time `t` originated from a prior
`Action.decide i` step selecting the least known index's input value. -/
lemma decided_origin (E : Execution n V) :
    ∀ {t : ℕ} {i : Fin n} {v : V}, (E.state t i).decided = some v →
      ∃ s < t, E.act s = Action.decide i ∧
        ∃ hne : (E.state s i).known.Nonempty,
          v = E.input (leastMem (E.state s i).known hne) := by
  intro t
  induction t with
  | zero =>
    intro i v hdec
    rw [E.init_state] at hdec
    change none = some v at hdec
    contradiction
  | succ t ih =>
    intro i v hdec
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩
      have hdec' : (E.state t i).decided = some v := by
        rw [hs'] at hdec
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hdec
        · simpa [setProc_ne _ hik] using hdec
      rcases ih hdec' with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩
    | informStopped k l =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      have hdec' : (E.state t i).decided = some v := by
        rw [hs'] at hdec
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hdec
        · simpa [setProc_ne _ hik] using hdec
      rcases ih hdec' with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      rw [hs'] at hdec
      rcases ih hdec with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩
    | receive k q sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩
      have hdec' : (E.state t i).decided = some v := by
        rw [hs'] at hdec
        by_cases hik : i = k
        · subst hik; simpa [setProc_self, recvUpdate_decided] using hdec
        · simpa [setProc_ne _ hik] using hdec
      rcases ih hdec' with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hne, _, hs'⟩
      by_cases hik : i = k
      · subst hik
        rw [hs', setProc_self] at hdec
        have hv : v = E.input (leastMem (E.state t i).known hne) :=
          (Option.some.inj hdec).symm
        exact ⟨t, Nat.lt_succ_self t, hact, hne, hv⟩
      · rw [hs', setProc_ne _ hik] at hdec
        rcases ih hdec with ⟨s, hs, hact', hne', hv⟩
        exact ⟨s, by omega, hact', hne', hv⟩
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩
      have hdec' : (E.state t i).decided = some v := by
        rw [hs'] at hdec
        by_cases hik : i = k
        · subst hik; simpa [setProc_self] using hdec
        · simpa [setProc_ne _ hik] using hdec
      rcases ih hdec' with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩
    | stutter =>
      rw [hact] at hstep; rw [hstep] at hdec
      rcases ih hdec with ⟨s, hs, hact', hne, hv⟩
      exact ⟨s, by omega, hact', hne, hv⟩

/-- Each port executes `Action.decide` at most once. -/
lemma decide_unique (E : Execution n V) {i : Fin n} {t₁ t₂ : ℕ}
    (h₁ : E.act t₁ = Action.decide i) (h₂ : E.act t₂ = Action.decide i) :
    t₁ = t₂ := by
  have hnot_lt : ∀ {a b : ℕ}, E.act a = Action.decide i → E.act b = Action.decide i → ¬ a < b := by
    intro a b ha hb hlt
    have hsa := E.step a; rw [ha] at hsa
    rcases hsa with ⟨_, _, hne, _, hs'⟩
    have hsome : (E.state (a + 1) i).decided =
        some (E.input (leastMem (E.state a i).known hne)) := by
      rw [hs', setProc_self]
    have hsome_b := E.decided_mono (by omega : a + 1 ≤ b) i hsome
    have hsb := E.step b; rw [hb] at hsb
    rw [hsb.2.1] at hsome_b
    contradiction
  have h12 := hnot_lt h₁ h₂
  have h21 := hnot_lt h₂ h₁
  omega

/-- **Validity**: every decided value is the initialized input value of some
port that was actually initialized before the decision. -/
def Validity (E : Execution n V) : Prop :=
  ∀ t i v, (E.state t i).decided = some v →
    ∃ j : Fin n, ∃ s < t, E.act s = Action.init j ∧ v = E.input j

theorem validity (E : Execution n V) : E.Validity := by
  intro t i v hdec
  rcases E.decided_origin hdec with ⟨s, hst, _, hne, hv⟩
  let j := leastMem (E.state s i).known hne
  have hj_mem : j ∈ (E.state s i).known := leastMem_mem _ hne
  rcases E.known_origin_initialized s i j hj_mem with ⟨u, hus, hinit⟩
  exact ⟨j, u, by omega, hinit, hv⟩

/-- **Unanimous validity**: if all initialized ports share the same input `v₀`,
then any decision must equal `v₀`. -/
def UnanimousValidity (E : Execution n V) : Prop :=
  ∀ v₀ : V, (∀ j s, E.act s = Action.init j → E.input j = v₀) →
    ∀ t i v, (E.state t i).decided = some v → v = v₀

theorem unanimous_validity (E : Execution n V) : E.UnanimousValidity := by
  intro v₀ hunan t i v hdec
  rcases E.validity t i v hdec with ⟨j, s, _, hinit, hv⟩
  rw [hv]
  exact hunan j s hinit

/-- **Decision integrity**: no port starts decided, every decision comes from a
unique `Action.decide` step, and once decided a port's decision never changes. -/
def DecisionIntegrity (E : Execution n V) : Prop :=
  (∀ i, (E.state 0 i).decided = none) ∧
  (∀ i t₁ t₂, E.act t₁ = Action.decide i → E.act t₂ = Action.decide i → t₁ = t₂) ∧
  (∀ s t i v, s ≤ t → (E.state s i).decided = some v → (E.state t i).decided = some v) ∧
  (∀ t i v, (E.state t i).decided = some v → ∃ s < t, E.act s = Action.decide i)

theorem decision_integrity (E : Execution n V) : E.DecisionIntegrity := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i; rw [E.init_state]; rfl
  · intro i t₁ t₂ h₁ h₂; exact E.decide_unique h₁ h₂
  · intro s t i v hst hdec; exact E.decided_mono hst i hdec
  · intro t i v hdec
    rcases E.decided_origin hdec with ⟨s, hst, hact, _, _⟩
    exact ⟨s, hst, hact⟩

/-! ## Uniform agreement -/

/-- **Key safety bound**: if actor `i₁` decides at time `t₁` with pair
`P₁ = (W₁, S₁)`, then for every time `t` and every actor `p ∉ S₁`,
`(E.state t p).known ⊆ W₁`.

Proof by strong induction on absolute time `t`:
- Before or at `p`'s ratification witness time `w ≤ t₁`, monotonicity bounds
  `p`'s knowledge by `W₁`.
- At and after `w`, `S₁ ⊆ (E.state t p).stopped`, so `p` ignores all messages
  from senders in `S₁`, while messages from senders outside `S₁` were broadcast
  strictly earlier and are bounded by the strong induction hypothesis; a local
  `init p` cannot add anything outside `W₁` since `p ∈ W₁` already holds from
  `p`'s witness. -/
lemma decide_known_upper_bound (E : Execution n V) {t₁ : ℕ} {i₁ : Fin n}
    (hdec : E.act t₁ = Action.decide i₁) :
    ∀ t, ∀ p, p ∉ (E.state t₁ i₁).stopped →
      (E.state t p).known ⊆ (E.state t₁ i₁).known := by
  have hstep₁ := E.step t₁
  rw [hdec] at hstep₁
  rcases hstep₁ with ⟨_, _, _, hcov₁, _⟩
  have hwit : ∀ p, p ∉ (E.state t₁ i₁).stopped →
      ∃ w ≤ t₁, (E.state w p).pair = (E.state t₁ i₁).pair ∧
        p ∈ (E.state t₁ i₁).known := by
    intro p hp
    have hmem_union : p ∈ (E.state t₁ i₁).stopped ∪ (E.state t₁ i₁).ratified := by
      rw [hcov₁]
      exact Finset.mem_univ p
    have hrat : p ∈ (E.state t₁ i₁).ratified := by
      rcases Finset.mem_union.mp hmem_union with h | h
      · exact (hp h).elim
      · exact h
    rcases E.ratified_time_witness hrat with ⟨w, hwle, hwpair, _, hpknown⟩
    exact ⟨w, hwle, hwpair, hpknown⟩
  intro t
  refine Nat.strongRecOn t fun t ih p hp => ?_
  cases t with
  | zero =>
    rw [E.init_state]
    exact Finset.empty_subset _
  | succ t =>
    rcases hwit p hp with ⟨w, _, hwpair, hpknown⟩
    by_cases htw : t + 1 ≤ w
    · have hsub : (E.state (t + 1) p).known ⊆ (E.state w p).known := E.known_mono htw p
      have hwk : (E.state w p).known = (E.state t₁ i₁).known :=
        congrArg InfoPair.known hwpair
      rwa [hwk] at hsub
    · have hwt : w ≤ t := by omega
      have hih_t : (E.state t p).known ⊆ (E.state t₁ i₁).known :=
        ih t (Nat.lt_succ_self t) p hp
      have hstep := E.step t
      cases hact : E.act t with
      | init k =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk
          simp only [setProc_self]
          exact Finset.insert_subset_iff.mpr ⟨hpknown, hih_t⟩
        · simp only [setProc_ne _ hpk]; exact hih_t
      | informStopped k l =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | broadcast k m =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']; exact hih_t
      | receive k q sendTime m =>
        rw [hact] at hstep; rcases hstep with ⟨_, hprior, hauth, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk
          simp only [setProc_self]
          by_cases hq : q ∈ (E.state t₁ i₁).stopped
          · have hws : (E.state t₁ i₁).stopped = (E.state w p).stopped :=
              (congrArg InfoPair.stopped hwpair).symm
            have hq_stop : q ∈ (E.state t p).stopped :=
              E.stopped_mono hwt p (hws ▸ hq)
            rw [recvUpdate_of_mem_stopped hq_stop]
            exact hih_t
          · have hbq := E.broadcast_spec hauth
            have hm_sub : m.known ⊆ (E.state t₁ i₁).known := by
              have hmk : m.known = (E.state sendTime q).known :=
                congrArg InfoPair.known hbq.2.2
              rw [hmk]
              exact ih sendTime (by omega) q hq
            exact recvUpdate_known_subset_union.trans (Finset.union_subset hih_t hm_sub)
        · simp only [setProc_ne _ hpk]; exact hih_t
      | decide k =>
        rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | stop k =>
        rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
        by_cases hpk : p = k
        · subst hpk; simp only [setProc_self]; exact hih_t
        · simp only [setProc_ne _ hpk]; exact hih_t
      | stutter =>
        rw [hact] at hstep; rw [hstep]; exact hih_t

private lemma decide_known_eq_of_le (E : Execution n V) {t₁ t₂ : ℕ} {i₁ i₂ : Fin n}
    (hle : t₁ ≤ t₂)
    (h₁ : E.act t₁ = Action.decide i₁) (h₂ : E.act t₂ = Action.decide i₂) :
    (E.state t₁ i₁).known = (E.state t₂ i₂).known := by
  have hstep₁ := E.step t₁; rw [h₁] at hstep₁
  rcases hstep₁ with ⟨_, _, _, hcov₁, _⟩
  have hstep₂ := E.step t₂; rw [h₂] at hstep₂
  rcases hstep₂ with ⟨halive₂, _, _, _, _⟩
  have halive₂_at_t₁ : (E.state t₁ i₂).alive = true := E.alive_anti hle halive₂
  have hi₂_not_stop : i₂ ∉ (E.state t₁ i₁).stopped := by
    intro hmem
    have hdead := E.stopped_sound t₁ i₁ i₂ hmem
    rw [hdead] at halive₂_at_t₁
    exact Bool.noConfusion halive₂_at_t₁
  have hsub_upper : (E.state t₂ i₂).known ⊆ (E.state t₁ i₁).known :=
    E.decide_known_upper_bound h₁ t₂ i₂ hi₂_not_stop
  have hi₂_rat : i₂ ∈ (E.state t₁ i₁).ratified := by
    have hmem : i₂ ∈ (E.state t₁ i₁).stopped ∪ (E.state t₁ i₁).ratified := by
      rw [hcov₁]; exact Finset.mem_univ i₂
    rcases Finset.mem_union.mp hmem with h | h
    · exact (hi₂_not_stop h).elim
    · exact h
  rcases E.ratified_time_witness hi₂_rat with ⟨w, hwle, hwpair, _, _⟩
  have hsub_lower : (E.state t₁ i₁).known ⊆ (E.state t₂ i₂).known := by
    have hwk : (E.state t₁ i₁).known = (E.state w i₂).known :=
      (congrArg InfoPair.known hwpair).symm
    rw [hwk]
    exact E.known_mono (le_trans hwle hle) i₂
  exact Finset.ext fun x => ⟨fun hx => hsub_lower hx, fun hx => hsub_upper hx⟩

/-- All deciding events in an execution decide from the exact same `known` mask
(hence the exact same vector of known values). -/
lemma decide_known_eq (E : Execution n V) {t₁ t₂ : ℕ} {i₁ i₂ : Fin n}
    (h₁ : E.act t₁ = Action.decide i₁) (h₂ : E.act t₂ = Action.decide i₂) :
    (E.state t₁ i₁).known = (E.state t₂ i₂).known := by
  by_cases hle : t₁ ≤ t₂
  · exact E.decide_known_eq_of_le hle h₁ h₂
  · exact (E.decide_known_eq_of_le (by omega) h₂ h₁).symm

/-- **Uniform agreement**: any two actors that decide (even if either or both
later stop) decide the exact same value. -/
def UniformAgreement (E : Execution n V) : Prop :=
  ∀ t₁ t₂ i₁ i₂ v₁ v₂,
    (E.state t₁ i₁).decided = some v₁ →
    (E.state t₂ i₂).decided = some v₂ →
    v₁ = v₂

theorem uniform_agreement (E : Execution n V) : E.UniformAgreement := by
  intro t₁ t₂ i₁ i₂ v₁ v₂ hdec₁ hdec₂
  rcases E.decided_origin hdec₁ with ⟨s₁, _, hact₁, hne₁, hv₁⟩
  rcases E.decided_origin hdec₂ with ⟨s₂, _, hact₂, hne₂, hv₂⟩
  have hkeq : (E.state s₁ i₁).known = (E.state s₂ i₂).known :=
    E.decide_known_eq hact₁ hact₂
  rw [hv₁, hv₂, leastMem_congr hkeq hne₁ hne₂]

/-! ## Failure-detector history correspondence -/

private lemma informed_subset_stopped (E : Execution n V) (t : ℕ) (q : Fin n) :
    (E.state t q).informed ⊆ (E.state t q).stopped := by
  induction t with
  | zero =>
    rw [E.init_state]
    exact Finset.Subset.rfl
  | succ t ih =>
    have hstep := E.step t
    cases hact : E.act t with
    | init i =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, hs'⟩; rw [hs']
      by_cases hqi : q = i
      · subst hqi; simpa only [setProc_self] using ih
      · simpa only [setProc_ne _ hqi] using ih
    | informStopped i j =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
      by_cases hqi : q = i
      · subst hqi
        simpa only [setProc_self] using Finset.insert_subset_insert j ih
      · simpa only [setProc_ne _ hqi] using ih
    | broadcast i m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rwa [hs']
    | receive i j sent m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
      by_cases hqi : q = i
      · subst hqi
        simpa only [setProc_self, recvUpdate_informed] using
          ih.trans (recvUpdate_stopped_subset (i := q) (j := j) (m := m))
      · simpa only [setProc_ne _ hqi] using ih
    | decide i =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
      by_cases hqi : q = i
      · subst hqi; simpa only [setProc_self] using ih
      · simpa only [setProc_ne _ hqi] using ih
    | stop i =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
      by_cases hqi : q = i
      · subst hqi; simpa only [setProc_self] using ih
      · simpa only [setProc_ne _ hqi] using ih
    | stutter =>
      rw [hact] at hstep; rwa [hstep]

/-- Extract direct detector reports. The algorithm remembers these reports
separately from information learned from another process. -/
def detectorHistory (E : Execution n V) : AsyncFailureDetector.History n where
  alive t p := (E.state t p).alive = true
  alive_mono hst h := E.alive_anti hst h
  suspects t q p := p ∈ (E.state t q).informed

theorem detectorHistory_strongAccuracy (E : Execution n V) :
    E.detectorHistory.StrongAccuracy := by
  intro t p q hp _ hmem
  have hdead := E.stopped_sound t q p (E.informed_subset_stopped t q hmem)
  change (E.state t p).alive = true at hp
  rw [hdead] at hp
  exact Bool.noConfusion hp

theorem detectorHistory_strongCompleteness (E : Execution n V) (hfair : E.Fair) :
    E.detectorHistory.StrongCompleteness := by
  intro p hp q hq
  obtain ⟨s, hs⟩ := hfair.detector_completeness p hp q hq
  have hstep := E.step s; rw [hs] at hstep
  rcases hstep with ⟨_, _, _, hs'⟩
  have hmem : p ∈ (E.state (s + 1) q).informed := by
    rw [hs', setProc_self]
    exact Finset.mem_insert.mpr (Or.inl rfl)
  exact ⟨s + 1, fun t ht => E.informed_mono ht q hmem⟩

theorem detectorHistory_perfect (E : Execution n V) (hfair : E.Fair) :
    E.detectorHistory.StrongCompleteness ∧ E.detectorHistory.StrongAccuracy :=
  ⟨E.detectorHistory_strongCompleteness hfair, E.detectorHistory_strongAccuracy⟩

/-! ## Stabilization and wait-free termination -/

/-- Each observer/target pair `(i, j)` receives `Action.informStopped i j` at
most once. -/
lemma informStopped_unique (E : Execution n V) {i j : Fin n} {t₁ t₂ : ℕ}
    (h₁ : E.act t₁ = Action.informStopped i j)
    (h₂ : E.act t₂ = Action.informStopped i j) :
    t₁ = t₂ := by
  have hnot_lt : ∀ {a b : ℕ},
      E.act a = Action.informStopped i j →
      E.act b = Action.informStopped i j → ¬ a < b := by
    intro a b ha hb hlt
    have hsa := E.step a; rw [ha] at hsa
    rcases hsa with ⟨_, _, _, hs'⟩
    have hmem : j ∈ (E.state (a + 1) i).informed := by
      rw [hs', setProc_self]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    have hmem_b := E.informed_mono (by omega : a + 1 ≤ b) i hmem
    have hsb := E.step b; rw [hb] at hsb
    exact hsb.2.2.1 hmem_b
  have h12 := hnot_lt h₁ h₂
  have h21 := hnot_lt h₂ h₁
  omega

/-- Because the population is finite and each `(i, j)` is reported at most
once, all `informStopped` events complete by some finite time. -/
lemma eventually_no_informStopped (E : Execution n V) :
    ∃ T, ∀ t ≥ T, ∀ i j, E.act t ≠ Action.informStopped i j := by
  classical
  have hbound : ∀ ij : Fin n × Fin n,
      ∃ T, ∀ t ≥ T, E.act t ≠ Action.informStopped ij.1 ij.2 := by
    intro ij
    by_cases h : ∃ s, E.act s = Action.informStopped ij.1 ij.2
    · rcases h with ⟨s, hs⟩
      refine ⟨s + 1, fun t ht hact => ?_⟩
      have heq := E.informStopped_unique hs hact
      omega
    · exact ⟨0, fun t _ hact => h ⟨t, hact⟩⟩
  choose cutoff hcutoff using hbound
  refine ⟨Finset.univ.sup cutoff, fun t ht i j => ?_⟩
  exact hcutoff (i, j) t
    ((Finset.le_sup (f := cutoff) (Finset.mem_univ (i, j))).trans ht)

/-- Eventually only correct actors remain alive. -/
lemma eventually_alive_iff_correct (E : Execution n V) :
    ∃ T, ∀ t ≥ T, ∀ p, (E.state t p).alive = true ↔ E.Correct p := by
  exact E.detectorHistory.eventually_alive_iff_correct

/-- Under `AllCorrectInitialized`, all correct actors are initialized by a
single finite cutoff time. -/
lemma eventually_all_correct_inited (E : Execution n V)
    (hinit : E.AllCorrectInitialized) :
    ∃ T, ∀ t ≥ T, ∀ p, E.Correct p → (E.state t p).inited = true := by
  classical
  have hbound : ∀ p : Fin n, ∃ T, ∀ t ≥ T, E.Correct p → (E.state t p).inited = true := by
    intro p
    by_cases hp : E.Correct p
    · obtain ⟨s, hs⟩ := hinit p hp
      have hstep := E.step s; rw [hs] at hstep
      rcases hstep with ⟨_, _, hs'⟩
      have hin : (E.state (s + 1) p).inited = true := by rw [hs', setProc_self]
      exact ⟨s + 1, fun t ht _ => E.inited_mono ht p hin⟩
    · exact ⟨0, fun _ _ hc => (hp hc).elim⟩
  choose cutoff hcutoff using hbound
  refine ⟨Finset.univ.sup cutoff, fun t ht p hp => ?_⟩
  exact hcutoff p t ((Finset.le_sup (f := cutoff) (Finset.mem_univ p)).trans ht) hp

/-- Because `(known, stopped)` is componentwise monotone with finite bounded
rank `≤ 2 * n`, every actor's knowledge pair eventually stabilizes permanently. -/
lemma eventually_pair_stable (E : Execution n V) :
    ∃ T, ∀ t ≥ T, ∀ p, (E.state t p).pair = (E.state T p).pair := by
  classical
  have hbound : ∀ p : Fin n,
      ∃ T, ∀ t ≥ T, (E.state t p).pair.rank = (E.state T p).pair.rank := by
    intro p
    exact eventually_const_of_mono_bounded
      (f := fun t => (E.state t p).pair.rank)
      (B := (Finset.univ : Finset (Fin n)).card + (Finset.univ : Finset (Fin n)).card)
      (fun hst => InfoPair.rank_le_of_le (E.pair_mono hst p))
      (fun t => (E.state t p).pair.rank_le_bound)
  choose cutoff hcutoff using hbound
  let T := Finset.univ.sup cutoff
  refine ⟨T, fun t ht p => ?_⟩
  have hcp : cutoff p ≤ T := Finset.le_sup (f := cutoff) (Finset.mem_univ p)
  have hrT : (E.state T p).pair.rank = (E.state (cutoff p) p).pair.rank :=
    hcutoff p T hcp
  have hrt : (E.state t p).pair.rank = (E.state (cutoff p) p).pair.rank :=
    hcutoff p t (le_trans hcp ht)
  exact (InfoPair.eq_of_le_of_rank_eq (E.pair_mono ht p) (hrT.trans hrt.symm)).symm

/-- **Wait-free termination**: in any fair execution where every correct port
is initialized, every correct port eventually decides (with no bound on crashes
or asynchronous message delay). -/
def WaitFreeTermination (E : Execution n V) : Prop :=
  ∀ i, E.Correct i → ∃ t v, (E.state t i).decided = some v

theorem wait_free_termination (E : Execution n V)
    (hfair : E.Fair) (hinitAll : E.AllCorrectInitialized) :
    E.WaitFreeTermination := by
  classical
  obtain ⟨T_crash, hcrash⟩ := E.eventually_alive_iff_correct
  obtain ⟨T_init, hinit⟩ := E.eventually_all_correct_inited hinitAll
  obtain ⟨T_noinf, hnoinf⟩ := E.eventually_no_informStopped
  obtain ⟨T_pair, hpair⟩ := E.eventually_pair_stable
  let T_stab := max (max T_crash T_init) (max T_noinf T_pair)
  have hT_init : T_init ≤ T_stab := le_trans (le_max_right _ _) (le_max_left _ _)
  have hT_noinf : T_noinf ≤ T_stab := le_trans (le_max_left _ _) (le_max_right _ _)
  have hT_pair : T_pair ≤ T_stab := le_trans (le_max_right _ _) (le_max_right _ _)
  -- Properties holding throughout the stable suffix `t ≥ T_stab`:
  have hinit_stab : ∀ t ≥ T_stab, ∀ p, E.Correct p → (E.state t p).inited = true :=
    fun t ht p hp => hinit t (le_trans hT_init ht) p hp
  have hnoinf_stab : ∀ t ≥ T_stab, ∀ i j, E.act t ≠ Action.informStopped i j :=
    fun t ht i j => hnoinf t (le_trans hT_noinf ht) i j
  have hpair_stab : ∀ t ≥ T_stab, ∀ p, (E.state t p).pair = (E.state T_stab p).pair := by
    intro t ht p
    have h1 := hpair t (le_trans hT_pair ht) p
    have h2 := hpair T_stab hT_pair p
    exact h1.trans h2.symm
  -- (1) In the stable suffix, `ratified` never shrinks at any correct actor.
  have hrat_step : ∀ t ≥ T_stab, ∀ i, E.Correct i →
      (E.state t i).ratified ⊆ (E.state (t + 1) i).ratified := by
    intro t ht i hi
    have hstep := E.step t
    cases hact : E.act t with
    | init k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hnotInit, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        have hin := hinit_stab t ht i hi
        rw [hin] at hnotInit
        exact Bool.noConfusion hnotInit
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | informStopped k l =>
      exact (hnoinf_stab t ht k l hact).elim
    | broadcast k m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
    | receive k j sendTime m =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik
        simp only [setProc_self]
        have hpeq : (recvUpdate i j m (E.state t i)).pair = (E.state t i).pair := by
          have h1 := hpair_stab (t + 1) (by omega) i
          have h2 := hpair_stab t ht i
          have hnext : (E.state (t + 1) i).pair = (E.state t i).pair := h1.trans h2.symm
          rwa [hs', setProc_self] at hnext
        exact recvUpdate_ratified_subset_of_pair_eq hpeq
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | decide k =>
      rw [hact] at hstep; rcases hstep with ⟨_, _, _, _, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact Finset.Subset.rfl
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | stop k =>
      rw [hact] at hstep; rcases hstep with ⟨_, hs'⟩; rw [hs']
      by_cases hik : i = k
      · subst hik; simp only [setProc_self]; exact Finset.Subset.rfl
      · simp only [setProc_ne _ hik]; exact Finset.Subset.rfl
    | stutter =>
      rw [hact] at hstep; rw [hstep]
  have hrat_mono : ∀ {s t : ℕ}, T_stab ≤ s → s ≤ t → ∀ i, E.Correct i →
      (E.state s i).ratified ⊆ (E.state t i).ratified := by
    intro s t hTs hst i hi
    induction hst with
    | refl => exact Finset.Subset.rfl
    | step hle ih => exact ih.trans (hrat_step _ (le_trans hTs hle) i hi)
  -- (2) Mutual broadcast and reliable delivery imply all correct peers share
  -- the exact same stable `(known, stopped)` pair.
  have hpair_le_peer : ∀ i j, E.Correct i → E.Correct j →
      (E.state T_stab j).pair ≤ (E.state T_stab i).pair := by
    intro i j hi hj
    have hena_j : ∀ t ≥ T_stab, (E.state t j).alive = true ∧ (E.state t j).inited = true :=
      fun t ht => ⟨hj t, hinit_stab t ht j hj⟩
    obtain ⟨s, hs_ge, hbs⟩ := hfair.broadcast j T_stab hena_j
    have hms : (E.state s j).pair = (E.state T_stab j).pair := hpair_stab s hs_ge j
    rw [hms] at hbs
    obtain ⟨t, hts, hrecv⟩ := hfair.reliable_delivery s j (E.state T_stab j).pair hbs i hi
    have ht_ge : T_stab ≤ t := le_trans hs_ge (Nat.le_of_lt hts)
    have hstep := E.step t; rw [hrecv] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hj_not_stop : j ∉ (E.state t i).stopped := by
      intro hmem
      have hdead := E.stopped_sound t i j hmem
      have halive := hj t
      rw [hdead] at halive
      exact Bool.noConfusion halive
    have hle := le_recvUpdate_pair (i := i) (m := (E.state T_stab j).pair) hj_not_stop
    have hnext_eq : (recvUpdate i j (E.state T_stab j).pair (E.state t i)).pair =
        (E.state T_stab i).pair := by
      have h1 := hpair_stab (t + 1) (by omega) i
      rwa [hs', setProc_self] at h1
    rwa [hnext_eq] at hle
  have hpair_eq_peer : ∀ i j, E.Correct i → E.Correct j →
      (E.state T_stab j).pair = (E.state T_stab i).pair :=
    fun i j hi hj => InfoPair.le_antisymm (hpair_le_peer i j hi hj) (hpair_le_peer j i hj hi)
  -- (3) Every failed port is already in every correct port's `stopped` set by `T_stab`.
  have hfailed_stopped : ∀ i j, E.Correct i → ¬ E.Correct j →
      ∀ t ≥ T_stab, j ∈ (E.state t i).stopped := by
    intro i j hi hj t ht
    obtain ⟨s, hs⟩ := hfair.detector_completeness j hj i hi
    have hs_lt : s < T_stab := by
      by_cases hlt : s < T_stab
      · exact hlt
      · exact (hnoinf_stab s (by omega) i j hs).elim
    have hstep := E.step s; rw [hs] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hmem : j ∈ (E.state (s + 1) i).stopped := by
      rw [hs', setProc_self]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    exact E.stopped_mono (by omega : s + 1 ≤ t) i hmem
  -- (4) Every correct peer `j` eventually enters and stays in every correct port `i`'s `ratified`.
  have hcorrect_ratified : ∀ i j, E.Correct i → E.Correct j →
      ∃ u ≥ T_stab, ∀ t ≥ u, j ∈ (E.state t i).ratified := by
    intro i j hi hj
    have hena_j : ∀ t ≥ T_stab, (E.state t j).alive = true ∧ (E.state t j).inited = true :=
      fun t ht => ⟨hj t, hinit_stab t ht j hj⟩
    obtain ⟨s, hs_ge, hbs⟩ := hfair.broadcast j T_stab hena_j
    have hms : (E.state s j).pair = (E.state T_stab j).pair := hpair_stab s hs_ge j
    rw [hms] at hbs
    obtain ⟨t, hts, hrecv⟩ := hfair.reliable_delivery s j (E.state T_stab j).pair hbs i hi
    have ht_ge : T_stab ≤ t := le_trans hs_ge (Nat.le_of_lt hts)
    have hstep := E.step t; rw [hrecv] at hstep
    rcases hstep with ⟨_, _, _, hs'⟩
    have hj_not_stop : j ∉ (E.state t i).stopped := by
      intro hmem
      have hdead := E.stopped_sound t i j hmem
      have halive := hj t
      rw [hdead] at halive
      exact Bool.noConfusion halive
    have hmeq : (E.state T_stab j).pair = (E.state t i).pair :=
      (hpair_eq_peer i j hi hj).trans (hpair_stab t ht_ge i).symm
    have hmem : j ∈ (E.state (t + 1) i).ratified := by
      rw [hs', setProc_self, recvUpdate_of_eq hj_not_stop hmeq]
      exact Finset.mem_insert.mpr (Or.inl rfl)
    refine ⟨t + 1, by omega, fun u hu => ?_⟩
    exact hrat_mono (by omega) hu i hi hmem
  -- (5) Combine across all `j : Fin n` to obtain permanent full coverage for `i`,
  -- then apply weak fairness of `decide`.
  intro i hi
  have hcov_each : ∀ j : Fin n,
      ∃ u ≥ T_stab, ∀ t ≥ u, j ∈ (E.state t i).stopped ∪ (E.state t i).ratified := by
    intro j
    by_cases hj : E.Correct j
    · obtain ⟨u, hu_ge, hu⟩ := hcorrect_ratified i j hi hj
      exact ⟨u, hu_ge, fun t ht => Finset.mem_union.mpr (Or.inr (hu t ht))⟩
    · exact ⟨T_stab, le_refl _, fun t ht =>
        Finset.mem_union.mpr (Or.inl (hfailed_stopped i j hi hj t ht))⟩
  choose rtime hrtime using hcov_each
  let T_cov := max T_stab (Finset.univ.sup rtime)
  have hTcov_ge : T_stab ≤ T_cov := le_max_left _ _
  have hcov : ∀ t ≥ T_cov, (E.state t i).stopped ∪ (E.state t i).ratified = Finset.univ := by
    intro t ht
    refine Finset.ext fun j => ⟨fun _ => Finset.mem_univ j, fun _ => ?_⟩
    have hj_le : rtime j ≤ t :=
      le_trans (le_trans (Finset.le_sup (f := rtime) (Finset.mem_univ j)) (le_max_right _ _)) ht
    exact (hrtime j).2 t hj_le
  exact Classical.byContradiction fun hno => by
    have hnone : ∀ t, (E.state t i).decided = none := by
      intro t
      cases hd : (E.state t i).decided with
      | none => rfl
      | some v => exact (hno ⟨t, v, hd⟩).elim
    have hena : ∀ t ≥ T_cov, DecideEnabled (E.state t i) := by
      intro t ht
      have hts : T_stab ≤ t := le_trans hTcov_ge ht
      refine ⟨hi t, hnone t, ?_, hcov t ht⟩
      exact ⟨i, E.inited_imp_self_known (hinit_stab t hts i hi)⟩
    obtain ⟨t, _, hdec⟩ := hfair.decide_weak_fairness i T_cov hena
    have hstep := E.step t; rw [hdec] at hstep
    rcases hstep with ⟨_, _, hne, _, hs'⟩
    have hsome : (E.state (t + 1) i).decided =
        some (E.input (leastMem (E.state t i).known hne)) := by
      rw [hs', setProc_self]
    rw [hnone (t + 1)] at hsome
    contradiction

/-! ## Combined Theorems (Lynch 1996, Theorem 21.8) -/

/-- Unconditional safety of `PerfectFDAgreement`: holds for every execution
regardless of fairness or which ports are initialized. -/
theorem perfectFDAgreement_safety (E : Execution n V) :
    E.Validity ∧
    E.UnanimousValidity ∧
    E.DecisionIntegrity ∧
    E.UniformAgreement ∧
    E.detectorHistory.StrongAccuracy :=
  ⟨E.validity, E.unanimous_validity, E.decision_integrity,
   E.uniform_agreement, E.detectorHistory_strongAccuracy⟩

/-- **Lynch (1996), Theorem 21.8**: `PerfectFDAgreement` solves uniform
wait-free consensus in the asynchronous crash-stop model with a perfect failure
detector `P` for any finite `Fin n` actors and any value type `V`. -/
theorem theorem_21_8 (E : Execution n V)
    (hfair : E.Fair) (hinit : E.AllCorrectInitialized) :
    E.Validity ∧
    E.UnanimousValidity ∧
    E.DecisionIntegrity ∧
    E.UniformAgreement ∧
    E.WaitFreeTermination ∧
    E.detectorHistory.StrongCompleteness ∧ E.detectorHistory.StrongAccuracy :=
  ⟨E.validity, E.unanimous_validity, E.decision_integrity,
   E.uniform_agreement, E.wait_free_termination hfair hinit,
   E.detectorHistory_perfect hfair⟩

end Execution

end DistributedAlgorithms.IOA.AsyncPerfectFailureDetector
