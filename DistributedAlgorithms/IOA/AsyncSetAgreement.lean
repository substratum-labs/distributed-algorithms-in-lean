import Mathlib.Data.Finset.Max
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree

/-!
# Asynchronous k-set agreement

Lynch, *Distributed Algorithms*, §21.5. Each process broadcasts its input
on its first step and waits for a quorum of input announcements. Announcements
are authenticated by their source and each destination counts each source once.
-/

namespace DistributedAlgorithms.IOA.AsyncSetAgreement

open SharedMemory.ReadWriteWaitFree

variable {n f : Nat}

/-- Each actor's first step sends its input to all peers. Each ordered pair
has one announcement, whose arrival may be arbitrarily late. An actor that
stops before its first step sends nothing. -/
structure Execution (n : Nat) where
  actor : Schedule n
  arrival : Fin n → Fin n → Option Nat
  afterSend : ∀ {p q t}, arrival p q = some t →
    actor t = q ∧ ∃ s < t, actor s = p
  reliable : ∀ p q, (∃ s, actor s = p) → Cofinal actor q →
    ∃ t, arrival p q = some t

/-- The receiver knows its own input immediately and learns other inputs
when their announcement arrives. -/
def heard (e : Execution n) (q : Fin n) (t : Nat) : Finset (Fin n) :=
  Finset.univ.filter fun p => p = q ∨ ∃ s < t, e.arrival p q = some s

theorem mem_heard_of_arrival (e : Execution n) {p q : Fin n} {t s : Nat}
    (h : e.arrival p q = some s) (hst : s < t) : p ∈ heard e q t := by
  simp [heard, h, hst]

theorem heard_mono (e : Execution n) (q : Fin n) {s t : Nat} (h : s ≤ t) :
    heard e q s ⊆ heard e q t := by
  intro p hp
  simp only [heard, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  rcases hp with heq | ⟨a, ha, harrival⟩
  · exact Or.inl heq
  · exact Or.inr ⟨a, ha.trans_le h, harrival⟩

/-- A decision is enabled at a step of the receiver once it knows
at least `n - f` distinct inputs. -/
def Ready (e : Execution n) (f : Nat) (q : Fin n) (t : Nat) : Prop :=
  e.actor t = q ∧ n - f ≤ (heard e q t).card

variable {V : Type} [LinearOrder V]

/-- Decide only at the first enabled step, selecting the least known input. -/
def Decides (e : Execution n) (f : Nat) (inputs : Fin n → V)
    (q : Fin n) (t : Nat) (v : V) : Prop :=
  Ready e f q t ∧ (∀ s < t, ¬ Ready e f q s) ∧
    (∃ p ∈ heard e q t, inputs p = v) ∧
    ∀ p ∈ heard e q t, v ≤ inputs p

theorem decision_valid {e : Execution n} {inputs : Fin n → V}
    {q : Fin n} {t : Nat} {v : V} (h : Decides e f inputs q t v) :
    ∃ p ∈ heard e q t, inputs p = v :=
  h.2.2.1

theorem decision_integrity {e : Execution n} {inputs : Fin n → V}
    {q : Fin n} {s t : Nat} {v w : V}
    (hv : Decides e f inputs q s v) (hw : Decides e f inputs q t w) :
    s = t ∧ v = w := by
  have hst : s = t := by
    rcases lt_trichotomy s t with h | h | h
    · exact (hw.2.1 s h hv.1).elim
    · exact h
    · exact (hv.2.1 t h hw.1).elim
  subst t
  obtain ⟨p, hp, rfl⟩ := hv.2.2.1
  obtain ⟨q', hq', rfl⟩ := hw.2.2.1
  exact ⟨rfl, le_antisymm (hv.2.2.2 _ hq') (hw.2.2.2 _ hp)⟩

/-- Any set of decisions, including those by actors that later stop,
is confined to the first `f + 1` input ranks. -/
theorem decision_cardinality (e : Execution n) (inputs : Fin n → V)
    (values : Finset V) (actual : ∀ v ∈ values, ∃ q t, Decides e f inputs q t v) :
    values.card ≤ f + 1 := by
  by_contra! hlarge
  have hne : values.Nonempty := Finset.card_pos.mp (by omega)
  let v := values.max' hne
  obtain ⟨q, t, hd⟩ := actual v (Finset.max'_mem _ _)
  let earlier := values.erase v
  have inclusion : earlier ⊆ ((Finset.univ : Finset (Fin n)) \ heard e q t).image inputs := by
    intro w hw
    have different := (Finset.mem_erase.mp hw).1
    have member := (Finset.mem_erase.mp hw).2
    have less : w < v := lt_of_le_of_ne (Finset.le_max' values w member) different
    obtain ⟨a, s, ha⟩ := actual w member
    obtain ⟨p, _, rfl⟩ := decision_valid ha
    refine Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    exact fun hp => (not_le_of_gt less) (hd.2.2.2 p hp)
  have hcard := (Finset.card_le_card inclusion).trans Finset.card_image_le
  have hdiff := Finset.card_sdiff_add_card_eq_card
    (show heard e q t ⊆ (Finset.univ : Finset (Fin n)) from Finset.subset_univ _)
  have hready := hd.1.2
  have hearlier : earlier.card = values.card - 1 :=
    Finset.card_erase_of_mem (Finset.max'_mem _ _)
  simp only [Finset.card_univ, Fintype.card_fin] at hdiff
  omega

/-- With at most `f` noncofinal actors, a correct receiver eventually
takes a step after receiving the input of every correct actor. -/
theorem eventually_ready (e : Execution n) (q : Fin n)
    (stopped : Finset (Fin n)) (budget : stopped.card ≤ f)
    (live : ∀ p ∉ stopped, Cofinal e.actor p) (hq : Cofinal e.actor q) :
    ∃ t, Ready e f q t := by
  classical
  let correct := (Finset.univ : Finset (Fin n)) \ stopped
  have delivery (p : Fin n) (hp : p ∈ correct) : ∃ s, e.arrival p q = some s := by
    have h := live p (Finset.mem_sdiff.mp hp).2
    obtain ⟨s, _, hs⟩ := h 0
    exact e.reliable p q ⟨s, hs⟩ hq
  let time (p : Fin n) := if hp : p ∈ correct then (delivery p hp).choose else 0
  obtain ⟨t, ht, hactor⟩ := hq (correct.sup time + 1)
  refine ⟨t, hactor, ?_⟩
  have subset : correct ⊆ heard e q t := by
    intro p hp
    have htime : e.arrival p q = some (time p) := by
      simpa [time, hp] using (delivery p hp).choose_spec
    have bound : time p ≤ correct.sup time := Finset.le_sup hp
    exact mem_heard_of_arrival e htime (by omega)
  have hsize := Finset.card_sdiff_add_card_eq_card
    (show stopped ⊆ (Finset.univ : Finset (Fin n)) from Finset.subset_univ _)
  change correct.card + stopped.card = _ at hsize
  simp only [Finset.card_univ, Fintype.card_fin] at hsize
  exact (show n - f ≤ correct.card by omega).trans (Finset.card_le_card subset)

/-- Every correct receiver makes its one decision. The bound on the
number of distinct decisions is independent of the termination argument. -/
theorem decision_termination (e : Execution n) (inputs : Fin n → V) (q : Fin n)
    (stopped : Finset (Fin n)) (budget : stopped.card ≤ f)
    (live : ∀ p ∉ stopped, Cofinal e.actor p) (hq : Cofinal e.actor q) :
    ∃ t v, Decides e f inputs q t v := by
  classical
  have existsStep := eventually_ready e q stopped budget live hq
  let t := Nat.find existsStep
  have hself : q ∈ heard e q t := by simp [heard]
  let known := (heard e q t).image inputs
  have hn : known.Nonempty := ⟨inputs q, Finset.mem_image_of_mem _ hself⟩
  refine ⟨t, known.min' hn, Nat.find_spec existsStep,
    (fun s hs => Nat.find_min existsStep hs), ?_, ?_⟩
  · exact Finset.mem_image.mp (Finset.min'_mem _ _)
  · intro p hp
    exact Finset.min'_le known _ (Finset.mem_image_of_mem _ hp)

/-- The minimum-announcement protocol solves uniform `k`-set agreement
when the crash bound is strictly less than `k`. -/
theorem min_announcement_solves {k : Nat} (resilience : f < k)
    (e : Execution n) (inputs : Fin n → V) :
    (∀ q t v, Decides e f inputs q t v → ∃ p, inputs p = v) ∧
    (∀ values : Finset V, (∀ v ∈ values, ∃ q t, Decides e f inputs q t v) →
      values.card ≤ k) ∧
    (∀ stopped : Finset (Fin n), stopped.card ≤ f →
      (∀ p ∉ stopped, Cofinal e.actor p) →
      ∀ q, Cofinal e.actor q → ∃ t v, Decides e f inputs q t v) := by
  refine ⟨?_, ?_, fun stopped budget live q => decision_termination e inputs q stopped budget live⟩
  · intro q t v h
    obtain ⟨p, _, hp⟩ := decision_valid h
    exact ⟨p, hp⟩
  · intro values actual
    exact (decision_cardinality e inputs values actual).trans resilience

end DistributedAlgorithms.IOA.AsyncSetAgreement
