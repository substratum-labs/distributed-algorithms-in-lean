import Mathlib.Data.Finset.Card

/-!
# Weakly Synchronous Schedules and Canonical Finite Compression

This module implements the finite weakly synchronous block-schedule execution kernel and
canonical right-to-left compression for Theorem 12.13 (impossibility of wait-free `k`-set
agreement), following:

* Michael Saks and Fotios Zaharoglou,
  *Wait-Free k-Set Agreement is Impossible: The Topology of Public Knowledge*,
  SIAM J. Comput. 29(5):1449–1483 (2000), §§2.3, 2.6, and 2.7
  (`https://courses.csail.mit.edu/6.852/08/papers/SaksZaharoglu.pdf`).

## Model (Saks–Zaharoglou §§2.3, 2.6)

* Actors are `Fin n` for arbitrary `n : Nat`.
* A round block (`Block n`) is a nonempty finite set of active actors.
* In a deterministic protocol (`Protocol n Local Msg Dec`), each active actor `i ∈ B`
  first appends an entry `P.write i (c.state i)`—depending solely on its own private
  state—to its own append-only public history `c.record i`.
* After all appends in `B` complete, every active actor `i ∈ B` simultaneously reads the
  entire post-write public record of all owners and transitions locally via
  `P.transition i (c.state i) r'`. Inactive actors (`i ∉ B`) leave both their public
  history and local state unchanged.
* Decisions are tagged values (`Entry.decide d`) published directly in the public records.
  Consequently, delaying a hidden actor's final read can change its unobserved post-read
  private state while preserving every owner's entire public record and all published
  decisions.

## Scope

This module stays strictly bounded to the finite compression kernel and its execution
effects, plus a minimal infinite-schedule prefix interface at the end. It does not build
the weighted bounded-prefix flag complex or assume any topological/parity (`FaceChains`)
conclusion.
-/

universe u v w

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

/-! ## Elementary `Finset` Helpers -/

section Helpers

private lemma disjoint_iff_inter_empty {α : Type*} [DecidableEq α] {s t : Finset α} :
    Disjoint s t ↔ s ∩ t = ∅ := by
  rw [Finset.disjoint_left, Finset.ext_iff]
  constructor
  · intro h a
    constructor
    · intro ha
      rcases Finset.mem_inter.1 ha with ⟨has, hat⟩
      exact absurd hat (h has)
    · intro ha
      simp at ha
  · intro h a has hat
    have ha : a ∈ (∅ : Finset α) := (h a).1 (Finset.mem_inter.2 ⟨has, hat⟩)
    simp at ha

private lemma disjoint_union_right_left {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : Disjoint s (t ∪ u)) : Disjoint s t := by
  rw [Finset.disjoint_left]
  intro a has hat
  exact Finset.disjoint_left.1 h has (Finset.mem_union.2 (Or.inl hat))

private lemma disjoint_union_right_right {α : Type*} [DecidableEq α] {s t u : Finset α}
    (h : Disjoint s (t ∪ u)) : Disjoint s u := by
  rw [Finset.disjoint_left]
  intro a has hau
  exact Finset.disjoint_left.1 h has (Finset.mem_union.2 (Or.inr hau))

end Helpers

/-! ## Blocks, Finite Block Schedules, and Protocols -/

/-- A round block in the weakly synchronous model: a nonempty finite set of active
actors. -/
@[ext]
structure Block (n : Nat) where
  actors : Finset (Fin n)
  nonempty : actors.Nonempty

instance {n : Nat} : DecidableEq (Block n) := fun B D =>
  decidable_of_iff (B.actors = D.actors) Block.ext_iff.symm

/-- Merge two round blocks by taking the union of their active actor sets. -/
def Block.union {n : Nat} (B D : Block n) : Block n where
  actors := B.actors ∪ D.actors
  nonempty := by
    rcases B.nonempty with ⟨i, hi⟩
    exact ⟨i, Finset.mem_union.2 (Or.inl hi)⟩

/-- A finite weakly synchronous schedule is a finite list of nonempty round blocks. -/
abbrev BlockSchedule (n : Nat) := List (Block n)

/-- The set of actors scheduled at least once in a finite block schedule. -/
def activeActors {n : Nat} : BlockSchedule n → Finset (Fin n)
  | [] => ∅
  | B :: σ => B.actors ∪ activeActors σ

/-- The weight of a finite block schedule: the sum of block cardinalities. -/
def weight {n : Nat} : BlockSchedule n → Nat
  | [] => 0
  | B :: σ => B.actors.card + weight σ

section ScheduleBasics

variable {n : Nat}

@[simp] theorem activeActors_nil : activeActors ([] : BlockSchedule n) = ∅ := rfl

@[simp] theorem activeActors_cons (B : Block n) (σ : BlockSchedule n) :
    activeActors (B :: σ) = B.actors ∪ activeActors σ := rfl

theorem activeActors_singleton (B : Block n) : activeActors [B] = B.actors :=
  Finset.union_empty B.actors

theorem activeActors_append (ρ τ : BlockSchedule n) :
    activeActors (ρ ++ τ) = activeActors ρ ∪ activeActors τ := by
  induction ρ with
  | nil => simp [activeActors]
  | cons B ρ ih => simp [activeActors, ih, Finset.union_assoc]

theorem mem_activeActors_iff {σ : BlockSchedule n} {i : Fin n} :
    i ∈ activeActors σ ↔ ∃ B ∈ σ, i ∈ B.actors := by
  induction σ with
  | nil => simp [activeActors]
  | cons B σ ih =>
      constructor
      · intro h
        rcases Finset.mem_union.1 h with hB | hσ
        · exact ⟨B, List.mem_cons.2 (Or.inl rfl), hB⟩
        · rcases ih.1 hσ with ⟨E, hE, hiE⟩
          exact ⟨E, List.mem_cons.2 (Or.inr hE), hiE⟩
      · rintro ⟨E, hE, hiE⟩
        rcases List.mem_cons.1 hE with rfl | hE'
        · exact Finset.mem_union.2 (Or.inl hiE)
        · exact Finset.mem_union.2 (Or.inr (ih.2 ⟨E, hE', hiE⟩))

theorem disjoint_activeActors_nil (S : Finset (Fin n)) :
    Disjoint S (activeActors ([] : BlockSchedule n)) := by
  rw [Finset.disjoint_left]
  intro _ _ h
  simp at h

theorem disjoint_activeActors_iff {S : Finset (Fin n)} {σ : BlockSchedule n} :
    Disjoint S (activeActors σ) ↔ ∀ B ∈ σ, Disjoint S B.actors := by
  constructor
  · intro h B hB
    rw [Finset.disjoint_left]
    intro i hiS hiB
    exact Finset.disjoint_left.1 h hiS (mem_activeActors_iff.2 ⟨B, hB, hiB⟩)
  · intro h
    rw [Finset.disjoint_left]
    intro i hiS hiσ
    rcases mem_activeActors_iff.1 hiσ with ⟨B, hB, hiB⟩
    exact Finset.disjoint_left.1 (h B hB) hiS hiB

@[simp] theorem weight_nil : weight ([] : BlockSchedule n) = 0 := rfl

@[simp] theorem weight_cons (B : Block n) (σ : BlockSchedule n) :
    weight (B :: σ) = B.actors.card + weight σ := rfl

theorem weight_singleton (B : Block n) : weight [B] = B.actors.card :=
  Nat.add_zero _

theorem weight_append (ρ τ : BlockSchedule n) :
    weight (ρ ++ τ) = weight ρ + weight τ := by
  induction ρ with
  | nil => simp [weight]
  | cons B ρ ih => simp [weight, ih, Nat.add_assoc]

theorem length_le_weight (σ : BlockSchedule n) : σ.length ≤ weight σ := by
  induction σ with
  | nil => simp [weight]
  | cons B σ ih =>
      have hpos : 0 < B.actors.card := B.nonempty.card_pos
      simp only [List.length_cons, weight]
      omega

end ScheduleBasics

/-! ## Tagged Public Records, Deterministic Protocols, and Execution -/

/-- A tagged entry appended to an owner's public record: either a protocol message or
a published decision value. -/
inductive Entry (Msg : Type v) (Dec : Type w) where
  | msg (m : Msg)
  | decide (d : Dec)
  deriving DecidableEq

/-- Extract the decision payload from a tagged public entry, if any. -/
def Entry.toDecision? {Msg : Type v} {Dec : Type w} : Entry Msg Dec → Option Dec
  | .msg _ => none
  | .decide d => some d

/-- The public record of all owners: each actor `i : Fin n` owns an append-only list of
tagged entries. -/
abbrev Record (n : Nat) (Msg : Type v) (Dec : Type w) := Fin n → List (Entry Msg Dec)

/-- The sequence of decision values published by owner `i` in public record `r`. -/
def publishedDecisions {n : Nat} {Msg : Type v} {Dec : Type w}
    (r : Record n Msg Dec) (i : Fin n) : List Dec :=
  (r i).filterMap Entry.toDecision?

/-- `hasDecided r i d` holds when decision `d` is published in owner `i`'s public record. -/
def hasDecided {n : Nat} {Msg : Type v} {Dec : Type w}
    (r : Record n Msg Dec) (i : Fin n) (d : Dec) : Prop :=
  Entry.decide d ∈ r i

/-- Pointwise list-prefix ordering on public records. -/
def RecordPrefix {n : Nat} {Msg : Type v} {Dec : Type w}
    (r₁ r₂ : Record n Msg Dec) : Prop :=
  ∀ i : Fin n, List.IsPrefix (r₁ i) (r₂ i)

section RecordPrefixLemmas

variable {n : Nat} {Msg : Type v} {Dec : Type w}

theorem RecordPrefix.refl (r : Record n Msg Dec) : RecordPrefix r r :=
  fun i => ⟨[], List.append_nil (r i)⟩

theorem RecordPrefix.trans {r₁ r₂ r₃ : Record n Msg Dec}
    (h₁₂ : RecordPrefix r₁ r₂) (h₂₃ : RecordPrefix r₂ r₃) : RecordPrefix r₁ r₃ := by
  intro i
  rcases h₁₂ i with ⟨t₁, ht₁⟩
  rcases h₂₃ i with ⟨t₂, ht₂⟩
  exact ⟨t₁ ++ t₂, by rw [← List.append_assoc, ht₁, ht₂]⟩

theorem RecordPrefix.publishedDecisions {r₁ r₂ : Record n Msg Dec}
    (h : RecordPrefix r₁ r₂) (i : Fin n) :
    List.IsPrefix (publishedDecisions r₁ i) (publishedDecisions r₂ i) := by
  rcases h i with ⟨t, ht⟩
  refine ⟨t.filterMap Entry.toDecision?, ?_⟩
  change (r₁ i).filterMap Entry.toDecision? ++ t.filterMap Entry.toDecision? =
    (r₂ i).filterMap Entry.toDecision?
  rw [← List.filterMap_append, ht]

theorem RecordPrefix.hasDecided {r₁ r₂ : Record n Msg Dec}
    (h : RecordPrefix r₁ r₂) {i : Fin n} {d : Dec}
    (hd : hasDecided r₁ i d) : hasDecided r₂ i d := by
  rcases h i with ⟨t, ht⟩
  change Entry.decide d ∈ r₂ i
  rw [← ht]
  exact List.mem_append.2 (Or.inl hd)

end RecordPrefixLemmas

/-- A deterministic protocol in the Saks–Zaharoglou weakly synchronous model:
* `write i s` is the tagged value appended by actor `i` to its own history, depending
  solely on `i` and its current private local state `s`.
* `transition i s r'` is actor `i`'s next local state after simultaneously reading the
  post-write public record `r'` of all owners. -/
structure Protocol (n : Nat) (Local : Type u) (Msg : Type v) (Dec : Type w) where
  write : Fin n → Local → Entry Msg Dec
  transition : Fin n → Local → Record n Msg Dec → Local

/-- A system configuration: each actor's private local state together with all owners'
public histories. -/
structure Config (n : Nat) (Local : Type u) (Msg : Type v) (Dec : Type w) where
  state : Fin n → Local
  record : Record n Msg Dec

/-- Initial configuration with given local states and empty public records. -/
def Config.init {n : Nat} {Local : Type u} {Msg : Type v} {Dec : Type w}
    (s₀ : Fin n → Local) : Config n Local Msg Dec where
  state := s₀
  record := fun _ => []

section Execution

variable {n : Nat} {Local : Type u} {Msg : Type v} {Dec : Type w}

/-- The write sub-phase of round block `B`: every active actor `i ∈ B` appends
`P.write i (c.state i)` to its own public record; inactive actors leave their records
unchanged. -/
def writePhase (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) : Record n Msg Dec :=
  fun i =>
    if i ∈ B.actors then
      c.record i ++ [P.write i (c.state i)]
    else
      c.record i

/-- Execute one round block `B`: all active actors append simultaneously via `writePhase`,
then all active actors simultaneously read the resulting public record and transition
locally; inactive actors keep both their local state and public record unchanged. -/
def step (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) : Config n Local Msg Dec :=
  let r' := writePhase P c B
  { state := fun i =>
      if i ∈ B.actors then
        P.transition i (c.state i) r'
      else
        c.state i
    record := r' }

/-- Finite list runner for a block schedule. -/
def run (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec) :
    BlockSchedule n → Config n Local Msg Dec
  | [] => c
  | B :: σ => run P (step P c B) σ

theorem step_record (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) : (step P c B).record = writePhase P c B := rfl

theorem step_state_of_mem (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∈ B.actors) :
    (step P c B).state i = P.transition i (c.state i) (writePhase P c B) := by
  simp only [step, ite_eq_left hi]

theorem step_state_of_not_mem (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∉ B.actors) :
    (step P c B).state i = c.state i := by
  simp only [step, ite_eq_right hi]

theorem step_record_of_mem (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∈ B.actors) :
    (step P c B).record i = c.record i ++ [P.write i (c.state i)] := by
  simp only [step, writePhase, ite_eq_left hi]

theorem step_record_of_not_mem (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∉ B.actors) :
    (step P c B).record i = c.record i := by
  simp only [step, writePhase, ite_eq_right hi]

@[simp] theorem run_nil (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec) :
    run P c [] = c := rfl

@[simp] theorem run_cons (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) (σ : BlockSchedule n) :
    run P c (B :: σ) = run P (step P c B) σ := rfl

theorem run_append (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (ρ τ : BlockSchedule n) :
    run P c (ρ ++ τ) = run P (run P c ρ) τ := by
  induction ρ generalizing c with
  | nil => rfl
  | cons B ρ ih => exact ih (step P c B)

theorem step_record_prefix (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B : Block n) :
    RecordPrefix c.record (step P c B).record := by
  intro i
  by_cases hi : i ∈ B.actors
  · rw [step_record_of_mem P c B hi]
    exact ⟨[P.write i (c.state i)], rfl⟩
  · rw [step_record_of_not_mem P c B hi]

theorem run_record_prefix (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (τ : BlockSchedule n) :
    RecordPrefix c.record (run P c τ).record := by
  induction τ generalizing c with
  | nil => exact RecordPrefix.refl c.record
  | cons B τ ih =>
      exact RecordPrefix.trans (step_record_prefix P c B) (ih (step P c B))

/-- An actor that never appears in `τ` keeps both its private state and public record
unchanged across `τ`. -/
theorem run_inactive_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (τ : BlockSchedule n) {i : Fin n}
    (hi : i ∉ activeActors τ) :
    (run P c τ).state i = c.state i ∧ (run P c τ).record i = c.record i := by
  induction τ generalizing c with
  | nil => exact ⟨rfl, rfl⟩
  | cons B τ ih =>
      have hiB : i ∉ B.actors := fun h => hi (Finset.mem_union.2 (Or.inl h))
      have hiτ : i ∉ activeActors τ := fun h => hi (Finset.mem_union.2 (Or.inr h))
      rcases ih (step P c B) hiτ with ⟨hs, hr⟩
      rw [step_state_of_not_mem P c B hiB] at hs
      rw [step_record_of_not_mem P c B hiB] at hr
      exact ⟨hs, hr⟩

/-! ## Locality / Stuttering Lemma -/

/-- Two configurations are aligned outside `S` if they have identical public records for
all owners and identical private local states for every actor outside `S`. -/
def AlignedOutside (S : Finset (Fin n)) (c₁ c₂ : Config n Local Msg Dec) : Prop :=
  c₁.record = c₂.record ∧ ∀ i, i ∉ S → c₁.state i = c₂.state i

/-- Single-step locality: executing a block disjoint from `S` preserves alignment outside
`S`. -/
theorem step_alignedOutside (P : Protocol n Local Msg Dec)
    {S : Finset (Fin n)} {c₁ c₂ : Config n Local Msg Dec} {B : Block n}
    (halign : AlignedOutside S c₁ c₂) (hdisj : Disjoint S B.actors) :
    AlignedOutside S (step P c₁ B) (step P c₂ B) := by
  have hrec : (step P c₁ B).record = (step P c₂ B).record := by
    funext i
    by_cases hiB : i ∈ B.actors
    · have hiS : i ∉ S := Finset.disjoint_right.1 hdisj hiB
      rw [step_record_of_mem P c₁ B hiB, step_record_of_mem P c₂ B hiB,
          halign.1, halign.2 i hiS]
    · rw [step_record_of_not_mem P c₁ B hiB, step_record_of_not_mem P c₂ B hiB, halign.1]
  refine ⟨hrec, fun i hiS => ?_⟩
  by_cases hiB : i ∈ B.actors
  · rw [step_state_of_mem P c₁ B hiB, step_state_of_mem P c₂ B hiB, halign.2 i hiS]
    exact congrArg (P.transition i (c₂.state i)) hrec
  · rw [step_state_of_not_mem P c₁ B hiB, step_state_of_not_mem P c₂ B hiB, halign.2 i hiS]

/-- Multi-step locality/stuttering lemma: two configurations with the same public record
and the same local states outside `S` remain aligned across any continuation disjoint
from `S` (and actors in `S` stutter with unchanged state and record). -/
theorem run_alignedOutside (P : Protocol n Local Msg Dec)
    {S : Finset (Fin n)} {c₁ c₂ : Config n Local Msg Dec} {τ : BlockSchedule n}
    (halign : AlignedOutside S c₁ c₂) (hdisj : Disjoint S (activeActors τ)) :
    AlignedOutside S (run P c₁ τ) (run P c₂ τ) := by
  induction τ generalizing c₁ c₂ with
  | nil => exact halign
  | cons B τ ih =>
      exact ih
        (step_alignedOutside P halign (disjoint_union_right_left hdisj))
        (disjoint_union_right_right hdisj)

theorem run_alignedOutside_record_eq (P : Protocol n Local Msg Dec)
    {S : Finset (Fin n)} {c₁ c₂ : Config n Local Msg Dec} {τ : BlockSchedule n}
    (halign : AlignedOutside S c₁ c₂) (hdisj : Disjoint S (activeActors τ)) :
    (run P c₁ τ).record = (run P c₂ τ).record :=
  (run_alignedOutside P halign hdisj).1

theorem run_alignedOutside_state_eq (P : Protocol n Local Msg Dec)
    {S : Finset (Fin n)} {c₁ c₂ : Config n Local Msg Dec} {τ : BlockSchedule n}
    (halign : AlignedOutside S c₁ c₂) (hdisj : Disjoint S (activeActors τ))
    (i : Fin n) (hi : i ∉ S) :
    (run P c₁ τ).state i = (run P c₂ τ).state i :=
  (run_alignedOutside P halign hdisj).2 i hi

/-! ## Essential Merge Lemma (Saks–Zaharoglou §2.6–2.7) -/

/-- Two-block merge preserves every owner's entire public record when `B` and `D` are
disjoint. -/
theorem step_merge_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n)
    (hBD : Disjoint B.actors D.actors) :
    (step P (step P c B) D).record = (step P c (B.union D)).record := by
  funext i
  by_cases hiD : i ∈ D.actors
  · have hiB : i ∉ B.actors := Finset.disjoint_right.1 hBD hiD
    have hiU : i ∈ (B.union D).actors := Finset.mem_union.2 (Or.inr hiD)
    rw [step_record_of_mem P (step P c B) D hiD,
        step_record_of_not_mem P c B hiB,
        step_state_of_not_mem P c B hiB,
        step_record_of_mem P c (B.union D) hiU]
  · by_cases hiB : i ∈ B.actors
    · have hiU : i ∈ (B.union D).actors := Finset.mem_union.2 (Or.inl hiB)
      rw [step_record_of_not_mem P (step P c B) D hiD,
          step_record_of_mem P c B hiB,
          step_record_of_mem P c (B.union D) hiU]
    · have hiU : i ∉ (B.union D).actors := by
        intro h
        rcases Finset.mem_union.1 h with hB | hD
        · exact hiB hB
        · exact hiD hD
      rw [step_record_of_not_mem P (step P c B) D hiD,
          step_record_of_not_mem P c B hiB,
          step_record_of_not_mem P c (B.union D) hiU]

/-- Two-block merge produces configurations aligned outside `B`: identical public records
for all owners, and identical private states for all actors outside `B`. -/
theorem step_merge_alignedOutside (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n)
    (hBD : Disjoint B.actors D.actors) :
    AlignedOutside B.actors (step P (step P c B) D) (step P c (B.union D)) := by
  have hrec : (step P (step P c B) D).record = (step P c (B.union D)).record :=
    step_merge_record_eq P c B D hBD
  refine ⟨hrec, fun i hiB => ?_⟩
  by_cases hiD : i ∈ D.actors
  · have hiU : i ∈ (B.union D).actors := Finset.mem_union.2 (Or.inr hiD)
    rw [step_state_of_mem P (step P c B) D hiD,
        step_state_of_not_mem P c B hiB,
        step_state_of_mem P c (B.union D) hiU]
    exact congrArg (P.transition i (c.state i)) hrec
  · have hiU : i ∉ (B.union D).actors := by
      intro h
      rcases Finset.mem_union.1 h with hB | hD
      · exact hiB hB
      · exact hiD hD
    rw [step_state_of_not_mem P (step P c B) D hiD,
        step_state_of_not_mem P c B hiB,
        step_state_of_not_mem P c (B.union D) hiU]

/-- Essential merge lemma: for a hidden block `B` followed by `D` and a continuation `τ`
disjoint from `B`, replacing `B, D` by `B ∪ D` preserves every owner's entire public
record and every private state outside `B`. -/
theorem merge_alignedOutside (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n) (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ)) :
    AlignedOutside B.actors (run P c (B :: D :: τ)) (run P c (B.union D :: τ)) :=
  run_alignedOutside P (step_merge_alignedOutside P c B D hBD) hBτ

/-- Essential merge lemma stated directly with per-block disjointness over the suffix. -/
theorem merge_alignedOutside_forall (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n) (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : ∀ E ∈ τ, Disjoint B.actors E.actors) :
    AlignedOutside B.actors (run P c (B :: D :: τ)) (run P c (B.union D :: τ)) :=
  merge_alignedOutside P c B D τ hBD (disjoint_activeActors_iff.2 hBτ)

theorem merge_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n) (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ)) :
    (run P c (B :: D :: τ)).record = (run P c (B.union D :: τ)).record :=
  (merge_alignedOutside P c B D τ hBD hBτ).1

theorem merge_state_eq_outside (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n) (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ))
    (i : Fin n) (hi : i ∉ B.actors) :
    (run P c (B :: D :: τ)).state i = (run P c (B.union D :: τ)).state i :=
  (merge_alignedOutside P c B D τ hBD hBτ).2 i hi

theorem merge_publishedDecisions_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B D : Block n) (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ)) (i : Fin n) :
    publishedDecisions (run P c (B :: D :: τ)).record i =
      publishedDecisions (run P c (B.union D :: τ)).record i := by
  rw [merge_record_eq P c B D τ hBD hBτ]

theorem merge_with_prefix_alignedOutside (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (ρ : BlockSchedule n) (B D : Block n)
    (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ)) :
    AlignedOutside B.actors
      (run P c (ρ ++ B :: D :: τ)) (run P c (ρ ++ B.union D :: τ)) := by
  rw [run_append, run_append]
  exact merge_alignedOutside P (run P c ρ) B D τ hBD hBτ

theorem merge_with_prefix_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (ρ : BlockSchedule n) (B D : Block n)
    (τ : BlockSchedule n)
    (hBD : Disjoint B.actors D.actors)
    (hBτ : Disjoint B.actors (activeActors τ)) :
    (run P c (ρ ++ B :: D :: τ)).record = (run P c (ρ ++ B.union D :: τ)).record :=
  (merge_with_prefix_alignedOutside P c ρ B D τ hBD hBτ).1

/-! ## Finite Quasi-Extension Lemma -/

/-- First-write lemma: if actor `i` is scheduled at least once in `τ`, then `i`'s
initial local state determines its first write in `τ`, so `c.record i ++ [P.write i (c.state i)]`
is a list prefix of `i`'s record after `τ`. -/
theorem first_write_prefix (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (τ : BlockSchedule n) {i : Fin n}
    (hi : i ∈ activeActors τ) :
    List.IsPrefix (c.record i ++ [P.write i (c.state i)]) ((run P c τ).record i) := by
  induction τ generalizing c with
  | nil =>
      simp [activeActors] at hi
  | cons B τ ih =>
      by_cases hiB : i ∈ B.actors
      · have hstep : (step P c B).record i = c.record i ++ [P.write i (c.state i)] :=
          step_record_of_mem P c B hiB
        rw [← hstep]
        exact run_record_prefix P (step P c B) τ i
      · have hiτ : i ∈ activeActors τ := by
          rcases Finset.mem_union.1 hi with hB | hτ
          · exact absurd hB hiB
          · exact hτ
        have h := ih (step P c B) hiτ
        rw [step_record_of_not_mem P c B hiB, step_state_of_not_mem P c B hiB] at h
        exact h

/-- Finite quasi-extension lemma: after a common prefix `ρ`, if an arbitrary suffix `τ`
schedules every actor in `U` at least once, then every owner's public record after
`ρ ++ [U]` is a list prefix of its public record after `ρ ++ τ`. -/
theorem finite_quasi_extension (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (ρ : BlockSchedule n) (U : Block n)
    (τ : BlockSchedule n) (hU : U.actors ⊆ activeActors τ) :
    RecordPrefix (run P c (ρ ++ [U])).record (run P c (ρ ++ τ)).record := by
  rw [run_append, run_append]
  set c₀ := run P c ρ
  intro i
  by_cases hi : i ∈ U.actors
  · change List.IsPrefix ((step P c₀ U).record i) ((run P c₀ τ).record i)
    rw [step_record_of_mem P c₀ U hi]
    exact first_write_prefix P c₀ τ (hU hi)
  · change List.IsPrefix ((step P c₀ U).record i) ((run P c₀ τ).record i)
    rw [step_record_of_not_mem P c₀ U hi]
    exact run_record_prefix P c₀ τ i

theorem finite_quasi_extension_decisions (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (ρ : BlockSchedule n) (U : Block n)
    (τ : BlockSchedule n) (hU : U.actors ⊆ activeActors τ) (i : Fin n) :
    List.IsPrefix
      (publishedDecisions (run P c (ρ ++ [U])).record i)
      (publishedDecisions (run P c (ρ ++ τ)).record i) :=
  (finite_quasi_extension P c ρ U τ hU).publishedDecisions i

theorem finite_quasi_extension_hasDecided (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (ρ : BlockSchedule n) (U : Block n)
    (τ : BlockSchedule n) (hU : U.actors ⊆ activeActors τ) {i : Fin n} {d : Dec}
    (hd : hasDecided (run P c (ρ ++ [U])).record i d) :
    hasDecided (run P c (ρ ++ τ)).record i d :=
  (finite_quasi_extension P c ρ U τ hU).hasDecided hd

end Execution

/-! ## Canonical Finite Compression (Recursion from the Right) -/

section Compression

variable {n : Nat} {Local : Type u} {Msg : Type v} {Dec : Type w}

/-- A finite block schedule has no hidden nonfinal block if every block followed by a
nonempty suffix shares at least one actor with that suffix. -/
inductive NoHiddenNonfinal : BlockSchedule n → Prop where
  | nil : NoHiddenNonfinal []
  | singleton (B : Block n) : NoHiddenNonfinal [B]
  | cons (B D : Block n) (τ : BlockSchedule n) :
      ¬ Disjoint B.actors (activeActors (D :: τ)) →
      NoHiddenNonfinal (D :: τ) →
      NoHiddenNonfinal (B :: D :: τ)

private theorem noHiddenNonfinal_of_split :
    ∀ σ : BlockSchedule n,
      (∀ (ρ : BlockSchedule n) (B : Block n) (τ : BlockSchedule n),
        σ = ρ ++ B :: τ → τ ≠ [] → ¬ Disjoint B.actors (activeActors τ)) →
      NoHiddenNonfinal σ
  | [], _ => .nil
  | [B], _ => .singleton B
  | B :: D :: τ, h =>
      .cons B D τ
        (h [] B (D :: τ) rfl (by simp))
        (noHiddenNonfinal_of_split (D :: τ) fun ρ B' τ' heq hτ' =>
          h (B :: ρ) B' τ' (by rw [List.cons_append, heq]) hτ')

/-- Equivalent split characterization of `NoHiddenNonfinal`: no nonfinal block `B` in
`σ = ρ ++ B :: τ` (`τ ≠ []`) is disjoint from all later blocks in `τ`. -/
theorem noHiddenNonfinal_iff_split {σ : BlockSchedule n} :
    NoHiddenNonfinal σ ↔
      ∀ (ρ : BlockSchedule n) (B : Block n) (τ : BlockSchedule n),
        σ = ρ ++ B :: τ → τ ≠ [] → ¬ Disjoint B.actors (activeActors τ) := by
  constructor
  · intro h
    induction h with
    | nil =>
        intro ρ B τ heq
        cases ρ <;> simp at heq
    | singleton B₀ =>
        intro ρ B τ heq hτ
        cases ρ with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            exact (hτ heq.2.symm).elim
        | cons E ρ' =>
            have hlen := congrArg List.length heq
            simp at hlen
    | cons B₀ D τ₀ hnot _ ih =>
        intro ρ B τ heq hτ
        cases ρ with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact hnot
        | cons E ρ' =>
            simp only [List.cons_append, List.cons.injEq] at heq
            exact ih ρ' B τ heq.2 hτ
  · exact noHiddenNonfinal_of_split σ

/-- Single right-to-left compression step: if `B` is hidden relative to a nonempty
compressed suffix `D :: τ`, merge `B` into its immediate successor `D`; otherwise
prepend `B` unchanged. -/
def compressCons (B : Block n) : BlockSchedule n → BlockSchedule n
  | [] => [B]
  | D :: τ =>
      if B.actors ∩ activeActors (D :: τ) = ∅ then
        B.union D :: τ
      else
        B :: D :: τ

/-- Canonical finite compression by recursion from the right. Every hidden nonfinal block
is merged into its immediate successor. -/
def compress : BlockSchedule n → BlockSchedule n
  | [] => []
  | B :: σ => compressCons B (compress σ)

theorem compressCons_activeActors (B : Block n) (σ : BlockSchedule n) :
    activeActors (compressCons B σ) = B.actors ∪ activeActors σ := by
  cases σ with
  | nil => rfl
  | cons D τ =>
      simp only [compressCons]
      split
      · simp only [activeActors, Block.union, Finset.union_assoc]
      · rfl

/-- Canonical compression preserves the active actor set exactly. -/
theorem compress_activeActors (σ : BlockSchedule n) :
    activeActors (compress σ) = activeActors σ := by
  induction σ with
  | nil => rfl
  | cons B σ ih =>
      simp only [compress, compressCons_activeActors, activeActors, ih]

theorem compressCons_weight (B : Block n) (σ : BlockSchedule n) :
    weight (compressCons B σ) = B.actors.card + weight σ := by
  cases σ with
  | nil => rfl
  | cons D τ =>
      simp only [compressCons]
      split
      · rename_i h
        have hdisj : Disjoint B.actors (activeActors (D :: τ)) :=
          disjoint_iff_inter_empty.2 h
        have hBD : Disjoint B.actors D.actors :=
          disjoint_union_right_left hdisj
        simp only [weight, Block.union, Finset.card_union_of_disjoint hBD, Nat.add_assoc]
      · rfl

/-- Canonical compression preserves schedule weight (sum of block cardinalities) exactly. -/
theorem compress_weight (σ : BlockSchedule n) :
    weight (compress σ) = weight σ := by
  induction σ with
  | nil => rfl
  | cons B σ ih =>
      simp only [compress, compressCons_weight, weight, ih]

theorem compressCons_noHiddenNonfinal (B : Block n) {σ : BlockSchedule n}
    (hσ : NoHiddenNonfinal σ) : NoHiddenNonfinal (compressCons B σ) := by
  cases hσ with
  | nil => exact .singleton B
  | singleton D =>
      simp only [compressCons]
      split
      · exact .singleton (B.union D)
      · rename_i h
        refine .cons B D [] ?_ (.singleton D)
        intro hdisj
        exact h (disjoint_iff_inter_empty.1 hdisj)
  | cons D E τ hD htail =>
      simp only [compressCons]
      split
      · refine .cons (B.union D) E τ ?_ htail
        intro hdisj
        apply hD
        rw [Finset.disjoint_left]
        intro i hiD hiE
        exact Finset.disjoint_left.1 hdisj (Finset.mem_union.2 (Or.inr hiD)) hiE
      · rename_i h
        refine .cons B D (E :: τ) ?_ (.cons D E τ hD htail)
        intro hdisj
        exact h (disjoint_iff_inter_empty.1 hdisj)

/-- The output of canonical compression contains no hidden nonfinal block. -/
theorem compress_noHiddenNonfinal (σ : BlockSchedule n) :
    NoHiddenNonfinal (compress σ) := by
  induction σ with
  | nil => exact .nil
  | cons B σ ih => exact compressCons_noHiddenNonfinal B ih

theorem compressCons_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (B : Block n) (σ : BlockSchedule n) :
    (run P c (compressCons B σ)).record = (run P c (B :: σ)).record := by
  cases σ with
  | nil => rfl
  | cons D τ =>
      simp only [compressCons]
      split
      · rename_i h
        have hdisj : Disjoint B.actors (activeActors (D :: τ)) :=
          disjoint_iff_inter_empty.2 h
        exact (merge_record_eq P c B D τ
          (disjoint_union_right_left hdisj)
          (disjoint_union_right_right hdisj)).symm
      · rfl

/-- Canonical compression preserves every owner's entire public record. -/
theorem compress_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (σ : BlockSchedule n) :
    (run P c (compress σ)).record = (run P c σ).record := by
  induction σ generalizing c with
  | nil => rfl
  | cons B σ ih =>
      calc
        (run P c (compress (B :: σ))).record
            = (run P c (compressCons B (compress σ))).record := rfl
        _ = (run P c (B :: compress σ)).record :=
            compressCons_record_eq P c B (compress σ)
        _ = (run P (step P c B) (compress σ)).record := rfl
        _ = (run P (step P c B) σ).record := ih (step P c B)
        _ = (run P c (B :: σ)).record := rfl

private theorem prefix_compressCons_replay (P : Protocol n Local Msg Dec)
    {B D : Block n} {compressed prefixTail : BlockSchedule n}
    (h : D :: prefixTail <+: compressCons B compressed) :
    ∃ suffix, suffix <+: compressed ∧
      weight (B :: suffix) = weight (D :: prefixTail) ∧
      ∀ c, (run P c (B :: suffix)).record = (run P c (D :: prefixTail)).record := by
  cases compressed with
  | nil =>
    change D :: prefixTail <+: [B] at h
    obtain ⟨rfl, tailEmpty⟩ := List.cons_prefix_cons.mp h
    have eq := List.prefix_nil.mp tailEmpty
    subst prefixTail
    exact ⟨[], List.prefix_rfl, rfl, fun _ => rfl⟩
  | cons C tail =>
    change D :: prefixTail <+: (if B.actors ∩ activeActors (C :: tail) = ∅
      then B.union C :: tail else B :: C :: tail) at h
    by_cases mergeable : B.actors ∩ activeActors (C :: tail) = ∅
    · rw [ite_eq_left mergeable] at h
      obtain ⟨headEq, tailPrefix⟩ := List.cons_prefix_cons.mp h
      subst D
      have shortened : C :: prefixTail <+: C :: tail :=
        List.cons_prefix_cons.mpr ⟨rfl, tailPrefix⟩
      have disjointAll : Disjoint B.actors (activeActors (C :: tail)) :=
        disjoint_iff_inter_empty.mpr mergeable
      have disjointTail : Disjoint B.actors (activeActors prefixTail) :=
        disjoint_activeActors_iff.mpr fun A ha =>
          disjoint_activeActors_iff.mp disjointAll A (List.mem_cons_of_mem C (tailPrefix.subset ha))
      have disjointHead : Disjoint B.actors C.actors := disjoint_union_right_left disjointAll
      refine ⟨C :: prefixTail, shortened, ?_, ?_⟩
      · simp only [weight, Block.union, Finset.card_union_of_disjoint disjointHead, Nat.add_assoc]
      · intro c
        exact merge_record_eq P c B C prefixTail disjointHead disjointTail
    · rw [ite_eq_right mergeable] at h
      obtain ⟨headEq, shortened⟩ := List.cons_prefix_cons.mp h
      subst D
      exact ⟨prefixTail, shortened, rfl, fun _ => rfl⟩

/-- Every compressed prefix has a raw prefix with the same cumulative weight
and public record. The raw prefix may end before the final block of the full
uncompressed schedule. -/
theorem compress_prefix_replay (P : Protocol n Local Msg Dec)
    {raw pre : BlockSchedule n} (h : pre <+: compress raw) :
    ∃ initial, initial <+: raw ∧ weight initial = weight pre ∧
      ∀ c, (run P c initial).record = (run P c pre).record := by
  induction raw generalizing pre with
  | nil =>
    have eq : pre = [] := List.prefix_nil.mp h
    subst pre
    exact ⟨[], List.prefix_rfl, rfl, fun _ => rfl⟩
  | cons B raw ih =>
    cases pre with
    | nil => exact ⟨[], List.nil_prefix, rfl, fun _ => rfl⟩
    | cons D prefixTail =>
      obtain ⟨suffix, hs, w, records⟩ :=
        prefix_compressCons_replay P (B := B) (compressed := compress raw) h
      obtain ⟨initial, hinit, winitial, earlier⟩ := ih hs
      refine ⟨B :: initial, List.cons_prefix_cons.mpr ⟨rfl, hinit⟩, ?_, ?_⟩
      · exact (congrArg (B.actors.card + ·) winitial).trans w
      · intro c
        exact (earlier (step P c B)).trans (records c)

private theorem prefix_of_weight_le {initial stem rest : BlockSchedule n}
    (h : initial <+: stem ++ rest) (w : weight initial ≤ weight stem) :
    initial <+: stem := by
  induction stem generalizing initial with
  | nil =>
    have len : initial.length = 0 := Nat.eq_zero_of_le_zero ((length_le_weight initial).trans w)
    have eq : initial = [] := List.length_eq_zero_iff.mp len
    simp [eq]
  | cons B stem ih =>
    cases initial with
    | nil => exact List.nil_prefix
    | cons C initial =>
      obtain ⟨headEq, shorter⟩ := List.cons_prefix_cons.mp h
      subst C
      exact List.cons_prefix_cons.mpr ⟨rfl, ih shorter (Nat.le_of_add_le_add_left w)⟩

/-- A compressed prefix that ends by the weight of a given raw stem contains
only records already published in that stem. -/
theorem record_prefix_of_compress_weight (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) {compressedPrefix stem rest : BlockSchedule n}
    (h : compressedPrefix <+: compress (stem ++ rest))
    (w : weight compressedPrefix ≤ weight stem) :
    RecordPrefix (run P c compressedPrefix).record (run P c stem).record := by
  obtain ⟨initial, hinit, sameWeight, sameRecord⟩ := compress_prefix_replay P h
  obtain ⟨tail, rfl⟩ := prefix_of_weight_le hinit (sameWeight.trans_le w)
  rw [← sameRecord c, run_append]
  exact run_record_prefix P (run P c initial) tail

/-- Canonical compression preserves all published decisions for every actor. -/
theorem compress_publishedDecisions_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (σ : BlockSchedule n) (i : Fin n) :
    publishedDecisions (run P c (compress σ)).record i =
      publishedDecisions (run P c σ).record i := by
  rw [compress_record_eq]

/-- Schedules already free of hidden nonfinal blocks are fixed points of `compress`. -/
theorem compress_eq_self_of_noHiddenNonfinal {σ : BlockSchedule n}
    (h : NoHiddenNonfinal σ) : compress σ = σ := by
  induction h with
  | nil => rfl
  | singleton B => rfl
  | cons B D τ hnot _ ih =>
      change compressCons B (compress (D :: τ)) = B :: D :: τ
      rw [ih]
      have hne : B.actors ∩ activeActors (D :: τ) ≠ ∅ :=
        fun he => hnot (disjoint_iff_inter_empty.2 he)
      change (if B.actors ∩ activeActors (D :: τ) = ∅
        then B.union D :: τ else B :: D :: τ) = _
      exact ite_eq_right hne

theorem compress_idem (σ : BlockSchedule n) : compress (compress σ) = compress σ :=
  compress_eq_self_of_noHiddenNonfinal (compress_noHiddenNonfinal σ)

theorem compressCons_length_le (B : Block n) (σ : BlockSchedule n) :
    (compressCons B σ).length ≤ σ.length + 1 := by
  cases σ with
  | nil => simp [compressCons]
  | cons D τ =>
      simp only [compressCons]
      split <;> (simp only [List.length_cons]; omega)

theorem compress_length_le (σ : BlockSchedule n) : (compress σ).length ≤ σ.length := by
  induction σ with
  | nil => simp [compress]
  | cons B σ ih =>
      have h := compressCons_length_le B (compress σ)
      simp only [compress, List.length_cons] at h ⊢
      omega

theorem compress_eq_nil_iff (σ : BlockSchedule n) : compress σ = [] ↔ σ = [] := by
  cases σ with
  | nil => simp [compress]
  | cons B σ =>
      constructor
      · intro h
        cases hc : compress σ with
        | nil =>
            simp [compress, hc, compressCons] at h
        | cons D τ =>
            simp only [compress, hc, compressCons] at h
            split at h <;> cases h
      · intro h
        cases h

end Compression

/-! ## Concrete Small-Block Check

A 2-actor example demonstrating that merging a hidden block `B = {0}` into its successor
`D = {1}` changes the inactive-after-`B` actor `0`'s unobserved post-read private state
(`0 ≠ 1`), while preserving every owner's entire public record, all published decisions,
and actor `1`'s private state.
-/

section ConcreteCheck

private def block0 : Block 2 where
  actors := {(0 : Fin 2)}
  nonempty := ⟨0, Finset.mem_singleton.2 rfl⟩

private def block1 : Block 2 where
  actors := {(1 : Fin 2)}
  nonempty := ⟨1, Finset.mem_singleton.2 rfl⟩

private def sampleProtocol : Protocol 2 Nat Unit Nat where
  write i _ := Entry.decide i.val
  transition i _ r :=
    match i.val with
    | 0 => (r 1).length
    | _ => (r 0).length

private def sampleInit : Config 2 Nat Unit Nat :=
  Config.init (fun _ => 0)

private lemma fin2_zero_ne_one : (0 : Fin 2) ≠ 1 := by
  intro h
  have hv : (0 : Nat) = 1 := congrArg Fin.val h
  exact Nat.zero_ne_one hv

private lemma h00 : (0 : Fin 2) ∈ block0.actors :=
  Finset.mem_singleton.2 rfl

private lemma h11 : (1 : Fin 2) ∈ block1.actors :=
  Finset.mem_singleton.2 rfl

private lemma h10 : (1 : Fin 2) ∉ block0.actors := by
  intro h
  exact fin2_zero_ne_one (Finset.mem_singleton.1 h).symm

private lemma h01 : (0 : Fin 2) ∉ block1.actors := by
  intro h
  exact fin2_zero_ne_one (Finset.mem_singleton.1 h)

private lemma h001 : (0 : Fin 2) ∈ (block0.union block1).actors :=
  Finset.mem_union.2 (Or.inl h00)

private lemma h101 : (1 : Fin 2) ∈ (block0.union block1).actors :=
  Finset.mem_union.2 (Or.inr h11)

private lemma hdisj01 : Disjoint block0.actors block1.actors := by
  rw [Finset.disjoint_left]
  intro i hi0 hi1
  have h0 : i = 0 := Finset.mem_singleton.1 hi0
  have h1 : i = 1 := Finset.mem_singleton.1 hi1
  exact fin2_zero_ne_one (h0.symm.trans h1)

private theorem sample_unmerged_state0 :
    (run sampleProtocol sampleInit [block0, block1]).state 0 = 0 := by
  change (step sampleProtocol (step sampleProtocol sampleInit block0) block1).state 0 = 0
  rw [step_state_of_not_mem sampleProtocol (step sampleProtocol sampleInit block0) block1 h01,
      step_state_of_mem sampleProtocol sampleInit block0 h00]
  have hr1 : writePhase sampleProtocol sampleInit block0 1 = [] :=
    step_record_of_not_mem sampleProtocol sampleInit block0 h10
  change (writePhase sampleProtocol sampleInit block0 1).length = 0
  rw [hr1]
  rfl

private theorem sample_merged_state0 :
    (run sampleProtocol sampleInit [block0.union block1]).state 0 = 1 := by
  change (step sampleProtocol sampleInit (block0.union block1)).state 0 = 1
  rw [step_state_of_mem sampleProtocol sampleInit (block0.union block1) h001]
  have hr1 : writePhase sampleProtocol sampleInit (block0.union block1) 1 =
      [Entry.decide 1] :=
    step_record_of_mem sampleProtocol sampleInit (block0.union block1) h101
  change (writePhase sampleProtocol sampleInit (block0.union block1) 1).length = 1
  rw [hr1]
  rfl

/-- Concrete check: canonical compression merges `[block0, block1]` into `[block0 ∪ block1]`. -/
theorem sample_compress_eq :
    compress [block0, block1] = [block0.union block1] := by
  have hempty : block0.actors ∩ activeActors [block1] = ∅ := by
    rw [activeActors_singleton]
    exact disjoint_iff_inter_empty.1 hdisj01
  change compressCons block0 [block1] = [block0.union block1]
  simp only [compressCons, ite_eq_left hempty]

/-- Concrete check: merging hidden `block0` into `block1` changes actor `0`'s private
state (`0` vs `1`), because delaying `0`'s read exposes `1`'s write. -/
theorem sample_hidden_merge_changes_inactive_state :
    (run sampleProtocol sampleInit [block0, block1]).state 0 ≠
      (run sampleProtocol sampleInit [block0.union block1]).state 0 := by
  rw [sample_unmerged_state0, sample_merged_state0]
  exact Nat.zero_ne_one

/-- Concrete check: despite changing actor `0`'s private state, the hidden merge
preserves every owner's entire public record. -/
theorem sample_hidden_merge_preserves_record :
    (run sampleProtocol sampleInit [block0, block1]).record =
      (run sampleProtocol sampleInit [block0.union block1]).record :=
  merge_record_eq sampleProtocol sampleInit block0 block1 []
    hdisj01 (disjoint_activeActors_nil block0.actors)

/-- Concrete check: the hidden merge preserves all published decisions for every actor. -/
theorem sample_hidden_merge_preserves_decisions (i : Fin 2) :
    publishedDecisions (run sampleProtocol sampleInit [block0, block1]).record i =
      publishedDecisions (run sampleProtocol sampleInit [block0.union block1]).record i := by
  rw [sample_hidden_merge_preserves_record]

/-- Concrete check: the hidden merge preserves the private state of actor `1 ∉ block0`. -/
theorem sample_hidden_merge_preserves_state1 :
    (run sampleProtocol sampleInit [block0, block1]).state 1 =
      (run sampleProtocol sampleInit [block0.union block1]).state 1 :=
  merge_state_eq_outside sampleProtocol sampleInit block0 block1 []
    hdisj01 (disjoint_activeActors_nil block0.actors) 1 h10

end ConcreteCheck

/-! ## Separate Infinite-Schedule Interface (for the Next Topology Module)

The finite compression kernel above is self-contained. To connect with the next module
(which will build the weighted bounded-prefix flags, establish a uniform termination
bound over cofinal infinite schedules via compactness, prove boundary incidence, and
present finite `FaceChains`), we state the minimal infinite-schedule prefix definitions
and the finite-horizon quasi-extension corollary separately below, without introducing
any topological or parity premises.
-/

section InfiniteInterface

variable {n : Nat} {Local : Type u} {Msg : Type v} {Dec : Type w}

/-- An infinite weakly synchronous schedule: a stream of nonempty round blocks. -/
abbrev InfBlockSchedule (n : Nat) := Nat → Block n

/-- The finite prefix consisting of the first `m` blocks of `stream`. -/
def takePrefix (stream : InfBlockSchedule n) : Nat → BlockSchedule n
  | 0 => []
  | m + 1 => takePrefix stream m ++ [stream m]

/-- The finite segment `[stream m, stream (m + 1), ..., stream (m + len - 1)]`. -/
def takeSegment (stream : InfBlockSchedule n) (m : Nat) : Nat → BlockSchedule n
  | 0 => []
  | len + 1 => takeSegment stream m len ++ [stream (m + len)]

/-- Actor `i` is cofinal in infinite block schedule `stream` if it is scheduled infinitely
often. -/
def CofinalBlock (stream : InfBlockSchedule n) (i : Fin n) : Prop :=
  ∀ m, ∃ m', m ≤ m' ∧ i ∈ (stream m').actors

theorem takePrefix_add (stream : InfBlockSchedule n) (m len : Nat) :
    takePrefix stream (m + len) = takePrefix stream m ++ takeSegment stream m len := by
  induction len with
  | zero => exact (List.append_nil (takePrefix stream m)).symm
  | succ len ih =>
      change takePrefix stream (m + len) ++ [stream (m + len)] =
        takePrefix stream m ++ (takeSegment stream m len ++ [stream (m + len)])
      rw [ih, List.append_assoc]

/-- Public records grow monotonically by list prefix along prefixes of an infinite
schedule. -/
theorem takePrefix_record_prefix (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (stream : InfBlockSchedule n) {m₁ m₂ : Nat}
    (hle : m₁ ≤ m₂) :
    RecordPrefix (run P c (takePrefix stream m₁)).record
      (run P c (takePrefix stream m₂)).record := by
  have hm : m₁ + (m₂ - m₁) = m₂ := by omega
  rw [← hm, takePrefix_add, run_append]
  exact run_record_prefix P (run P c (takePrefix stream m₁)) (takeSegment stream m₁ (m₂ - m₁))

/-- Compressing any finite prefix of an infinite schedule preserves its public record. -/
theorem takePrefix_compress_record_eq (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (stream : InfBlockSchedule n) (m : Nat) :
    (run P c (compress (takePrefix stream m))).record =
      (run P c (takePrefix stream m)).record :=
  compress_record_eq P c (takePrefix stream m)

theorem mem_activeActors_takeSegment (stream : InfBlockSchedule n) (m : Nat)
    {len j : Nat} (hj : j < len) {i : Fin n} (hi : i ∈ (stream (m + j)).actors) :
    i ∈ activeActors (takeSegment stream m len) := by
  induction len with
  | zero => omega
  | succ len ih =>
      rw [takeSegment, activeActors_append, activeActors_singleton]
      by_cases hjeq : j = len
      · subst hjeq
        exact Finset.mem_union.2 (Or.inr hi)
      · have hj' : j < len := by omega
        exact Finset.mem_union.2 (Or.inl (ih hj'))

theorem activeActors_takeSegment_mono (stream : InfBlockSchedule n) (m : Nat)
    {len₁ len₂ : Nat} (hle : len₁ ≤ len₂) :
    activeActors (takeSegment stream m len₁) ⊆ activeActors (takeSegment stream m len₂) := by
  induction len₂ with
  | zero =>
      have h0 : len₁ = 0 := by omega
      subst h0
      exact fun _ hi => hi
  | succ len₂ ih =>
      by_cases heq : len₁ = len₂ + 1
      · subst heq
        exact fun _ hi => hi
      · have hle' : len₁ ≤ len₂ := by omega
        intro i hi
        rw [takeSegment, activeActors_append]
        exact Finset.mem_union.2 (Or.inl (ih hle' hi))

private theorem exists_segment_covering_upto {stream : InfBlockSchedule n} (m : Nat)
    (S : Finset (Fin n)) (hcof : ∀ i ∈ S, CofinalBlock stream i) :
    ∀ k, ∃ len, ∀ i : Fin n, i.val < k → i ∈ S → i ∈ activeActors (takeSegment stream m len)
  | 0 => ⟨0, fun i hk => by omega⟩
  | k + 1 => by
      rcases exists_segment_covering_upto m S hcof k with ⟨len₁, hlen₁⟩
      by_cases hk : k < n
      · let j : Fin n := ⟨k, hk⟩
        by_cases hjS : j ∈ S
        · rcases hcof j hjS m with ⟨m', hm', hjm'⟩
          refine ⟨max len₁ (m' - m + 1), fun i hik hiS => ?_⟩
          by_cases hik' : i.val < k
          · exact activeActors_takeSegment_mono stream m
              (by omega : len₁ ≤ max len₁ (m' - m + 1)) (hlen₁ i hik' hiS)
          · have hij : i = j := Fin.ext (by change i.val = k; omega)
            rw [hij]
            have hmEq : m + (m' - m) = m' := by omega
            have hlt : m' - m < max len₁ (m' - m + 1) := by omega
            rw [← hmEq] at hjm'
            exact mem_activeActors_takeSegment stream m hlt hjm'
        · refine ⟨len₁, fun i hik hiS => ?_⟩
          by_cases hik' : i.val < k
          · exact hlen₁ i hik' hiS
          · have hij : i = j := Fin.ext (by change i.val = k; omega)
            rw [hij] at hiS
            exact absurd hiS hjS
      · refine ⟨len₁, fun i hik hiS => ?_⟩
        have hik' : i.val < k := by
          have hilt := i.isLt
          omega
        exact hlen₁ i hik' hiS

/-- Any finite set of actors that are all cofinal in `stream` is covered by some finite
segment starting at `m`. -/
theorem exists_segment_covering {stream : InfBlockSchedule n} (m : Nat)
    (S : Finset (Fin n)) (hcof : ∀ i ∈ S, CofinalBlock stream i) :
    ∃ len, S ⊆ activeActors (takeSegment stream m len) := by
  rcases exists_segment_covering_upto m S hcof n with ⟨len, hlen⟩
  exact ⟨len, fun i hiS => hlen i i.isLt hiS⟩

/-- Finite-horizon quasi-extension into an infinite schedule: if every actor of `U` is
cofinal in `stream`, then after any prefix `takePrefix stream m`, there is a finite horizon `M ≥ m`
whose public record extends that of `takePrefix stream m ++ [U]` by list prefix. -/
theorem cofinal_quasi_extension (P : Protocol n Local Msg Dec)
    (c : Config n Local Msg Dec) (stream : InfBlockSchedule n) (m : Nat)
    (U : Block n) (hcof : ∀ i ∈ U.actors, CofinalBlock stream i) :
    ∃ M, m ≤ M ∧
      RecordPrefix (run P c (takePrefix stream m ++ [U])).record
        (run P c (takePrefix stream M)).record := by
  rcases exists_segment_covering m U.actors hcof with ⟨len, hlen⟩
  refine ⟨m + len, Nat.le_add_right m len, ?_⟩
  rw [takePrefix_add]
  exact finite_quasi_extension P c (takePrefix stream m) U (takeSegment stream m len) hlen

end InfiniteInterface

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
