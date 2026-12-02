import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import DistributedAlgorithms.SharedMemory.WeaklySynchronous

/-!
# Weighted Range-Cutoff Flag Cells for Weakly Synchronous Schedules

This module formalizes the flag-cell representations used in the Saks–Zaharoglou
wait-free lower bound (§6.2, Lemmas 6.10–6.13) supporting Lynch Theorem 12.13:

- Per-actor occurrence counts (`actorCount`) and their exact invariance under
  canonical compression (`compress_actorCount`), yielding last-block cancellation
  once a stem is fixed (`eq_last_block_of_compress_append_singleton_eq`).
- No-merge compression lemmas for schedules terminated by a block intersecting
  every stem block (in particular, the full face `J`), and the standalone
  one-missing-actor compression preimage classification for `stem ++ [J.erase p]`
  (`compress_append_erase_cases` and `compress_append_erase_stem_cases`).
- Flags (`Flag`), weighted range-cutoff flag representations (`FlagRep`),
  flag vertices (`FlagVertex`), full cells (`FlagRep.cell`), cell cardinality
  (`FlagRep.card_cell`), and full-cell injectivity (`FlagRep.eq_of_cell_eq`).
- Dominant survivor views (`Flag.exists_dominant_survivor`) and the canonical
  facet-to-face extension (`Flag.extendToFace`, `FlagRep.extendToFace`) with
  uniqueness when the missing actor `p` is absent from the stem and survivor views.
-/

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

/-! ## Auxiliary List and Block Helpers -/

private theorem append_singleton_inj {α : Type*} {l₁ l₂ : List α} {a b : α}
    (h : l₁ ++ [a] = l₂ ++ [b]) : l₁ = l₂ ∧ a = b := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1⟩
    | cons x xs =>
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  | cons x xs ih =>
    cases l₂ with
    | nil =>
      have hlen := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
    | cons y ys =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, htail⟩
      rcases ih htail with ⟨rfl, rfl⟩
      exact ⟨rfl, rfl⟩

private theorem exists_append_singleton_of_ne_nil {α : Type*} {l : List α} (h : l ≠ []) :
    ∃ init : List α, ∃ last : α, l = init ++ [last] := by
  induction l with
  | nil => exact (h rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      rcases ih (by intro h'; cases h') with ⟨init, last, hxs⟩
      exact ⟨x :: init, last, by rw [List.cons_append, hxs]⟩

private theorem inter_eq_empty_iff_disjoint {α : Type*} [DecidableEq α] {s t : Finset α} :
    s ∩ t = ∅ ↔ Disjoint s t := by
  constructor
  · intro h
    rw [Finset.disjoint_left]
    intro a has hat
    have hmem : a ∈ s ∩ t := Finset.mem_inter.2 ⟨has, hat⟩
    rw [h] at hmem
    simp at hmem
  · intro h
    ext a
    simp only [Finset.mem_inter]
    constructor
    · rintro ⟨has, hat⟩
      exact (Finset.disjoint_left.1 h has hat).elim
    · intro hmem
      simp at hmem

/-- The singleton round block containing only actor `p`. -/
def singletonBlock {n : Nat} (p : Fin n) : Block n where
  actors := {p}
  nonempty := ⟨p, Finset.mem_singleton.2 rfl⟩

@[simp] theorem singletonBlock_actors {n : Nat} (p : Fin n) :
    (singletonBlock p).actors = {p} := rfl

/-- The round block consisting of all actors in a nonempty face `J`. -/
def faceBlock {n : Nat} (J : Finset (Fin n)) (hJ : J.Nonempty) : Block n where
  actors := J
  nonempty := hJ

@[simp] theorem faceBlock_actors {n : Nat} (J : Finset (Fin n)) (hJ : J.Nonempty) :
    (faceBlock J hJ).actors = J := rfl

theorem eq_nil_of_activeActors_subset_empty {n : Nat} {σ : BlockSchedule n}
    (h : activeActors σ ⊆ ∅) : σ = [] := by
  cases σ with
  | nil => rfl
  | cons B τ =>
    rcases B.nonempty with ⟨a, ha⟩
    have hmem : a ∈ (∅ : Finset (Fin n)) := h (Finset.mem_union.2 (Or.inl ha))
    simp at hmem

theorem eq_singletonBlock_of_subset_of_disjoint_erase {n : Nat}
    {J : Finset (Fin n)} {p : Fin n} {B : Block n}
    (hsub : B.actors ⊆ J) (hdisj : Disjoint B.actors (J.erase p)) :
    B = singletonBlock p := by
  apply Block.ext
  ext a
  simp only [singletonBlock_actors, Finset.mem_singleton]
  constructor
  · intro ha
    by_contra hne
    exact Finset.disjoint_left.1 hdisj ha (Finset.mem_erase.2 ⟨hne, hsub ha⟩)
  · intro hap
    subst a
    rcases B.nonempty with ⟨b, hb⟩
    have hbp : b = p := by
      by_contra hne
      exact Finset.disjoint_left.1 hdisj hb (Finset.mem_erase.2 ⟨hne, hsub hb⟩)
    exact hbp ▸ hb

theorem union_singletonBlock_erase_actors {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    {IBlock : Block n} (hp : p ∈ J) (hI : IBlock.actors = J.erase p) :
    ((singletonBlock p).union IBlock).actors = J := by
  ext a
  simp only [Block.union, singletonBlock_actors, hI, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_erase]
  by_cases h : a = p
  · subst h
    simp [hp]
  · simp [h]

/-! ## Per-Actor Occurrence Counts Under Compression -/

/-- Exact number of round blocks in a finite schedule containing actor `a`. -/
def actorCount {n : Nat} (a : Fin n) : BlockSchedule n → Nat
  | [] => 0
  | B :: σ => (if a ∈ B.actors then 1 else 0) + actorCount a σ

@[simp] theorem actorCount_nil {n : Nat} (a : Fin n) :
    actorCount a ([] : BlockSchedule n) = 0 := rfl

@[simp] theorem actorCount_cons {n : Nat} (a : Fin n) (B : Block n) (σ : BlockSchedule n) :
    actorCount a (B :: σ) = (if a ∈ B.actors then 1 else 0) + actorCount a σ := rfl

@[simp] theorem actorCount_singleton {n : Nat} (a : Fin n) (B : Block n) :
    actorCount a [B] = if a ∈ B.actors then 1 else 0 :=
  Nat.add_zero _

theorem actorCount_append {n : Nat} (a : Fin n) (ρ τ : BlockSchedule n) :
    actorCount a (ρ ++ τ) = actorCount a ρ + actorCount a τ := by
  induction ρ with
  | nil => simp [actorCount]
  | cons B ρ ih => simp [actorCount, ih, Nat.add_assoc]

theorem actorCount_eq_zero_iff {n : Nat} {a : Fin n} {σ : BlockSchedule n} :
    actorCount a σ = 0 ↔ a ∉ activeActors σ := by
  induction σ with
  | nil => simp [actorCount, activeActors]
  | cons B σ ih =>
    simp only [actorCount_cons, activeActors_cons, Finset.mem_union, not_or]
    by_cases ha : a ∈ B.actors
    · simp [ha]
    · simp [ha, ih]

theorem actorCount_pos_iff {n : Nat} {a : Fin n} {σ : BlockSchedule n} :
    0 < actorCount a σ ↔ a ∈ activeActors σ := by
  constructor
  · intro hpos
    by_contra ha
    exact Nat.ne_of_gt hpos (actorCount_eq_zero_iff.2 ha)
  · intro ha
    exact Nat.pos_of_ne_zero fun h0 => actorCount_eq_zero_iff.1 h0 ha

theorem compressCons_actorCount {n : Nat} (a : Fin n) (B : Block n) (σ : BlockSchedule n) :
    actorCount a (compressCons B σ) = (if a ∈ B.actors then 1 else 0) + actorCount a σ := by
  cases σ with
  | nil => rfl
  | cons D τ =>
    simp only [compressCons]
    split
    · rename_i h
      simp only [actorCount_cons, Block.union, Finset.mem_union]
      by_cases haB : a ∈ B.actors
      · have haD : a ∉ D.actors := by
          intro haD
          have hmem : a ∈ B.actors ∩ activeActors (D :: τ) :=
            Finset.mem_inter.2 ⟨haB, Finset.mem_union.2 (Or.inl haD)⟩
          rw [h] at hmem
          simp at hmem
        simp [haB, haD]
      · by_cases haD : a ∈ D.actors <;> simp [haB, haD]
    · rfl

/-- Canonical compression preserves the exact occurrence count of every actor. -/
theorem compress_actorCount {n : Nat} (a : Fin n) (σ : BlockSchedule n) :
    actorCount a (compress σ) = actorCount a σ := by
  induction σ with
  | nil => rfl
  | cons B σ ih =>
    simp only [compress, compressCons_actorCount, actorCount_cons, ih]

/-- Once the stem is fixed, equality of compressed schedules determines the final block
by subtracting the stem's per-actor occurrence counts. -/
theorem eq_last_block_of_compress_append_singleton_eq {n : Nat}
    {stem : BlockSchedule n} {U V : Block n}
    (h : compress (stem ++ [U]) = compress (stem ++ [V])) :
    U = V := by
  apply Block.ext
  ext a
  have hc := congrArg (actorCount a) h
  simp only [compress_actorCount, actorCount_append, actorCount_singleton] at hc
  have hind : (if a ∈ U.actors then 1 else 0) = (if a ∈ V.actors then 1 else 0) :=
    Nat.add_left_cancel hc
  by_cases hU : a ∈ U.actors <;> by_cases hV : a ∈ V.actors <;> simp [hU, hV] at hind ⊢

/-! ## No-Merge Lemmas and One-Missing-Actor Compression Preimage -/

theorem compressCons_eq_cons_of_not_disjoint {n : Nat} {B : Block n} {σ : BlockSchedule n}
    (h : ¬ Disjoint B.actors (activeActors σ)) :
    compressCons B σ = B :: σ := by
  cases σ with
  | nil => rfl
  | cons D τ =>
    have hne : B.actors ∩ activeActors (D :: τ) ≠ ∅ := fun hinter =>
      h (inter_eq_empty_iff_disjoint.1 hinter)
    simp only [compressCons, ite_eq_right hne]

private theorem noHiddenNonfinal_cons_of_ne_nil {n : Nat} {B : Block n} {σ : BlockSchedule n}
    (hne : σ ≠ []) (hnot : ¬ Disjoint B.actors (activeActors σ)) (hσ : NoHiddenNonfinal σ) :
    NoHiddenNonfinal (B :: σ) := by
  cases σ with
  | nil => exact (hne rfl).elim
  | cons D τ => exact .cons B D τ hnot hσ

theorem noHiddenNonfinal_append_singleton_of_not_disjoint {n : Nat}
    {stem : BlockSchedule n} {B : Block n}
    (h : ∀ A ∈ stem, ¬ Disjoint A.actors B.actors) :
    NoHiddenNonfinal (stem ++ [B]) := by
  induction stem with
  | nil => exact .singleton B
  | cons A σ ih =>
    have hA : ¬ Disjoint A.actors B.actors := h A (List.mem_cons.2 (Or.inl rfl))
    have hσ : NoHiddenNonfinal (σ ++ [B]) :=
      ih fun E hE => h E (List.mem_cons.2 (Or.inr hE))
    refine noHiddenNonfinal_cons_of_ne_nil (by intro hnil; cases σ <;> simp at hnil) ?_ hσ
    intro hdisj
    apply hA
    rw [Finset.disjoint_left]
    intro a haA haB
    exact Finset.disjoint_left.1 hdisj haA
      (mem_activeActors_iff.2
        ⟨B, List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), haB⟩)

theorem compress_append_singleton_of_not_disjoint {n : Nat}
    {stem : BlockSchedule n} {B : Block n}
    (h : ∀ A ∈ stem, ¬ Disjoint A.actors B.actors) :
    compress (stem ++ [B]) = stem ++ [B] :=
  compress_eq_self_of_noHiddenNonfinal (noHiddenNonfinal_append_singleton_of_not_disjoint h)

/-- No-merge lemma when the terminating block contains all stem actors (in particular,
when the final block is the full face `J`). -/
theorem noHiddenNonfinal_append_singleton_of_subset {n : Nat}
    {stem : BlockSchedule n} {B : Block n}
    (hsub : activeActors stem ⊆ B.actors) :
    NoHiddenNonfinal (stem ++ [B]) := by
  refine noHiddenNonfinal_append_singleton_of_not_disjoint fun A hA hdisj => ?_
  rcases A.nonempty with ⟨a, ha⟩
  exact Finset.disjoint_left.1 hdisj ha (hsub (mem_activeActors_iff.2 ⟨A, hA, ha⟩))

/-- Compression performs no merges when the final block covers all active actors of the
stem (e.g., `B = faceBlock J hJ` with `activeActors stem ⊆ J`). -/
theorem compress_append_singleton_of_subset {n : Nat}
    {stem : BlockSchedule n} {B : Block n}
    (hsub : activeActors stem ⊆ B.actors) :
    compress (stem ++ [B]) = stem ++ [B] :=
  compress_eq_self_of_noHiddenNonfinal (noHiddenNonfinal_append_singleton_of_subset hsub)

/-- Standalone one-missing-actor compression preimage lemma: for `I = J.erase p` and any
(not necessarily compressed) `stem` supported on `J`, compressing `stem ++ [IBlock]`
either performs no merge at all, or merges exactly one final singleton-`p` block into
its immediate successor `D`, where `D` and all later blocks omit `p`. -/
theorem compress_append_erase_cases {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    {IBlock : Block n} (hI : IBlock.actors = J.erase p)
    (stem : BlockSchedule n) (hstem : activeActors stem ⊆ J) :
    (compress (stem ++ [IBlock]) = stem ++ [IBlock] ∧ NoHiddenNonfinal (stem ++ [IBlock])) ∨
    (∃ pre : BlockSchedule n, ∃ D : Block n, ∃ post : BlockSchedule n,
      stem ++ [IBlock] = pre ++ singletonBlock p :: D :: post ∧
      p ∉ D.actors ∧
      p ∉ activeActors post ∧
      D.actors ⊆ J.erase p ∧
      compress (stem ++ [IBlock]) = pre ++ (singletonBlock p).union D :: post) := by
  induction stem with
  | nil =>
    exact Or.inl ⟨rfl, .singleton IBlock⟩
  | cons B σ ih =>
    have hB : B.actors ⊆ J := fun a ha => hstem (Finset.mem_union.2 (Or.inl ha))
    have hσ : activeActors σ ⊆ J := fun a ha => hstem (Finset.mem_union.2 (Or.inr ha))
    rcases ih hσ with ⟨hcomp, hnh⟩ | ⟨pre, D, post, hraw, hpD, hpPost, hDJ, hcomp⟩
    · by_cases hdisj : Disjoint B.actors (activeActors (σ ++ [IBlock]))
      · have hdisjI : Disjoint B.actors (J.erase p) := by
          rw [Finset.disjoint_left]
          intro a haB haI
          have haI' : a ∈ IBlock.actors := hI.symm ▸ haI
          exact Finset.disjoint_left.1 hdisj haB
            (mem_activeActors_iff.2
              ⟨IBlock, List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))), haI'⟩)
        have hBp : B = singletonBlock p :=
          eq_singletonBlock_of_subset_of_disjoint_erase hB hdisjI
        have hpTail : p ∉ activeActors (σ ++ [IBlock]) :=
          Finset.disjoint_left.1 hdisj (by rw [hBp]; exact Finset.mem_singleton.2 rfl)
        cases hsplit : σ ++ [IBlock] with
        | nil =>
          cases σ <;> simp at hsplit
        | cons D post =>
          rw [hsplit] at hpTail
          have hpD : p ∉ D.actors := fun hpD =>
            hpTail (Finset.mem_union.2 (Or.inl hpD))
          have hpPost : p ∉ activeActors post := fun hpPost =>
            hpTail (Finset.mem_union.2 (Or.inr hpPost))
          have hDJ : D.actors ⊆ J.erase p := by
            intro a haD
            have haAct : a ∈ activeActors (σ ++ [IBlock]) := by
              rw [hsplit]
              exact Finset.mem_union.2 (Or.inl haD)
            have haJ : a ∈ J := by
              rw [activeActors_append, activeActors_singleton, hI] at haAct
              rcases Finset.mem_union.1 haAct with haσ | haI
              · exact hσ haσ
              · exact Finset.erase_subset p J haI
            have hne : a ≠ p := fun hEq => hpD (hEq ▸ haD)
            exact Finset.mem_erase.2 ⟨hne, haJ⟩
          have hinter : B.actors ∩ activeActors (D :: post) = ∅ :=
            inter_eq_empty_iff_disjoint.2 (hsplit ▸ hdisj)
          refine Or.inr ⟨[], D, post, ?_, hpD, hpPost, hDJ, ?_⟩
          · rw [List.cons_append, List.nil_append, hsplit, hBp]
          · rw [List.cons_append, compress, hcomp, hsplit, compressCons,
              ite_eq_left hinter, hBp, List.nil_append]
      · refine Or.inl ⟨?_, ?_⟩
        · rw [List.cons_append, compress, hcomp]
          exact compressCons_eq_cons_of_not_disjoint hdisj
        · rw [List.cons_append]
          exact noHiddenNonfinal_cons_of_ne_nil
            (by intro hnil; cases σ <;> simp at hnil) hdisj hnh
    · have hnot : ¬ Disjoint B.actors (activeActors (compress (σ ++ [IBlock]))) := by
        rw [compress_activeActors]
        intro hdisj
        rcases B.nonempty with ⟨a, haB⟩
        have haJ : a ∈ J := hB haB
        have haAct : a ∈ activeActors (σ ++ [IBlock]) := by
          by_cases hap : a = p
          · rw [hap, hraw]
            exact mem_activeActors_iff.2
              ⟨singletonBlock p, List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))),
                Finset.mem_singleton.2 rfl⟩
          · exact mem_activeActors_iff.2
              ⟨IBlock, List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))),
                hI.symm ▸ Finset.mem_erase.2 ⟨hap, haJ⟩⟩
        exact Finset.disjoint_left.1 hdisj haB haAct
      refine Or.inr ⟨B :: pre, D, post, ?_, hpD, hpPost, hDJ, ?_⟩
      · rw [List.cons_append, List.cons_append, hraw]
      · rw [List.cons_append, compress, compressCons_eq_cons_of_not_disjoint hnot,
          hcomp, List.cons_append]

/-- Stem-level refinement of `compress_append_erase_cases`, separating whether a hidden
singleton-`p` block merges into the terminating block `IBlock` or into an earlier stem
block `D`. -/
theorem compress_append_erase_stem_cases {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    {IBlock : Block n} (hI : IBlock.actors = J.erase p)
    (stem : BlockSchedule n) (hstem : activeActors stem ⊆ J) :
    (compress (stem ++ [IBlock]) = stem ++ [IBlock] ∧ NoHiddenNonfinal (stem ++ [IBlock])) ∨
    (∃ pre : BlockSchedule n,
      stem = pre ++ [singletonBlock p] ∧
      p ∈ J ∧
      compress (stem ++ [IBlock]) = pre ++ [(singletonBlock p).union IBlock]) ∨
    (∃ pre : BlockSchedule n, ∃ D : Block n, ∃ post : BlockSchedule n,
      stem = pre ++ singletonBlock p :: D :: post ∧
      p ∉ D.actors ∧
      p ∉ activeActors post ∧
      D.actors ⊆ J.erase p ∧
      compress (stem ++ [IBlock]) = pre ++ (singletonBlock p).union D :: (post ++ [IBlock])) := by
  rcases compress_append_erase_cases hI stem hstem with
    hno | ⟨pre, D, post, hraw, hpD, hpPost, hDJ, hcomp⟩
  · exact Or.inl hno
  · cases post with
    | nil =>
      have hraw' : stem ++ [IBlock] = (pre ++ [singletonBlock p]) ++ [D] := by
        simpa [List.append_assoc] using hraw
      rcases append_singleton_inj hraw' with ⟨hstemEq, hID⟩
      have hpJ : p ∈ J := by
        apply hstem
        rw [hstemEq]
        exact mem_activeActors_iff.2
          ⟨singletonBlock p, List.mem_append.2 (Or.inr (List.mem_cons.2 (Or.inl rfl))),
            Finset.mem_singleton.2 rfl⟩
      refine Or.inr (Or.inl ⟨pre, hstemEq, hpJ, ?_⟩)
      rw [hcomp, ← hID]
    | cons E rest =>
      rcases exists_append_singleton_of_ne_nil (l := E :: rest) (by intro h; cases h) with
        ⟨postTail, L, hpost⟩
      have hraw' : stem ++ [IBlock] = (pre ++ singletonBlock p :: D :: postTail) ++ [L] := by
        rw [hraw, hpost]
        simp only [List.append_assoc, List.cons_append]
      rcases append_singleton_inj hraw' with ⟨hstemEq, hIL⟩
      have hpPostTail : p ∉ activeActors postTail := by
        intro hp
        apply hpPost
        rw [hpost, activeActors_append]
        exact Finset.mem_union.2 (Or.inl hp)
      refine Or.inr (Or.inr ⟨pre, D, postTail, hstemEq, hpD, hpPostTail, hDJ, ?_⟩)
      rw [hcomp, hpost, ← hIL]

theorem compress_append_erase_of_not_mem {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    {IBlock : Block n} (hI : IBlock.actors = J.erase p)
    {stem : BlockSchedule n} (hstem : activeActors stem ⊆ J)
    (hp : p ∉ activeActors stem) :
    compress (stem ++ [IBlock]) = stem ++ [IBlock] := by
  apply compress_append_singleton_of_subset
  intro a ha
  rw [hI]
  have hne : a ≠ p := fun hEq => hp (hEq ▸ ha)
  exact Finset.mem_erase.2 ⟨hne, hstem ha⟩

/-! ## Flags on a Face -/

/-- A flag on a face `J : Finset (Fin n)`, specified by the first chain view `view i`
in which each owner `i ∈ J` appears. -/
@[ext]
structure Flag {n : Nat} (J : Finset (Fin n)) where
  view : {i // i ∈ J} → Finset (Fin n)
  subset : ∀ i, view i ⊆ J
  self_mem : ∀ i, i.1 ∈ view i
  nested : ∀ i j, view i ⊆ view j ∨ view j ⊆ view i
  coherent : ∀ i j, i.1 ∈ view j → view i ⊆ view j

theorem Flag.nonempty {n : Nat} {J : Finset (Fin n)} (F : Flag J) (i : {i // i ∈ J}) :
    (F.view i).Nonempty :=
  ⟨i.1, F.self_mem i⟩

/-- The final round block corresponding to owner `i`'s view in flag `F`. -/
def Flag.block {n : Nat} {J : Finset (Fin n)} (F : Flag J) (i : {i // i ∈ J}) : Block n where
  actors := F.view i
  nonempty := F.nonempty i

@[simp] theorem Flag.block_actors {n : Nat} {J : Finset (Fin n)} (F : Flag J)
    (i : {i // i ∈ J}) : (F.block i).actors = F.view i := rfl

/-- Every nonempty finite set of owners in a flag has a member whose view contains all
views of members in the set. -/
theorem Flag.exists_max_view_on {n : Nat} {J : Finset (Fin n)} (F : Flag J)
    {S : Finset {i // i ∈ J}} (hS : S.Nonempty) :
    ∃ q ∈ S, ∀ i ∈ S, F.view i ⊆ F.view q := by
  revert hS
  refine Finset.induction_on S ?_ ?_
  · intro h
    rcases h with ⟨x, hx⟩
    simp at hx
  · intro a t _ ih _
    rcases t.eq_empty_or_nonempty with rfl | ht
    · refine ⟨a, Finset.mem_insert.2 (Or.inl rfl), fun i hi => ?_⟩
      rcases Finset.mem_insert.1 hi with rfl | hmem
      · exact fun _ h => h
      · simp at hmem
    · rcases ih ht with ⟨b, hb, hmax⟩
      rcases F.nested a b with hab | hba
      · refine ⟨b, Finset.mem_insert.2 (Or.inr hb), fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact hab
        · exact hmax i hit
      · refine ⟨a, Finset.mem_insert.2 (Or.inl rfl), fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact fun _ h => h
        · exact fun _ h => hba (hmax i hit h)

/-- On any nonempty face `J`, a maximal view of a flag equals `J`. -/
theorem Flag.exists_view_eq_face {n : Nat} {J : Finset (Fin n)} (hJ : J.Nonempty)
    (F : Flag J) : ∃ i : {i // i ∈ J}, F.view i = J := by
  have hS : J.attach.Nonempty := by
    rcases hJ with ⟨x, hx⟩
    exact ⟨⟨x, hx⟩, Finset.mem_attach J ⟨x, hx⟩⟩
  rcases F.exists_max_view_on hS with ⟨q, _, hmax⟩
  refine ⟨q, ?_⟩
  ext a
  constructor
  · exact fun ha => F.subset q ha
  · intro ha
    exact hmax ⟨a, ha⟩ (Finset.mem_attach J ⟨a, ha⟩) (F.self_mem ⟨a, ha⟩)

/-- For any nonempty erased facet `I = J.erase p`, some survivor `q ∈ I` has maximal view
among all survivors, and that view is either `I` or `J`. -/
theorem Flag.exists_dominant_survivor {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hI : (J.erase p).Nonempty) (F : Flag J) :
    ∃ q : {i // i ∈ J}, q.1 ∈ J.erase p ∧
      (∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → F.view i ⊆ F.view q) ∧
      (F.view q = J.erase p ∨ F.view q = J) := by
  let S : Finset {i // i ∈ J} :=
    (J.erase p).attach.image fun x => ⟨x.1, Finset.erase_subset p J x.2⟩
  have hS : S.Nonempty := by
    rcases hI with ⟨x, hx⟩
    exact ⟨⟨x, Finset.erase_subset p J hx⟩,
      Finset.mem_image.2 ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩⟩
  rcases F.exists_max_view_on hS with ⟨q, hqS, hmax⟩
  have hqI : q.1 ∈ J.erase p := by
    rcases Finset.mem_image.1 hqS with ⟨x, _, hxq⟩
    rw [← hxq]
    exact x.2
  have hmaxI : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → F.view i ⊆ F.view q := by
    intro i hi
    have hiS : i ∈ S :=
      Finset.mem_image.2 ⟨⟨i.1, hi⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    exact hmax i hiS
  have hIsub : J.erase p ⊆ F.view q := fun a ha =>
    hmaxI ⟨a, Finset.erase_subset p J ha⟩ ha (F.self_mem ⟨a, Finset.erase_subset p J ha⟩)
  have hcases : F.view q = J.erase p ∨ F.view q = J := by
    by_cases hpq : p ∈ F.view q
    · refine Or.inr ?_
      ext a
      constructor
      · exact fun ha => F.subset q ha
      · intro ha
        by_cases hap : a = p
        · exact hap ▸ hpq
        · exact hIsub (Finset.mem_erase.2 ⟨hap, ha⟩)
    · refine Or.inl ?_
      ext a
      constructor
      · intro ha
        have hap : a ≠ p := fun hEq => hpq (hEq ▸ ha)
        exact Finset.mem_erase.2 ⟨hap, F.subset q ha⟩
      · exact fun ha => hIsub ha
  exact ⟨q, hqI, hmaxI, hcases⟩

/-- Canonical extension of a flag on `J.erase p` to `J` by adding the top level `J` for `p`
while keeping every survivor view unchanged. -/
def Flag.extendToFace {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (F : Flag (J.erase p)) : Flag J where
  view i := if h : i.1 = p then J else F.view ⟨i.1, Finset.mem_erase.2 ⟨h, i.2⟩⟩
  subset i := by
    by_cases h : i.1 = p
    · simp only [dite_eq_left h]
      exact fun _ ha => ha
    · simp only [dite_eq_right h]
      exact fun _ ha => Finset.erase_subset p J (F.subset _ ha)
  self_mem i := by
    by_cases h : i.1 = p
    · simp only [dite_eq_left h]
      exact i.2
    · simp only [dite_eq_right h]
      exact F.self_mem ⟨i.1, Finset.mem_erase.2 ⟨h, i.2⟩⟩
  nested i j := by
    by_cases hi : i.1 = p
    · right
      simp only [dite_eq_left hi]
      by_cases hj : j.1 = p
      · simp only [dite_eq_left hj]
        exact fun _ ha => ha
      · simp only [dite_eq_right hj]
        exact fun _ ha => Finset.erase_subset p J (F.subset _ ha)
    · by_cases hj : j.1 = p
      · left
        simp only [dite_eq_right hi, dite_eq_left hj]
        exact fun _ ha => Finset.erase_subset p J (F.subset _ ha)
      · simp only [dite_eq_right hi, dite_eq_right hj]
        exact F.nested _ _
  coherent i j hij := by
    by_cases hj : j.1 = p
    · simp only [dite_eq_left hj]
      by_cases hi : i.1 = p
      · simp only [dite_eq_left hi]
        exact fun _ ha => ha
      · simp only [dite_eq_right hi]
        exact fun _ ha => Finset.erase_subset p J (F.subset _ ha)
    · simp only [dite_eq_right hj] at hij ⊢
      have hi : i.1 ≠ p := fun hEq =>
        (Finset.mem_erase.1 (F.subset _ hij)).1 hEq
      simp only [dite_eq_right hi]
      exact F.coherent _ _ hij

@[simp] theorem Flag.extendToFace_view_of_eq {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (F : Flag (J.erase p)) {i : {i // i ∈ J}} (hi : i.1 = p) :
    (F.extendToFace).view i = J := by
  simp only [Flag.extendToFace, dite_eq_left hi]

@[simp] theorem Flag.extendToFace_view_of_ne {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (F : Flag (J.erase p)) {i : {i // i ∈ J}} (hi : i.1 ≠ p) :
    (F.extendToFace).view i = F.view ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩ := by
  simp only [Flag.extendToFace, dite_eq_right hi]

/-! ## Weighted Range-Cutoff Flag Representations, Cells, and Full-Cell Injectivity -/

/-- A weighted range-cutoff flag representation on face `J` at threshold `m`. -/
@[ext]
structure FlagRep {n : Nat} (J : Finset (Fin n)) (m : Nat) where
  stem : BlockSchedule n
  flag : Flag J
  stem_actors_subset : activeActors stem ⊆ J
  stem_weight_le : weight stem ≤ m
  cutoff_lt : ∀ i : {i // i ∈ J}, m < weight stem + (flag.view i).card

/-- A flag-cell vertex: owner label together with its compressed finite schedule. -/
@[ext]
structure FlagVertex (n : Nat) where
  owner : Fin n
  schedule : BlockSchedule n

instance {n : Nat} : DecidableEq (FlagVertex n) := fun v w =>
  match decEq v.owner w.owner, decEq v.schedule w.schedule with
  | isTrue ho, isTrue hs => isTrue (FlagVertex.ext ho hs)
  | isFalse ho, _ => isFalse fun h => ho (congrArg FlagVertex.owner h)
  | _, isFalse hs => isFalse fun h => hs (congrArg FlagVertex.schedule h)

/-- Raw finite schedule `stem ++ [U(i)]` associated with owner `i` in `R`. -/
def FlagRep.rawSchedule {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) : BlockSchedule n :=
  R.stem ++ [R.flag.block i]

/-- Admissible vertex assigned to owner `i` by flag representation `R`. -/
def FlagRep.vertex {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) : FlagVertex n where
  owner := i.1
  schedule := compress (R.rawSchedule i)

@[simp] theorem FlagRep.vertex_owner {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    (R.vertex i).owner = i.1 := rfl

@[simp] theorem FlagRep.vertex_schedule {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    (R.vertex i).schedule = compress (R.stem ++ [R.flag.block i]) := rfl

theorem FlagRep.vertex_injective {n m : Nat} {J : Finset (Fin n)} (R : FlagRep J m) :
    Function.Injective R.vertex := by
  intro i j h
  exact Subtype.ext (congrArg FlagVertex.owner h)

theorem FlagRep.vertex_weight {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    weight (R.vertex i).schedule = weight R.stem + (R.flag.view i).card := by
  simp only [FlagRep.vertex_schedule, compress_weight, weight_append, weight_singleton,
    Flag.block_actors]

theorem FlagRep.vertex_weight_gt_cutoff {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    m < weight (R.vertex i).schedule := by
  rw [R.vertex_weight i]
  exact R.cutoff_lt i

theorem FlagRep.vertex_weight_le_max {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    weight (R.vertex i).schedule ≤ weight R.stem + J.card := by
  rw [R.vertex_weight i]
  exact Nat.add_le_add_left (Finset.card_le_card (R.flag.subset i)) _

theorem FlagRep.view_eq_face_iff_weight_eq {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    R.flag.view i = J ↔ weight (R.vertex i).schedule = weight R.stem + J.card := by
  rw [R.vertex_weight i]
  constructor
  · intro h
    rw [h]
  · intro h
    have hcard : (R.flag.view i).card = J.card := Nat.add_left_cancel h
    exact Finset.eq_of_subset_of_card_le (R.flag.subset i) (Nat.le_of_eq hcard.symm)

theorem FlagRep.vertex_schedule_of_view_eq_face {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) {i : {i // i ∈ J}} (hview : R.flag.view i = J) :
    (R.vertex i).schedule = R.stem ++ [R.flag.block i] := by
  rw [FlagRep.vertex_schedule]
  apply compress_append_singleton_of_subset
  rw [Flag.block_actors, hview]
  exact R.stem_actors_subset

theorem FlagRep.vertex_activeActors {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    activeActors (R.vertex i).schedule = activeActors R.stem ∪ R.flag.view i := by
  simp only [FlagRep.vertex_schedule, compress_activeActors, activeActors_append,
    activeActors_singleton, Flag.block_actors]

/-- The full cell of a flag representation on `J`: the image of all owners in `J`. -/
def FlagRep.cell {n m : Nat} {J : Finset (Fin n)} (R : FlagRep J m) :
    Finset (FlagVertex n) :=
  J.attach.image R.vertex

theorem FlagRep.mem_cell_iff {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (v : FlagVertex n) :
    v ∈ R.cell ↔ ∃ i : {i // i ∈ J}, R.vertex i = v := by
  simp [FlagRep.cell]

theorem FlagRep.vertex_mem_cell {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) (i : {i // i ∈ J}) :
    R.vertex i ∈ R.cell :=
  (R.mem_cell_iff (R.vertex i)).2 ⟨i, rfl⟩

theorem FlagRep.cell_eq_univ_image {n m : Nat} {J : Finset (Fin n)}
    (R : FlagRep J m) [Fintype {i // i ∈ J}] :
    R.cell = Finset.univ.image R.vertex := by
  ext v
  simp [FlagRep.cell]

/-- A full flag cell on `J` has cardinality `J.card`. -/
theorem FlagRep.card_cell {n m : Nat} {J : Finset (Fin n)} (R : FlagRep J m) :
    R.cell.card = J.card := by
  rw [FlagRep.cell, Finset.card_image_of_injective _ R.vertex_injective, Finset.card_attach]

/-- The owner labels of a full flag cell recover its face `J`. -/
theorem FlagRep.owners_cell {n m : Nat} {J : Finset (Fin n)} (R : FlagRep J m) :
    R.cell.image FlagVertex.owner = J := by
  ext a
  simp only [Finset.mem_image, FlagRep.mem_cell_iff]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact i.2
  · intro ha
    exact ⟨R.vertex ⟨a, ha⟩, ⟨⟨a, ha⟩, rfl⟩, rfl⟩

theorem FlagRep.face_eq_of_cell_eq {n m : Nat} {J₁ J₂ : Finset (Fin n)}
    {R₁ : FlagRep J₁ m} {R₂ : FlagRep J₂ m} (h : R₁.cell = R₂.cell) :
    J₁ = J₂ := by
  rw [← R₁.owners_cell, ← R₂.owners_cell, h]

theorem FlagRep.vertex_eq_of_cell_eq {n m : Nat} {J : Finset (Fin n)}
    {R₁ R₂ : FlagRep J m} (h : R₁.cell = R₂.cell) (i : {i // i ∈ J}) :
    R₁.vertex i = R₂.vertex i := by
  have hmem : R₁.vertex i ∈ R₂.cell := h ▸ R₁.vertex_mem_cell i
  rcases (R₂.mem_cell_iff _).1 hmem with ⟨j, hj⟩
  have hij : j = i := Subtype.ext (congrArg FlagVertex.owner hj)
  exact hj.symm.trans (congrArg R₂.vertex hij)

/-- Full-cell injectivity: a flag representation on `J` is uniquely determined by its
full cell of vertices. -/
theorem FlagRep.eq_of_cell_eq {n m : Nat} {J : Finset (Fin n)}
    {R₁ R₂ : FlagRep J m} (h : R₁.cell = R₂.cell) :
    R₁ = R₂ := by
  rcases J.eq_empty_or_nonempty with rfl | hJ
  · have hstem₁ : R₁.stem = [] := eq_nil_of_activeActors_subset_empty R₁.stem_actors_subset
    have hstem₂ : R₂.stem = [] := eq_nil_of_activeActors_subset_empty R₂.stem_actors_subset
    apply FlagRep.ext
    · exact hstem₁.trans hstem₂.symm
    · apply Flag.ext
      funext i
      exact (Finset.notMem_empty i.val i.property).elim
  · have hv : ∀ i : {i // i ∈ J}, R₁.vertex i = R₂.vertex i :=
      FlagRep.vertex_eq_of_cell_eq h
    rcases R₁.flag.exists_view_eq_face hJ with ⟨i₁, hi₁⟩
    rcases R₂.flag.exists_view_eq_face hJ with ⟨i₂, hi₂⟩
    have hw₁ : weight R₁.stem + J.card = weight R₂.stem + (R₂.flag.view i₁).card := by
      have hsched := congrArg (fun v => weight v.schedule) (hv i₁)
      rw [R₁.vertex_weight i₁, R₂.vertex_weight i₁, hi₁] at hsched
      exact hsched
    have hw₂ : weight R₁.stem + (R₁.flag.view i₂).card = weight R₂.stem + J.card := by
      have hsched := congrArg (fun v => weight v.schedule) (hv i₂)
      rw [R₁.vertex_weight i₂, R₂.vertex_weight i₂, hi₂] at hsched
      exact hsched
    have hle₁ : weight R₁.stem ≤ weight R₂.stem := by
      have hcard := Finset.card_le_card (R₂.flag.subset i₁)
      omega
    have hle₂ : weight R₂.stem ≤ weight R₁.stem := by
      have hcard := Finset.card_le_card (R₁.flag.subset i₂)
      omega
    have hweq : weight R₁.stem = weight R₂.stem := Nat.le_antisymm hle₁ hle₂
    have hi₁₂ : R₂.flag.view i₁ = J := by
      have hcard : (R₂.flag.view i₁).card = J.card := by omega
      exact Finset.eq_of_subset_of_card_le (R₂.flag.subset i₁) (Nat.le_of_eq hcard.symm)
    have hstem : R₁.stem = R₂.stem := by
      have hsched := congrArg FlagVertex.schedule (hv i₁)
      rw [R₁.vertex_schedule_of_view_eq_face hi₁,
          R₂.vertex_schedule_of_view_eq_face hi₁₂] at hsched
      exact (append_singleton_inj hsched).1
    apply FlagRep.ext hstem
    apply Flag.ext
    funext i
    have hsched := congrArg FlagVertex.schedule (hv i)
    simp only [FlagRep.vertex_schedule, hstem] at hsched
    exact congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hsched)

theorem FlagRep.cell_injective {n m : Nat} {J : Finset (Fin n)} :
    Function.Injective (FlagRep.cell (n := n) (J := J) (m := m)) :=
  fun _ _ h => FlagRep.eq_of_cell_eq h

/-! ## Boundary Facet Extension and Uniqueness When `p` Is Absent -/

/-- Canonical extension of a flag representation on a nonempty erased facet `J.erase p`
to the full face `J`, preserving the stem and every survivor view and assigning view `J`
to the missing actor `p`. -/
def FlagRep.extendToFace {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hI : (J.erase p).Nonempty) (R : FlagRep (J.erase p) m) : FlagRep J m where
  stem := R.stem
  flag := R.flag.extendToFace
  stem_actors_subset := fun _ ha => Finset.erase_subset p J (R.stem_actors_subset ha)
  stem_weight_le := R.stem_weight_le
  cutoff_lt i := by
    by_cases hi : i.1 = p
    · rw [Flag.extendToFace_view_of_eq R.flag hi]
      rcases hI with ⟨q, hq⟩
      have hqlt := R.cutoff_lt ⟨q, hq⟩
      have hcard : (R.flag.view ⟨q, hq⟩).card ≤ J.card :=
        Finset.card_le_card (fun _ ha => Finset.erase_subset p J (R.flag.subset ⟨q, hq⟩ ha))
      omega
    · rw [Flag.extendToFace_view_of_ne R.flag hi]
      exact R.cutoff_lt ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩

theorem FlagRep.extendToFace_vertex_of_ne {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hI : (J.erase p).Nonempty) (R : FlagRep (J.erase p) m)
    {i : {i // i ∈ J}} (hi : i.1 ≠ p) :
    (R.extendToFace hI).vertex i = R.vertex ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩ := by
  apply FlagVertex.ext
  · rfl
  · simp only [FlagRep.vertex_schedule, FlagRep.extendToFace]
    have hblk : (R.flag.extendToFace).block i =
        R.flag.block ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩ := by
      apply Block.ext
      exact Flag.extendToFace_view_of_ne R.flag hi
    rw [hblk]

theorem FlagRep.extendToFace_cell_erase {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ J) (hI : (J.erase p).Nonempty) (R : FlagRep (J.erase p) m) :
    (R.extendToFace hI).cell.erase ((R.extendToFace hI).vertex ⟨p, hp⟩) = R.cell := by
  ext v
  simp only [Finset.mem_erase, FlagRep.mem_cell_iff]
  constructor
  · rintro ⟨hne, i, rfl⟩
    have hi : i.1 ≠ p := fun hEq =>
      hne (congrArg (R.extendToFace hI).vertex (Subtype.ext hEq))
    exact ⟨⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩, (R.extendToFace_vertex_of_ne hI hi).symm⟩
  · rintro ⟨j, rfl⟩
    have hjne : j.1 ≠ p := (Finset.mem_erase.1 j.2).1
    have hjJ : j.1 ∈ J := Finset.erase_subset p J j.2
    have hv : (R.extendToFace hI).vertex ⟨j.1, hjJ⟩ = R.vertex j :=
      R.extendToFace_vertex_of_ne hI (i := ⟨j.1, hjJ⟩) hjne
    refine ⟨?_, ⟨j.1, hjJ⟩, hv⟩
    intro heq
    exact hjne (congrArg FlagVertex.owner heq)

/-- If a flag representation `R₁` on `J` has no `p` in its stem and every survivor view
stays inside `I = J.erase p`, then any representation `R₂` on `J` sharing all survivor
vertices with `R₁` must equal `R₁`. -/
theorem FlagRep.eq_of_survivor_vertices_eq_of_p_absent {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    {R₁ R₂ : FlagRep J m}
    (hsurv : ∀ i : {i // i ∈ J}, i.1 ≠ p → R₁.vertex i = R₂.vertex i)
    (hpStem : p ∉ activeActors R₁.stem)
    (hpViews : ∀ i : {i // i ∈ J}, i.1 ≠ p → R₁.flag.view i ⊆ J.erase p) :
    R₁ = R₂ := by
  rcases R₁.flag.exists_dominant_survivor hI with ⟨q₁, hq₁I, _, hq₁cases⟩
  rcases R₂.flag.exists_dominant_survivor hI with ⟨q₂, hq₂I, hq₂max, hq₂cases⟩
  have hq₁ne : q₁.1 ≠ p := (Finset.mem_erase.1 hq₁I).1
  have hq₂ne : q₂.1 ≠ p := (Finset.mem_erase.1 hq₂I).1
  have hview₁q₁ : R₁.flag.view q₁ = J.erase p := by
    rcases hq₁cases with hEq | hEq
    · exact hEq
    · have hpIn : p ∈ J.erase p := hpViews q₁ hq₁ne (by simpa only [hEq] using hp)
      exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
  have hpNotAct₂ : p ∉ activeActors (R₂.vertex q₂).schedule := by
    rw [← hsurv q₂ hq₂ne, R₁.vertex_activeActors q₂]
    intro hmem
    rcases Finset.mem_union.1 hmem with hst | hvw
    · exact hpStem hst
    · exact (Finset.mem_erase.1 (hpViews q₂ hq₂ne hvw)).1 rfl
  rw [R₂.vertex_activeActors q₂] at hpNotAct₂
  have hpStem₂ : p ∉ activeActors R₂.stem := fun h =>
    hpNotAct₂ (Finset.mem_union.2 (Or.inl h))
  have hpView₂q₂ : p ∉ R₂.flag.view q₂ := fun h =>
    hpNotAct₂ (Finset.mem_union.2 (Or.inr h))
  have hview₂q₂ : R₂.flag.view q₂ = J.erase p := by
    rcases hq₂cases with hEq | hEq
    · exact hEq
    · exact (hpView₂q₂ (by simpa only [hEq] using hp)).elim
  have hpViews₂ : ∀ i : {i // i ∈ J}, i.1 ≠ p → R₂.flag.view i ⊆ J.erase p := by
    intro i hi
    have hiI : i.1 ∈ J.erase p := Finset.mem_erase.2 ⟨hi, i.2⟩
    rw [← hview₂q₂]
    exact hq₂max i hiI
  have hw₁ : weight R₁.stem + (J.erase p).card = weight R₂.stem + (R₂.flag.view q₁).card := by
    have hsched := congrArg (fun v => weight v.schedule) (hsurv q₁ hq₁ne)
    rw [R₁.vertex_weight q₁, R₂.vertex_weight q₁, hview₁q₁] at hsched
    exact hsched
  have hw₂ : weight R₁.stem + (R₁.flag.view q₂).card = weight R₂.stem + (J.erase p).card := by
    have hsched := congrArg (fun v => weight v.schedule) (hsurv q₂ hq₂ne)
    rw [R₁.vertex_weight q₂, R₂.vertex_weight q₂, hview₂q₂] at hsched
    exact hsched
  have hle₁ : weight R₁.stem ≤ weight R₂.stem := by
    have hcard := Finset.card_le_card (hpViews₂ q₁ hq₁ne)
    omega
  have hle₂ : weight R₂.stem ≤ weight R₁.stem := by
    have hcard := Finset.card_le_card (hpViews q₂ hq₂ne)
    omega
  have hweq : weight R₁.stem = weight R₂.stem := Nat.le_antisymm hle₁ hle₂
  have hview₂q₁ : R₂.flag.view q₁ = J.erase p := by
    have hcard : (R₂.flag.view q₁).card = (J.erase p).card := by omega
    exact Finset.eq_of_subset_of_card_le (hpViews₂ q₁ hq₁ne) (Nat.le_of_eq hcard.symm)
  have hsub₁ : activeActors R₁.stem ⊆ (R₁.flag.block q₁).actors := by
    intro a ha
    rw [Flag.block_actors, hview₁q₁]
    have hne : a ≠ p := fun hEq => hpStem (hEq ▸ ha)
    exact Finset.mem_erase.2 ⟨hne, R₁.stem_actors_subset ha⟩
  have hsub₂ : activeActors R₂.stem ⊆ (R₂.flag.block q₁).actors := by
    intro a ha
    rw [Flag.block_actors, hview₂q₁]
    have hne : a ≠ p := fun hEq => hpStem₂ (hEq ▸ ha)
    exact Finset.mem_erase.2 ⟨hne, R₂.stem_actors_subset ha⟩
  have hstem : R₁.stem = R₂.stem := by
    have hsched := congrArg FlagVertex.schedule (hsurv q₁ hq₁ne)
    rw [FlagRep.vertex_schedule, FlagRep.vertex_schedule,
        compress_append_singleton_of_subset hsub₁,
        compress_append_singleton_of_subset hsub₂] at hsched
    exact (append_singleton_inj hsched).1
  apply FlagRep.ext hstem
  apply Flag.ext
  funext i
  by_cases hi : i.1 = p
  · have hJ : J.Nonempty := ⟨p, hp⟩
    have hv₁ : R₁.flag.view i = J := by
      rcases R₁.flag.exists_view_eq_face hJ with ⟨k, hk⟩
      by_cases hkp : k.1 = p
      · have hik : i = k := Subtype.ext (hi.trans hkp.symm)
        exact hik ▸ hk
      · have hpIn : p ∈ J.erase p := hpViews k hkp (by simpa only [hk] using hp)
        exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
    have hv₂ : R₂.flag.view i = J := by
      rcases R₂.flag.exists_view_eq_face hJ with ⟨k, hk⟩
      by_cases hkp : k.1 = p
      · have hik : i = k := Subtype.ext (hi.trans hkp.symm)
        exact hik ▸ hk
      · have hpIn : p ∈ J.erase p := hpViews₂ k hkp (by simpa only [hk] using hp)
        exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
    exact hv₁.trans hv₂.symm
  · have hsched := congrArg FlagVertex.schedule (hsurv i hi)
    simp only [FlagRep.vertex_schedule, hstem] at hsched
    exact congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hsched)

/-- Every flag representation `R₀` on a nonempty erased facet `J.erase p` has a unique
extension to a flag representation on `J` whose cell contains `R₀.cell`, namely
`R₀.extendToFace hI`. -/
theorem FlagRep.eq_extendToFace_of_cell_subset {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    {R₀ : FlagRep (J.erase p) m} {R : FlagRep J m}
    (hsub : R₀.cell ⊆ R.cell) :
    R = R₀.extendToFace hI := by
  refine (FlagRep.eq_of_survivor_vertices_eq_of_p_absent hp hI ?_ ?_ ?_).symm
  · intro i hi
    let i' : {x // x ∈ J.erase p} := ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩
    have hv : (R₀.extendToFace hI).vertex i = R₀.vertex i' :=
      R₀.extendToFace_vertex_of_ne hI hi
    have hmem : R₀.vertex i' ∈ R.cell := hsub (R₀.vertex_mem_cell i')
    rcases (R.mem_cell_iff _).1 hmem with ⟨j, hj⟩
    have hij : j = i := Subtype.ext (congrArg FlagVertex.owner hj)
    exact hv.trans (hj.symm.trans (congrArg R.vertex hij))
  · intro hpAct
    exact (Finset.mem_erase.1 (R₀.stem_actors_subset hpAct)).1 rfl
  · intro i hi
    change R₀.flag.extendToFace.view i ⊆ J.erase p
    rw [Flag.extendToFace_view_of_ne R₀.flag hi]
    exact R₀.flag.subset ⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
