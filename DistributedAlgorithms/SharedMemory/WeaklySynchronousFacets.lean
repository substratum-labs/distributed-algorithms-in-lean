import DistributedAlgorithms.SharedMemory.WeaklySynchronousFlags

/-!
# Missing-Owner Facet Classification for Weakly Synchronous Flag Cells

This module proves the codimension-one missing-owner facet classification for weighted
weakly synchronous flag representations (`FlagRep J m`) at a missing owner `p ∈ J` with
nonempty surviving facet `I = J.erase p`.

* **Boundary case (`IsBoundaryFacet p R`)**: when every surviving vertex support excludes
  `p`, `R` restricts to `R₀ : FlagRep (J.erase p) m` with exact surviving vertices,
  `R₀.extendToFace hI = R`, and every `T : FlagRep J m` agreeing with `R` on `I` equals
  `R`.
* **Interior case (`IsInteriorFacet p R`)**: when some surviving vertex support contains
  `p`, there exists a unique partner `S : FlagRep J m` with `S ≠ R`, `S.cell ≠ R.cell`,
  `AgreeExcept p R S`, and every `T : FlagRep J m` agreeing with `R` on `I` satisfies
  `T = R ∨ T = S`.
-/

namespace DistributedAlgorithms.SharedMemory.WeaklySynchronous

/-! ## Elementary Finset and Compression Helpers -/

private theorem inter_eq_empty_of_forall {α : Type*} [DecidableEq α] {s t : Finset α}
    (h : ∀ a, a ∈ s → a ∉ t) : s ∩ t = ∅ := by
  ext a
  constructor
  · intro ha
    rcases Finset.mem_inter.1 ha with ⟨has, hat⟩
    exact (h a has hat).elim
  · intro ha
    simp at ha

private theorem card_union_singleton_of_not_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∉ s) :
    (s ∪ {a}).card = s.card + 1 := by
  have hdisj : Disjoint s {a} := by
    rw [Finset.disjoint_left]
    intro x hx hxa
    rw [Finset.mem_singleton] at hxa
    exact ha (hxa ▸ hx)
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]

private theorem card_erase_add_one_of_mem {α : Type*} [DecidableEq α]
    {s : Finset α} {a : α} (ha : a ∈ s) :
    (s.erase a).card + 1 = s.card := by
  have eq := Finset.card_erase_of_mem ha
  have positive := Finset.card_pos.mpr ⟨a, ha⟩
  omega

private theorem card_pair_of_ne {α : Type*} [DecidableEq α] {a b : α} (h : a ≠ b) :
    ({a, b} : Finset α).card = 2 := by
  have hunion : ({b} : Finset α) ∪ {a} = {a, b} := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    exact or_comm
  have hnot : a ∉ ({b} : Finset α) := by
    rw [Finset.mem_singleton]
    exact h
  rw [← hunion, card_union_singleton_of_not_mem hnot, Finset.card_singleton]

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

private theorem compress_ne_nil_of_ne_nil {n : Nat} {σ : BlockSchedule n} (h : σ ≠ []) :
    compress σ ≠ [] := by
  cases σ with
  | nil => exact (h rfl).elim
  | cons B rest =>
    simp only [compress]
    cases compress rest with
    | nil => simp [compressCons]
    | cons D τ =>
      simp only [compressCons]
      split <;> simp

private theorem compress_append_eq_of_compress_eq {n : Nat}
    (pre tail₁ tail₂ : BlockSchedule n) (h : compress tail₁ = compress tail₂) :
    compress (pre ++ tail₁) = compress (pre ++ tail₂) := by
  induction pre with
  | nil => exact h
  | cons B pre ih =>
    simp only [List.cons_append, compress, ih]

private theorem compress_eq_self_cons {n : Nat} {B : Block n} {σ : BlockSchedule n}
    (h : compress (B :: σ) = B :: σ) :
    compress σ = σ ∧ (σ ≠ [] → B.actors ∩ activeActors σ ≠ ∅) := by
  have hlen : (compress σ).length ≤ σ.length := compress_length_le σ
  simp only [compress] at h
  cases hτ : compress σ with
  | nil =>
    rw [hτ] at h
    simp only [compressCons, List.cons.injEq] at h
    refine ⟨h.2, fun hne => (hne h.2.symm).elim⟩
  | cons D ρ =>
    rw [hτ] at h hlen
    simp only [compressCons] at h
    split at h
    · have hl := congrArg List.length h
      simp only [List.length_cons] at hl hlen
      omega
    · rename_i hneInter
      simp only [List.cons.injEq] at h
      refine ⟨h.2, fun _ => ?_⟩
      rw [← h.2]
      exact hneInter

private theorem compress_eq_self_append_not_inter_empty {n : Nat}
    {pre : BlockSchedule n} {B : Block n} {tail : BlockSchedule n}
    (h : compress (pre ++ B :: tail) = pre ++ B :: tail) (htail : tail ≠ []) :
    B.actors ∩ activeActors tail ≠ ∅ := by
  induction pre with
  | nil =>
    rw [List.nil_append] at h
    exact (compress_eq_self_cons h).2 htail
  | cons A pre ih =>
    rw [List.cons_append] at h
    exact ih (compress_eq_self_cons h).1

private theorem exists_last_occurrence {n : Nat} {p : Fin n} {τ : BlockSchedule n}
    (hp : p ∈ activeActors τ) :
    ∃ pre : BlockSchedule n, ∃ S : Block n, ∃ post : BlockSchedule n,
      τ = pre ++ S :: post ∧ p ∈ S.actors ∧ p ∉ activeActors post := by
  induction τ with
  | nil =>
    simp [activeActors] at hp
  | cons B rest ih =>
    by_cases hprest : p ∈ activeActors rest
    · rcases ih hprest with ⟨pre, S, post, hEq, hpS, hpPost⟩
      exact ⟨B :: pre, S, post, by rw [List.cons_append, hEq], hpS, hpPost⟩
    · have hpB : p ∈ B.actors := by
        rw [activeActors_cons, Finset.mem_union] at hp
        rcases hp with h | h
        · exact h
        · exact (hprest h).elim
      exact ⟨[], B, rest, rfl, hpB, hprest⟩

private theorem last_occurrence_unique {n : Nat} {p : Fin n}
    {pre₁ pre₂ post₁ post₂ : BlockSchedule n} {S₁ S₂ : Block n}
    (heq : pre₁ ++ S₁ :: post₁ = pre₂ ++ S₂ :: post₂)
    (hp₁ : p ∈ S₁.actors) (hpost₁ : p ∉ activeActors post₁)
    (hp₂ : p ∈ S₂.actors) (hpost₂ : p ∉ activeActors post₂) :
    pre₁ = pre₂ ∧ S₁ = S₂ ∧ post₁ = post₂ := by
  induction pre₁ generalizing pre₂ with
  | nil =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      exact ⟨rfl, heq.1, heq.2⟩
    | cons B pre₂' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hpPost : p ∈ activeActors post₁ := by
        rw [heq.2, activeActors_append, activeActors_cons]
        exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl hp₂)))
      exact (hpost₁ hpPost).elim
  | cons A pre₁' ih =>
    cases pre₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      have hpPost : p ∈ activeActors post₂ := by
        rw [← heq.2, activeActors_append, activeActors_cons]
        exact Finset.mem_union.2 (Or.inr (Finset.mem_union.2 (Or.inl hp₁)))
      exact (hpost₂ hpPost).elim
    | cons B pre₂' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases ih heq.2 with ⟨hpre, hS, hpost⟩
      exact ⟨by rw [heq.1, hpre], hS, hpost⟩

/-- Splitting a last `p`-occurrence block `(singletonBlock p).union D` into
`singletonBlock p :: D` before a nonempty `p`-free tail leaves compression unchanged. -/
private theorem compress_singleton_union_split {n : Nat} {p : Fin n}
    {D : Block n} {tail : BlockSchedule n}
    (hpD : p ∉ D.actors) (hpTail : p ∉ activeActors tail) (htail : tail ≠ []) :
    compress (singletonBlock p :: D :: tail) =
      compress ((singletonBlock p).union D :: tail) := by
  have hne : compress tail ≠ [] := compress_ne_nil_of_ne_nil htail
  cases hρ : compress tail with
  | nil => exact (hne hρ).elim
  | cons E rest =>
    have hpER : p ∉ activeActors (E :: rest) := by
      rw [← hρ, compress_activeActors]
      exact hpTail
    have hcomp1 : compress (singletonBlock p :: D :: tail) =
        compressCons (singletonBlock p) (compressCons D (E :: rest)) := by
      simp only [compress, hρ]
    have hcomp2 : compress ((singletonBlock p).union D :: tail) =
        compressCons ((singletonBlock p).union D) (E :: rest) := by
      simp only [compress, hρ]
    rw [hcomp1, hcomp2]
    by_cases hD : D.actors ∩ activeActors (E :: rest) = ∅
    · have hS : ((singletonBlock p).union D).actors ∩ activeActors (E :: rest) = ∅ := by
        apply inter_eq_empty_of_forall
        intro a haS haER
        rcases Finset.mem_union.1 haS with hap | haD
        · rw [singletonBlock_actors, Finset.mem_singleton] at hap
          exact hpER (hap ▸ haER)
        · have hmem : a ∈ D.actors ∩ activeActors (E :: rest) :=
            Finset.mem_inter.2 ⟨haD, haER⟩
          rw [hD] at hmem
          simp at hmem
      have hP : (singletonBlock p).actors ∩ activeActors (D.union E :: rest) = ∅ := by
        apply inter_eq_empty_of_forall
        intro a hap haAct
        rw [singletonBlock_actors, Finset.mem_singleton] at hap
        subst a
        rw [activeActors_cons] at haAct
        rcases Finset.mem_union.1 haAct with haDE | haRest
        · rcases Finset.mem_union.1 haDE with hpD' | hpE
          · exact hpD hpD'
          · exact hpER (Finset.mem_union.2 (Or.inl hpE))
        · exact hpER (Finset.mem_union.2 (Or.inr haRest))
      simp only [compressCons, ite_eq_left hD, ite_eq_left hP, ite_eq_left hS]
      congr 1
      apply Block.ext
      exact (Finset.union_assoc _ _ _).symm
    · have hS : ((singletonBlock p).union D).actors ∩ activeActors (E :: rest) ≠ ∅ := by
        intro hEq
        apply hD
        apply inter_eq_empty_of_forall
        intro a haD haER
        have hmem : a ∈ ((singletonBlock p).union D).actors ∩ activeActors (E :: rest) :=
          Finset.mem_inter.2 ⟨Finset.mem_union.2 (Or.inr haD), haER⟩
        rw [hEq] at hmem
        simp at hmem
      have hP : (singletonBlock p).actors ∩ activeActors (D :: E :: rest) = ∅ := by
        apply inter_eq_empty_of_forall
        intro a hap haAct
        rw [singletonBlock_actors, Finset.mem_singleton] at hap
        subst a
        rw [activeActors_cons] at haAct
        rcases Finset.mem_union.1 haAct with hpD' | hpER'
        · exact hpD hpD'
        · exact hpER hpER'
      simp only [compressCons, ite_eq_right hD, ite_eq_left hP, ite_eq_right hS]

/-- Shifting a trailing `singletonBlock p` from the stem into a `p`-free final block
leaves the compressed schedule unchanged. -/
private theorem compress_append_singleton_p_append {n : Nat} {p : Fin n}
    (τ : BlockSchedule n) {U : Block n} (hpU : p ∉ U.actors) :
    compress ((τ ++ [singletonBlock p]) ++ [U]) =
      compress (τ ++ [(singletonBlock p).union U]) := by
  have htail : compress (singletonBlock p :: [U]) = compress [(singletonBlock p).union U] := by
    have hP : (singletonBlock p).actors ∩ activeActors [U] = ∅ := by
      apply inter_eq_empty_of_forall
      intro a hap haU
      rw [singletonBlock_actors, Finset.mem_singleton] at hap
      rw [activeActors_singleton] at haU
      exact hpU (hap ▸ haU)
    simp only [compress, compressCons, ite_eq_left hP]
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    compress_append_eq_of_compress_eq τ (singletonBlock p :: [U])
      [(singletonBlock p).union U] htail

/-! ## Flag Minimum View and Missing-Owner View Classification -/

/-- Every nonempty finite set of owners in a flag has a member whose view is contained in
all views of members in the set. -/
theorem Flag.exists_min_view_on {n : Nat} {J : Finset (Fin n)} (F : Flag J)
    {S : Finset {i // i ∈ J}} (hS : S.Nonempty) :
    ∃ q ∈ S, ∀ i ∈ S, F.view q ⊆ F.view i := by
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
    · rcases ih ht with ⟨b, hb, hmin⟩
      rcases F.nested a b with hab | hba
      · refine ⟨a, Finset.mem_insert.2 (Or.inl rfl), fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact fun _ h => h
        · exact fun _ h => hmin i hit (hab h)
      · refine ⟨b, Finset.mem_insert.2 (Or.inr hb), fun i hi => ?_⟩
        rcases Finset.mem_insert.1 hi with rfl | hit
        · exact hba
        · exact hmin i hit

private def Flag.withMissingView {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (F : Flag J) (W : Finset (Fin n))
    (hWsub : W ⊆ J) (hpW : p ∈ W)
    (hWwith : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ F.view i → W ⊆ F.view i)
    (hWwithout : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ F.view i → F.view i ⊆ W)
    (hWcoh : ∀ i : {i // i ∈ J}, i.1 ≠ p → i.1 ∈ W → F.view i ⊆ W) :
    Flag J where
  view i := if i.1 = p then W else F.view i
  subset i := by
    by_cases hi : i.1 = p
    · simp only [ite_eq_left hi]
      exact hWsub
    · simp only [ite_eq_right hi]
      exact F.subset i
  self_mem i := by
    by_cases hi : i.1 = p
    · simp only [ite_eq_left hi]
      rw [hi]
      exact hpW
    · simp only [ite_eq_right hi]
      exact F.self_mem i
  nested i j := by
    by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
    · simp only [ite_eq_left hi, ite_eq_left hj]
      exact Or.inl (fun _ h => h)
    · simp only [ite_eq_left hi, ite_eq_right hj]
      by_cases hpj : p ∈ F.view j
      · exact Or.inl (hWwith j hj hpj)
      · exact Or.inr (hWwithout j hj hpj)
    · simp only [ite_eq_right hi, ite_eq_left hj]
      by_cases hpi : p ∈ F.view i
      · exact Or.inr (hWwith i hi hpi)
      · exact Or.inl (hWwithout i hi hpi)
    · simp only [ite_eq_right hi, ite_eq_right hj]
      exact F.nested i j
  coherent i j h := by
    by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
    · simp only [ite_eq_left hi, ite_eq_left hj]
      exact fun _ hx => hx
    · simp only [ite_eq_left hi, ite_eq_right hj] at h ⊢
      rw [hi] at h
      exact hWwith j hj h
    · simp only [ite_eq_right hi, ite_eq_left hj] at h ⊢
      exact hWcoh i hi h
    · simp only [ite_eq_right hi, ite_eq_right hj] at h ⊢
      exact F.coherent i j h

/-- Reusable classification of all possible missing-owner views extending fixed survivor
views when at least one survivor view contains `p`. There are exactly two distinct valid
flags on `J` agreeing with `F` on `J.erase p`:
1. `F₁`, assigning `p` the minimal surviving view containing `p`;
2. `F₂`, assigning `p` either `{p}` (when all surviving views contain `p`) or
   `F.view i_max ∪ {p}` (where `F.view i_max` is the maximal surviving view omitting `p`). -/
theorem Flag.classify_missing_owner_view {n : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ J) (F : Flag J)
    (hwith : ∃ i : {i // i ∈ J}, i.1 ≠ p ∧ p ∈ F.view i) :
    ∃ (F₁ F₂ : Flag J) (i_min : {i // i ∈ J}),
      F₁ ≠ F₂ ∧
      i_min.1 ≠ p ∧ p ∈ F.view i_min ∧
      F₁.view ⟨p, hp⟩ = F.view i_min ∧
      (∀ i : {i // i ∈ J}, i.1 ≠ p → F₁.view i = F.view i) ∧
      (∀ i : {i // i ∈ J}, i.1 ≠ p → F₂.view i = F.view i) ∧
      (((∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ F.view i) ∧ F₂.view ⟨p, hp⟩ = {p}) ∨
        (∃ i_max : {i // i ∈ J}, i_max.1 ≠ p ∧ p ∉ F.view i_max ∧
          F₂.view ⟨p, hp⟩ = F.view i_max ∪ {p})) ∧
      ∀ G : Flag J, (∀ i : {i // i ∈ J}, i.1 ≠ p → G.view i = F.view i) → G = F₁ ∨ G = F₂ := by
  let Swith : Finset {i // i ∈ J} :=
    J.attach.filter (fun i => i.1 ≠ p ∧ p ∈ F.view i)
  let Swithout : Finset {i // i ∈ J} :=
    J.attach.filter (fun i => i.1 ≠ p ∧ p ∉ F.view i)
  have hSwith : Swith.Nonempty := by
    rcases hwith with ⟨i₀, hi₀ne, hp₀⟩
    exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_attach J i₀, hi₀ne, hp₀⟩⟩
  rcases F.exists_min_view_on hSwith with ⟨i_min, hi_min_mem, hmin_raw⟩
  rcases (Finset.mem_filter.1 hi_min_mem).2 with ⟨hi_min_ne, hp_min⟩
  have hmin : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ F.view i → F.view i_min ⊆ F.view i :=
    fun i hi hpi => hmin_raw i (Finset.mem_filter.2 ⟨Finset.mem_attach J i, hi, hpi⟩)
  let F₁ : Flag J :=
    F.withMissingView (F.view i_min) (F.subset i_min) hp_min hmin
      (fun i _ hpi => by
        rcases F.nested i i_min with h | h
        · exact h
        · exact (hpi (h hp_min)).elim)
      (fun i _ himem => F.coherent i i_min himem)
  have hF₁p : F₁.view ⟨p, hp⟩ = F.view i_min := by
    change (if (⟨p, hp⟩ : {i // i ∈ J}).1 = p then F.view i_min else F.view ⟨p, hp⟩) =
      F.view i_min
    rw [ite_eq_left rfl]
  have hF₁surv : ∀ i : {i // i ∈ J}, i.1 ≠ p → F₁.view i = F.view i := by
    intro i hi
    change (if i.1 = p then F.view i_min else F.view i) = F.view i
    rw [ite_eq_right hi]
  rcases Swithout.eq_empty_or_nonempty with hEmpty | hNonempty
  · have hallP : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ F.view i := by
      intro i hi
      by_contra hnotP
      have hmem : i ∈ Swithout := Finset.mem_filter.2 ⟨Finset.mem_attach J i, hi, hnotP⟩
      rw [hEmpty] at hmem
      simp at hmem
    let F₂ : Flag J :=
      F.withMissingView {p}
        (fun a ha => by
          rw [Finset.mem_singleton] at ha
          exact ha ▸ hp)
        (Finset.mem_singleton.2 rfl)
        (fun i _ hpi a ha => by
          rw [Finset.mem_singleton] at ha
          exact ha ▸ hpi)
        (fun i hi hnotP => (hnotP (hallP i hi)).elim)
        (fun i hi himem => by
          rw [Finset.mem_singleton] at himem
          exact (hi himem).elim)
    have hF₂p : F₂.view ⟨p, hp⟩ = {p} := by
      change (if (⟨p, hp⟩ : {i // i ∈ J}).1 = p then ({p} : Finset (Fin n)) else F.view ⟨p, hp⟩) =
        {p}
      rw [ite_eq_left rfl]
    have hF₂surv : ∀ i : {i // i ∈ J}, i.1 ≠ p → F₂.view i = F.view i := by
      intro i hi
      change (if i.1 = p then ({p} : Finset (Fin n)) else F.view i) = F.view i
      rw [ite_eq_right hi]
    have hne : F₁ ≠ F₂ := by
      intro hEq
      have hpEq : F.view i_min = {p} := by
        rw [← hF₁p, ← hF₂p, hEq]
      have himem : i_min.1 ∈ ({p} : Finset (Fin n)) := hpEq ▸ F.self_mem i_min
      rw [Finset.mem_singleton] at himem
      exact hi_min_ne himem
    refine ⟨F₁, F₂, i_min, hne, hi_min_ne, hp_min, hF₁p, hF₁surv, hF₂surv,
      Or.inl ⟨hallP, hF₂p⟩, ?_⟩
    intro G hG
    have hGpSub : G.view ⟨p, hp⟩ ⊆ F.view i_min := by
      have hpGmin : p ∈ G.view i_min := by
        rw [hG i_min hi_min_ne]
        exact hp_min
      have hsub := G.coherent ⟨p, hp⟩ i_min hpGmin
      rw [hG i_min hi_min_ne] at hsub
      exact hsub
    by_cases hGpEq : G.view ⟨p, hp⟩ = {p}
    · right
      apply Flag.ext
      funext i
      by_cases hi : i.1 = p
      · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
        rw [hiEq, hGpEq, hF₂p]
      · rw [hG i hi, hF₂surv i hi]
    · left
      have hEx : ∃ a, a ∈ G.view ⟨p, hp⟩ ∧ a ≠ p := by
        by_contra hall
        apply hGpEq
        ext a
        simp only [Finset.mem_singleton]
        constructor
        · intro ha
          by_contra hne'
          exact hall ⟨a, ha, hne'⟩
        · intro ha
          exact ha ▸ G.self_mem ⟨p, hp⟩
      rcases hEx with ⟨a, haG, hap⟩
      have haJ : a ∈ J := G.subset ⟨p, hp⟩ haG
      have hminSub : F.view i_min ⊆ G.view ⟨p, hp⟩ := by
        have h1 : F.view i_min ⊆ F.view ⟨a, haJ⟩ := hmin ⟨a, haJ⟩ hap (hallP ⟨a, haJ⟩ hap)
        have h2 : G.view ⟨a, haJ⟩ ⊆ G.view ⟨p, hp⟩ := G.coherent ⟨a, haJ⟩ ⟨p, hp⟩ haG
        rw [hG ⟨a, haJ⟩ hap] at h2
        exact fun x hx => h2 (h1 hx)
      have hGpEq₁ : G.view ⟨p, hp⟩ = F.view i_min := by
        ext x
        exact ⟨fun hx => hGpSub hx, fun hx => hminSub hx⟩
      apply Flag.ext
      funext i
      by_cases hi : i.1 = p
      · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
        rw [hiEq, hGpEq₁, hF₁p]
      · rw [hG i hi, hF₁surv i hi]
  · rcases F.exists_max_view_on hNonempty with ⟨i_max, hi_max_mem, hmax_raw⟩
    rcases (Finset.mem_filter.1 hi_max_mem).2 with ⟨hi_max_ne, hp_max⟩
    have hmax : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ F.view i → F.view i ⊆ F.view i_max :=
      fun i hi hpi => hmax_raw i (Finset.mem_filter.2 ⟨Finset.mem_attach J i, hi, hpi⟩)
    let W₂ : Finset (Fin n) := F.view i_max ∪ {p}
    let F₂ : Flag J :=
      F.withMissingView W₂
        (fun a ha => by
          rcases Finset.mem_union.1 ha with h1 | h2
          · exact F.subset i_max h1
          · rw [Finset.mem_singleton] at h2
            exact h2 ▸ hp)
        (Finset.mem_union.2 (Or.inr (Finset.mem_singleton.2 rfl)))
        (fun i _ hpi a ha => by
          rcases Finset.mem_union.1 ha with h1 | h2
          · rcases F.nested i_max i with hle | hge
            · exact hle h1
            · exact (hp_max (hge hpi)).elim
          · rw [Finset.mem_singleton] at h2
            exact h2 ▸ hpi)
        (fun i hi hnotP a ha =>
          Finset.mem_union.2 (Or.inl (hmax i hi hnotP ha)))
        (fun i hi himem a ha => by
          rcases Finset.mem_union.1 himem with h1 | h2
          · exact Finset.mem_union.2 (Or.inl (F.coherent i i_max h1 ha))
          · rw [Finset.mem_singleton] at h2
            exact (hi h2).elim)
    have hF₂p : F₂.view ⟨p, hp⟩ = F.view i_max ∪ {p} := by
      change (if (⟨p, hp⟩ : {i // i ∈ J}).1 = p then W₂ else F.view ⟨p, hp⟩) = W₂
      rw [ite_eq_left rfl]
    have hF₂surv : ∀ i : {i // i ∈ J}, i.1 ≠ p → F₂.view i = F.view i := by
      intro i hi
      change (if i.1 = p then W₂ else F.view i) = F.view i
      rw [ite_eq_right hi]
    have hne : F₁ ≠ F₂ := by
      intro hEq
      have hpEq : F.view i_min = F.view i_max ∪ {p} := by
        rw [← hF₁p, ← hF₂p, hEq]
      have himem : i_min.1 ∈ F.view i_max ∪ {p} := hpEq ▸ F.self_mem i_min
      rcases Finset.mem_union.1 himem with h1 | h2
      · exact hp_max (F.coherent i_min i_max h1 hp_min)
      · rw [Finset.mem_singleton] at h2
        exact hi_min_ne h2
    refine ⟨F₁, F₂, i_min, hne, hi_min_ne, hp_min, hF₁p, hF₁surv, hF₂surv,
      Or.inr ⟨i_max, hi_max_ne, hp_max, hF₂p⟩, ?_⟩
    intro G hG
    have hGpSub : G.view ⟨p, hp⟩ ⊆ F.view i_min := by
      have hpGmin : p ∈ G.view i_min := by
        rw [hG i_min hi_min_ne]
        exact hp_min
      have hsub := G.coherent ⟨p, hp⟩ i_min hpGmin
      rw [hG i_min hi_min_ne] at hsub
      exact hsub
    have hW₂Sub : W₂ ⊆ G.view ⟨p, hp⟩ := by
      intro a ha
      rcases Finset.mem_union.1 ha with h1 | h2
      · rcases G.nested i_max ⟨p, hp⟩ with hle | hge
        · rw [hG i_max hi_max_ne] at hle
          exact hle h1
        · rw [hG i_max hi_max_ne] at hge
          exact (hp_max (hge (G.self_mem ⟨p, hp⟩))).elim
      · rw [Finset.mem_singleton] at h2
        exact h2 ▸ G.self_mem ⟨p, hp⟩
    by_cases hGpEq : G.view ⟨p, hp⟩ = W₂
    · right
      apply Flag.ext
      funext i
      by_cases hi : i.1 = p
      · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
        rw [hiEq, hGpEq, hF₂p]
      · rw [hG i hi, hF₂surv i hi]
    · left
      have hEx : ∃ a, a ∈ G.view ⟨p, hp⟩ ∧ a ∉ W₂ := by
        by_contra hall
        apply hGpEq
        ext a
        constructor
        · intro ha
          by_contra hnot
          exact hall ⟨a, ha, hnot⟩
        · exact fun ha => hW₂Sub ha
      rcases hEx with ⟨a, haG, haW₂⟩
      have haJ : a ∈ J := G.subset ⟨p, hp⟩ haG
      have hap : a ≠ p := fun hEq =>
        haW₂ (Finset.mem_union.2 (Or.inr (Finset.mem_singleton.2 hEq)))
      have hpa : p ∈ F.view ⟨a, haJ⟩ := by
        by_contra hnotP
        have hsub : F.view ⟨a, haJ⟩ ⊆ F.view i_max := hmax ⟨a, haJ⟩ hap hnotP
        exact haW₂ (Finset.mem_union.2 (Or.inl (hsub (F.self_mem ⟨a, haJ⟩))))
      have hminSub : F.view i_min ⊆ G.view ⟨p, hp⟩ := by
        have h1 : F.view i_min ⊆ F.view ⟨a, haJ⟩ := hmin ⟨a, haJ⟩ hap hpa
        have h2 : G.view ⟨a, haJ⟩ ⊆ G.view ⟨p, hp⟩ := G.coherent ⟨a, haJ⟩ ⟨p, hp⟩ haG
        rw [hG ⟨a, haJ⟩ hap] at h2
        exact fun x hx => h2 (h1 hx)
      have hGpEq₁ : G.view ⟨p, hp⟩ = F.view i_min := by
        ext x
        exact ⟨fun hx => hGpSub hx, fun hx => hminSub hx⟩
      apply Flag.ext
      funext i
      by_cases hi : i.1 = p
      · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
        rw [hiEq, hGpEq₁, hF₁p]
      · rw [hG i hi, hF₁surv i hi]

/-! ## Survivor Agreement, Cell Injectivity, and Facet Predicates -/

/-- Pointwise vertex agreement of two flag representations on `J` at all surviving owners
in `J.erase p`. -/
def AgreeExcept {n m : Nat} {J : Finset (Fin n)} (p : Fin n)
    (R S : FlagRep J m) : Prop :=
  ∀ i : {i // i ∈ J}, i.1 ≠ p → R.vertex i = S.vertex i

theorem AgreeExcept.refl {n m : Nat} {J : Finset (Fin n)} (p : Fin n) (R : FlagRep J m) :
    AgreeExcept p R R :=
  fun _ _ => rfl

theorem AgreeExcept.symm {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    {R S : FlagRep J m} (h : AgreeExcept p R S) :
    AgreeExcept p S R :=
  fun i hi => (h i hi).symm

theorem AgreeExcept.trans {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    {R S T : FlagRep J m} (h₁ : AgreeExcept p R S) (h₂ : AgreeExcept p S T) :
    AgreeExcept p R T :=
  fun i hi => (h₁ i hi).trans (h₂ i hi)

theorem AgreeExcept.eq_of_stem_eq_of_p_view_eq {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J)
    {R S : FlagRep J m} (hagree : AgreeExcept p R S)
    (hstem : R.stem = S.stem) (hpview : R.flag.view ⟨p, hp⟩ = S.flag.view ⟨p, hp⟩) :
    R = S := by
  apply FlagRep.ext hstem
  apply Flag.ext
  funext i
  by_cases hi : i.1 = p
  · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
    rw [hiEq, hpview]
  · have hsched := congrArg FlagVertex.schedule (hagree i hi)
    simp only [FlagRep.vertex_schedule, hstem] at hsched
    exact congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hsched)

theorem FlagRep.facet_subset_cell_iff_agreeExcept {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) {R T : FlagRep J m} :
    R.cell.erase (R.vertex ⟨p, hp⟩) ⊆ T.cell ↔ AgreeExcept p R T := by
  constructor
  · intro hsub i hi
    have hne : R.vertex i ≠ R.vertex ⟨p, hp⟩ := fun heq =>
      hi (congrArg FlagVertex.owner heq)
    have hmem : R.vertex i ∈ T.cell :=
      hsub (Finset.mem_erase.2 ⟨hne, R.vertex_mem_cell i⟩)
    rcases (T.mem_cell_iff _).1 hmem with ⟨j, hj⟩
    have hij : j = i := Subtype.ext (congrArg FlagVertex.owner hj)
    exact hj.symm.trans (congrArg T.vertex hij)
  · intro hagree v hv
    rcases Finset.mem_erase.1 hv with ⟨hne, hmem⟩
    rcases (R.mem_cell_iff _).1 hmem with ⟨i, rfl⟩
    have hi : i.1 ≠ p := fun heq =>
      hne (congrArg R.vertex (Subtype.ext heq))
    rw [hagree i hi]
    exact T.vertex_mem_cell i

theorem FlagRep.facet_eq_iff_agreeExcept {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) {R T : FlagRep J m} :
    R.cell.erase (R.vertex ⟨p, hp⟩) = T.cell.erase (T.vertex ⟨p, hp⟩) ↔
      AgreeExcept p R T := by
  constructor
  · intro hEq
    refine (FlagRep.facet_subset_cell_iff_agreeExcept hp).1 ?_
    rw [hEq]
    exact Finset.erase_subset _ _
  · intro hagree
    ext v
    simp only [Finset.mem_erase, FlagRep.mem_cell_iff]
    constructor
    · rintro ⟨hne, i, rfl⟩
      have hi : i.1 ≠ p := fun heq =>
        hne (congrArg R.vertex (Subtype.ext heq))
      refine ⟨?_, i, (hagree i hi).symm⟩
      intro heq
      exact hi (congrArg FlagVertex.owner heq)
    · rintro ⟨hne, i, rfl⟩
      have hi : i.1 ≠ p := fun heq =>
        hne (congrArg T.vertex (Subtype.ext heq))
      refine ⟨?_, i, hagree i hi⟩
      intro heq
      exact hi (congrArg FlagVertex.owner heq)

/-- Boundary facet condition at missing owner `p`: every surviving vertex support omits `p`. -/
def IsBoundaryFacet {n m : Nat} {J : Finset (Fin n)} (p : Fin n)
    (R : FlagRep J m) : Prop :=
  ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ activeActors (R.vertex i).schedule

/-- Interior facet condition at missing owner `p`: some surviving vertex support contains `p`. -/
def IsInteriorFacet {n m : Nat} {J : Finset (Fin n)} (p : Fin n)
    (R : FlagRep J m) : Prop :=
  ∃ i : {i // i ∈ J}, i.1 ≠ p ∧ p ∈ activeActors (R.vertex i).schedule

theorem isBoundaryFacet_or_isInteriorFacet {n m : Nat}
    {J : Finset (Fin n)} (p : Fin n) (R : FlagRep J m) :
    IsBoundaryFacet p R ∨ IsInteriorFacet p R := by
  by_cases h : IsInteriorFacet p R
  · exact Or.inr h
  · left
    intro i hi hpAct
    exact h ⟨i, hi, hpAct⟩

theorem not_isBoundaryFacet_iff_isInteriorFacet {n m : Nat}
    {J : Finset (Fin n)} (p : Fin n) (R : FlagRep J m) :
    ¬ IsBoundaryFacet p R ↔ IsInteriorFacet p R := by
  constructor
  · intro h
    rcases isBoundaryFacet_or_isInteriorFacet p R with hb | hi
    · exact (h hb).elim
    · exact hi
  · rintro ⟨i, hi, hpAct⟩ hb
    exact hb i hi hpAct

/-! ## Boundary Case: Restriction to `J.erase p` and Uniqueness -/

/-- Restrict a boundary flag representation on `J` to the erased facet `J.erase p`. -/
def FlagRep.restrictToErase {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hI : (J.erase p).Nonempty) (R : FlagRep J m) (hbdry : IsBoundaryFacet p R) :
    FlagRep (J.erase p) m where
  stem := R.stem
  flag :=
    { view := fun i => R.flag.view ⟨i.1, Finset.erase_subset p J i.2⟩
      subset := fun i a ha => by
        have hine : i.1 ≠ p := (Finset.mem_erase.1 i.2).1
        have hpNot : p ∉ activeActors (R.vertex ⟨i.1, Finset.erase_subset p J i.2⟩).schedule :=
          hbdry ⟨i.1, Finset.erase_subset p J i.2⟩ hine
        rw [R.vertex_activeActors] at hpNot
        have hap : a ≠ p := fun hEq =>
          hpNot (Finset.mem_union.2 (Or.inr (hEq ▸ ha)))
        exact Finset.mem_erase.2 ⟨hap, R.flag.subset ⟨i.1, Finset.erase_subset p J i.2⟩ ha⟩
      self_mem := fun i => R.flag.self_mem ⟨i.1, Finset.erase_subset p J i.2⟩
      nested := fun i j =>
        R.flag.nested ⟨i.1, Finset.erase_subset p J i.2⟩ ⟨j.1, Finset.erase_subset p J j.2⟩
      coherent := fun i j h =>
        R.flag.coherent ⟨i.1, Finset.erase_subset p J i.2⟩ ⟨j.1, Finset.erase_subset p J j.2⟩ h }
  stem_actors_subset := fun a ha => by
    rcases hI with ⟨q, hq⟩
    have hqne : q ≠ p := (Finset.mem_erase.1 hq).1
    have hpNot : p ∉ activeActors (R.vertex ⟨q, Finset.erase_subset p J hq⟩).schedule :=
      hbdry ⟨q, Finset.erase_subset p J hq⟩ hqne
    rw [R.vertex_activeActors] at hpNot
    have hap : a ≠ p := fun hEq =>
      hpNot (Finset.mem_union.2 (Or.inl (hEq ▸ ha)))
    exact Finset.mem_erase.2 ⟨hap, R.stem_actors_subset ha⟩
  stem_weight_le := R.stem_weight_le
  cutoff_lt := fun i => R.cutoff_lt ⟨i.1, Finset.erase_subset p J i.2⟩

theorem FlagRep.restrictToErase_vertex {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hI : (J.erase p).Nonempty) (R : FlagRep J m) (hbdry : IsBoundaryFacet p R)
    (i : {i // i ∈ J.erase p}) :
    (R.restrictToErase hI hbdry).vertex i =
      R.vertex ⟨i.1, Finset.erase_subset p J i.2⟩ :=
  rfl

theorem FlagRep.restrictToErase_cell {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ J) (hI : (J.erase p).Nonempty) (R : FlagRep J m)
    (hbdry : IsBoundaryFacet p R) :
    (R.restrictToErase hI hbdry).cell = R.cell.erase (R.vertex ⟨p, hp⟩) := by
  ext v
  simp only [Finset.mem_erase, FlagRep.mem_cell_iff]
  constructor
  · rintro ⟨j, rfl⟩
    have hjne : j.1 ≠ p := (Finset.mem_erase.1 j.2).1
    have hjJ : j.1 ∈ J := Finset.erase_subset p J j.2
    refine ⟨?_, ⟨j.1, hjJ⟩, rfl⟩
    intro heq
    exact hjne (congrArg FlagVertex.owner heq)
  · rintro ⟨hne, i, rfl⟩
    have hi : i.1 ≠ p := fun hEq =>
      hne (congrArg R.vertex (Subtype.ext hEq))
    exact ⟨⟨i.1, Finset.mem_erase.2 ⟨hi, i.2⟩⟩, rfl⟩

theorem FlagRep.extendToFace_restrictToErase {n m : Nat} {J : Finset (Fin n)} {p : Fin n}
    (hp : p ∈ J) (hI : (J.erase p).Nonempty) (R : FlagRep J m)
    (hbdry : IsBoundaryFacet p R) :
    (R.restrictToErase hI hbdry).extendToFace hI = R := by
  have hsub : (R.restrictToErase hI hbdry).cell ⊆ R.cell := by
    rw [R.restrictToErase_cell hp hI hbdry]
    exact Finset.erase_subset _ _
  exact (FlagRep.eq_extendToFace_of_cell_subset hp hI hsub).symm

theorem FlagRep.eq_of_agreeExcept_of_isBoundaryFacet {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    {R T : FlagRep J m} (hbdry : IsBoundaryFacet p R) (hagree : AgreeExcept p R T) :
    T = R := by
  have hsub : (R.restrictToErase hI hbdry).cell ⊆ T.cell := by
    rw [R.restrictToErase_cell hp hI hbdry]
    exact (FlagRep.facet_subset_cell_iff_agreeExcept hp).2 hagree
  exact (FlagRep.eq_extendToFace_of_cell_subset hp hI hsub).trans
    (R.extendToFace_restrictToErase hp hI hbdry)

/-- Boundary facet classification: every boundary representation `R` restricts to a
representation `R₀` on `J.erase p` with exact surviving cell, has canonical full extension
`R`, and is the unique full representation agreeing with `R` on `J.erase p`. -/
theorem FlagRep.boundary_facet_classification {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    (R : FlagRep J m) (hbdry : IsBoundaryFacet p R) :
    ∃ R₀ : FlagRep (J.erase p) m,
      (∀ i : {i // i ∈ J.erase p}, R₀.vertex i = R.vertex ⟨i.1, Finset.erase_subset p J i.2⟩) ∧
      R₀.cell = R.cell.erase (R.vertex ⟨p, hp⟩) ∧
      R₀.extendToFace hI = R ∧
      ∀ T : FlagRep J m, AgreeExcept p R T → T = R :=
  ⟨R.restrictToErase hI hbdry,
    R.restrictToErase_vertex hI hbdry,
    R.restrictToErase_cell hp hI hbdry,
    R.extendToFace_restrictToErase hp hI hbdry,
    fun _ hagree => R.eq_of_agreeExcept_of_isBoundaryFacet hp hI hbdry hagree⟩

/-! ## Interior Case: Dominant Survivor Transfer and Two-Route Pairing -/

/-- A survivor `q ∈ J.erase p` that is dominant in `R` is also dominant in any `T`
agreeing with `R` on `J.erase p`, because compressed vertex weights agree on survivors. -/
private theorem dominant_survivor_of_agreeExcept {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} {R T : FlagRep J m}
    (hagree : AgreeExcept p R T)
    {q : {i // i ∈ J}} (hqI : q.1 ∈ J.erase p)
    (hqMax : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → R.flag.view i ⊆ R.flag.view q) :
    (∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → T.flag.view i ⊆ T.flag.view q) ∧
      (T.flag.view q = J.erase p ∨ T.flag.view q = J) := by
  have hqne : q.1 ≠ p := (Finset.mem_erase.1 hqI).1
  have hmaxT : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → T.flag.view i ⊆ T.flag.view q := by
    intro i hiI
    have hine : i.1 ≠ p := (Finset.mem_erase.1 hiI).1
    have hcardR : (R.flag.view i).card ≤ (R.flag.view q).card :=
      Finset.card_le_card (hqMax i hiI)
    have hwi : weight (T.vertex i).schedule = weight (R.vertex i).schedule :=
      congrArg (fun v => weight v.schedule) (hagree i hine).symm
    have hwq : weight (T.vertex q).schedule = weight (R.vertex q).schedule :=
      congrArg (fun v => weight v.schedule) (hagree q hqne).symm
    rw [T.vertex_weight i, R.vertex_weight i] at hwi
    rw [T.vertex_weight q, R.vertex_weight q] at hwq
    have hcardT : (T.flag.view i).card ≤ (T.flag.view q).card := by omega
    rcases T.flag.nested i q with hiq | hqi
    · exact hiq
    · have hEq : T.flag.view q = T.flag.view i :=
        Finset.eq_of_subset_of_card_le hqi hcardT
      rw [hEq]
  have hIsub : J.erase p ⊆ T.flag.view q := fun a ha =>
    hmaxT ⟨a, Finset.erase_subset p J ha⟩ ha (T.flag.self_mem ⟨a, Finset.erase_subset p J ha⟩)
  refine ⟨hmaxT, ?_⟩
  by_cases hpq : p ∈ T.flag.view q
  · refine Or.inr ?_
    ext a
    constructor
    · exact fun ha => T.flag.subset q ha
    · intro ha
      by_cases hap : a = p
      · exact hap ▸ hpq
      · exact hIsub (Finset.mem_erase.2 ⟨hap, ha⟩)
  · refine Or.inl ?_
    ext a
    constructor
    · intro ha
      have hap : a ≠ p := fun hEq => hpq (hEq ▸ ha)
      exact Finset.mem_erase.2 ⟨hap, T.flag.subset q ha⟩
    · exact fun ha => hIsub ha

private theorem p_view_eq_face_of_dominant_eq_erase {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) {T : FlagRep J m}
    {q : {i // i ∈ J}}
    (hqMax : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → T.flag.view i ⊆ T.flag.view q)
    (hqErase : T.flag.view q = J.erase p) :
    T.flag.view ⟨p, hp⟩ = J := by
  rcases T.flag.exists_view_eq_face ⟨p, hp⟩ with ⟨k, hk⟩
  by_cases hkp : k.1 = p
  · have hEq : (⟨p, hp⟩ : {i // i ∈ J}) = k := Subtype.ext hkp.symm
    exact hEq ▸ hk
  · have hpIn : p ∈ J.erase p := by
      rw [← hqErase]
      exact hqMax k (Finset.mem_erase.2 ⟨hkp, k.2⟩) (hk.symm ▸ hp)
    exact ((Finset.mem_erase.1 hpIn).1 rfl).elim

/-- Interior Case 1: the dominant compressed vertex ends in `I = J.erase p`.
Every agreeing representation shares the same flag (with `view p = J` and all survivor
views inside `I`) and uses either the normalized stem `τ` or the stem obtained by
splitting the last `p`-block `Sblk` of `τ` into `singletonBlock p :: (Sblk \ {p})`. -/
private theorem interior_case_one {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J)
    {R : FlagRep J m} {q : {i // i ∈ J}} (hqI : q.1 ∈ J.erase p)
    (hqMax : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → R.flag.view i ⊆ R.flag.view q)
    {τ : BlockSchedule n} {L : Block n}
    (hσq : (R.vertex q).schedule = τ ++ [L])
    (hL : L.actors = J.erase p)
    (hpτ : p ∈ activeActors τ) :
    ∃ S : FlagRep J m, S ≠ R ∧ AgreeExcept p R S ∧
      ∀ T : FlagRep J m, AgreeExcept p R T → T = R ∨ T = S := by
  have hqne : q.1 ≠ p := (Finset.mem_erase.1 hqI).1
  rcases exists_last_occurrence hpτ with ⟨pre, Sblk, post, hτEq, hpSblk, hpPost⟩
  have hT_analyze : ∀ T : FlagRep J m, AgreeExcept p R T →
      T.flag.view q = J.erase p ∧
      T.flag.view ⟨p, hp⟩ = J ∧
      (∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ T.flag.view i) ∧
      ((T.stem = τ ∧ compress (τ ++ [L]) = τ ++ [L]) ∨
        (∃ D' : Block n, T.stem = pre ++ singletonBlock p :: D' :: post ∧
          D'.actors = Sblk.actors.erase p)) := by
    intro T hagree
    rcases dominant_survivor_of_agreeExcept hagree hqI hqMax with ⟨hmaxT, hqTcases⟩
    have hqTErase : T.flag.view q = J.erase p := by
      rcases hqTcases with hE | hJ
      · exact hE
      · have hs := T.vertex_schedule_of_view_eq_face hJ
        have hEq : T.stem ++ [T.flag.block q] = τ ++ [L] := by
          rw [← hs, ← congrArg FlagVertex.schedule (hagree q hqne), hσq]
        have hblk : T.flag.block q = L := (append_singleton_inj hEq).2
        have hpIn : p ∈ J.erase p := by
          rw [← hL, ← hblk, Flag.block_actors, hJ]
          exact hp
        exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
    have hpViewT : T.flag.view ⟨p, hp⟩ = J :=
      p_view_eq_face_of_dominant_eq_erase hp hmaxT hqTErase
    have hTnoP : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ T.flag.view i := by
      intro i hi hpi
      have hpIn : p ∈ J.erase p := by
        rw [← hqTErase]
        exact hmaxT i (Finset.mem_erase.2 ⟨hi, i.2⟩) hpi
      exact (Finset.mem_erase.1 hpIn).1 rfl
    have hTblk : T.flag.block q = L := Block.ext (hqTErase.trans hL.symm)
    have hcompT : compress (T.stem ++ [L]) = τ ++ [L] := by
      have hs := congrArg FlagVertex.schedule (hagree q hqne)
      rw [FlagRep.vertex_schedule] at hs
      simpa only [FlagRep.vertex_schedule, hTblk] using hs.symm.trans hσq
    refine ⟨hqTErase, hpViewT, hTnoP, ?_⟩
    rcases compress_append_erase_stem_cases hL T.stem T.stem_actors_subset with
      ⟨hcomp, _⟩ | ⟨pre', _, _, hcomp⟩ |
        ⟨pre', D', post', hTstem, hpD', hpPost', _, hcomp⟩
    · left
      have hEq : T.stem ++ [L] = τ ++ [L] := hcomp.symm.trans hcompT
      have hstem : T.stem = τ := (append_singleton_inj hEq).1
      exact ⟨hstem, hstem ▸ hcompT⟩
    · have hEq : pre' ++ [(singletonBlock p).union L] = τ ++ [L] := hcomp.symm.trans hcompT
      have hblk : (singletonBlock p).union L = L := (append_singleton_inj hEq).2
      have hpIn : p ∈ J.erase p := by
        rw [← hL, ← hblk]
        exact Finset.mem_union.2 (Or.inl (Finset.mem_singleton.2 rfl))
      exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
    · right
      have hcomp' : (pre' ++ (singletonBlock p).union D' :: post') ++ [L] = τ ++ [L] := by
        rw [List.append_assoc, List.cons_append]
        exact hcomp.symm.trans hcompT
      have hτEq' : pre' ++ (singletonBlock p).union D' :: post' = pre ++ Sblk :: post :=
        (append_singleton_inj hcomp').1.trans hτEq
      have hpUnion : p ∈ ((singletonBlock p).union D').actors :=
        Finset.mem_union.2 (Or.inl (Finset.mem_singleton.2 rfl))
      rcases last_occurrence_unique hτEq' hpUnion hpPost' hpSblk hpPost with
        ⟨rfl, hUeq, rfl⟩
      refine ⟨D', hTstem, ?_⟩
      ext a
      rw [← hUeq]
      simp only [Block.union, singletonBlock_actors, Finset.mem_erase, Finset.mem_union,
        Finset.mem_singleton]
      constructor
      · intro ha
        exact ⟨fun hEq => hpD' (hEq ▸ ha), Or.inr ha⟩
      · rintro ⟨hne, hEq | ha⟩
        · exact (hne hEq).elim
        · exact ha
  rcases hT_analyze R (AgreeExcept.refl p R) with ⟨_, hRp, hRnoP, hRbranch⟩
  have hD_nonempty : (Sblk.actors.erase p).Nonempty := by
    rcases hRbranch with ⟨_, hcompSelf⟩ | ⟨D', _, hD'act⟩
    · have htailNe : post ++ [L] ≠ [] := by
        intro hnil
        cases post <;> simp at hnil
      have hcompSelf' : compress (pre ++ Sblk :: (post ++ [L])) =
          pre ++ Sblk :: (post ++ [L]) := by
        have hrew : pre ++ Sblk :: (post ++ [L]) = τ ++ [L] := by
          rw [hτEq, List.append_assoc, List.cons_append]
        rw [hrew]
        exact hcompSelf
      have hneInter : Sblk.actors ∩ activeActors (post ++ [L]) ≠ ∅ :=
        compress_eq_self_append_not_inter_empty hcompSelf' htailNe
      have hEx : ∃ a, a ∈ Sblk.actors ∧ a ∈ activeActors (post ++ [L]) := by
        by_contra hall
        apply hneInter
        apply inter_eq_empty_of_forall
        intro a haS haAct
        exact hall ⟨a, haS, haAct⟩
      rcases hEx with ⟨a, haS, haAct⟩
      have hap : a ≠ p := by
        intro hEq
        subst a
        rw [activeActors_append, activeActors_singleton, hL] at haAct
        rcases Finset.mem_union.1 haAct with hp1 | hp2
        · exact hpPost hp1
        · exact (Finset.mem_erase.1 hp2).1 rfl
      exact ⟨a, Finset.mem_erase.2 ⟨hap, haS⟩⟩
    · rw [← hD'act]
      exact D'.nonempty
  let D : Block n := ⟨Sblk.actors.erase p, hD_nonempty⟩
  have hpD : p ∉ D.actors := fun h => (Finset.mem_erase.1 h).1 rfl
  have hSD : (singletonBlock p).union D = Sblk := by
    apply Block.ext
    ext a
    simp only [Block.union, singletonBlock_actors, D, Finset.mem_union,
      Finset.mem_singleton, Finset.mem_erase]
    by_cases hap : a = p
    · subst hap
      simp [hpSblk]
    · simp [hap]
  let τ₁ : BlockSchedule n := τ
  let τ₂ : BlockSchedule n := pre ++ singletonBlock p :: D :: post
  have hτ_ne : τ₁ ≠ τ₂ := by
    intro hEq
    have hl := congrArg List.length hEq
    dsimp only [τ₁, τ₂] at hl
    rw [hτEq] at hl
    simp only [List.length_append, List.length_cons] at hl
    omega
  have hτ_act : activeActors τ₂ = activeActors τ₁ := by
    dsimp only [τ₁, τ₂]
    rw [hτEq]
    simp only [activeActors_append, activeActors_cons, ← hSD, Block.union, Finset.union_assoc]
  have hτ_wt : weight τ₂ = weight τ₁ := by
    dsimp only [τ₁, τ₂]
    rw [hτEq, weight_append, weight_append]
    simp only [weight, singletonBlock_actors, Finset.card_singleton]
    have hcard : D.actors.card + 1 = Sblk.actors.card := card_erase_add_one_of_mem hpSblk
    omega
  have hτ_comp : ∀ V : Block n, p ∉ V.actors →
      compress (τ₂ ++ [V]) = compress (τ₁ ++ [V]) := by
    intro V hpV
    dsimp only [τ₁, τ₂]
    rw [hτEq]
    have htailNe : post ++ [V] ≠ [] := by
      intro hnil
      cases post <;> simp at hnil
    have hpTail : p ∉ activeActors (post ++ [V]) := by
      rw [activeActors_append, activeActors_singleton]
      intro hmem
      rcases Finset.mem_union.1 hmem with h1 | h2
      · exact hpPost h1
      · exact hpV h2
    have hrew1 : (pre ++ singletonBlock p :: D :: post) ++ [V] =
        pre ++ singletonBlock p :: D :: (post ++ [V]) := by
      simp only [List.append_assoc, List.cons_append]
    have hrew2 : (pre ++ Sblk :: post) ++ [V] = pre ++ Sblk :: (post ++ [V]) := by
      simp only [List.append_assoc, List.cons_append]
    rw [hrew1, hrew2]
    apply compress_append_eq_of_compress_eq
    rw [← hSD]
    exact compress_singleton_union_split hpD hpTail htailNe
  have hT_stem : ∀ T : FlagRep J m, AgreeExcept p R T →
      (T.stem = τ₁ ∨ T.stem = τ₂) ∧ T.flag.view ⟨p, hp⟩ = J := by
    intro T hagree
    rcases hT_analyze T hagree with ⟨_, hTp, _, hbr⟩
    refine ⟨?_, hTp⟩
    rcases hbr with ⟨hEq, _⟩ | ⟨D', hEq, hD'act⟩
    · exact Or.inl hEq
    · have hD'eq : D' = D := Block.ext hD'act
      exact Or.inr (by simpa only [hD'eq] using hEq)
  rcases (hT_stem R (AgreeExcept.refl p R)).1 with hRstem | hRstem
  · let S : FlagRep J m :=
      { stem := τ₂
        flag := R.flag
        stem_actors_subset := by
          rw [hτ_act, ← hRstem]
          exact R.stem_actors_subset
        stem_weight_le := by
          rw [hτ_wt, ← hRstem]
          exact R.stem_weight_le
        cutoff_lt := fun i => by
          rw [hτ_wt, ← hRstem]
          exact R.cutoff_lt i }
    have hne : S ≠ R := fun hEq =>
      hτ_ne.symm ((congrArg FlagRep.stem hEq).trans hRstem)
    have hRS : AgreeExcept p R S := by
      intro i hi
      apply FlagVertex.ext <;> try rfl
      simp only [FlagRep.vertex_schedule]
      change compress (R.stem ++ [R.flag.block i]) = compress (τ₂ ++ [R.flag.block i])
      rw [hRstem]
      exact (hτ_comp (R.flag.block i) (hRnoP i hi)).symm
    refine ⟨S, hne, hRS, fun T hagree => ?_⟩
    rcases hT_stem T hagree with ⟨hTst | hTst, hTp⟩
    · exact Or.inl (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp hagree.symm
        (hTst.trans hRstem.symm) (hTp.trans hRp.symm))
    · exact Or.inr (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp (hagree.symm.trans hRS)
        hTst (hTp.trans hRp.symm))
  · let S : FlagRep J m :=
      { stem := τ₁
        flag := R.flag
        stem_actors_subset := by
          rw [← hτ_act, ← hRstem]
          exact R.stem_actors_subset
        stem_weight_le := by
          rw [← hτ_wt, ← hRstem]
          exact R.stem_weight_le
        cutoff_lt := fun i => by
          rw [← hτ_wt, ← hRstem]
          exact R.cutoff_lt i }
    have hne : S ≠ R := fun hEq =>
      hτ_ne ((congrArg FlagRep.stem hEq).trans hRstem)
    have hRS : AgreeExcept p R S := by
      intro i hi
      apply FlagVertex.ext <;> try rfl
      simp only [FlagRep.vertex_schedule]
      change compress (R.stem ++ [R.flag.block i]) = compress (τ₁ ++ [R.flag.block i])
      rw [hRstem]
      exact hτ_comp (R.flag.block i) (hRnoP i hi)
    refine ⟨S, hne, hRS, fun T hagree => ?_⟩
    rcases hT_stem T hagree with ⟨hTst | hTst, hTp⟩
    · exact Or.inr (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp (hagree.symm.trans hRS)
        hTst (hTp.trans hRp.symm))
    · exact Or.inl (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp hagree.symm
        (hTst.trans hRstem.symm) (hTp.trans hRp.symm))

private theorem mem_survivor_view_of_modeA_modeB {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} {τ : BlockSchedule n}
    {R T : FlagRep J m} (hagree : AgreeExcept p R T)
    (hRstem : R.stem = τ)
    (hTstem : T.stem = τ ++ [singletonBlock p])
    (hTnoP : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ T.flag.view i) :
    ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ R.flag.view i := by
  intro i hi
  have hc := congrArg (fun v => actorCount p v.schedule) (hagree i hi)
  have hpSing : p ∈ (singletonBlock p).actors := Finset.mem_singleton.2 rfl
  simp only [FlagRep.vertex_schedule, compress_actorCount, actorCount_append,
    actorCount_singleton, hRstem, hTstem, ite_eq_left hpSing] at hc
  by_contra hnotR
  have hnR : p ∉ (R.flag.block i).actors := hnotR
  have hnT : p ∉ (T.flag.block i).actors := hTnoP i hi
  rw [ite_eq_right hnR, ite_eq_right hnT] at hc
  omega

/-- Interior Case 2: the dominant compressed vertex ends in `J`.
Each agreeing representation is either in Mode 2A (`stem = τ`, `view q = J`) or in
Mode 2B (`stem = τ ++ [singletonBlock p]`, `view q = J.erase p`, `view p = J`). -/
private theorem interior_case_two {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    {R : FlagRep J m} {q : {i // i ∈ J}} (hqI : q.1 ∈ J.erase p)
    (hqMax : ∀ i : {i // i ∈ J}, i.1 ∈ J.erase p → R.flag.view i ⊆ R.flag.view q)
    {τ : BlockSchedule n} {L : Block n}
    (hσq : (R.vertex q).schedule = τ ++ [L])
    (hL : L.actors = J) :
    ∃ S : FlagRep J m, S ≠ R ∧ AgreeExcept p R S ∧
      ∀ T : FlagRep J m, AgreeExcept p R T → T = R ∨ T = S := by
  have hqne : q.1 ≠ p := (Finset.mem_erase.1 hqI).1
  have hT_modes : ∀ T : FlagRep J m, AgreeExcept p R T →
      (T.flag.view q = J ∧ T.stem = τ) ∨
      (T.flag.view q = J.erase p ∧ T.stem = τ ++ [singletonBlock p] ∧
        T.flag.view ⟨p, hp⟩ = J ∧
        (∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ T.flag.view i) ∧
        weight τ + 1 ≤ m) := by
    intro T hagree
    rcases dominant_survivor_of_agreeExcept hagree hqI hqMax with ⟨hmaxT, hqTcases⟩
    rcases hqTcases with hqErase | hqJ
    · right
      have hpViewT : T.flag.view ⟨p, hp⟩ = J :=
        p_view_eq_face_of_dominant_eq_erase hp hmaxT hqErase
      have hTnoP : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∉ T.flag.view i := by
        intro i hi hpi
        have hpIn : p ∈ J.erase p := by
          rw [← hqErase]
          exact hmaxT i (Finset.mem_erase.2 ⟨hi, i.2⟩) hpi
        exact (Finset.mem_erase.1 hpIn).1 rfl
      have hcompT : compress (T.stem ++ [T.flag.block q]) = τ ++ [L] := by
        have hs := congrArg FlagVertex.schedule (hagree q hqne)
        rw [FlagRep.vertex_schedule] at hs
        exact hs.symm.trans hσq
      have hTstem : T.stem = τ ++ [singletonBlock p] := by
        rcases compress_append_erase_stem_cases (show (T.flag.block q).actors = J.erase p from hqErase) T.stem T.stem_actors_subset with
          ⟨hcomp, _⟩ | ⟨pre, hst, _, hcomp⟩ | ⟨pre, D', post, _, _, _, _, hcomp⟩
        · have hEq : T.stem ++ [T.flag.block q] = τ ++ [L] := hcomp.symm.trans hcompT
          have hblk : T.flag.block q = L := (append_singleton_inj hEq).2
          have hpIn : p ∈ J.erase p := by
            rw [← hqErase, ← Flag.block_actors, hblk, hL]
            exact hp
          exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
        · have hEq : pre ++ [(singletonBlock p).union (T.flag.block q)] = τ ++ [L] :=
            hcomp.symm.trans hcompT
          have hpre : pre = τ := (append_singleton_inj hEq).1
          exact hpre ▸ hst
        · have hEq : (pre ++ (singletonBlock p).union D' :: post) ++ [T.flag.block q] =
              τ ++ [L] := by
            rw [List.append_assoc, List.cons_append]
            exact hcomp.symm.trans hcompT
          have hblk : T.flag.block q = L := (append_singleton_inj hEq).2
          have hpIn : p ∈ J.erase p := by
            rw [← hqErase, ← Flag.block_actors, hblk, hL]
            exact hp
          exact ((Finset.mem_erase.1 hpIn).1 rfl).elim
      have hwt : weight τ + 1 ≤ m := by
        have hw := T.stem_weight_le
        rw [hTstem, weight_append, weight_singleton, singletonBlock_actors,
          Finset.card_singleton] at hw
        exact hw
      exact ⟨hqErase, hTstem, hpViewT, hTnoP, hwt⟩
    · left
      have hs := T.vertex_schedule_of_view_eq_face hqJ
      have hEq : T.stem ++ [T.flag.block q] = τ ++ [L] := by
        rw [← hs, ← congrArg FlagVertex.schedule (hagree q hqne), hσq]
      exact ⟨hqJ, (append_singleton_inj hEq).1⟩
  rcases hT_modes R (AgreeExcept.refl p R) with
    ⟨hqR, hRstem⟩ | ⟨hqR, hRstem, hRpview, hRnoP, hτwt⟩
  · -- Branch A: `R` is in Mode 2A (`R.stem = τ`, `R.flag.view q = J`).
    have hwith : ∃ i : {i // i ∈ J}, i.1 ≠ p ∧ p ∈ R.flag.view i :=
      ⟨q, hqne, hqR.symm ▸ hp⟩
    rcases Flag.classify_missing_owner_view hp R.flag hwith with
      ⟨F₁, F₂, i_min, hFne, hi_min_ne, _, hF₁p, hF₁surv, hF₂surv, hF₂cases, hGclass⟩
    let R₁ : FlagRep J m :=
      { stem := τ
        flag := F₁
        stem_actors_subset := hRstem ▸ R.stem_actors_subset
        stem_weight_le := hRstem ▸ R.stem_weight_le
        cutoff_lt := fun i => by
          by_cases hi : i.1 = p
          · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
            rw [hiEq, hF₁p, ← hRstem]
            exact R.cutoff_lt i_min
          · rw [hF₁surv i hi, ← hRstem]
            exact R.cutoff_lt i }
    have hRR₁ : AgreeExcept p R R₁ := by
      intro i hi
      apply FlagVertex.ext <;> try rfl
      simp only [FlagRep.vertex_schedule]
      have hblk : R₁.flag.block i = R.flag.block i := Block.ext (hF₁surv i hi)
      change compress (R.stem ++ [R.flag.block i]) = compress (τ ++ [R₁.flag.block i])
      rw [hRstem, hblk]
    by_cases hcut₂ : m < weight τ + (F₂.view ⟨p, hp⟩).card
    · -- Both missing-owner views `F₁` and `F₂` pass the cutoff; Mode 2B is impossible.
      let R₂ : FlagRep J m :=
        { stem := τ
          flag := F₂
          stem_actors_subset := hRstem ▸ R.stem_actors_subset
          stem_weight_le := hRstem ▸ R.stem_weight_le
          cutoff_lt := fun i => by
            by_cases hi : i.1 = p
            · have hiEq : i = ⟨p, hp⟩ := Subtype.ext hi
              rw [hiEq]
              exact hcut₂
            · rw [hF₂surv i hi, ← hRstem]
              exact R.cutoff_lt i }
      have hRR₂ : AgreeExcept p R R₂ := by
        intro i hi
        apply FlagVertex.ext <;> try rfl
        simp only [FlagRep.vertex_schedule]
        have hblk : R₂.flag.block i = R.flag.block i := Block.ext (hF₂surv i hi)
        change compress (R.stem ++ [R.flag.block i]) = compress (τ ++ [R₂.flag.block i])
        rw [hRstem, hblk]
      have hR₁neR₂ : R₁ ≠ R₂ := fun hEq => hFne (congrArg FlagRep.flag hEq)
      have hAllTwo : ∀ T : FlagRep J m, AgreeExcept p R T → T = R₁ ∨ T = R₂ := by
        intro T hagree
        rcases hT_modes T hagree with
          ⟨_, hTstem⟩ | ⟨_, hTstem, _, hTnoP, hτwt⟩
        · have hTsurv : ∀ i : {i // i ∈ J}, i.1 ≠ p → T.flag.view i = R.flag.view i := by
            intro i hi
            have hs := congrArg FlagVertex.schedule (hagree i hi)
            simp only [FlagRep.vertex_schedule, hRstem, hTstem] at hs
            exact (congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hs)).symm
          rcases hGclass T.flag hTsurv with hF | hF
          · exact Or.inl (FlagRep.ext hTstem hF)
          · exact Or.inr (FlagRep.ext hTstem hF)
        · have hallP := mem_survivor_view_of_modeA_modeB hagree hRstem hTstem hTnoP
          rcases hF₂cases with ⟨_, hF₂p⟩ | ⟨i_max, hi_max_ne, hp_max, _⟩
          · rw [hF₂p, Finset.card_singleton] at hcut₂
            omega
          · exact (hp_max (hallP i_max hi_max_ne)).elim
      rcases hAllTwo R (AgreeExcept.refl p R) with hR | hR
      · refine ⟨R₂, ?_, hRR₂, ?_⟩
        · intro eq
          exact hR₁neR₂ (hR.symm.trans eq.symm)
        · intro T hT
          rcases hAllTwo T hT with ht | ht
          · exact Or.inl (ht.trans hR.symm)
          · exact Or.inr ht
      · refine ⟨R₁, ?_, hRR₁, ?_⟩
        · intro eq
          exact hR₁neR₂ (eq.trans hR)
        · intro T hT
          rcases hAllTwo T hT with ht | ht
          · exact Or.inr ht
          · exact Or.inl (ht.trans hR.symm)
    · -- `F₂` fails the cutoff, so `F₂.view p = {p}`, `weight τ < m`, `R = R₁`, and Mode 2B pairs `R`.
      have hAllP_and_p : (∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ R.flag.view i) ∧
          F₂.view ⟨p, hp⟩ = {p} := by
        rcases hF₂cases with h | ⟨i_max, hi_max_ne, hp_max, hF₂p⟩
        · exact h
        · exfalso
          apply hcut₂
          rw [hF₂p, card_union_singleton_of_not_mem hp_max]
          have hlt := R.cutoff_lt i_max
          rw [hRstem] at hlt
          omega
      rcases hAllP_and_p with ⟨hallP, hF₂p⟩
      have hτwt : weight τ + 1 ≤ m := by
        rw [hF₂p, Finset.card_singleton] at hcut₂
        omega
      have hModeA_eq : ∀ T : FlagRep J m, AgreeExcept p R T → T.stem = τ → T = R₁ := by
        intro T hagree hTstem
        have hTsurv : ∀ i : {i // i ∈ J}, i.1 ≠ p → T.flag.view i = R.flag.view i := by
          intro i hi
          have hs := congrArg FlagVertex.schedule (hagree i hi)
          simp only [FlagRep.vertex_schedule, hRstem, hTstem] at hs
          exact (congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hs)).symm
        rcases hGclass T.flag hTsurv with hF | hF
        · exact FlagRep.ext hTstem hF
        · exfalso
          have hlt := T.cutoff_lt ⟨p, hp⟩
          rw [hTstem, hF, hF₂p, Finset.card_singleton] at hlt
          omega
      have hReqR₁ : R = R₁ := hModeA_eq R (AgreeExcept.refl p R) hRstem
      let S_B : FlagRep J m :=
        { stem := τ ++ [singletonBlock p]
          flag :=
            { view := fun i => if i.1 = p then J else (R.flag.view i).erase p
              subset := fun i => by
                by_cases hi : i.1 = p
                · simp only [ite_eq_left hi]
                  exact fun _ h => h
                · simp only [ite_eq_right hi]
                  exact fun a ha => R.flag.subset i (Finset.erase_subset p _ ha)
              self_mem := fun i => by
                by_cases hi : i.1 = p
                · simp only [ite_eq_left hi]
                  rw [hi]
                  exact hp
                · simp only [ite_eq_right hi]
                  exact Finset.mem_erase.2 ⟨hi, R.flag.self_mem i⟩
              nested := fun i j => by
                by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
                · simp only [ite_eq_left hi, ite_eq_left hj]
                  exact Or.inl (fun _ h => h)
                · simp only [ite_eq_left hi, ite_eq_right hj]
                  exact Or.inr (fun a ha => R.flag.subset j (Finset.erase_subset p _ ha))
                · simp only [ite_eq_right hi, ite_eq_left hj]
                  exact Or.inl (fun a ha => R.flag.subset i (Finset.erase_subset p _ ha))
                · simp only [ite_eq_right hi, ite_eq_right hj]
                  rcases R.flag.nested i j with hij | hji
                  · exact Or.inl (fun a ha =>
                      let ⟨hne, hm⟩ := Finset.mem_erase.1 ha
                      Finset.mem_erase.2 ⟨hne, hij hm⟩)
                  · exact Or.inr (fun a ha =>
                      let ⟨hne, hm⟩ := Finset.mem_erase.1 ha
                      Finset.mem_erase.2 ⟨hne, hji hm⟩)
              coherent := fun i j h => by
                by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
                · simp only [ite_eq_left hi, ite_eq_left hj]
                  exact fun _ x => x
                · simp only [ite_eq_left hi, ite_eq_right hj] at h ⊢
                  rw [hi] at h
                  exact ((Finset.mem_erase.1 h).1 rfl).elim
                · simp only [ite_eq_right hi, ite_eq_left hj]
                  exact fun a ha => R.flag.subset i (Finset.erase_subset p _ ha)
                · simp only [ite_eq_right hi, ite_eq_right hj] at h ⊢
                  have hij := R.flag.coherent i j (Finset.erase_subset p _ h)
                  exact fun a ha =>
                    let ⟨hne, hm⟩ := Finset.mem_erase.1 ha
                    Finset.mem_erase.2 ⟨hne, hij hm⟩ }
          stem_actors_subset := fun a ha => by
            rw [activeActors_append, activeActors_singleton, singletonBlock_actors] at ha
            rcases Finset.mem_union.1 ha with hτa | hpa
            · exact R.stem_actors_subset (hRstem.symm ▸ hτa)
            · rw [Finset.mem_singleton] at hpa
              exact hpa ▸ hp
          stem_weight_le := by
            rw [weight_append, weight_singleton, singletonBlock_actors, Finset.card_singleton]
            exact hτwt
          cutoff_lt := fun i => by
            rw [weight_append, weight_singleton, singletonBlock_actors, Finset.card_singleton]
            by_cases hi : i.1 = p
            · simp only [ite_eq_left hi]
              have hqlt := R.cutoff_lt q
              rw [hRstem, hqR] at hqlt
              omega
            · simp only [ite_eq_right hi]
              have hlt := R.cutoff_lt i
              rw [hRstem] at hlt
              have hcard := card_erase_add_one_of_mem (hallP i hi)
              omega }
      have hne : S_B ≠ R := by
        intro hEq
        have hl := congrArg (fun X => X.stem.length) hEq
        change (τ ++ [singletonBlock p]).length = R.stem.length at hl
        rw [hRstem] at hl
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        omega
      have hRS : AgreeExcept p R S_B := by
        intro i hi
        apply FlagVertex.ext <;> try rfl
        simp only [FlagRep.vertex_schedule]
        have hblk_actors : (S_B.flag.block i).actors = (R.flag.view i).erase p := by
          change (if i.1 = p then J else (R.flag.view i).erase p) = (R.flag.view i).erase p
          rw [ite_eq_right hi]
        have hpU : p ∉ (S_B.flag.block i).actors := by
          rw [hblk_actors]
          exact fun h => (Finset.mem_erase.1 h).1 rfl
        have hunion : (singletonBlock p).union (S_B.flag.block i) = R.flag.block i := by
          apply Block.ext
          ext a
          simp only [Block.union, singletonBlock_actors, hblk_actors, Flag.block_actors,
            Finset.mem_union, Finset.mem_singleton, Finset.mem_erase]
          by_cases hap : a = p
          · subst hap
            simp [hallP i hi]
          · simp [hap]
        change compress (R.stem ++ [R.flag.block i]) =
          compress ((τ ++ [singletonBlock p]) ++ [S_B.flag.block i])
        rw [hRstem, compress_append_singleton_p_append τ hpU, hunion]
      have hSBp : S_B.flag.view ⟨p, hp⟩ = J := by
        change (if (⟨p, hp⟩ : {i // i ∈ J}).1 = p then J else (R.flag.view ⟨p, hp⟩).erase p) = J
        rw [ite_eq_left rfl]
      refine ⟨S_B, hne, hRS, fun T hagree => ?_⟩
      rcases hT_modes T hagree with
        ⟨_, hTstem⟩ | ⟨_, hTstem, hTp, _, _⟩
      · exact Or.inl ((hModeA_eq T hagree hTstem).trans hReqR₁.symm)
      · exact Or.inr (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp (hagree.symm.trans hRS)
          hTstem (hTp.trans hSBp.symm))
  · -- Branch B: `R` is in Mode 2B (`R.stem = τ ++ [singletonBlock p]`, `R.flag.view q = J.erase p`).
    let SI : Finset {i // i ∈ J} := J.attach.filter (fun i => i.1 ≠ p)
    have hSI : SI.Nonempty := by
      rcases hI with ⟨a, ha⟩
      exact ⟨⟨a, Finset.erase_subset p J ha⟩,
        Finset.mem_filter.2 ⟨Finset.mem_attach J _, (Finset.mem_erase.1 ha).1⟩⟩
    rcases R.flag.exists_min_view_on hSI with ⟨i_min, hi_min_mem, hmin_raw⟩
    have hi_min_ne : i_min.1 ≠ p := (Finset.mem_filter.1 hi_min_mem).2
    have hmin : ∀ i : {i // i ∈ J}, i.1 ≠ p → R.flag.view i_min ⊆ R.flag.view i :=
      fun i hi => hmin_raw i (Finset.mem_filter.2 ⟨Finset.mem_attach J i, hi⟩)
    let S_A : FlagRep J m :=
      { stem := τ
        flag :=
          { view := fun i => if i.1 = p then R.flag.view i_min ∪ {p} else R.flag.view i ∪ {p}
            subset := fun i a ha => by
              by_cases hi : i.1 = p
              · simp only [ite_eq_left hi] at ha
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact R.flag.subset i_min h1
                · rw [Finset.mem_singleton] at h2
                  exact h2 ▸ hp
              · simp only [ite_eq_right hi] at ha
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact R.flag.subset i h1
                · rw [Finset.mem_singleton] at h2
                  exact h2 ▸ hp
            self_mem := fun i => by
              by_cases hi : i.1 = p
              · simp only [ite_eq_left hi]
                rw [hi]
                exact Finset.mem_union.2 (Or.inr (Finset.mem_singleton.2 rfl))
              · simp only [ite_eq_right hi]
                exact Finset.mem_union.2 (Or.inl (R.flag.self_mem i))
            nested := fun i j => by
              by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
              · simp only [ite_eq_left hi, ite_eq_left hj]
                exact Or.inl (fun _ h => h)
              · simp only [ite_eq_left hi, ite_eq_right hj]
                refine Or.inl fun a ha => ?_
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact Finset.mem_union.2 (Or.inl (hmin j hj h1))
                · exact Finset.mem_union.2 (Or.inr h2)
              · simp only [ite_eq_right hi, ite_eq_left hj]
                refine Or.inr fun a ha => ?_
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact Finset.mem_union.2 (Or.inl (hmin i hi h1))
                · exact Finset.mem_union.2 (Or.inr h2)
              · simp only [ite_eq_right hi, ite_eq_right hj]
                rcases R.flag.nested i j with hij | hji
                · refine Or.inl fun a ha => ?_
                  rcases Finset.mem_union.1 ha with h1 | h2
                  · exact Finset.mem_union.2 (Or.inl (hij h1))
                  · exact Finset.mem_union.2 (Or.inr h2)
                · refine Or.inr fun a ha => ?_
                  rcases Finset.mem_union.1 ha with h1 | h2
                  · exact Finset.mem_union.2 (Or.inl (hji h1))
                  · exact Finset.mem_union.2 (Or.inr h2)
            coherent := fun i j h => by
              by_cases hi : i.1 = p <;> by_cases hj : j.1 = p
              · simp only [ite_eq_left hi, ite_eq_left hj]
                exact fun _ x => x
              · simp only [ite_eq_left hi, ite_eq_right hj]
                intro a ha
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact Finset.mem_union.2 (Or.inl (hmin j hj h1))
                · exact Finset.mem_union.2 (Or.inr h2)
              · simp only [ite_eq_right hi, ite_eq_left hj] at h ⊢
                have hmem : i.1 ∈ R.flag.view i_min := by
                  rcases Finset.mem_union.1 h with h1 | h2
                  · exact h1
                  · rw [Finset.mem_singleton] at h2
                    exact (hi h2).elim
                have hsub := R.flag.coherent i i_min hmem
                intro a ha
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact Finset.mem_union.2 (Or.inl (hsub h1))
                · exact Finset.mem_union.2 (Or.inr h2)
              · simp only [ite_eq_right hi, ite_eq_right hj] at h ⊢
                have hmem : i.1 ∈ R.flag.view j := by
                  rcases Finset.mem_union.1 h with h1 | h2
                  · exact h1
                  · rw [Finset.mem_singleton] at h2
                    exact (hi h2).elim
                have hsub := R.flag.coherent i j hmem
                intro a ha
                rcases Finset.mem_union.1 ha with h1 | h2
                · exact Finset.mem_union.2 (Or.inl (hsub h1))
                · exact Finset.mem_union.2 (Or.inr h2) }
        stem_actors_subset := fun a ha => by
          apply R.stem_actors_subset
          rw [hRstem, activeActors_append]
          exact Finset.mem_union.2 (Or.inl ha)
        stem_weight_le := by omega
        cutoff_lt := fun i => by
          by_cases hi : i.1 = p
          · simp only [ite_eq_left hi]
            have hlt := R.cutoff_lt i_min
            rw [hRstem, weight_append, weight_singleton, singletonBlock_actors,
              Finset.card_singleton] at hlt
            rw [card_union_singleton_of_not_mem (hRnoP i_min hi_min_ne)]
            omega
          · simp only [ite_eq_right hi]
            have hlt := R.cutoff_lt i
            rw [hRstem, weight_append, weight_singleton, singletonBlock_actors,
              Finset.card_singleton] at hlt
            rw [card_union_singleton_of_not_mem (hRnoP i hi)]
            omega }
    have hne : S_A ≠ R := by
      intro hEq
      have hl := congrArg (fun X => X.stem.length) hEq
      change τ.length = R.stem.length at hl
      rw [hRstem] at hl
      simp only [List.length_append, List.length_cons, List.length_nil] at hl
      omega
    have hRS : AgreeExcept p R S_A := by
      intro i hi
      apply FlagVertex.ext <;> try rfl
      simp only [FlagRep.vertex_schedule]
      have hblk_actors : (S_A.flag.block i).actors = R.flag.view i ∪ {p} := by
        change (if i.1 = p then R.flag.view i_min ∪ {p} else R.flag.view i ∪ {p}) =
          R.flag.view i ∪ {p}
        rw [ite_eq_right hi]
      have hpU : p ∉ (R.flag.block i).actors := hRnoP i hi
      have hunion : (singletonBlock p).union (R.flag.block i) = S_A.flag.block i := by
        apply Block.ext
        ext a
        simp only [Block.union, singletonBlock_actors, hblk_actors, Flag.block_actors,
          Finset.mem_union, Finset.mem_singleton]
        exact or_comm
      change compress (R.stem ++ [R.flag.block i]) = compress (τ ++ [S_A.flag.block i])
      rw [hRstem, compress_append_singleton_p_append τ hpU, hunion]
    have hSAallP : ∀ i : {i // i ∈ J}, i.1 ≠ p → p ∈ S_A.flag.view i := by
      intro i hi
      change p ∈ (if i.1 = p then R.flag.view i_min ∪ {p} else R.flag.view i ∪ {p})
      rw [ite_eq_right hi]
      exact Finset.mem_union.2 (Or.inr (Finset.mem_singleton.2 rfl))
    rcases Flag.classify_missing_owner_view hp S_A.flag ⟨q, hqne, hSAallP q hqne⟩ with
      ⟨F₁, F₂, _, _, _, _, _, _, _, hF₂cases, hGclass⟩
    have hF₂p : F₂.view ⟨p, hp⟩ = {p} := by
      rcases hF₂cases with ⟨_, h⟩ | ⟨i_max, hi_max_ne, hp_max, _⟩
      · exact h
      · exact (hp_max (hSAallP i_max hi_max_ne)).elim
    have hSAF₁ : S_A.flag = F₁ := by
      rcases hGclass S_A.flag (fun _ _ => rfl) with h | h
      · exact h
      · exfalso
        have hlt := S_A.cutoff_lt ⟨p, hp⟩
        change m < weight τ + (S_A.flag.view ⟨p, hp⟩).card at hlt
        rw [h, hF₂p, Finset.card_singleton] at hlt
        omega
    refine ⟨S_A, hne, hRS, fun T hagree => ?_⟩
    rcases hT_modes T hagree with
      ⟨_, hTstem⟩ | ⟨_, hTstem, hTp, _, _⟩
    · right
      have hST : AgreeExcept p S_A T := hRS.symm.trans hagree
      have hTsurv : ∀ i : {i // i ∈ J}, i.1 ≠ p → T.flag.view i = S_A.flag.view i := by
        intro i hi
        have hs := congrArg FlagVertex.schedule (hST i hi)
        simp only [FlagRep.vertex_schedule, hTstem] at hs
        exact (congrArg Block.actors (eq_last_block_of_compress_append_singleton_eq hs)).symm
      rcases hGclass T.flag hTsurv with hTF₁ | hTF₂
      · exact FlagRep.ext hTstem (hTF₁.trans hSAF₁.symm)
      · exfalso
        have hlt := T.cutoff_lt ⟨p, hp⟩
        rw [hTstem, hTF₂, hF₂p, Finset.card_singleton] at hlt
        omega
    · exact Or.inl (AgreeExcept.eq_of_stem_eq_of_p_view_eq hp hagree.symm
        (hTstem.trans hRstem.symm) (hTp.trans hRpview.symm))

/-- Interior facet classification (Saks–Zaharoglou Lemma 6.10 on a codimension-one facet):
if some surviving vertex support of `R` contains `p`, then there exists a distinct full
representation `S` agreeing with `R` on all survivors in `J.erase p`, and every `T`
agreeing with `R` on `J.erase p` equals `R` or `S`. -/
theorem FlagRep.interior_facet_classification {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    (R : FlagRep J m) (hint : IsInteriorFacet p R) :
    ∃ S : FlagRep J m, S ≠ R ∧ AgreeExcept p R S ∧
      ∀ T : FlagRep J m, AgreeExcept p R T → T = R ∨ T = S := by
  rcases R.flag.exists_dominant_survivor hI with ⟨q, hqI, hqMax, hqCases⟩
  have hpσq : p ∈ activeActors (R.vertex q).schedule := by
    rcases hint with ⟨i₀, hi₀ne, hpAct₀⟩
    rw [R.vertex_activeActors] at hpAct₀ ⊢
    rcases Finset.mem_union.1 hpAct₀ with hst | hvw
    · exact Finset.mem_union.2 (Or.inl hst)
    · exact Finset.mem_union.2 (Or.inr (hqMax i₀ (Finset.mem_erase.2 ⟨hi₀ne, i₀.2⟩) hvw))
  have hσne : (R.vertex q).schedule ≠ [] := by
    intro hnil
    rw [hnil, activeActors_nil] at hpσq
    simp at hpσq
  rcases exists_append_singleton_of_ne_nil hσne with ⟨τ, L, hσq⟩
  have hLcases : L.actors = J.erase p ∨ L.actors = J := by
    rcases hqCases with hqE | hqJ
    · rcases compress_append_erase_stem_cases (show (R.flag.block q).actors = J.erase p from hqE) R.stem R.stem_actors_subset with
        ⟨hcomp, _⟩ | ⟨pre, _, _, hcomp⟩ | ⟨pre, D', post, _, _, _, _, hcomp⟩
      · have hEq : τ ++ [L] = R.stem ++ [R.flag.block q] := hσq.symm.trans hcomp
        have hblk : L = R.flag.block q := (append_singleton_inj hEq).2
        exact Or.inl (by rw [hblk, Flag.block_actors, hqE])
      · have hEq : τ ++ [L] = pre ++ [(singletonBlock p).union (R.flag.block q)] :=
          hσq.symm.trans hcomp
        have hblk : L = (singletonBlock p).union (R.flag.block q) := (append_singleton_inj hEq).2
        exact Or.inr (by rw [hblk]; exact union_singletonBlock_erase_actors hp hqE)
      · have hEq : τ ++ [L] =
            (pre ++ (singletonBlock p).union D' :: post) ++ [R.flag.block q] := by
          rw [List.append_assoc, List.cons_append]
          exact hσq.symm.trans hcomp
        have hblk : L = R.flag.block q := (append_singleton_inj hEq).2
        exact Or.inl (by rw [hblk, Flag.block_actors, hqE])
    · have hEq : τ ++ [L] = R.stem ++ [R.flag.block q] :=
        hσq.symm.trans (R.vertex_schedule_of_view_eq_face hqJ)
      have hblk : L = R.flag.block q := (append_singleton_inj hEq).2
      exact Or.inr (by rw [hblk, Flag.block_actors, hqJ])
  rcases hLcases with hLErase | hLJ
  · have hpτ : p ∈ activeActors τ := by
      rw [hσq, activeActors_append, activeActors_singleton, hLErase] at hpσq
      rcases Finset.mem_union.1 hpσq with h | h
      · exact h
      · exact ((Finset.mem_erase.1 h).1 rfl).elim
    exact interior_case_one hp hqI hqMax hσq hLErase hpτ
  · exact interior_case_two hp hI hqI hqMax hσq hLJ

/-! ## Cell-Level Classification and Exact Incidence Counts -/

theorem FlagRep.boundary_facet_cell_classification {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    (R : FlagRep J m) (hbdry : IsBoundaryFacet p R) :
    ∃ R₀ : FlagRep (J.erase p) m,
      R₀.cell = R.cell.erase (R.vertex ⟨p, hp⟩) ∧
      R₀.extendToFace hI = R ∧
      ∀ T : FlagRep J m, R.cell.erase (R.vertex ⟨p, hp⟩) ⊆ T.cell → T = R := by
  rcases R.boundary_facet_classification hp hI hbdry with
    ⟨R₀, _, hcell, hext, huniq⟩
  exact ⟨R₀, hcell, hext, fun T hsub =>
    huniq T ((FlagRep.facet_subset_cell_iff_agreeExcept hp).1 hsub)⟩

theorem FlagRep.interior_facet_cell_classification {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    (R : FlagRep J m) (hint : IsInteriorFacet p R) :
    ∃ S : FlagRep J m,
      S ≠ R ∧
      S.cell ≠ R.cell ∧
      S.cell.erase (S.vertex ⟨p, hp⟩) = R.cell.erase (R.vertex ⟨p, hp⟩) ∧
      ∀ T : FlagRep J m, R.cell.erase (R.vertex ⟨p, hp⟩) ⊆ T.cell → T = R ∨ T = S := by
  rcases R.interior_facet_classification hp hI hint with ⟨S, hne, hRS, huniq⟩
  refine ⟨S, hne, fun hcell => hne (FlagRep.cell_injective hcell),
    (FlagRep.facet_eq_iff_agreeExcept hp).2 hRS.symm, fun T hsub =>
      huniq T ((FlagRep.facet_subset_cell_iff_agreeExcept hp).1 hsub)⟩

/-- Complete dichotomy for a codimension-one missing-owner facet of any full flag cell. -/
theorem FlagRep.missing_owner_facet_dichotomy {n m : Nat}
    {J : Finset (Fin n)} {p : Fin n} (hp : p ∈ J) (hI : (J.erase p).Nonempty)
    (R : FlagRep J m) :
    (IsBoundaryFacet p R ∧
      ∃ R₀ : FlagRep (J.erase p) m,
        R₀.cell = R.cell.erase (R.vertex ⟨p, hp⟩) ∧
        R₀.extendToFace hI = R ∧
        ∀ T : FlagRep J m, R.cell.erase (R.vertex ⟨p, hp⟩) ⊆ T.cell → T = R) ∨
    (IsInteriorFacet p R ∧
      ∃ S : FlagRep J m,
        S ≠ R ∧
        S.cell ≠ R.cell ∧
        S.cell.erase (S.vertex ⟨p, hp⟩) = R.cell.erase (R.vertex ⟨p, hp⟩) ∧
        ∀ T : FlagRep J m, R.cell.erase (R.vertex ⟨p, hp⟩) ⊆ T.cell → T = R ∨ T = S) := by
  rcases isBoundaryFacet_or_isInteriorFacet p R with hbdry | hint
  · exact Or.inl ⟨hbdry, R.boundary_facet_cell_classification hp hI hbdry⟩
  · exact Or.inr ⟨hint, R.interior_facet_cell_classification hp hI hint⟩

end DistributedAlgorithms.SharedMemory.WeaklySynchronous
