import DistributedAlgorithms.ResourceAllocation.Model

/-!
# Coloring Algorithm (Lynch, *Distributed Algorithms*, §11.3.3, pp. 349–351)

Operational machine and reachable invariant layer for Lynch's resource-coloring
algorithm with finite resource type `R`, `n` users (`needs : Needs n R`), and
proper resource coloring `color : R → Fin k`:

* Generic closed-system step equations and reachable-invariant induction.
* Proper coloring, checked strictly color-ordered per-process resource lists
  (`NeedOrder`), realizability (`NeedOrder.ofProperColoring`) and uniqueness,
  and length bounds (`≤ k`, `= (needs i).card`).
* Typed FIFO queue operations (`enqueue`, `dequeue`, `fifoRank`) and queue/rank
  properties including duplicate-free length bounds by `usersOf needs r`.
* `Coloring` machine over §11.1 `RestrictedSignature needs` with one FIFO RMW
  cell per resource, static `RestrictedAccess`, empty-needs support, atomic
  poll (enqueue-if-absent + head check), hold-until-release, fixed-order
  one-cell-at-a-time cleanup, and cyclic `tryEntry`/`grant`/`release`/`done`
  port behavior.
* Definitional relational step equations, unique controlled action per active PC,
  and active enabledness.
* Parametric reachable invariant (`StateInv` / `Invariant`), safety
  (`WellFormed`, `Quiescent`, `Exclusion (needsExclusion needs)`), active
  enabledness, phase/queue ownership, strictly higher-color wait hierarchy,
  and neighbor-remainder unblockedness.
* Local step effects, head persistence until head removal, FIFO rank
  persistence / decrement-by-1 on head removal, and rank-1 promotion before poll
  for the timing and fairness/progress proofs (Lemma 11.5 and Theorem 11.6).
-/

namespace DistributedAlgorithms.ResourceAllocation.Coloring

open IOA
open SharedMemory.LocalReplay hiding closed
open MutualExclusion (Region Request Reply ports Label Machine Collection Config
  regionAt interaction closed processOp Owned Active Enabled locallyReady
  enabled_iff_local Reachable)

set_option allowUnsafeReducibility true in
attribute [local reducible] MutualExclusion.ports RestrictedSignature.toSignature

/-! ### 1. Generic Closed-System Step Equations and Reachable Invariants -/

section GenericClosed

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}

theorem closed_initial_iff {s : Config U} :
    (closed A U).initial s ↔
      ((∀ i, A.procStart i (s.1.proc i)) ∧ ∀ x, A.varStart x (s.1.heap x)) ∧
      ∀ i, U.start (s.2 i) :=
  Iff.rfl

theorem closed_step_port_input_iff {s t : Config U} {i : Fin n} {b : Request} :
    (closed A U).step s ⟨i, .port .input b⟩ t ↔
      A.port (d := .input) b (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send b (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_port_output_iff {s t : Config U} {i : Fin n} {b : Reply} :
    (closed A U).step s ⟨i, .port .output b⟩ t ↔
      A.port (d := .output) b (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive b (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_internal_iff {s t : Config U} {i : Fin n} {a : M.Local i} :
    (closed A U).step s ⟨i, .internal a⟩ t ↔
      A.localStep a (s.1.proc i) (t.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 i = s.2 i ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_access_iff {s t : Config U} {i : Fin n} {x : M.Var}
    {a : M.Access i x} :
    (closed A U).step s ⟨i, .access x a⟩ t ↔
      A.ready a (s.1.proc i) ∧
      A.outcome a (s.1.proc i) (s.1.heap x) (t.1.proc i) (t.1.heap x) ∧
      (∀ y, y ≠ x → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 i = s.2 i ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩ => ⟨h1, h2, h3, h4, h5, h6⟩,
   fun ⟨h1, h2, h3, h4, h5, h6⟩ => ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5, h6⟩⟩

theorem closed_step_user_iff {s t : Config U} {i : Fin n} {a : M.Private i} :
    (closed A U).step s ⟨i, .user a⟩ t ↔
      t.1.proc i = s.1.proc i ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.internal a (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) :=
  ⟨fun ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
   fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩⟩

theorem closed_step_proc_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    t.1.proc j = s.1.proc j :=
  hstep.1.2 j hne

theorem closed_step_user_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    t.2 j = s.2 j :=
  hstep.2.2 j hne

theorem closed_step_region_ne {s t : Config U} {a : Label M} {j : Fin n}
    (hstep : (closed A U).step s a t) (hne : j ≠ a.1) :
    regionAt U t j = regionAt U s j :=
  congrArg U.region (closed_step_user_ne hstep hne)

/-- Generic reachable-invariant induction principle for `(closed A U)`. -/
theorem invariant_of_reachable_generic
    (Inv : Config U → Prop)
    (hinit : ∀ s, (closed A U).initial s → Inv s)
    (hstep : ∀ s a t, Inv s → (closed A U).step s a t → Inv t)
    {s : Config U} (hr : Reachable A U s) : Inv s := by
  obtain ⟨z, as, initial, run⟩ := hr
  have hz := hinit z initial
  clear initial
  induction run with
  | nil => exact hz
  | cons step _ ih => exact ih (hstep _ _ _ hz step)

end GenericClosed

/-! ### 2. Proper Coloring, Strictly Ordered Needs, and Realizability -/

/-- Proper resource coloring (Lynch §11.3.3, p. 349): any two distinct
resources jointly needed by the same user receive distinct colors. -/
def ProperColoring {n k : Nat} {R : Type} (needs : Needs n R) (color : R → Fin k) : Prop :=
  ∀ i, ∀ r₁ ∈ needs i, ∀ r₂ ∈ needs i, r₁ ≠ r₂ → color r₁ ≠ color r₂

/-- The finite set of users whose need set contains resource `r`. -/
noncomputable def usersOf {n : Nat} {R : Type} (needs : Needs n R) (r : R) : Finset (Fin n) :=
  open Classical in Finset.univ.filter (fun i => r ∈ needs i)

theorem mem_usersOf {n : Nat} {R : Type} {needs : Needs n R} {r : R} {i : Fin n} :
    i ∈ usersOf needs r ↔ r ∈ needs i := by
  unfold usersOf
  simp [Finset.mem_filter]

private theorem pairwise_getElem_lt {α : Type} {Rel : α → α → Prop} {l : List α}
    (hpw : l.Pairwise Rel) :
    ∀ {p q : Nat} (hp : p < l.length) (hq : q < l.length), p < q → Rel l[p] l[q] := by
  induction hpw with
  | nil => intro p _ hp; cases hp
  | @cons a tl hhead _ ih =>
    intro p q hp hq hpq
    cases p with
    | zero =>
      cases q with
      | zero => omega
      | succ q' => exact hhead _ (List.getElem_mem (Nat.lt_of_succ_lt_succ hq))
    | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
        exact ih (Nat.lt_of_succ_lt_succ hp) (Nat.lt_of_succ_lt_succ hq)
          (Nat.lt_of_succ_lt_succ hpq)

private theorem exists_fin_getElem_of_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) :
    ∃ idx : Fin l.length, l[idx.val]'idx.isLt = x := by
  induction l with
  | nil => cases hx
  | cons a tl ih =>
    cases hx with
    | head => exact ⟨⟨0, Nat.succ_pos _⟩, rfl⟩
    | tail _ htl =>
      obtain ⟨idx, hidx⟩ := ih htl
      exact ⟨⟨idx.val + 1, Nat.succ_lt_succ idx.isLt⟩, hidx⟩

private theorem pairwise_append_singleton {α : Type} {Rel : α → α → Prop}
    {l : List α} {b : α} (hl : l.Pairwise Rel) (hb : ∀ a ∈ l, Rel a b) :
    (l ++ [b]).Pairwise Rel := by
  induction hl with
  | nil =>
    exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | @cons a tl ha _ ih =>
    apply List.Pairwise.cons
    · intro x hx
      rcases List.mem_append.mp hx with hxtl | hxb
      · exact ha x hxtl
      · rcases List.mem_cons.mp hxb with rfl | hnil
        · exact hb a (List.Mem.head tl)
        · cases hnil
    · exact ih (fun x hx => hb x (List.Mem.tail a hx))

private theorem nodup_length_le_finset_card {α : Type} [DecidableEq α]
    {l : List α} {S : Finset α} (hnd : l.Nodup) (hsub : ∀ x ∈ l, x ∈ S) :
    l.length ≤ S.card := by
  induction l generalizing S with
  | nil => exact Nat.zero_le _
  | cons a tl ih =>
    cases hnd with
    | cons ha_ne htl_nd =>
      have ha : a ∈ S := hsub a (List.Mem.head tl)
      have htl : ∀ x ∈ tl, x ∈ S.erase a := by
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨fun h => ha_ne x hx h.symm, hsub x (List.Mem.tail a hx)⟩
      have hle := ih htl_nd htl
      have hcard := Finset.card_erase_add_one ha
      change tl.length + 1 ≤ S.card
      omega

private theorem finset_card_le_list_length {α : Type} [DecidableEq α]
    {S : Finset α} {l : List α} (hsub : ∀ x ∈ S, x ∈ l) :
    S.card ≤ l.length := by
  induction l generalizing S with
  | nil =>
    rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · exact Nat.zero_le _
    · have hnil := hsub x hx
      cases hnil
  | cons a tl ih =>
    by_cases ha : a ∈ S
    · have htl : ∀ x ∈ S.erase a, x ∈ tl := by
        intro x hx
        obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
        rcases List.mem_cons.mp (hsub x hxS) with rfl | hmem
        · exact False.elim (hne rfl)
        · exact hmem
      have hle := ih htl
      have hcard := Finset.card_erase_add_one ha
      change S.card ≤ tl.length + 1
      omega
    · have htl : ∀ x ∈ S, x ∈ tl := by
        intro x hxS
        rcases List.mem_cons.mp (hsub x hxS) with rfl | hmem
        · exact False.elim (ha hxS)
        · exact hmem
      have hle := ih htl
      change S.card ≤ tl.length + 1
      omega

private def finPrefixList (n : Nat) : (m : Nat) → m ≤ n → List (Fin n)
  | 0, _ => []
  | m + 1, hm => ⟨m, hm⟩ :: finPrefixList n m (Nat.le_of_succ_le hm)

private theorem finPrefixList_length (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n), (finPrefixList n m hm).length = m
  | 0, _ => rfl
  | m + 1, hm => congrArg Nat.succ (finPrefixList_length n m (Nat.le_of_succ_le hm))

private theorem mem_finPrefixList (n : Nat) :
    ∀ (m : Nat) (hm : m ≤ n) (x : Fin n), x.val < m → x ∈ finPrefixList n m hm
  | 0, _, _, hx => nomatch hx
  | m + 1, hm, x, hx => by
    by_cases hxm : x.val = m
    · have hxeq : x = ⟨m, hm⟩ := Fin.ext hxm
      rw [hxeq]
      exact List.Mem.head _
    · exact List.Mem.tail _ (mem_finPrefixList n m (Nat.le_of_succ_le hm) x (by omega))

theorem finset_fin_card_le (n : Nat) (S : Finset (Fin n)) : S.card ≤ n :=
  calc S.card
      ≤ (finPrefixList n n (Nat.le_refl n)).length :=
        finset_card_le_list_length (fun x _ => mem_finPrefixList n n (Nat.le_refl n) x x.isLt)
    _ = n := finPrefixList_length n n (Nat.le_refl n)

theorem usersOf_card_le_n {n : Nat} {R : Type} (needs : Needs n R) (r : R) :
    (usersOf needs r).card ≤ n :=
  finset_fin_card_le n (usersOf needs r)

/-- Checked per-process list representation of `needs`, strictly ordered by
ascending `color`. Every proper coloring realizes a unique `NeedOrder`. -/
structure NeedOrder {n k : Nat} {R : Type} (needs : Needs n R) (color : R → Fin k) where
  list : Fin n → List R
  mem_iff : ∀ i r, r ∈ list i ↔ r ∈ needs i
  strictlyOrdered : ∀ i, (list i).Pairwise (fun r₁ r₂ => color r₁ < color r₂)

/-- The `idx`-th resource in process `i`'s strictly color-ordered need list. -/
def resAt {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (idx : Fin (ord.list i).length) : R :=
  (ord.list i)[idx.val]'idx.isLt

theorem resAt_mem_list {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (idx : Fin (ord.list i).length) :
    resAt ord i idx ∈ ord.list i :=
  List.getElem_mem idx.isLt

theorem resAt_mem_needs {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (idx : Fin (ord.list i).length) :
    resAt ord i idx ∈ needs i :=
  (ord.mem_iff i _).mp (resAt_mem_list ord i idx)

theorem color_resAt_lt {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n)
    {idx₁ idx₂ : Fin (ord.list i).length} (hlt : idx₁.val < idx₂.val) :
    color (resAt ord i idx₁) < color (resAt ord i idx₂) :=
  pairwise_getElem_lt (ord.strictlyOrdered i) idx₁.isLt idx₂.isLt hlt

theorem resAt_injective {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n)
    {idx₁ idx₂ : Fin (ord.list i).length}
    (heq : resAt ord i idx₁ = resAt ord i idx₂) : idx₁ = idx₂ := by
  by_contra hne
  have hval : idx₁.val ≠ idx₂.val := fun h => hne (Fin.ext h)
  rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
  · have hcol := color_resAt_lt ord i hlt
    rw [heq] at hcol
    exact Nat.lt_irrefl _ hcol
  · have hcol := color_resAt_lt ord i hgt
    rw [heq] at hcol
    exact Nat.lt_irrefl _ hcol

namespace NeedOrder

theorem nodup {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) : (ord.list i).Nodup := by
  exact (ord.strictlyOrdered i).imp (fun h heq => by
    subst heq
    exact (lt_irrefl _) h)


theorem exists_idx_of_mem {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {i : Fin n} {r : R} (hr : r ∈ needs i) :
    ∃ idx : Fin (ord.list i).length, resAt ord i idx = r :=
  exists_fin_getElem_of_mem ((ord.mem_iff i r).mpr hr)

theorem idx_unique {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {i : Fin n} {r : R}
    {idx₁ idx₂ : Fin (ord.list i).length}
    (h1 : resAt ord i idx₁ = r) (h2 : resAt ord i idx₂ = r) : idx₁ = idx₂ :=
  resAt_injective ord i (h1.trans h2.symm)

theorem properColoring {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : ProperColoring needs color := by
  intro i r₁ hr₁ r₂ hr₂ hne
  obtain ⟨idx₁, h1⟩ := ord.exists_idx_of_mem hr₁
  obtain ⟨idx₂, h2⟩ := ord.exists_idx_of_mem hr₂
  have hidx_ne : idx₁.val ≠ idx₂.val := by
    intro hv
    have heq : idx₁ = idx₂ := Fin.ext hv
    exact hne (h1.symm.trans (by rw [heq]; exact h2))
  rcases Nat.lt_or_gt_of_ne hidx_ne with hlt | hgt
  · have hcol := color_resAt_lt ord i hlt
    rw [h1, h2] at hcol
    intro heq
    rw [heq] at hcol
    exact Nat.lt_irrefl _ hcol
  · have hcol := color_resAt_lt ord i hgt
    rw [h1, h2] at hcol
    intro heq
    rw [heq] at hcol
    exact Nat.lt_irrefl _ hcol

private theorem length_add_le_of_strictly_colored {k : Nat} {R : Type}
    (color : R → Fin k) :
    ∀ (l : List R) (m : Nat), m ≤ k →
      l.Pairwise (fun r₁ r₂ => color r₁ < color r₂) →
      (∀ r ∈ l, m ≤ (color r).val) →
      l.length + m ≤ k
  | [], _, hm, _, _ => by simpa using hm
  | a :: tl, m, _, hpw, hbound => by
    cases hpw with
    | cons ha htl =>
      have ham : m ≤ (color a).val := hbound a (List.Mem.head tl)
      have hak : (color a).val + 1 ≤ k := (color a).isLt
      have htl_bound : ∀ r ∈ tl, (color a).val + 1 ≤ (color r).val :=
        fun r hr => ha r hr
      have ih := length_add_le_of_strictly_colored color tl ((color a).val + 1) hak htl htl_bound
      change (tl.length + 1) + m ≤ k
      omega

theorem length_le_k {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) : (ord.list i).length ≤ k := by
  have h := length_add_le_of_strictly_colored color (ord.list i) 0 (Nat.zero_le k)
    (ord.strictlyOrdered i) (fun _ _ => Nat.zero_le _)
  simpa using h

theorem length_eq_card {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) : (ord.list i).length = (needs i).card := by
  classical
  exact Nat.le_antisymm
    (nodup_length_le_finset_card (ord.nodup i) (fun r hr => (ord.mem_iff i r).mp hr))
    (finset_card_le_list_length (fun r hr => (ord.mem_iff i r).mpr hr))

theorem list_eq_nil_iff {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) :
    ord.list i = [] ↔ needs i = ∅ := by
  constructor
  · intro hnil
    rcases (needs i).eq_empty_or_nonempty with hemp | ⟨r, hr⟩
    · exact hemp
    · have hmem := (ord.mem_iff i r).mpr hr
      rw [hnil] at hmem
      cases hmem
  · intro hemp
    cases hl : ord.list i with
    | nil => rfl
    | cons r _ =>
      have hr : r ∈ needs i := (ord.mem_iff i r).mp (by rw [hl]; exact List.Mem.head _)
      rw [hemp] at hr
      cases hr

private theorem eq_of_pairwise_color {k : Nat} {R : Type} (color : R → Fin k) :
    ∀ {l₁ l₂ : List R},
      l₁.Pairwise (fun r₁ r₂ => color r₁ < color r₂) →
      l₂.Pairwise (fun r₁ r₂ => color r₁ < color r₂) →
      (∀ r, r ∈ l₁ ↔ r ∈ l₂) →
      l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hiff => by
    have hb := (hiff b).mpr (List.Mem.head _)
    cases hb
  | a :: _, [], _, _, hiff => by
    have ha := (hiff a).mp (List.Mem.head _)
    cases ha
  | a :: tl₁, b :: tl₂, hpw₁, hpw₂, hiff => by
    cases hpw₁ with
    | cons ha htl₁ =>
      cases hpw₂ with
      | cons hb htl₂ =>
        have hab : a = b := by
          rcases List.mem_cons.mp ((hiff a).mp (List.Mem.head tl₁)) with rfl | ha₂
          · rfl
          · rcases List.mem_cons.mp ((hiff b).mpr (List.Mem.head tl₂)) with hba | hb₁
            · exact hba.symm
            · have h1 : (color a).val < (color b).val := ha b hb₁
              have h2 : (color b).val < (color a).val := hb a ha₂
              omega
        subst hab
        congr 1
        apply eq_of_pairwise_color color htl₁ htl₂
        intro r
        constructor
        · intro hr₁
          rcases List.mem_cons.mp ((hiff r).mp (List.Mem.tail a hr₁)) with rfl | hr₂
          · exact False.elim (Nat.lt_irrefl _ (ha r hr₁))
          · exact hr₂
        · intro hr₂
          rcases List.mem_cons.mp ((hiff r).mpr (List.Mem.tail a hr₂)) with rfl | hr₁
          · exact False.elim (Nat.lt_irrefl _ (hb r hr₂))
          · exact hr₁

/-- Uniqueness: any two `NeedOrder`s for the same `needs` and `color` produce
the exact same per-process resource lists. -/
theorem eq_list {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord₁ ord₂ : NeedOrder needs color) (i : Fin n) :
    ord₁.list i = ord₂.list i :=
  eq_of_pairwise_color color (ord₁.strictlyOrdered i) (ord₂.strictlyOrdered i)
    (fun r => (ord₁.mem_iff i r).trans (ord₂.mem_iff i r).symm)

/-! #### Realizability of `NeedOrder` from any `ProperColoring` -/

private noncomputable def resourceAtColor {n k : Nat} {R : Type}
    (needs : Needs n R) (color : R → Fin k) (i : Fin n) (c : Fin k) : Option R :=
  open Classical in
  if h : ∃ r, r ∈ needs i ∧ color r = c then some (Classical.choose h) else none

private theorem resourceAtColor_spec {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k} {i : Fin n} {c : Fin k} {r : R}
    (h : resourceAtColor needs color i c = some r) :
    r ∈ needs i ∧ color r = c := by
  unfold resourceAtColor at h
  split at h
  · rename_i hex
    have eq := Option.some.inj h
    subst eq
    exact Classical.choose_spec hex
  · cases h

private theorem resourceAtColor_none_spec {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k} {i : Fin n} {c : Fin k}
    (h : resourceAtColor needs color i c = none) :
    ∀ r ∈ needs i, color r ≠ c := by
  unfold resourceAtColor at h
  split at h
  · cases h
  · rename_i hnot
    intro r hr hc
    exact hnot ⟨r, hr, hc⟩

private noncomputable def orderedNeedsAux {n k : Nat} {R : Type}
    (needs : Needs n R) (color : R → Fin k) (i : Fin n) :
    (m : Nat) → m ≤ k → List R
  | 0, _ => []
  | m + 1, hm =>
    let rest := orderedNeedsAux needs color i m (Nat.le_of_succ_le hm)
    match resourceAtColor needs color i ⟨m, hm⟩ with
    | none => rest
    | some r => rest ++ [r]

private theorem mem_orderedNeedsAux_iff {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k}
    (hproper : ProperColoring needs color) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ k) (r : R),
      r ∈ orderedNeedsAux needs color i m hm ↔ r ∈ needs i ∧ (color r).val < m
  | 0, _, r => by
    simp [orderedNeedsAux]
  | m + 1, hm, r => by
    have ih := mem_orderedNeedsAux_iff hproper i m (Nat.le_of_succ_le hm)
    simp only [orderedNeedsAux]
    cases hopt : resourceAtColor needs color i ⟨m, hm⟩ with
    | none =>
      have hnone := resourceAtColor_none_spec hopt
      rw [ih]
      constructor
      · rintro ⟨hr, hlt⟩
        exact ⟨hr, Nat.lt_succ_of_lt hlt⟩
      · rintro ⟨hr, hlt⟩
        refine ⟨hr, ?_⟩
        by_contra hge
        have heq : (color r).val = m := by omega
        exact hnone r hr (Fin.ext heq)
    | some r₀ =>
      obtain ⟨hr₀_mem, hr₀_col⟩ := resourceAtColor_spec hopt
      rw [List.mem_append, ih]
      constructor
      · rintro (⟨hr, hlt⟩ | hr_sing)
        · exact ⟨hr, Nat.lt_succ_of_lt hlt⟩
        · rcases List.mem_cons.mp hr_sing with rfl | hnil
          · exact ⟨hr₀_mem, by rw [hr₀_col]; exact Nat.lt_succ_self m⟩
          · cases hnil
      · rintro ⟨hr, hlt⟩
        by_cases hltm : (color r).val < m
        · exact .inl ⟨hr, hltm⟩
        · right
          have hval : (color r).val = m := by omega
          have hcol : color r = color r₀ := by
            rw [hr₀_col]
            exact Fin.ext hval
          have heq : r = r₀ := by
            by_contra hne
            exact hproper i r hr r₀ hr₀_mem hne hcol
          rw [heq]
          exact List.Mem.head []

private theorem pairwise_orderedNeedsAux {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k}
    (hproper : ProperColoring needs color) (i : Fin n) :
    ∀ (m : Nat) (hm : m ≤ k),
      (orderedNeedsAux needs color i m hm).Pairwise (fun r₁ r₂ => color r₁ < color r₂)
  | 0, _ => List.Pairwise.nil
  | m + 1, hm => by
    have ih := pairwise_orderedNeedsAux hproper i m (Nat.le_of_succ_le hm)
    simp only [orderedNeedsAux]
    cases hopt : resourceAtColor needs color i ⟨m, hm⟩ with
    | none => exact ih
    | some r₀ =>
      obtain ⟨_, hr₀_col⟩ := resourceAtColor_spec hopt
      apply pairwise_append_singleton ih
      intro a ha
      have hlt : (color a).val < m :=
        ((mem_orderedNeedsAux_iff hproper i m (Nat.le_of_succ_le hm) a).mp ha).2
      change (color a).val < (color r₀).val
      rw [hr₀_col]
      exact hlt

/-- Realizability: every proper resource coloring admits a `NeedOrder`. -/
noncomputable def ofProperColoring {n k : Nat} {R : Type}
    (needs : Needs n R) (color : R → Fin k) (hproper : ProperColoring needs color) :
    NeedOrder needs color where
  list i := orderedNeedsAux needs color i k (Nat.le_refl k)
  mem_iff i r := by
    rw [mem_orderedNeedsAux_iff hproper i k (Nat.le_refl k) r]
    exact ⟨fun h => h.1, fun h => ⟨h, (color r).isLt⟩⟩
  strictlyOrdered i := pairwise_orderedNeedsAux hproper i k (Nat.le_refl k)

end NeedOrder

/-! ### 3. Typed FIFO Queue Operations and Rank/Position Properties -/

namespace FIFOQueue

/-- Atomic enqueue-if-absent for a FIFO queue stored in a shared resource cell. -/
def enqueue {n : Nat} (i : Fin n) (q : List (Fin n)) : List (Fin n) :=
  if i ∈ q then q else q ++ [i]

/-- Atomic head removal (FIFO pop) for a FIFO queue. -/
def dequeue {n : Nat} (q : List (Fin n)) : List (Fin n) :=
  q.tail

/-- 0-based FIFO rank (position from head) of `i` in `q` (returns `q.length` if `i ∉ q`). -/
def fifoRank {n : Nat} (i : Fin n) : List (Fin n) → Nat
  | [] => 0
  | a :: tl => if i = a then 0 else fifoRank i tl + 1

theorem enqueue_of_mem {n : Nat} {i : Fin n} {q : List (Fin n)} (hm : i ∈ q) :
    enqueue i q = q := by
  simp [enqueue, hm]

theorem enqueue_of_not_mem {n : Nat} {i : Fin n} {q : List (Fin n)} (hnm : i ∉ q) :
    enqueue i q = q ++ [i] := by
  simp [enqueue, hnm]

theorem mem_enqueue_iff {n : Nat} {i x : Fin n} {q : List (Fin n)} :
    x ∈ enqueue i q ↔ x ∈ q ∨ x = i := by
  unfold enqueue
  split
  · rename_i hi
    exact ⟨fun hx => .inl hx, fun h => h.elim id (fun heq => heq ▸ hi)⟩
  · rw [List.mem_append]
    simp

theorem mem_of_mem_enqueue_ne {n : Nat} {i x : Fin n} {q : List (Fin n)}
    (hm : x ∈ enqueue i q) (hne : x ≠ i) : x ∈ q := by
  rcases mem_enqueue_iff.mp hm with hq | rfl
  · exact hq
  · exact False.elim (hne rfl)

theorem mem_of_head? {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hh : q.head? = some i) : i ∈ q := by
  cases q with
  | nil => cases hh
  | cons a tl =>
    cases Option.some.inj hh
    exact List.Mem.head tl

theorem mem_of_mem_dequeue {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ dequeue q) : i ∈ q := by
  cases q with
  | nil => cases hm
  | cons a tl => exact List.Mem.tail a hm

theorem head?_enqueue_of_head? {n : Nat} {i j : Fin n} {q : List (Fin n)}
    (hh : q.head? = some j) : (enqueue i q).head? = some j := by
  cases q with
  | nil => cases hh
  | cons a tl =>
    unfold enqueue
    split
    · exact hh
    · exact hh

theorem head?_enqueue_eq_some_iff {n : Nat} (q : List (Fin n)) (i : Fin n) :
    (enqueue i q).head? = some i ↔ q = [] ∨ q.head? = some i := by
  cases q with
  | nil => simp [enqueue]
  | cons a tl =>
    unfold enqueue
    split <;> simp

theorem nodup_enqueue {n : Nat} {i : Fin n} {q : List (Fin n)} (hnd : q.Nodup) :
    (enqueue i q).Nodup := by
  unfold enqueue
  split
  · exact hnd
  · rename_i hnot
    exact pairwise_append_singleton hnd (fun a ha heq => hnot (heq ▸ ha))

theorem nodup_dequeue {n : Nat} {q : List (Fin n)} (hnd : q.Nodup) :
    (dequeue q).Nodup := by
  cases hnd with
  | nil => exact List.Pairwise.nil
  | cons _ htl => exact htl

theorem not_mem_dequeue_of_head? {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hnd : q.Nodup) (hh : q.head? = some i) : i ∉ dequeue q := by
  cases q with
  | nil => cases hh
  | cons a tl =>
    cases Option.some.inj hh
    cases hnd with
    | cons ha _ => exact fun hmem => ha _ hmem rfl

theorem enqueue_preserves_legal {n : Nat} {P : Fin n → Prop} {i : Fin n} {q : List (Fin n)}
    (hleg : ∀ x ∈ q, P x) (hi : P i) :
    ∀ x ∈ enqueue i q, P x := by
  intro x hx
  rcases mem_enqueue_iff.mp hx with hq | rfl
  · exact hleg x hq
  · exact hi

theorem dequeue_preserves_legal {n : Nat} {P : Fin n → Prop} {q : List (Fin n)}
    (hleg : ∀ x ∈ q, P x) :
    ∀ x ∈ dequeue q, P x :=
  fun x hx => hleg x (mem_of_mem_dequeue hx)

theorem length_le_usersCard {n : Nat} {R : Type} {needs : Needs n R} {r : R}
    {q : List (Fin n)} (hnd : q.Nodup) (hleg : ∀ i ∈ q, r ∈ needs i) :
    q.length ≤ (usersOf needs r).card :=
  nodup_length_le_finset_card hnd (fun i hi => mem_usersOf.mpr (hleg i hi))

theorem length_le_n {n : Nat} {R : Type} {needs : Needs n R} {r : R}
    {q : List (Fin n)} (hnd : q.Nodup) (hleg : ∀ i ∈ q, r ∈ needs i) :
    q.length ≤ n :=
  Nat.le_trans (length_le_usersCard hnd hleg) (usersOf_card_le_n needs r)

theorem fifoRank_lt_length_of_mem {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) : fifoRank i q < q.length := by
  induction q with
  | nil => cases hm
  | cons a tl ih =>
    simp only [fifoRank, List.length_cons]
    by_cases hia : i = a
    · simp [hia]
    · simp only [hia, ↓reduceIte]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact False.elim (hia rfl)
      · exact Nat.succ_lt_succ (ih htl)

theorem fifoRank_eq_zero_of_head? {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hh : q.head? = some i) : fifoRank i q = 0 := by
  cases q with
  | nil => cases hh
  | cons a tl =>
    have hia : a = i := Option.some.inj hh
    simp [fifoRank, hia]

theorem head?_of_mem_fifoRank_zero {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) (hr : fifoRank i q = 0) : q.head? = some i := by
  cases q with
  | nil => cases hm
  | cons a tl =>
    simp only [fifoRank] at hr
    by_cases hia : i = a
    · subst hia; rfl
    · simp [hia] at hr

theorem fifoRank_eq_zero_iff {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) : fifoRank i q = 0 ↔ q.head? = some i :=
  ⟨head?_of_mem_fifoRank_zero hm, fifoRank_eq_zero_of_head?⟩

theorem fifoRank_pos_iff {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) : 0 < fifoRank i q ↔ q.head? ≠ some i := by
  constructor
  · intro hpos hh
    rw [fifoRank_eq_zero_of_head? hh] at hpos
    exact Nat.lt_irrefl 0 hpos
  · intro hnh
    have hne : fifoRank i q ≠ 0 := fun hz => hnh (head?_of_mem_fifoRank_zero hm hz)
    omega

theorem fifoRank_append_of_mem {n : Nat} {i : Fin n} {q l : List (Fin n)}
    (hm : i ∈ q) : fifoRank i (q ++ l) = fifoRank i q := by
  induction q with
  | nil => cases hm
  | cons a tl ih =>
    simp only [List.cons_append, fifoRank]
    by_cases hia : i = a
    · simp [hia]
    · simp only [hia, ↓reduceIte]
      rcases List.mem_cons.mp hm with rfl | htl
      · exact False.elim (hia rfl)
      · exact congrArg Nat.succ (ih htl)

theorem fifoRank_enqueue_of_mem {n : Nat} {i j : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) : fifoRank i (enqueue j q) = fifoRank i q := by
  unfold enqueue
  split
  · rfl
  · exact fifoRank_append_of_mem hm

private theorem fifoRank_append_singleton_of_not_mem {n : Nat} {i : Fin n} :
    ∀ {q : List (Fin n)}, i ∉ q → fifoRank i (q ++ [i]) = q.length
  | [], _ => by simp [fifoRank]
  | a :: tl, hnm => by
    have hia : i ≠ a := fun h => hnm (h ▸ List.Mem.head tl)
    have hnt : i ∉ tl := fun h => hnm (List.Mem.tail a h)
    simp only [List.cons_append, fifoRank, hia, ↓reduceIte, List.length_cons]
    exact congrArg Nat.succ (fifoRank_append_singleton_of_not_mem hnt)

theorem fifoRank_enqueue_self_of_not_mem {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hnm : i ∉ q) : fifoRank i (enqueue i q) = q.length := by
  rw [enqueue_of_not_mem hnm]
  exact fifoRank_append_singleton_of_not_mem hnm

theorem mem_dequeue_of_mem_ne_head? {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) (hnh : q.head? ≠ some i) : i ∈ dequeue q := by
  cases q with
  | nil => cases hm
  | cons a tl =>
    rcases List.mem_cons.mp hm with rfl | htl
    · exact False.elim (hnh rfl)
    · exact htl

theorem fifoRank_dequeue_add_one {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) (hnh : q.head? ≠ some i) :
    fifoRank i (dequeue q) + 1 = fifoRank i q := by
  cases q with
  | nil => cases hm
  | cons a tl =>
    have hne : i ≠ a := fun h => hnh (by rw [h]; rfl)
    simp [dequeue, fifoRank, hne]

theorem exists_head?_of_mem_ne_head? {n : Nat} {i : Fin n} {q : List (Fin n)}
    (hm : i ∈ q) (hnh : q.head? ≠ some i) :
    ∃ j, j ≠ i ∧ q.head? = some j := by
  cases q with
  | nil => cases hm
  | cons a tl =>
    exact ⟨a, fun h => hnh (by rw [h]; rfl), rfl⟩

end FIFOQueue

/-! ### 4. The Coloring Machine and Restricted Shared-Memory Access -/

/-- Local program counter of a process with `len` color-ordered resource needs.
When `len = 0` (empty needs), `trying` and `exiting` are uninhabited and
`tryEntry` / `release` jump directly to `leaveTry` / `leaveExit`. -/
inductive PC (len : Nat) where
  | rem
  | trying (idx : Fin len)
  | leaveTry
  | crit
  | exiting (idx : Fin len)
  | leaveExit
  deriving DecidableEq

/-- Initial PC upon receiving `tryEntry`: `trying 0` if `len > 0`, else `leaveTry`. -/
def tryStartPC (len : Nat) : PC len :=
  if h : 0 < len then .trying ⟨0, h⟩ else .leaveTry

/-- Initial PC upon receiving `release`: `exiting 0` if `len > 0`, else `leaveExit`. -/
def exitStartPC (len : Nat) : PC len :=
  if h : 0 < len then .exiting ⟨0, h⟩ else .leaveExit

/-- Next PC after observing head ownership of resource `idx` in the trying loop. -/
def nextTryPC {len : Nat} (idx : Fin len) : PC len :=
  if h : idx.val + 1 < len then .trying ⟨idx.val + 1, h⟩ else .leaveTry

/-- Next PC after dequeuing resource `idx` in the exit cleanup loop. -/
def nextExitPC {len : Nat} (idx : Fin len) : PC len :=
  if h : idx.val + 1 < len then .exiting ⟨idx.val + 1, h⟩ else .leaveExit

theorem tryStartPC_of_pos {len : Nat} (h : 0 < len) :
    tryStartPC len = .trying ⟨0, h⟩ := by
  simp [tryStartPC, h]

theorem tryStartPC_of_zero : tryStartPC 0 = .leaveTry := rfl

theorem exitStartPC_of_pos {len : Nat} (h : 0 < len) :
    exitStartPC len = .exiting ⟨0, h⟩ := by
  simp [exitStartPC, h]

theorem exitStartPC_of_zero : exitStartPC 0 = .leaveExit := rfl

theorem nextTryPC_of_lt {len : Nat} {idx : Fin len} (h : idx.val + 1 < len) :
    nextTryPC idx = .trying ⟨idx.val + 1, h⟩ := by
  simp [nextTryPC, h]

theorem nextTryPC_of_last {len : Nat} {idx : Fin len} (h : idx.val + 1 = len) :
    nextTryPC idx = .leaveTry := by
  have hnot : ¬ idx.val + 1 < len := by omega
  simp [nextTryPC, hnot]

theorem nextExitPC_of_lt {len : Nat} {idx : Fin len} (h : idx.val + 1 < len) :
    nextExitPC idx = .exiting ⟨idx.val + 1, h⟩ := by
  simp [nextExitPC, h]

theorem nextExitPC_of_last {len : Nat} {idx : Fin len} (h : idx.val + 1 = len) :
    nextExitPC idx = .leaveExit := by
  have hnot : ¬ idx.val + 1 < len := by omega
  simp [nextExitPC, hnot]

/-- Atomic RMW operations on a single shared resource FIFO cell:
`poll` (append self iff absent and test whether head = self) and
`reset` (dequeue head). -/
inductive CellOp where
  | poll
  | reset
  deriving DecidableEq

/-- Restricted shared-memory signature for the Coloring algorithm over `needs`:
one FIFO queue cell per resource `r : R`, statically authorized only for users
`i` with `r ∈ needs i`. -/
@[reducible] def restrictedSig {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : RestrictedSignature needs where
  finiteResources := inferInstance
  Value _ := List (Fin n)
  Proc i := PC (ord.list i).length
  User _ := PUnit
  Local _ := PEmpty
  Access _ _ _ := CellOp
  Private _ := PEmpty

/-- Chapter 9/10 `Signature` induced by `restrictedSig ord`. -/
abbrev sig {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : Signature n :=
  (restrictedSig ord).toSignature

def pollOp {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (idx : Fin (ord.list i).length) :
    (ports (sig ord)).Access i (resAt ord i idx) :=
  ⟨resAt_mem_needs ord i idx, .poll⟩

def resetOp {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (idx : Fin (ord.list i).length) :
    (ports (sig ord)).Access i (resAt ord i idx) :=
  ⟨resAt_mem_needs ord i idx, .reset⟩

/-- Cyclic port transition relation. Inputs self-loop outside their expected
phases for input-enabledness; user guards enforce matching regions in the
closed product. -/
def portStep {len : Nat} : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → PC len → PC len → Prop
  | .input, .tryEntry, .rem, q => q = tryStartPC len
  | .input, .tryEntry, p, q => q = p
  | .input, .release, .crit, q => q = exitStartPC len
  | .input, .release, p, q => q = p
  | .output, .grant, .leaveTry, q => q = .crit
  | .output, .done, .leaveExit, q => q = .rem
  | .output, _, _, _ => False

theorem portStep_tryEntry_iff {len : Nat} {p q : PC len} :
    portStep (d := .input) .tryEntry p q ↔
      (if p = .rem then q = tryStartPC len else q = p) := by
  cases p <;> simp [portStep]

theorem portStep_release_iff {len : Nat} {p q : PC len} :
    portStep (d := .input) .release p q ↔
      (if p = .crit then q = exitStartPC len else q = p) := by
  cases p <;> simp [portStep]

theorem portStep_grant_iff {len : Nat} {p q : PC len} :
    portStep (d := .output) .grant p q ↔ p = .leaveTry ∧ q = .crit := by
  cases p <;> simp [portStep]

theorem portStep_done_iff {len : Nat} {p q : PC len} :
    portStep (d := .output) .done p q ↔ p = .leaveExit ∧ q = .rem := by
  cases p <;> simp [portStep]

/-- Readiness predicate for atomic RMW operations on a single resource cell. -/
def readyStep {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (r : R) :
    CellOp → PC (ord.list i).length → Prop
  | .poll, .trying idx => r = resAt ord i idx
  | .reset, .exiting idx => r = resAt ord i idx
  | _, _ => False

/-- Next `(PC, queue)` produced by an atomic RMW poll: append `i` iff absent,
then advance to `nextTryPC idx` iff `i` is now at the head of the queue. -/
def pollStep {n len : Nat} (i : Fin n) (idx : Fin len) (v : List (Fin n)) :
    PC len × List (Fin n) :=
  let w := FIFOQueue.enqueue i v
  if w.head? = some i then (nextTryPC idx, w) else (.trying idx, w)

theorem pollStep_eq_iff {n len : Nat} (i : Fin n) (idx : Fin len)
    (v : List (Fin n)) (q : PC len) (w : List (Fin n)) :
    (q, w) = pollStep i idx v ↔
      w = FIFOQueue.enqueue i v ∧
      q = (if (FIFOQueue.enqueue i v).head? = some i then nextTryPC idx else .trying idx) := by
  unfold pollStep
  dsimp only
  by_cases h : (FIFOQueue.enqueue i v).head? = some i <;> simp [h, and_comm]

/-- Atomic RMW outcome relation of the Coloring algorithm. -/
def outcomeStep {n k : Nat} {R : Type} {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (i : Fin n) (r : R) (op : CellOp)
    (p : PC (ord.list i).length) (v : List (Fin n))
    (q : PC (ord.list i).length) (w : List (Fin n)) : Prop :=
  match op, p with
  | .poll, .trying idx =>
      r = resAt ord i idx ∧ (q, w) = pollStep i idx v
  | .reset, .exiting idx =>
      r = resAt ord i idx ∧ q = nextExitPC idx ∧ w = FIFOQueue.dequeue v
  | _, _ => False

/-- Lynch §11.3.3 Coloring shared-memory algorithm as a Chapter 10 `Machine`
over the restricted signature `sig ord`. -/
@[reducible] def machine {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : Machine (sig ord) where
  procStart _ p := p = .rem
  varStart _ v := v = []
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨[], rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port { _ d } b p q := portStep (d := d) b p q
  localStep a _ _ := nomatch a
  ready {i r} a p := readyStep ord i r a.op p
  outcome {i r} a p v q w := outcomeStep ord i r a.op p v q w
  accessTotal := by
    intro i r a p hready v
    rcases a with ⟨_, op⟩
    cases op with
    | poll =>
      cases p with
      | trying idx =>
        exact ⟨(pollStep i idx v).1, (pollStep i idx v).2, hready, rfl⟩
      | _ => exact False.elim hready
    | reset =>
      cases p with
      | exiting idx =>
        exact ⟨nextExitPC idx, FIFOQueue.dequeue v, hready, rfl, rfl⟩
      | _ => exact False.elim hready
  userPort _ _ _ := True
  privateStep a _ _ := nomatch a
  procInput := by
    intro _ b p
    cases b <;> cases p <;> exact ⟨_, rfl⟩
  userInput _ _ := ⟨PUnit.unit, trivial⟩

/-- Canonical `NeedOrder`, signature, and `Machine` directly from a
`ProperColoring`. -/
noncomputable abbrev canonicalOrder {n k : Nat} {R : Type}
    (needs : Needs n R) (color : R → Fin k) (hproper : ProperColoring needs color) :
    NeedOrder needs color :=
  NeedOrder.ofProperColoring needs color hproper

noncomputable abbrev canonicalSig {n k : Nat} {R : Type} [Finite R]
    (needs : Needs n R) (color : R → Fin k) (hproper : ProperColoring needs color) :
    Signature n :=
  sig (canonicalOrder needs color hproper)

noncomputable abbrev canonicalMachine {n k : Nat} {R : Type} [Finite R]
    (needs : Needs n R) (color : R → Fin k) (hproper : ProperColoring needs color) :
    Machine (canonicalSig needs color hproper) :=
  machine (canonicalOrder needs color hproper)

/-- Static §11.1.4 restricted shared-memory access certificate for `Coloring`. -/
def restrictedAccess {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) : RestrictedAccess needs (machine ord) :=
  (restrictedSig ord).restrictedAccess (machine ord)

theorem step_access_mem {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} {r : R} {a : (ports (sig ord)).Access i r}
    (hstep : (closed (machine ord) U).step s ⟨i, .access r a⟩ t) :
    r ∈ needs i :=
  (restrictedAccess ord).step_access_mem hstep

theorem heap_frame_outside_needs {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} {op : Op (ports (sig ord)) i} {y : R}
    (hstep : (closed (machine ord) U).step s ⟨i, op⟩ t) (hout : y ∉ needs i) :
    t.1.heap y = s.1.heap y :=
  (restrictedAccess ord).heap_frame_outside_needs hstep hout

/-! ### 5. Definitional Step Equations, Unique Controlled Actions, and Enabledness -/

theorem step_not_internal {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} (a : (sig ord).Local i) :
    ¬ (closed (machine ord) U).step s ⟨i, .internal a⟩ t :=
  nomatch a

theorem step_not_user {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} (a : (sig ord).Private i) :
    ¬ (closed (machine ord) U).step s ⟨i, .user a⟩ t :=
  nomatch a

theorem step_tryEntry_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} :
    (closed (machine ord) U).step s ⟨i, .port .input .tryEntry⟩ t ↔
      (if s.1.proc i = .rem
       then t.1.proc i = tryStartPC (ord.list i).length
       else t.1.proc i = s.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send .tryEntry (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_input_iff]
  change portStep (d := .input) .tryEntry (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_tryEntry_iff]

theorem step_release_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} :
    (closed (machine ord) U).step s ⟨i, .port .input .release⟩ t ↔
      (if s.1.proc i = .crit
       then t.1.proc i = exitStartPC (ord.list i).length
       else t.1.proc i = s.1.proc i) ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.send .release (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_input_iff]
  change portStep (d := .input) .release (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_release_iff]

theorem step_grant_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} :
    (closed (machine ord) U).step s ⟨i, .port .output .grant⟩ t ↔
      s.1.proc i = .leaveTry ∧
      t.1.proc i = .crit ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive .grant (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_output_iff]
  change portStep (d := .output) .grant (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_grant_iff, and_assoc]

theorem step_done_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} :
    (closed (machine ord) U).step s ⟨i, .port .output .done⟩ t ↔
      s.1.proc i = .leaveExit ∧
      t.1.proc i = .rem ∧
      t.1.heap = s.1.heap ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      U.receive .done (s.2 i) (t.2 i) ∧
      (∀ j, j ≠ i → t.2 j = s.2 j) := by
  rw [closed_step_port_output_iff]
  change portStep (d := .output) .done (s.1.proc i) (t.1.proc i) ∧ _ ↔ _
  rw [portStep_done_iff, and_assoc]

theorem step_poll_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} {idx : Fin (ord.list i).length} :
    (closed (machine ord) U).step s ⟨i, .access (resAt ord i idx) (pollOp ord i idx)⟩ t ↔
      s.1.proc i = .trying idx ∧
      t.1.heap (resAt ord i idx) = FIFOQueue.enqueue i (s.1.heap (resAt ord i idx)) ∧
      t.1.proc i = (if (FIFOQueue.enqueue i (s.1.heap (resAt ord i idx))).head? = some i
                    then nextTryPC idx else .trying idx) ∧
      (∀ y, y ≠ resAt ord i idx → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep ord i (resAt ord i idx) .poll (s.1.proc i) at hready
    change outcomeStep ord i (resAt ord i idx) .poll (s.1.proc i)
      (s.1.heap (resAt ord i idx)) (t.1.proc i) (t.1.heap (resAt ord i idx)) at hout
    cases hpc : s.1.proc i with
    | trying cur =>
      rw [hpc] at hready hout
      change resAt ord i idx = resAt ord i cur at hready
      have hcur : cur = idx := (resAt_injective ord i hready).symm
      subst cur
      obtain ⟨_, hpoll⟩ := hout
      obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
      exact ⟨rfl, hw, hq, hheap_ne, hproc_ne, huser⟩
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hw, hq, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep ord i (resAt ord i idx) .poll (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep ord i (resAt ord i idx) .poll (s.1.proc i)
        (s.1.heap (resAt ord i idx)) (t.1.proc i) (t.1.heap (resAt ord i idx))
      rw [hpc]
      exact ⟨rfl, (pollStep_eq_iff ..).mpr ⟨hw, hq⟩⟩

theorem step_reset_iff {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} {idx : Fin (ord.list i).length} :
    (closed (machine ord) U).step s ⟨i, .access (resAt ord i idx) (resetOp ord i idx)⟩ t ↔
      s.1.proc i = .exiting idx ∧
      t.1.proc i = nextExitPC idx ∧
      t.1.heap (resAt ord i idx) = FIFOQueue.dequeue (s.1.heap (resAt ord i idx)) ∧
      (∀ y, y ≠ resAt ord i idx → t.1.heap y = s.1.heap y) ∧
      (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
      t.2 = s.2 := by
  rw [closed_step_access_iff]
  constructor
  · rintro ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩
    have huser : t.2 = s.2 := by
      funext j
      by_cases hji : j = i
      · exact hji ▸ huser_i
      · exact huser_ne j hji
    change readyStep ord i (resAt ord i idx) .reset (s.1.proc i) at hready
    change outcomeStep ord i (resAt ord i idx) .reset (s.1.proc i)
      (s.1.heap (resAt ord i idx)) (t.1.proc i) (t.1.heap (resAt ord i idx)) at hout
    cases hpc : s.1.proc i with
    | exiting cur =>
      rw [hpc] at hready hout
      change resAt ord i idx = resAt ord i cur at hready
      have hcur : cur = idx := (resAt_injective ord i hready).symm
      subst cur
      obtain ⟨_, hq, hw⟩ := hout
      exact ⟨rfl, hq, hw, hheap_ne, hproc_ne, huser⟩
    | _ =>
      rw [hpc] at hready
      exact False.elim hready
  · rintro ⟨hpc, hq, hw, hheap_ne, hproc_ne, huser⟩
    refine ⟨?_, ?_, hheap_ne, hproc_ne, congrFun huser i, fun j _ => congrFun huser j⟩
    · change readyStep ord i (resAt ord i idx) .reset (s.1.proc i)
      rw [hpc]
      rfl
    · change outcomeStep ord i (resAt ord i idx) .reset (s.1.proc i)
        (s.1.heap (resAt ord i idx)) (t.1.proc i) (t.1.heap (resAt ord i idx))
      rw [hpc]
      exact ⟨rfl, hq, hw⟩

theorem owned_step_trying_eq {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t)
    (hpc : s.1.proc i = .trying idx) :
    a = ⟨i, .access (resAt ord i idx) (pollOp ord i idx)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access r x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep ord i r aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll =>
      change r = resAt ord i idx at hready
      subst hready
      rfl
    | reset => exact False.elim hready

theorem owned_step_leaveTry_eq {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t)
    (hpc : s.1.proc i = .leaveTry) :
    a = ⟨i, .port .output .grant⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b with
      | grant => rfl
      | done => exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access r x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨_, aop⟩
    change readyStep ord i r aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop <;> exact False.elim hready

theorem owned_step_exiting_eq {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t)
    (hpc : s.1.proc i = .exiting idx) :
    a = ⟨i, .access (resAt ord i idx) (resetOp ord i idx)⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b <;> exact False.elim hport
  | internal x => nomatch x
  | user x => nomatch x
  | access r x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨hmem, aop⟩
    change readyStep ord i r aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop with
    | poll => exact False.elim hready
    | reset =>
      change r = resAt ord i idx at hready
      subst hready
      rfl

theorem owned_step_leaveExit_eq {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t)
    (hpc : s.1.proc i = .leaveExit) :
    a = ⟨i, .port .output .done⟩ := by
  rcases a with ⟨j, op⟩
  rcases howned with ⟨hj, hpop⟩
  change j = i at hj
  subst j
  cases op with
  | port d b =>
    cases d with
    | input => cases hpop
    | output =>
      have hport := (closed_step_port_output_iff.mp hstep).1
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      rw [hpc] at hport
      cases b with
      | grant => exact False.elim hport
      | done => rfl
  | internal x => nomatch x
  | user x => nomatch x
  | access r x =>
    have hready := (closed_step_access_iff.mp hstep).1
    rcases x with ⟨_, aop⟩
    change readyStep ord i r aop (s.1.proc i) at hready
    rw [hpc] at hready
    cases aop <;> exact False.elim hready

theorem enabled_iff_active_pc {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s : Config U} {i : Fin n} :
    Enabled (machine ord) U s i ↔ s.1.proc i ≠ .rem ∧ s.1.proc i ≠ .crit := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases hpc : s.1.proc i with
    | rem =>
      rw [hpc] at hready
      cases op with
      | port d b =>
        cases d with
        | input => exact False.elim hready
        | output =>
          rcases hready with ⟨q, hq⟩
          cases b <;> exact False.elim hq
      | internal a => nomatch a
      | access r a =>
        rcases a with ⟨_, aop⟩
        cases aop <;> exact False.elim hready
      | user a => exact False.elim hready
    | crit =>
      rw [hpc] at hready
      cases op with
      | port d b =>
        cases d with
        | input => exact False.elim hready
        | output =>
          rcases hready with ⟨q, hq⟩
          cases b <;> exact False.elim hq
      | internal a => nomatch a
      | access r a =>
        rcases a with ⟨_, aop⟩
        cases aop <;> exact False.elim hready
      | user a => exact False.elim hready
    | _ => exact ⟨by simp, by simp⟩
  · rintro ⟨hrem, hcrit⟩
    cases hpc : s.1.proc i with
    | rem => exact False.elim (hrem hpc)
    | crit => exact False.elim (hcrit hpc)
    | trying idx => exact ⟨.access (resAt ord i idx) (pollOp ord i idx), rfl⟩
    | leaveTry => exact ⟨.port .output .grant, .crit, rfl⟩
    | exiting idx => exact ⟨.access (resAt ord i idx) (resetOp ord i idx), rfl⟩
    | leaveExit => exact ⟨.port .output .done, .rem, rfl⟩

/-! ### 6. Reachable Invariant, Safety, Quiescence, Exclusion, and Ownership -/

/-- User region corresponding to each program counter. -/
def expectedRegion {len : Nat} : PC len → Region
  | .rem => .remainder
  | .trying _ => .trying
  | .leaveTry => .trying
  | .crit => .critical
  | .exiting _ => .exit
  | .leaveExit => .exit

theorem expectedRegion_eq_remainder_iff {len : Nat} {p : PC len} :
    expectedRegion p = .remainder ↔ p = .rem := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_critical_iff {len : Nat} {p : PC len} :
    expectedRegion p = .critical ↔ p = .crit := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_trying_iff {len : Nat} {p : PC len} :
    expectedRegion p = .trying ↔ (∃ idx, p = .trying idx) ∨ p = .leaveTry := by
  cases p <;> simp [expectedRegion]

theorem expectedRegion_eq_exit_iff {len : Nat} {p : PC len} :
    expectedRegion p = .exit ↔ (∃ idx, p = .exiting idx) ∨ p = .leaveExit := by
  cases p <;> simp [expectedRegion]

theorem active_expectedRegion_iff {len : Nat} {p : PC len} :
    Active (expectedRegion p) ↔ p ≠ .rem ∧ p ≠ .crit := by
  cases p <;> simp [expectedRegion, Active]

theorem expectedRegion_tryStartPC (len : Nat) :
    expectedRegion (tryStartPC len) = .trying := by
  unfold tryStartPC
  split <;> rfl

theorem expectedRegion_exitStartPC (len : Nat) :
    expectedRegion (exitStartPC len) = .exit := by
  unfold exitStartPC
  split <;> rfl

theorem expectedRegion_nextTryPC {len : Nat} (idx : Fin len) :
    expectedRegion (nextTryPC idx) = .trying := by
  unfold nextTryPC
  split <;> rfl

theorem expectedRegion_nextExitPC {len : Nat} (idx : Fin len) :
    expectedRegion (nextExitPC idx) = .exit := by
  unfold nextExitPC
  split <;> rfl

/-- Phases in which process `i` is guaranteed to own (be at the head of) its
`idx`-th resource `resAt ord i idx`. Note that in `trying idx`, `i` may already
have been promoted to the head of `resAt ord i idx` before executing its poll. -/
def holdsIdx {len : Nat} (idx : Fin len) : PC len → Prop
  | .rem => False
  | .trying cur => idx.val < cur.val
  | .leaveTry => True
  | .crit => True
  | .exiting cur => cur.val ≤ idx.val
  | .leaveExit => False

/-- Phases in which process `i` is permitted to appear anywhere in the FIFO queue
of its `idx`-th resource `resAt ord i idx`. -/
def mayQueueIdx {len : Nat} (idx : Fin len) : PC len → Prop
  | .rem => False
  | .trying cur => idx.val ≤ cur.val
  | .leaveTry => True
  | .crit => True
  | .exiting cur => cur.val ≤ idx.val
  | .leaveExit => False

theorem holdsIdx_imp_mayQueueIdx {len : Nat} {idx : Fin len} {p : PC len} :
    holdsIdx idx p → mayQueueIdx idx p := by
  cases p with
  | trying cur => exact Nat.le_of_lt
  | _ => exact id

theorem eq_trying_of_mayQueueIdx_not_holdsIdx {len : Nat} {idx : Fin len} {p : PC len}
    (hm : mayQueueIdx idx p) (nh : ¬ holdsIdx idx p) : p = .trying idx := by
  cases p with
  | rem => exact False.elim hm
  | leaveTry => exact False.elim (nh trivial)
  | crit => exact False.elim (nh trivial)
  | exiting cur => exact False.elim (nh hm)
  | leaveExit => exact False.elim hm
  | trying cur =>
    change idx.val ≤ cur.val at hm
    change ¬ idx.val < cur.val at nh
    have heq : cur = idx := Fin.ext (by omega)
    rw [heq]

theorem not_holdsIdx_tryStartPC {len : Nat} (idx : Fin len) :
    ¬ holdsIdx idx (tryStartPC len) := by
  unfold tryStartPC
  split
  · change ¬ idx.val < 0
    omega
  · rename_i hnot
    exact False.elim (hnot (Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt))

theorem holdsIdx_exitStartPC {len : Nat} (idx : Fin len) :
    holdsIdx idx (exitStartPC len) := by
  unfold exitStartPC
  split
  · exact Nat.zero_le idx.val
  · rename_i hnot
    exact False.elim (hnot (Nat.lt_of_le_of_lt (Nat.zero_le idx.val) idx.isLt))

theorem mayQueueIdx_exitStartPC {len : Nat} (idx : Fin len) :
    mayQueueIdx idx (exitStartPC len) :=
  holdsIdx_imp_mayQueueIdx (holdsIdx_exitStartPC idx)

theorem holdsIdx_nextTryPC_iff {len : Nat} {cur idx : Fin len} :
    holdsIdx idx (nextTryPC cur) ↔ idx.val ≤ cur.val := by
  unfold nextTryPC
  split
  · rename_i hlt
    change idx.val < cur.val + 1 ↔ idx.val ≤ cur.val
    omega
  · rename_i hnot
    have hidx := idx.isLt
    change True ↔ idx.val ≤ cur.val
    constructor
    · intro _; omega
    · intro _; trivial

theorem mayQueueIdx_nextTryPC_of_le {len : Nat} {cur idx : Fin len}
    (hle : idx.val ≤ cur.val) : mayQueueIdx idx (nextTryPC cur) := by
  unfold nextTryPC
  split
  · change idx.val ≤ cur.val + 1
    omega
  · trivial

theorem holdsIdx_nextExitPC_iff {len : Nat} {cur idx : Fin len} :
    holdsIdx idx (nextExitPC cur) ↔ cur.val < idx.val := by
  unfold nextExitPC
  split
  · change cur.val + 1 ≤ idx.val ↔ cur.val < idx.val
    omega
  · rename_i hnot
    have hidx := idx.isLt
    change False ↔ cur.val < idx.val
    constructor
    · exact False.elim
    · intro hlt; omega

theorem mayQueueIdx_nextExitPC_iff {len : Nat} {cur idx : Fin len} :
    mayQueueIdx idx (nextExitPC cur) ↔ cur.val < idx.val := by
  unfold nextExitPC
  split
  · change cur.val + 1 ≤ idx.val ↔ cur.val < idx.val
    omega
  · rename_i hnot
    have hidx := idx.isLt
    change False ↔ cur.val < idx.val
    constructor
    · exact False.elim
    · intro hlt; omega

/-- Parametric reachable state invariant of the Coloring algorithm:
1. Every resource queue is duplicate-free.
2. Every queued entry in resource `r` belongs to a user needing `r`.
3. Every process PC agrees with its user's region.
4. Every owned index (`holdsIdx idx`) places `i` at the head of `resAt ord i idx`.
5. Any queue membership of `i` in `resAt ord i idx` requires `mayQueueIdx idx`. -/
structure StateInv {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (s : SystemState (ports (sig ord))) (reg : Fin n → Region) : Prop where
  queueNoDup : ∀ r, (s.heap r).Nodup
  queueLegal : ∀ r i, i ∈ s.heap r → r ∈ needs i
  regionAgree : ∀ i, reg i = expectedRegion (s.proc i)
  holdsHead : ∀ i (idx : Fin (ord.list i).length),
    holdsIdx idx (s.proc i) → (s.heap (resAt ord i idx)).head? = some i
  memRequiresPhase : ∀ i (idx : Fin (ord.list i).length),
    i ∈ s.heap (resAt ord i idx) → mayQueueIdx idx (s.proc i)

/-- Reachable configuration invariant for `machine ord` closed with user collection `U`. -/
def Invariant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (U : Collection (sig ord)) (s : Config U) : Prop :=
  StateInv ord s.1 (regionAt U s)

theorem stateInv_init {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (s : SystemState (ports (sig ord)))
    (hproc : ∀ i, s.proc i = .rem) (hheap : ∀ r, s.heap r = []) :
    StateInv ord s (fun _ => .remainder) where
  queueNoDup r := by rw [hheap r]; exact List.Pairwise.nil
  queueLegal r i hm := by rw [hheap r] at hm; cases hm
  regionAgree i := by rw [hproc i]; rfl
  holdsHead i idx hh := by rw [hproc i] at hh; exact False.elim hh
  memRequiresPhase i idx hm := by rw [hheap] at hm; cases hm

theorem invariant_init {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)} {s : Config U}
    (hinit : (closed (machine ord) U).initial s) : Invariant ord U s := by
  have hreg : regionAt U s = fun _ => .remainder := by
    funext i
    exact U.remainder (hinit.2 i)
  unfold Invariant
  rw [hreg]
  exact stateInv_init ord s.1 hinit.1.1 hinit.1.2

theorem invariant_step {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)}
    (hinv : Invariant ord U s) (hstep : (closed (machine ord) U).step s a t) :
    Invariant ord U t := by
  rcases a with ⟨i, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := closed_step_port_input_iff.mp hstep
      obtain ⟨hsrc, htgt⟩ := U.sends hsend
      have hreg_i : regionAt U s i = expectedRegion (s.1.proc i) := hinv.regionAgree i
      change portStep (d := .input) b (s.1.proc i) (t.1.proc i) at hport
      cases b with
      | tryEntry =>
        have hpc_i : s.1.proc i = .rem :=
          expectedRegion_eq_remainder_iff.mp (hreg_i.symm.trans hsrc)
        rw [hpc_i] at hport
        change t.1.proc i = tryStartPC (ord.list i).length at hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r; rw [hheap]; exact hinv.queueNoDup r
        · intro r j hm; rw [hheap] at hm; exact hinv.queueLegal r j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hport, expectedRegion_tryStartPC]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          by_cases hji : j = i
          · subst j; rw [hport] at hh; exact False.elim (not_holdsIdx_tryStartPC idx hh)
          · rw [hheap]; rw [hproc_ne j hji] at hh; exact hinv.holdsHead j idx hh
        · intro j idx hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j
            have hprev := hinv.memRequiresPhase i idx hm
            rw [hpc_i] at hprev
            exact False.elim hprev
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j idx hm
      | release =>
        have hpc_i : s.1.proc i = .crit :=
          expectedRegion_eq_critical_iff.mp (hreg_i.symm.trans hsrc)
        rw [hpc_i] at hport
        change t.1.proc i = exitStartPC (ord.list i).length at hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r; rw [hheap]; exact hinv.queueNoDup r
        · intro r j hm; rw [hheap] at hm; exact hinv.queueLegal r j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hport, expectedRegion_exitStartPC]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          rw [hheap]
          by_cases hji : j = i
          · subst j; exact hinv.holdsHead i idx (by rw [hpc_i]; trivial)
          · rw [hproc_ne j hji] at hh; exact hinv.holdsHead j idx hh
        · intro j idx hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j; rw [hport]; exact mayQueueIdx_exitStartPC idx
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j idx hm
    | output =>
      obtain ⟨hport, hheap, hproc_ne, hrecv, huser_ne⟩ := closed_step_port_output_iff.mp hstep
      have htgt := U.receives hrecv
      change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
      cases b with
      | grant =>
        obtain ⟨hpc_i, hnext_i⟩ := portStep_grant_iff.mp hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r; rw [hheap]; exact hinv.queueNoDup r
        · intro r j hm; rw [hheap] at hm; exact hinv.queueLegal r j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hnext_i]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          rw [hheap]
          by_cases hji : j = i
          · subst j; exact hinv.holdsHead i idx (by rw [hpc_i]; trivial)
          · rw [hproc_ne j hji] at hh; exact hinv.holdsHead j idx hh
        · intro j idx hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j; rw [hnext_i]; trivial
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j idx hm
      | done =>
        obtain ⟨hpc_i, hnext_i⟩ := portStep_done_iff.mp hport
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro r; rw [hheap]; exact hinv.queueNoDup r
        · intro r j hm; rw [hheap] at hm; exact hinv.queueLegal r j hm
        · intro j
          by_cases hji : j = i
          · subst j; rw [hnext_i]; exact htgt
          · rw [regionAt, huser_ne j hji, hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          by_cases hji : j = i
          · subst j; rw [hnext_i] at hh; exact False.elim hh
          · rw [hheap]; rw [hproc_ne j hji] at hh; exact hinv.holdsHead j idx hh
        · intro j idx hm
          rw [hheap] at hm
          by_cases hji : j = i
          · subst j
            have hprev := hinv.memRequiresPhase i idx hm
            rw [hpc_i] at hprev
            exact False.elim hprev
          · rw [hproc_ne j hji]; exact hinv.memRequiresPhase j idx hm
  | access r x =>
    obtain ⟨hready, hout, hheap_ne, hproc_ne, huser_i, huser_ne⟩ :=
      closed_step_access_iff.mp hstep
    have hreg_eq : ∀ j, regionAt U t j = regionAt U s j := by
      intro j
      by_cases hji : j = i
      · subst j; exact congrArg U.region huser_i
      · exact congrArg U.region (huser_ne j hji)
    rcases x with ⟨hmem_r, aop⟩
    change readyStep ord i r aop (s.1.proc i) at hready
    change outcomeStep ord i r aop (s.1.proc i) (s.1.heap r) (t.1.proc i) (t.1.heap r) at hout
    cases aop with
    | poll =>
      cases hpc : s.1.proc i with
      | trying cur =>
        rw [hpc] at hready hout
        change r = resAt ord i cur at hready
        subst r
        obtain ⟨_, hpoll⟩ := hout
        obtain ⟨hw, hq⟩ := (pollStep_eq_iff ..).mp hpoll
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = resAt ord i cur
          · subst g; rw [hw]; exact FIFOQueue.nodup_enqueue (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = resAt ord i cur
          · subst g
            rw [hw] at hm
            exact FIFOQueue.enqueue_preserves_legal (hinv.queueLegal _)
              (resAt_mem_needs ord i cur) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j
            rw [hinv.regionAgree i, hpc, hq]
            split
            · exact (expectedRegion_nextTryPC cur).symm
            · rfl
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          by_cases hji : j = i
          · subst j
            rw [hq] at hh
            split at hh
            · rename_i hhead
              have hle : idx.val ≤ cur.val := holdsIdx_nextTryPC_iff.mp hh
              by_cases hcur : idx = cur
              · subst hcur; rw [hw]; exact hhead
              · have hlt : idx.val < cur.val := by
                  have hne : idx.val ≠ cur.val := fun h => hcur (Fin.ext h)
                  omega
                have hres_ne : resAt ord i idx ≠ resAt ord i cur :=
                  fun h => hcur (resAt_injective ord i h)
                rw [hheap_ne _ hres_ne]
                exact hinv.holdsHead i idx (by rw [hpc]; exact hlt)
            · have hlt : idx.val < cur.val := hh
              have hres_ne : resAt ord i idx ≠ resAt ord i cur := by
                intro h
                have := congrArg Fin.val (resAt_injective ord i h)
                omega
              rw [hheap_ne _ hres_ne]
              exact hinv.holdsHead i idx (by rw [hpc]; exact hlt)
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j idx hh
            by_cases hg : resAt ord j idx = resAt ord i cur
            · rw [hg, hw]
              rw [hg] at hsh
              exact FIFOQueue.head?_enqueue_of_head? hsh
            · rw [hheap_ne _ hg]; exact hsh
        · intro j idx hm
          by_cases hji : j = i
          · subst j
            have hle : idx.val ≤ cur.val := by
              by_cases hcur : idx = cur
              · subst hcur; exact Nat.le_refl _
              · have hres_ne : resAt ord i idx ≠ resAt ord i cur :=
                  fun h => hcur (resAt_injective ord i h)
                rw [hheap_ne _ hres_ne] at hm
                have hprev := hinv.memRequiresPhase i idx hm
                rw [hpc] at hprev
                exact hprev
            rw [hq]
            split
            · exact mayQueueIdx_nextTryPC_of_le hle
            · exact hle
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j idx
            by_cases hg : resAt ord j idx = resAt ord i cur
            · rw [hg, hw] at hm
              rw [hg]
              exact FIFOQueue.mem_of_mem_enqueue_ne hm hji
            · rw [hheap_ne _ hg] at hm; exact hm
      | _ =>
        rw [hpc] at hready
        exact False.elim hready
    | reset =>
      cases hpc : s.1.proc i with
      | exiting cur =>
        rw [hpc] at hready hout
        change r = resAt ord i cur at hready
        subst r
        obtain ⟨_, hq, hw⟩ := hout
        have hhead_i : (s.1.heap (resAt ord i cur)).head? = some i :=
          hinv.holdsHead i cur (by rw [hpc]; exact Nat.le_refl _)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · intro g
          by_cases hg : g = resAt ord i cur
          · subst g; rw [hw]; exact FIFOQueue.nodup_dequeue (hinv.queueNoDup _)
          · rw [hheap_ne g hg]; exact hinv.queueNoDup g
        · intro g j hm
          by_cases hg : g = resAt ord i cur
          · subst g
            rw [hw] at hm
            exact FIFOQueue.dequeue_preserves_legal (hinv.queueLegal _) j hm
          · rw [hheap_ne g hg] at hm; exact hinv.queueLegal g j hm
        · intro j
          rw [hreg_eq j]
          by_cases hji : j = i
          · subst j
            rw [hinv.regionAgree i, hpc, hq]
            exact (expectedRegion_nextExitPC cur).symm
          · rw [hproc_ne j hji]; exact hinv.regionAgree j
        · intro j idx hh
          by_cases hji : j = i
          · subst j
            rw [hq] at hh
            have hlt : cur.val < idx.val := holdsIdx_nextExitPC_iff.mp hh
            have hres_ne : resAt ord i idx ≠ resAt ord i cur := by
              intro h
              have := congrArg Fin.val (resAt_injective ord i h)
              omega
            rw [hheap_ne _ hres_ne]
            exact hinv.holdsHead i idx (by rw [hpc]; exact Nat.le_of_lt hlt)
          · rw [hproc_ne j hji] at hh
            have hsh := hinv.holdsHead j idx hh
            have hne : resAt ord j idx ≠ resAt ord i cur := by
              intro heq
              rw [heq, hhead_i] at hsh
              exact hji (Option.some.inj hsh).symm
            rw [hheap_ne _ hne]
            exact hsh
        · intro j idx hm
          by_cases hji : j = i
          · subst j
            rw [hq]
            have hcur_ne : idx ≠ cur := by
              intro heq
              subst heq
              rw [hw] at hm
              exact FIFOQueue.not_mem_dequeue_of_head? (hinv.queueNoDup _) hhead_i hm
            have hres_ne : resAt ord i idx ≠ resAt ord i cur :=
              fun h => hcur_ne (resAt_injective ord i h)
            rw [hheap_ne _ hres_ne] at hm
            have hprev : cur.val ≤ idx.val := by
              have h := hinv.memRequiresPhase i idx hm
              rw [hpc] at h
              exact h
            have hlt : cur.val < idx.val := by
              have hne : idx.val ≠ cur.val := fun h => hcur_ne (Fin.ext h)
              omega
            exact mayQueueIdx_nextExitPC_iff.mpr hlt
          · rw [hproc_ne j hji]
            apply hinv.memRequiresPhase j idx
            by_cases hg : resAt ord j idx = resAt ord i cur
            · rw [hg, hw] at hm
              rw [hg]
              exact FIFOQueue.mem_of_mem_dequeue hm
            · rw [hheap_ne _ hg] at hm; exact hm
      | _ =>
        rw [hpc] at hready
        exact False.elim hready

/-- Every reachable configuration of `machine ord` satisfies `Invariant ord U s`. -/
theorem invariant_of_reachable {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {s : Config U} (hr : Reachable (machine ord) U s) : Invariant ord U s :=
  invariant_of_reachable_generic (Invariant ord U)
    (fun _ h => invariant_init h)
    (fun _ _ _ hinv hstep => invariant_step hinv hstep)
    hr

/-! #### Invariant Corollaries: Queue Bounds, Ownership, and Color Wait Hierarchy -/

namespace Invariant

variable {n k : Nat} {R : Type} [Finite R]
  {needs : Needs n R} {color : R → Fin k}
  {ord : NeedOrder needs color} {U : Collection (sig ord)} {s : Config U}

theorem queue_length_le_usersCard (hinv : Invariant ord U s) (r : R) :
    (s.1.heap r).length ≤ (usersOf needs r).card :=
  FIFOQueue.length_le_usersCard (hinv.queueNoDup r) (hinv.queueLegal r)

theorem queue_length_le_n (hinv : Invariant ord U s) (r : R) :
    (s.1.heap r).length ≤ n :=
  FIFOQueue.length_le_n (hinv.queueNoDup r) (hinv.queueLegal r)

theorem queue_spec (hinv : Invariant ord U s) (r : R) :
    (s.1.heap r).length ≤ (usersOf needs r).card ∧
    (s.1.heap r).Nodup ∧
    ∀ i ∈ s.1.heap r, r ∈ needs i :=
  ⟨hinv.queue_length_le_usersCard r, hinv.queueNoDup r, hinv.queueLegal r⟩

theorem head_unique {r : R} {i j : Fin n}
    (hi : (s.1.heap r).head? = some i) (hj : (s.1.heap r).head? = some j) : i = j :=
  Option.some.inj (hi.symm.trans hj)

theorem rem_not_mem (hinv : Invariant ord U s) {i : Fin n}
    (hpc : s.1.proc i = .rem) (r : R) : i ∉ s.1.heap r := by
  intro hm
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem (hinv.queueLegal r i hm)
  have hmay := hinv.memRequiresPhase i idx (hidx.symm ▸ hm)
  rw [hpc] at hmay
  exact hmay

theorem leaveExit_not_mem (hinv : Invariant ord U s) {i : Fin n}
    (hpc : s.1.proc i = .leaveExit) (r : R) : i ∉ s.1.heap r := by
  intro hm
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem (hinv.queueLegal r i hm)
  have hmay := hinv.memRequiresPhase i idx (hidx.symm ▸ hm)
  rw [hpc] at hmay
  exact hmay

theorem trying_holds_earlier (hinv : Invariant ord U s) {i : Fin n}
    {cur idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .trying cur) (hlt : idx.val < cur.val) :
    (s.1.heap (resAt ord i idx)).head? = some i :=
  hinv.holdsHead i idx (by rw [hpc]; exact hlt)

theorem trying_not_mem_later (hinv : Invariant ord U s) {i : Fin n}
    {cur idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .trying cur) (hlt : cur.val < idx.val) :
    i ∉ s.1.heap (resAt ord i idx) := by
  intro hm
  have hmay := hinv.memRequiresPhase i idx hm
  rw [hpc] at hmay
  change idx.val ≤ cur.val at hmay
  omega

theorem holds_all_of_phase (hinv : Invariant ord U s) {i : Fin n}
    (hpc : s.1.proc i = .leaveTry ∨ s.1.proc i = .crit) :
    ∀ r ∈ needs i, (s.1.heap r).head? = some i := by
  intro r hr
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem hr
  rw [← hidx]
  apply hinv.holdsHead i idx
  rcases hpc with h | h <;> rw [h] <;> trivial

theorem exiting_holds_ge (hinv : Invariant ord U s) {i : Fin n}
    {cur idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .exiting cur) (hle : cur.val ≤ idx.val) :
    (s.1.heap (resAt ord i idx)).head? = some i :=
  hinv.holdsHead i idx (by rw [hpc]; exact hle)

theorem exiting_not_mem_earlier (hinv : Invariant ord U s) {i : Fin n}
    {cur idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .exiting cur) (hlt : idx.val < cur.val) :
    i ∉ s.1.heap (resAt ord i idx) := by
  intro hm
  have hmay := hinv.memRequiresPhase i idx hm
  rw [hpc] at hmay
  change cur.val ≤ idx.val at hmay
  omega

theorem no_overlap_holding_all (hinv : Invariant ord U s) {i j : Fin n}
    (hi : s.1.proc i = .leaveTry ∨ s.1.proc i = .crit)
    (hj : s.1.proc j = .leaveTry ∨ s.1.proc j = .crit) :
    ¬ Overlap needs i j := by
  rintro ⟨hne, r, hri, hrj⟩
  have h1 := hinv.holds_all_of_phase hi r hri
  have h2 := hinv.holds_all_of_phase hj r hrj
  exact hne (head_unique h1 h2)

/-- While `i` is trying its `cur`-th resource, every earlier resource `idx < cur`
is held at head by `i` and has strictly smaller color than `resAt ord i cur`. -/
theorem trying_waits_for_strictly_higher_color (hinv : Invariant ord U s) {i : Fin n}
    {cur idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .trying cur) (hlt : idx.val < cur.val) :
    (s.1.heap (resAt ord i idx)).head? = some i ∧
    color (resAt ord i idx) < color (resAt ord i cur) :=
  ⟨hinv.trying_holds_earlier hpc hlt, color_resAt_lt ord i hlt⟩

/-- Resource-indexed form of the color wait hierarchy: if `i` is trying
`resAt ord i cur` while appearing in any other resource `r ≠ resAt ord i cur`,
then `i` holds head of `r` and `color r < color (resAt ord i cur)`. -/
theorem trying_higher_color_of_holds (hinv : Invariant ord U s) {i : Fin n}
    {cur : Fin (ord.list i).length} {r : R}
    (hpc : s.1.proc i = .trying cur)
    (hmem : i ∈ s.1.heap r) (hne : r ≠ resAt ord i cur) :
    (s.1.heap r).head? = some i ∧ color r < color (resAt ord i cur) := by
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem (hinv.queueLegal r i hmem)
  have hmay : idx.val ≤ cur.val := by
    have h := hinv.memRequiresPhase i idx (hidx.symm ▸ hmem)
    rw [hpc] at h
    exact h
  have hlt : idx.val < cur.val := by
    have hval_ne : idx.val ≠ cur.val := by
      intro hv
      have heq : idx = cur := Fin.ext hv
      exact hne (hidx.symm.trans (by rw [heq]))
    omega
  rw [← hidx]
  exact hinv.trying_waits_for_strictly_higher_color hpc hlt

/-- Complete phase classification of the current head `j` of resource `r`:
`j` either has not yet polled `r` (`trying idx`), is waiting on a resource of
strictly higher color (`trying cur` with `color r < color (resAt ord j cur)`),
is ready to emit `grant` (`leaveTry`), is in `crit`, or is exiting at `cur ≤ idx`
(at most `idx.val - cur.val + 1 ≤ k` cleanup steps from dequeuing `r`). -/
theorem head_phase_classification (hinv : Invariant ord U s) {r : R} {j : Fin n}
    (hh : (s.1.heap r).head? = some j) :
    ∃ idx : Fin (ord.list j).length, resAt ord j idx = r ∧
      (s.1.proc j = .trying idx ∨
       (∃ cur : Fin (ord.list j).length, idx.val < cur.val ∧
          s.1.proc j = .trying cur ∧ color r < color (resAt ord j cur)) ∨
       s.1.proc j = .leaveTry ∨
       s.1.proc j = .crit ∨
       (∃ cur : Fin (ord.list j).length, cur.val ≤ idx.val ∧ s.1.proc j = .exiting cur)) := by
  have hmem : j ∈ s.1.heap r := FIFOQueue.mem_of_head? hh
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem (hinv.queueLegal r j hmem)
  have hmay := hinv.memRequiresPhase j idx (hidx.symm ▸ hmem)
  refine ⟨idx, hidx, ?_⟩
  cases hpc : s.1.proc j with
  | rem => rw [hpc] at hmay; exact False.elim hmay
  | leaveExit => rw [hpc] at hmay; exact False.elim hmay
  | leaveTry => exact .inr (.inr (.inl rfl))
  | crit => exact .inr (.inr (.inr (.inl rfl)))
  | exiting cur =>
    rw [hpc] at hmay
    exact .inr (.inr (.inr (.inr ⟨cur, hmay, rfl⟩)))
  | trying cur =>
    rw [hpc] at hmay
    change idx.val ≤ cur.val at hmay
    by_cases hcur : cur = idx
    · subst hcur
      exact .inl rfl
    · have hlt : idx.val < cur.val := by
        have hne : cur.val ≠ idx.val := fun h => hcur (Fin.ext h)
        omega
      have hcol : color r < color (resAt ord j cur) := by
        rw [← hidx]
        exact color_resAt_lt ord j hlt
      exact .inr (.inl ⟨cur, hlt, rfl, hcol⟩)

/-- Any process queued in `r` that is not at the head of `r` must be in
`trying idx` for the unique index `idx` with `resAt ord i idx = r`. -/
theorem waiter_pc_of_mem_not_head (hinv : Invariant ord U s) {r : R} {i : Fin n}
    (hmem : i ∈ s.1.heap r) (hnh : (s.1.heap r).head? ≠ some i) :
    ∃ idx : Fin (ord.list i).length, resAt ord i idx = r ∧ s.1.proc i = .trying idx := by
  obtain ⟨idx, hidx⟩ := ord.exists_idx_of_mem (hinv.queueLegal r i hmem)
  have hmay := hinv.memRequiresPhase i idx (hidx.symm ▸ hmem)
  have hnot_holds : ¬ holdsIdx idx (s.1.proc i) := by
    intro hh
    have hhead := hinv.holdsHead i idx hh
    rw [hidx] at hhead
    exact hnh hhead
  exact ⟨idx, hidx, eq_trying_of_mayQueueIdx_not_holdsIdx hmay hnot_holds⟩

theorem waiter_pc_of_fifoRank_pos (hinv : Invariant ord U s) {r : R} {i : Fin n}
    (hmem : i ∈ s.1.heap r) (hpos : 0 < FIFOQueue.fifoRank i (s.1.heap r)) :
    ∃ idx : Fin (ord.list i).length, resAt ord i idx = r ∧ s.1.proc i = .trying idx :=
  hinv.waiter_pc_of_mem_not_head hmem ((FIFOQueue.fifoRank_pos_iff hmem).mp hpos)

/-- When every overlapping user of `i` is in `remainder`, no other user appears
in any resource needed by `i`, so every needed resource queue is either empty
or already headed by `i` (supporting `IndependentProgress`). -/
theorem no_other_in_resource_of_neighbors_rem (hinv : Invariant ord U s) {i : Fin n}
    (hrem : ∀ j, Overlap needs i j → regionAt U s j = .remainder) :
    ∀ r ∈ needs i, ∀ j, j ≠ i → j ∉ s.1.heap r := by
  intro r hr j hne hmem
  have hrj : r ∈ needs j := hinv.queueLegal r j hmem
  have hreg_j : regionAt U s j = .remainder := hrem j ⟨hne.symm, r, hr, hrj⟩
  have hpc_j : s.1.proc j = .rem :=
    expectedRegion_eq_remainder_iff.mp ((hinv.regionAgree j).symm.trans hreg_j)
  exact hinv.rem_not_mem hpc_j r hmem

theorem resources_unblocked_of_neighbors_rem (hinv : Invariant ord U s) {i : Fin n}
    (hrem : ∀ j, Overlap needs i j → regionAt U s j = .remainder) :
    ∀ r ∈ needs i, s.1.heap r = [] ∨ (s.1.heap r).head? = some i := by
  intro r hr
  have hno := hinv.no_other_in_resource_of_neighbors_rem hrem r hr
  cases hq : s.1.heap r with
  | nil => exact .inl rfl
  | cons a tl =>
    by_cases hai : a = i
    · subst a; exact .inr rfl
    · exact False.elim (hno a hai (by rw [hq]; exact List.Mem.head tl))

end Invariant

/-! #### Reachable Well-Formedness, Quiescence, Exclusion, and Active Enabledness -/

theorem wellFormed {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (U : Collection (sig ord)) :
    WellFormed (machine ord) U := by
  intro s hr i b t hstep
  have hinv := invariant_of_reachable ord hr
  have hport := (closed_step_port_output_iff.mp hstep).1
  change portStep (d := .output) b (s.1.proc i) (t.1.proc i) at hport
  rw [hinv.regionAgree i]
  cases b with
  | grant =>
    rw [(portStep_grant_iff.mp hport).1]
    rfl
  | done =>
    rw [(portStep_done_iff.mp hport).1]
    rfl

theorem quiescent {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (U : Collection (sig ord)) :
    Quiescent (machine ord) U := by
  intro s hr i hnotAct hen
  have hinv := invariant_of_reachable ord hr
  rw [enabled_iff_active_pc] at hen
  rw [hinv.regionAgree i, active_expectedRegion_iff] at hnotAct
  exact hnotAct hen

theorem exclusion {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) (U : Collection (sig ord)) :
    Exclusion (needsExclusion needs) (machine ord) U := by
  intro s hr
  have hinv := invariant_of_reachable ord hr
  rw [needsExclusion_safe_iff]
  intro i hi j hj hov
  rw [mem_criticalUsers] at hi hj
  have hpi : s.1.proc i = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree i).symm.trans hi)
  have hpj : s.1.proc j = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree j).symm.trans hj)
  exact hinv.no_overlap_holding_all (.inr hpi) (.inr hpj) hov

theorem enabled_iff_active_of_invariant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s : Config U} (hinv : Invariant ord U s) (i : Fin n) :
    Enabled (machine ord) U s i ↔ Active (regionAt U s i) := by
  rw [enabled_iff_active_pc, hinv.regionAgree i, active_expectedRegion_iff]

theorem enabled_iff_active_of_reachable {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {s : Config U} (hr : Reachable (machine ord) U s) (i : Fin n) :
    Enabled (machine ord) U s i ↔ Active (regionAt U s i) :=
  enabled_iff_active_of_invariant (invariant_of_reachable ord hr) i

theorem active_enabled {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) {U : Collection (sig ord)}
    {s : Config U} (hr : Reachable (machine ord) U s) {i : Fin n}
    (hact : Active (regionAt U s i)) :
    Enabled (machine ord) U s i :=
  (enabled_iff_active_of_reachable ord hr i).mpr hact

/-! ### 7. Local Step Lemmas, Head Persistence, and FIFO Rank Persistence -/

theorem step_tryEntry_of_invariant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s ⟨i, .port .input .tryEntry⟩ t) :
    s.1.proc i = .rem ∧
    t.1.proc i = tryStartPC (ord.list i).length ∧
    t.1.heap = s.1.heap ∧
    (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
    regionAt U s i = .remainder ∧
    regionAt U t i = .trying ∧
    (∀ j, j ≠ i → t.2 j = s.2 j) := by
  obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := step_tryEntry_iff.mp hstep
  obtain ⟨hsrc, htgt⟩ := U.sends hsend
  have hpc : s.1.proc i = .rem :=
    expectedRegion_eq_remainder_iff.mp ((hinv.regionAgree i).symm.trans hsrc)
  simp [hpc] at hport
  exact ⟨hpc, hport, hheap, hproc_ne, hsrc, htgt, huser_ne⟩

theorem step_release_of_invariant {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s ⟨i, .port .input .release⟩ t) :
    s.1.proc i = .crit ∧
    t.1.proc i = exitStartPC (ord.list i).length ∧
    t.1.heap = s.1.heap ∧
    (∀ j, j ≠ i → t.1.proc j = s.1.proc j) ∧
    regionAt U s i = .critical ∧
    regionAt U t i = .exit ∧
    (∀ j, j ≠ i → t.2 j = s.2 j) := by
  obtain ⟨hport, hheap, hproc_ne, hsend, huser_ne⟩ := step_release_iff.mp hstep
  obtain ⟨hsrc, htgt⟩ := U.sends hsend
  have hpc : s.1.proc i = .crit :=
    expectedRegion_eq_critical_iff.mp ((hinv.regionAgree i).symm.trans hsrc)
  simp [hpc] at hport
  exact ⟨hpc, hport, hheap, hproc_ne, hsrc, htgt, huser_ne⟩

/-- On an invariant state, an active process cannot receive a user input
(`tryEntry` or `release`). -/
theorem no_input_step_of_active {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {i : Fin n} {b : Request}
    (hinv : Invariant ord U s)
    (hact : s.1.proc i ≠ .rem ∧ s.1.proc i ≠ .crit) :
    ¬ (closed (machine ord) U).step s ⟨i, .port .input b⟩ t := by
  intro hstep
  have hsend := (closed_step_port_input_iff.mp hstep).2.2.2.1
  have hsrc := (U.sends hsend).1
  change regionAt U s i = b.source at hsrc
  rw [hinv.regionAgree i] at hsrc
  cases b with
  | tryEntry => exact hact.1 (expectedRegion_eq_remainder_iff.mp hsrc)
  | release => exact hact.2 (expectedRegion_eq_critical_iff.mp hsrc)

/-- Every step from an invariant state where `i` is active is either owned by
another process (preserving `i`'s PC and region) or is an `Owned i` step. -/
theorem step_active_proc_cases {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hact : s.1.proc i ≠ .rem ∧ s.1.proc i ≠ .crit) :
    (a.1 ≠ i ∧ t.1.proc i = s.1.proc i ∧ regionAt U t i = regionAt U s i) ∨
    Owned i a := by
  by_cases hai : a.1 = i
  · right
    rcases a with ⟨j, op⟩
    change j = i at hai
    subst j
    cases op with
    | port d b =>
      cases d with
      | input => exact False.elim (no_input_step_of_active hinv hact hstep)
      | output => exact ⟨rfl, by simp [processOp]⟩
    | internal x => nomatch x
    | user x => nomatch x
    | access r x => exact ⟨rfl, by simp [processOp]⟩
  · left
    exact ⟨hai, closed_step_proc_ne hstep (Ne.symm hai),
      closed_step_region_ne hstep (Ne.symm hai)⟩

theorem step_not_owned_preserves_active_proc {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hact : s.1.proc i ≠ .rem ∧ s.1.proc i ≠ .crit)
    (hnot : ¬ Owned i a) :
    t.1.proc i = s.1.proc i ∧ regionAt U t i = regionAt U s i := by
  rcases step_active_proc_cases hinv hstep hact with ⟨_, hp, hr⟩ | hown
  · exact ⟨hp, hr⟩
  · exact False.elim (hnot hown)

/-! #### Atomic Poll, Grant, Reset, and Done Effects -/

theorem poll_advances_of_head {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .trying idx)
    (hhead : (s.1.heap (resAt ord i idx)).head? = some i)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    t.1.proc i = nextTryPC idx ∧ t.1.heap = s.1.heap := by
  have ha := owned_step_trying_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, hheap_ne, _, _⟩ := step_poll_iff.mp hstep
  have henq : FIFOQueue.enqueue i (s.1.heap (resAt ord i idx)) = s.1.heap (resAt ord i idx) :=
    FIFOQueue.enqueue_of_mem (FIFOQueue.mem_of_head? hhead)
  rw [henq] at hw hq
  simp only [hhead, ↓reduceIte] at hq
  have hheap : t.1.heap = s.1.heap := by
    funext y
    by_cases hy : y = resAt ord i idx
    · subst hy; exact hw
    · exact hheap_ne y hy
  exact ⟨hq, hheap⟩

theorem poll_advances_of_empty {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (hpc : s.1.proc i = .trying idx)
    (hempty : s.1.heap (resAt ord i idx) = [])
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    t.1.proc i = nextTryPC idx ∧ t.1.heap (resAt ord i idx) = [i] := by
  have ha := owned_step_trying_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := step_poll_iff.mp hstep
  rw [hempty] at hw hq
  exact ⟨by simpa [FIFOQueue.enqueue] using hq, by simpa [FIFOQueue.enqueue] using hw⟩

theorem poll_enqueues_behind {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i j : Fin n}
    {idx : Fin (ord.list i).length}
    (hinv : Invariant ord U s)
    (hpc : s.1.proc i = .trying idx)
    (hhead : (s.1.heap (resAt ord i idx)).head? = some j) (hne : i ≠ j)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    t.1.proc i = .trying idx ∧
    t.1.heap (resAt ord i idx) = FIFOQueue.enqueue i (s.1.heap (resAt ord i idx)) ∧
    i ∈ t.1.heap (resAt ord i idx) ∧
    (t.1.heap (resAt ord i idx)).head? = some j ∧
    0 < FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) ∧
    FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) <
      (usersOf needs (resAt ord i idx)).card := by
  have ha := owned_step_trying_eq howned hstep hpc
  subst ha
  obtain ⟨_, hw, hq, _, _, _⟩ := step_poll_iff.mp hstep
  have hh' : (FIFOQueue.enqueue i (s.1.heap (resAt ord i idx))).head? = some j :=
    FIFOQueue.head?_enqueue_of_head? hhead
  have hne_head : (FIFOQueue.enqueue i (s.1.heap (resAt ord i idx))).head? ≠ some i := by
    rw [hh']
    intro h
    exact hne (Option.some.inj h).symm
  simp only [hne_head, ↓reduceIte] at hq
  have hmem_t : i ∈ t.1.heap (resAt ord i idx) := by
    rw [hw]
    exact FIFOQueue.mem_enqueue_iff.mpr (.inr rfl)
  have hh_t : (t.1.heap (resAt ord i idx)).head? = some j := by
    rw [hw]
    exact hh'
  have hpos : 0 < FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) :=
    (FIFOQueue.fifoRank_pos_iff hmem_t).mpr (by
      rw [hh_t]
      intro h
      exact hne (Option.some.inj h).symm)
  have hinv_t := invariant_step hinv hstep
  have hlt : FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) <
      (usersOf needs (resAt ord i idx)).card :=
    Nat.lt_of_lt_of_le (FIFOQueue.fifoRank_lt_length_of_mem hmem_t)
      (hinv_t.queue_length_le_usersCard _)
  exact ⟨hq, hw, hmem_t, hh_t, hpos, hlt⟩

theorem poll_effect {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (hinv : Invariant ord U s)
    (hpc : s.1.proc i = .trying idx)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    (t.1.proc i = nextTryPC idx ∧ (t.1.heap (resAt ord i idx)).head? = some i) ∨
    (t.1.proc i = .trying idx ∧
      i ∈ t.1.heap (resAt ord i idx) ∧
      ∃ j, j ≠ i ∧ (t.1.heap (resAt ord i idx)).head? = some j ∧
      0 < FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) ∧
      FIFOQueue.fifoRank i (t.1.heap (resAt ord i idx)) <
        (usersOf needs (resAt ord i idx)).card) := by
  cases hq : s.1.heap (resAt ord i idx) with
  | nil =>
    obtain ⟨hp, hw⟩ := poll_advances_of_empty hpc hq howned hstep
    exact .inl ⟨hp, by rw [hw]; rfl⟩
  | cons j tl =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨hp, hheap⟩ := poll_advances_of_head hpc (by rw [hq]; rfl) howned hstep
      exact .inl ⟨hp, by rw [hheap, hq]; rfl⟩
    · obtain ⟨hp, _, hmem_t, hh_t, hpos, hlt⟩ :=
        poll_enqueues_behind hinv hpc (by rw [hq]; rfl) hij howned hstep
      exact .inr ⟨hp, hmem_t, j, Ne.symm hij, hh_t, hpos, hlt⟩

theorem poll_preserves_earlier_heads {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {cur : Fin (ord.list i).length}
    (hinv : Invariant ord U s)
    (hpc : s.1.proc i = .trying cur)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t)
    {idx : Fin (ord.list i).length} (hlt : idx.val < cur.val) :
    t.1.heap (resAt ord i idx) = s.1.heap (resAt ord i idx) ∧
    (t.1.heap (resAt ord i idx)).head? = some i := by
  have ha := owned_step_trying_eq howned hstep hpc
  subst ha
  obtain ⟨_, _, _, hheap_ne, _, _⟩ := step_poll_iff.mp hstep
  have hne : resAt ord i idx ≠ resAt ord i cur := by
    intro h
    have := congrArg Fin.val (resAt_injective ord i h)
    omega
  have heq := hheap_ne _ hne
  exact ⟨heq, by rw [heq]; exact hinv.trying_holds_earlier hpc hlt⟩

theorem grant_effect {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (hpc : s.1.proc i = .leaveTry)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    a = ⟨i, .port .output .grant⟩ ∧
    t.1.proc i = .crit ∧
    regionAt U t i = .critical ∧
    t.1.heap = s.1.heap := by
  have ha := owned_step_leaveTry_eq howned hstep hpc
  subst ha
  obtain ⟨_, hq, hheap, _, hrecv, _⟩ := step_grant_iff.mp hstep
  exact ⟨rfl, hq, U.receives hrecv, hheap⟩

theorem reset_effect {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (hinv : Invariant ord U s)
    (hpc : s.1.proc i = .exiting idx)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    a = ⟨i, .access (resAt ord i idx) (resetOp ord i idx)⟩ ∧
    t.1.proc i = nextExitPC idx ∧
    (s.1.heap (resAt ord i idx)).head? = some i ∧
    t.1.heap (resAt ord i idx) = FIFOQueue.dequeue (s.1.heap (resAt ord i idx)) ∧
    i ∉ t.1.heap (resAt ord i idx) ∧
    (∀ y, y ≠ resAt ord i idx → t.1.heap y = s.1.heap y) := by
  have ha := owned_step_exiting_eq howned hstep hpc
  subst ha
  obtain ⟨_, hq, hw, hheap_ne, _, _⟩ := step_reset_iff.mp hstep
  have hhead : (s.1.heap (resAt ord i idx)).head? = some i :=
    hinv.holdsHead i idx (by rw [hpc]; exact Nat.le_refl _)
  refine ⟨rfl, hq, hhead, hw, ?_, hheap_ne⟩
  rw [hw]
  exact FIFOQueue.not_mem_dequeue_of_head? (hinv.queueNoDup _) hhead

theorem done_effect {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    (hpc : s.1.proc i = .leaveExit)
    (howned : Owned i a) (hstep : (closed (machine ord) U).step s a t) :
    a = ⟨i, .port .output .done⟩ ∧
    t.1.proc i = .rem ∧
    regionAt U t i = .remainder ∧
    t.1.heap = s.1.heap := by
  have ha := owned_step_leaveExit_eq howned hstep hpc
  subst ha
  obtain ⟨_, hq, hheap, _, hrecv, _⟩ := step_done_iff.mp hstep
  exact ⟨rfl, hq, U.receives hrecv, hheap⟩

/-! #### Head Persistence and FIFO Rank Persistence Until Head Removal -/

/-- Head persistence: on any invariant state, the head `j` of resource `r`
remains head of `r` after any step unless `j` itself dequeues `r` in its
corresponding `exiting` step. -/
theorem head_persists_or_reset {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {r : R} {j : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hhead : (s.1.heap r).head? = some j) :
    (t.1.heap r).head? = some j ∨
      (a.1 = j ∧
        ∃ idx : Fin (ord.list j).length,
          r = resAt ord j idx ∧
          s.1.proc j = .exiting idx ∧
          t.1.proc j = nextExitPC idx ∧
          a = ⟨j, .access (resAt ord j idx) (resetOp ord j idx)⟩ ∧
          t.1.heap r = FIFOQueue.dequeue (s.1.heap r) ∧
          j ∉ t.1.heap r) := by
  rcases a with ⟨m, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      have hheap := (closed_step_port_input_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hhead)
    | output =>
      have hheap := (closed_step_port_output_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hhead)
  | access g x =>
    obtain ⟨hready, hout, hheap_ne, _, _, _⟩ := closed_step_access_iff.mp hstep
    by_cases hgr : g = r
    · subst g
      rcases x with ⟨hmem_r, aop⟩
      change readyStep ord m r aop (s.1.proc m) at hready
      change outcomeStep ord m r aop (s.1.proc m) (s.1.heap r) (t.1.proc m) (t.1.heap r) at hout
      cases aop with
      | poll =>
        cases hpc : s.1.proc m with
        | trying idx =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          exact .inl (by rw [hw]; exact FIFOQueue.head?_enqueue_of_head? hhead)
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
      | reset =>
        cases hpc : s.1.proc m with
        | exiting idx =>
          rw [hpc] at hready hout
          change r = resAt ord m idx at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hmhead : (s.1.heap r).head? = some m := by
            rw [hready]
            exact hinv.holdsHead m idx (by rw [hpc]; exact Nat.le_refl _)
          have hmj : m = j := Option.some.inj (hmhead.symm.trans hhead)
          subst m
          have hnotmem : j ∉ t.1.heap r := by
            rw [hw]
            exact FIFOQueue.not_mem_dequeue_of_head? (hinv.queueNoDup r) hhead
          refine .inr ⟨rfl, idx, hready, hpc, hq, ?_, hw, hnotmem⟩
          subst hready
          rfl
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
    · exact .inl (by rw [hheap_ne r (Ne.symm hgr)]; exact hhead)

/-- Once `i` is at the head of `resAt ord i idx` while still at `trying idx`,
it remains head of `resAt ord i idx` across every step (including its own
advancement poll). -/
theorem head_persists_while_trying {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {i : Fin n}
    {idx : Fin (ord.list i).length}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hpc : s.1.proc i = .trying idx)
    (hhead : (s.1.heap (resAt ord i idx)).head? = some i) :
    (t.1.heap (resAt ord i idx)).head? = some i := by
  rcases head_persists_or_reset hinv hstep hhead with hstay | ⟨_, _, _, hexit, _⟩
  · exact hstay
  · rw [hpc] at hexit
    cases hexit

/-- FIFO rank persistence and exact decrement-by-1 on head removal:
for any queued non-head waiter `i` in `s.1.heap r`, every step either preserves
`i`'s membership, exact `fifoRank`, and the incumbent head of `r`, or is the
incumbent head `j`'s `reset` step on `r`, which keeps `i ∈ t.1.heap r` and
decreases `fifoRank i` by exactly 1. -/
theorem fifoRank_persists_or_head_dequeued {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {r : R} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hmem : i ∈ s.1.heap r)
    (hnotHead : (s.1.heap r).head? ≠ some i) :
    (i ∈ t.1.heap r ∧
      FIFOQueue.fifoRank i (t.1.heap r) = FIFOQueue.fifoRank i (s.1.heap r) ∧
      (t.1.heap r).head? = (s.1.heap r).head?) ∨
    (∃ j, j ≠ i ∧ (s.1.heap r).head? = some j ∧
      a.1 = j ∧
      ∃ idx : Fin (ord.list j).length,
        r = resAt ord j idx ∧
        s.1.proc j = .exiting idx ∧
        t.1.proc j = nextExitPC idx ∧
        a = ⟨j, .access (resAt ord j idx) (resetOp ord j idx)⟩ ∧
        t.1.heap r = FIFOQueue.dequeue (s.1.heap r) ∧
        i ∈ t.1.heap r ∧
        FIFOQueue.fifoRank i (t.1.heap r) + 1 = FIFOQueue.fifoRank i (s.1.heap r)) := by
  obtain ⟨j, hji, hjhead⟩ := FIFOQueue.exists_head?_of_mem_ne_head? hmem hnotHead
  rcases a with ⟨m, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      have hheap := (closed_step_port_input_iff.mp hstep).2.1
      exact .inl ⟨by rw [hheap]; exact hmem, by rw [hheap], by rw [hheap]⟩
    | output =>
      have hheap := (closed_step_port_output_iff.mp hstep).2.1
      exact .inl ⟨by rw [hheap]; exact hmem, by rw [hheap], by rw [hheap]⟩
  | access g x =>
    obtain ⟨hready, hout, hheap_ne, _, _, _⟩ := closed_step_access_iff.mp hstep
    by_cases hgr : g = r
    · subst g
      rcases x with ⟨hmem_r, aop⟩
      change readyStep ord m r aop (s.1.proc m) at hready
      change outcomeStep ord m r aop (s.1.proc m) (s.1.heap r) (t.1.proc m) (t.1.heap r) at hout
      cases aop with
      | poll =>
        cases hpc : s.1.proc m with
        | trying idx =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          refine .inl ⟨?_, ?_, ?_⟩
          · rw [hw]; exact FIFOQueue.mem_enqueue_iff.mpr (.inl hmem)
          · rw [hw]; exact FIFOQueue.fifoRank_enqueue_of_mem hmem
          · rw [hw, hjhead]; exact FIFOQueue.head?_enqueue_of_head? hjhead
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
      | reset =>
        cases hpc : s.1.proc m with
        | exiting idx =>
          rw [hpc] at hready hout
          change r = resAt ord m idx at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hmhead : (s.1.heap r).head? = some m := by
            rw [hready]
            exact hinv.holdsHead m idx (by rw [hpc]; exact Nat.le_refl _)
          have hmj : m = j := Option.some.inj (hmhead.symm.trans hjhead)
          subst m
          have hmem_t : i ∈ t.1.heap r := by
            rw [hw]
            exact FIFOQueue.mem_dequeue_of_mem_ne_head? hmem hnotHead
          have hrank_t : FIFOQueue.fifoRank i (t.1.heap r) + 1 =
              FIFOQueue.fifoRank i (s.1.heap r) := by
            rw [hw]
            exact FIFOQueue.fifoRank_dequeue_add_one hmem hnotHead
          refine .inr ⟨j, hji, hjhead, rfl, idx, hready, hpc, hq, ?_, hw, hmem_t, hrank_t⟩
          subst hready
          rfl
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
    · have heq := hheap_ne r (Ne.symm hgr)
      exact .inl ⟨by rw [heq]; exact hmem, by rw [heq], by rw [heq]⟩

/-- Monotonicity corollary: a queued non-head waiter remains queued and its
`fifoRank` never increases across any step. -/
theorem mem_and_fifoRank_le_of_not_head {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {r : R} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hmem : i ∈ s.1.heap r)
    (hnotHead : (s.1.heap r).head? ≠ some i) :
    i ∈ t.1.heap r ∧ FIFOQueue.fifoRank i (t.1.heap r) ≤ FIFOQueue.fifoRank i (s.1.heap r) := by
  rcases fifoRank_persists_or_head_dequeued hinv hstep hmem hnotHead with
    ⟨hmem_t, hrank_eq, _⟩ | ⟨_, _, _, _, _, _, _, _, _, _, hmem_t, hrank_dec⟩
  · exact ⟨hmem_t, Nat.le_of_eq hrank_eq⟩
  · exact ⟨hmem_t, by omega⟩

/-- Promotion-before-poll corollary: a rank-1 waiter `i` becomes head of `r`
(while keeping its `trying` PC unchanged) on the exact step in which the
incumbent head `j` resets `r`. -/
theorem waiter_rank_one_promoted_to_head {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    {ord : NeedOrder needs color} {U : Collection (sig ord)}
    {s t : Config U} {a : Label (sig ord)} {r : R} {i : Fin n}
    (hinv : Invariant ord U s)
    (hstep : (closed (machine ord) U).step s a t)
    (hmem : i ∈ s.1.heap r)
    (hrank : FIFOQueue.fifoRank i (s.1.heap r) = 1) :
    (i ∈ t.1.heap r ∧
      FIFOQueue.fifoRank i (t.1.heap r) = 1 ∧
      (t.1.heap r).head? = (s.1.heap r).head?) ∨
    (∃ j, j ≠ i ∧ (s.1.heap r).head? = some j ∧
      a.1 = j ∧
      ∃ idx : Fin (ord.list j).length,
        r = resAt ord j idx ∧
        s.1.proc j = .exiting idx ∧
        t.1.proc j = nextExitPC idx ∧
        a = ⟨j, .access (resAt ord j idx) (resetOp ord j idx)⟩ ∧
        (t.1.heap r).head? = some i ∧
        t.1.proc i = s.1.proc i) := by
  have hnh : (s.1.heap r).head? ≠ some i := by
    intro hh
    rw [FIFOQueue.fifoRank_eq_zero_of_head? hh] at hrank
    exact Nat.zero_ne_one hrank
  rcases fifoRank_persists_or_head_dequeued hinv hstep hmem hnh with
    hstay | ⟨j, hji, hjhead, haj, idx, hr, hpcj, hqtj, ha, _, hmem_t, hrank_t⟩
  · rw [hrank] at hstay
    exact .inl hstay
  · have hzero : FIFOQueue.fifoRank i (t.1.heap r) = 0 := by omega
    have hhead_t : (t.1.heap r).head? = some i :=
      FIFOQueue.head?_of_mem_fifoRank_zero hmem_t hzero
    have hproc_i : t.1.proc i = s.1.proc i :=
      closed_step_proc_ne hstep (by rw [haj]; exact Ne.symm hji)
    exact .inr ⟨j, hji, hjhead, haj, idx, hr, hpcj, hqtj, ha, hhead_t, hproc_i⟩

/-! ### 8. The Resource Graph and Waiting Chains -/

/-- The resource graph joins two distinct resources used by a common process. -/
def ResourceEdge {n : Nat} {R : Type} (needs : Needs n R) (r s : R) : Prop :=
  r ≠ s ∧ ∃ i, r ∈ needs i ∧ s ∈ needs i

theorem properColoring_iff_resourceEdge {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k} :
    ProperColoring needs color ↔ ∀ r s, ResourceEdge needs r s → color r ≠ color s := by
  constructor
  · rintro h r s ⟨hne, i, hr, hs⟩
    exact h i r hr s hs hne
  · intro h i r hr s hs hne
    exact h r s ⟨hne, i, hr, hs⟩

/-- A process waits for the owner at the head of a resource queue. -/
structure WaitingEdge (n : Nat) (R : Type) where
  waiter : Fin n
  resource : R
  owner : Fin n

/-- An edge of the waiting graph at a particular boundary. -/
def WaitingEdge.Holds {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    {U : Collection (sig ord)} (s : Config U) (edge : WaitingEdge n R) : Prop :=
  ∃ idx : Fin (ord.list edge.waiter).length,
    resAt ord edge.waiter idx = edge.resource ∧
    s.1.proc edge.waiter = .trying idx ∧
    (s.1.heap edge.resource).head? = some edge.owner ∧
    edge.waiter ≠ edge.owner

theorem consecutive_waitingEdges_increase {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    {U : Collection (sig ord)} {s : Config U} (inv : Invariant ord U s)
    {a b : WaitingEdge n R} (ha : a.Holds s) (hb : b.Holds s)
    (link : a.owner = b.waiter) :
    color a.resource < color b.resource := by
  obtain ⟨_, _, _, hhead, _⟩ := ha
  obtain ⟨idx, hr, hpc, hhead', hne⟩ := hb
  have hresources : a.resource ≠ b.resource := by
    intro same
    rw [same] at hhead
    exact hne (link.symm.trans (Option.some.inj (hhead.symm.trans hhead')))
  have hmem : b.waiter ∈ s.1.heap a.resource :=
    link ▸ FIFOQueue.mem_of_head? hhead
  rw [← hr]
  exact (inv.trying_higher_color_of_holds hpc hmem (hr.symm ▸ hresources)).2

/-- A waiting chain has at most one edge per color. Consecutive waits
correspond to one process retaining a lower-colored resource while seeking a
higher-colored one. -/
theorem waiting_chain_length_le_colors {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    {U : Collection (sig ord)} {s : Config U} (inv : Invariant ord U s)
    (edges : List (WaitingEdge n R))
    (legal : ∀ edge ∈ edges, edge.Holds s)
    (chain : edges.IsChain (fun a b => a.owner = b.waiter)) :
    edges.length ≤ k := by
  have from_head (tail : List (WaitingEdge n R)) : ∀ first : WaitingEdge n R,
      (∀ e ∈ first :: tail, e.Holds s) →
      (first :: tail).IsChain (fun a b => a.owner = b.waiter) →
      (color first.resource).val + (first :: tail).length ≤ k := by
    induction tail with
    | nil =>
      intro first _ _
      exact (color first.resource).isLt
    | cons second tail ih =>
      intro first hlegal hchain
      obtain ⟨link, rest⟩ := List.isChain_cons_cons.mp hchain
      have increase := consecutive_waitingEdges_increase inv
        (hlegal first (by simp)) (hlegal second (by simp)) link
      have bound := ih second (fun e he => hlegal e (List.mem_cons_of_mem _ he)) rest
      change (color first.resource).val < (color second.resource).val at increase
      simp only [List.length_cons] at bound ⊢
      omega
  cases edges with
  | nil => simp
  | cons first tail =>
    have bound := from_head tail first legal chain
    omega

end DistributedAlgorithms.ResourceAllocation.Coloring
