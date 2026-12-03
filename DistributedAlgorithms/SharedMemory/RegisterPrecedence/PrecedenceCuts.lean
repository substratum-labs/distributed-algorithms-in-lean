import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin

namespace DistributedAlgorithms.SharedMemory.RegisterPrecedence

variable {Op : Type} [DecidableEq Op]

/-- Physical invocation and reply indices for a completed call. -/
structure Interval where
  invoke : Nat
  reply : Nat
  endsLater : invoke < reply

/-- A strict ordering of completed register operations. Each predecessor
set is finite. An operation that precedes a call in this ordering cannot
be invoked after that call's reply. -/
structure Timing (op : Op → Interval) where
  before : Op → Op → Prop
  trans : ∀ {a b c}, before a b → before b c → before a c
  irrefl : ∀ a, ¬ before a a
  predecessors : Op → Finset Op
  mem_predecessors : ∀ {a b}, a ∈ predecessors b ↔ before a b
  noReverseTime : ∀ {a b}, before a b → (op a).invoke ≤ (op b).reply

variable {op : Op → Interval} (t : Timing op)

/-- Place an operation just after its own invocation and all invocations
of its predecessors. Ties in these physical cuts can be ordered later. -/
def Timing.cut (a : Op) : Nat :=
  (insert a (t.predecessors a)).sup (fun b => (op b).invoke + 1)

theorem Timing.cut_after_invocation (a : Op) : (op a).invoke < t.cut a := by
  have included : a ∈ insert a (t.predecessors a) := Finset.mem_insert_self _ _
  exact Finset.le_sup (f := fun b => (op b).invoke + 1) included

/-- When the preceding response and the later invocation occupy distinct
physical events, the latest predecessor invocation is strictly before the
selected operation's reply. -/
theorem Timing.cut_before_response
    (distinctEvents : ∀ {a b}, (op a).invoke ≠ (op b).reply)
    (a : Op) : t.cut a ≤ (op a).reply := by
  apply Finset.sup_le
  intro b member
  rcases Finset.mem_insert.mp member with rfl | prior
  · exact (op b).endsLater
  · have bound := t.noReverseTime (t.mem_predecessors.mp prior)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne bound distinctEvents)

/-- The operation together with its predecessors forms a subset of that
same down-set for any later operation. -/
theorem Timing.downset_subset {a b : Op} (ordered : t.before a b) :
    insert a (t.predecessors a) ⊆ t.predecessors b := by
  intro x included
  rcases Finset.mem_insert.mp included with rfl | prior
  · exact t.mem_predecessors.mpr ordered
  · exact t.mem_predecessors.mpr (t.trans (t.mem_predecessors.mp prior) ordered)

theorem Timing.cuts_nondecreasing {a b : Op} (ordered : t.before a b) : t.cut a ≤ t.cut b :=
  Finset.sup_mono fun _ h => Finset.mem_insert_of_mem (t.downset_subset ordered h)

/-- Predecessor cardinality increases strictly along the given order.
This provides a finite tie-breaker for calls at the same cut. -/
theorem Timing.predecessor_count_increases {a b : Op} (ordered : t.before a b) :
    (t.predecessors a).card < (t.predecessors b).card := by
  have missing : a ∉ t.predecessors a := fun h => t.irrefl a (t.mem_predecessors.mp h)
  have bound := Finset.card_le_card (t.downset_subset ordered)
  rwa [Finset.card_insert_of_notMem missing] at bound

/-- Within a physical cut, larger predecessor counts sort later. For
incomparable operations with the same count, use invocation indices. -/
def Timing.linearBefore (a b : Op) : Prop :=
  t.cut a < t.cut b ∨
    t.cut a = t.cut b ∧ ((t.predecessors a).card < (t.predecessors b).card ∨
      (t.predecessors a).card = (t.predecessors b).card ∧ (op a).invoke < (op b).invoke)

theorem Timing.extension_extends {a b : Op} (ordered : t.before a b) : t.linearBefore a b := by
  have cut := t.cuts_nondecreasing ordered
  have count := t.predecessor_count_increases ordered
  unfold Timing.linearBefore
  omega

theorem Timing.extension_trans {a b c : Op}
    (ab : t.linearBefore a b) (bc : t.linearBefore b c) : t.linearBefore a c := by
  unfold Timing.linearBefore at *
  omega

theorem Timing.extension_irrefl (a : Op) : ¬ t.linearBefore a a := by
  unfold Timing.linearBefore
  omega

theorem Timing.extension_total (unique : Function.Injective fun a => (op a).invoke)
    {a b : Op} (different : a ≠ b) : t.linearBefore a b ∨ t.linearBefore b a := by
  have invokes : (op a).invoke ≠ (op b).invoke := fun same => different (unique same)
  unfold Timing.linearBefore
  omega

theorem Timing.extension_respects_real_time
    (distinctEvents : ∀ {a b}, (op a).invoke ≠ (op b).reply)
    {a b : Op} (nonoverlap : (op a).reply < (op b).invoke) : t.linearBefore a b := by
  have first := t.cut_before_response distinctEvents a
  have second := t.cut_after_invocation b
  exact Or.inl (by omega)

theorem Timing.comparable_predecessors {a b : Op}
    (comparability : t.before a b ∨ t.before b a) :
    t.linearBefore a b ↔ t.before a b := by
  constructor
  · intro earlier
    rcases comparability with forward | backward
    · exact forward
    · have contradiction := t.extension_trans earlier (t.extension_extends backward)
      exact (t.extension_irrefl a contradiction).elim
  · exact t.extension_extends


omit [DecidableEq Op] in
/-- With unique invocation positions, every predecessor of a completed
call has an invocation among the finitely many indices up to its reply. -/
private theorem finite_predecessor_set (op : Op → Interval) (before : Op → Op → Prop)
    (unique : Function.Injective fun a => (op a).invoke)
    (respects : ∀ {a b}, before a b → (op a).invoke ≤ (op b).reply) (b : Op) :
    Finite {a : Op // before a b} := by
  let index (a : {a : Op // before a b}) : Fin ((op b).reply + 1) :=
    ⟨(op a.val).invoke, Nat.lt_succ_of_le (respects a.property)⟩
  apply Finite.of_injective index
  intro a a' same
  apply Subtype.ext
  exact unique (congrArg Fin.val same)

private noncomputable def predecessorFinset (op : Op → Interval) (before : Op → Op → Prop)
    (unique : Function.Injective fun a => (op a).invoke)
    (respects : ∀ {a b}, before a b → (op a).invoke ≤ (op b).reply) (b : Op) : Finset Op := by
  letI := finite_predecessor_set op before unique respects b
  letI := Fintype.ofFinite {a : Op // before a b}
  exact (Finset.univ : Finset {a : Op // before a b}).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Build finite predecessor sets from complete operation intervals.
The proof packages the lecture's predecessor-finiteness condition when
the operation identities are distinguished by invocation positions. -/
noncomputable def Timing.ofCompleted (op : Op → Interval) (before : Op → Op → Prop)
    (trans : ∀ {a b c}, before a b → before b c → before a c)
    (irrefl : ∀ a, ¬ before a a)
    (unique : Function.Injective fun a => (op a).invoke)
    (respects : ∀ {a b}, before a b → (op a).invoke ≤ (op b).reply) :
    Timing op where
  before := before
  trans := trans
  irrefl := irrefl
  noReverseTime := respects
  predecessors := predecessorFinset op before unique respects
  mem_predecessors := by
    intro a b
    unfold predecessorFinset
    simp

private noncomputable def cutOrder {op : Op → Interval} (t : Timing op)
    (a b : Op) : Bool :=
  Classical.propDecidable (a = b ∨ t.linearBefore a b) |> fun d => @decide _ d

private theorem cutOrder_eq_true {op : Op → Interval} (t : Timing op)
    {a b : Op} : cutOrder t a b = true ↔ a = b ∨ t.linearBefore a b := by
  simp [cutOrder]

/-- Sort a finite operation list by the shared linear extension. -/
noncomputable def Timing.sort {op : Op → Interval} (t : Timing op) (xs : List Op) : List Op :=
  xs.mergeSort (cutOrder t)

theorem Timing.sort_perm {op : Op → Interval} (t : Timing op) (xs : List Op) :
    (t.sort xs).Perm xs := List.mergeSort_perm _ _

theorem Timing.sort_pairwise {op : Op → Interval} (t : Timing op)
    (unique : Function.Injective fun a => (op a).invoke)
    {xs : List Op} (nodup : xs.Nodup) : (t.sort xs).Pairwise t.linearBefore := by
  classical
  have weak : (t.sort xs).Pairwise (fun a b => a = b ∨ t.linearBefore a b) := by
    unfold Timing.sort
    apply List.Pairwise.imp _ (List.pairwise_mergeSort (le := cutOrder t) ?_ ?_ _)
    · intro x y relation
      exact (cutOrder_eq_true t).mp relation
    · intro a b c ab bc
      apply (cutOrder_eq_true t).mpr
      rcases ((cutOrder_eq_true t).mp ab) with rfl | earlier
      · exact (cutOrder_eq_true t).mp bc
      · rcases ((cutOrder_eq_true t).mp bc) with rfl | later
        · exact Or.inr earlier
        · exact Or.inr (t.extension_trans earlier later)
    · intro a b
      apply Bool.or_eq_true_iff.mpr
      by_cases eq : a = b
      · exact Or.inl ((cutOrder_eq_true t).mpr (Or.inl eq))
      · exact (t.extension_total unique eq).imp
          (fun h => (cutOrder_eq_true t).mpr (Or.inr h)) (fun h => (cutOrder_eq_true t).mpr (Or.inr h))
  have strengthen (ys : List Op) (weak : ys.Pairwise (fun a b => a = b ∨ t.linearBefore a b))
      (distinct : ys.Nodup) : ys.Pairwise t.linearBefore := by
    induction ys with
    | nil => exact .nil
    | cons a tail ih =>
      obtain ⟨head, rest⟩ := List.pairwise_cons.mp weak
      obtain ⟨notMember, nodup⟩ := List.nodup_cons.mp distinct
      apply List.pairwise_cons.mpr
      refine ⟨fun b member => (head b member).resolve_left (fun equal => notMember (equal.symm ▸ member)), ih rest nodup⟩
  exact strengthen _ weak ((t.sort_perm xs).nodup_iff.mpr nodup)


end DistributedAlgorithms.SharedMemory.RegisterPrecedence
