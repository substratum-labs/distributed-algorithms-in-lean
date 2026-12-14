import Mathlib.Data.Fintype.Card
import DistributedAlgorithms.MutualExclusion.Drain

/-! Lynch, *Distributed Algorithms* (1996), §§10.8.1–10.8.2, pp. 300–302.
Single-writer read/write register lower bound for mutual exclusion. -/
namespace DistributedAlgorithms.MutualExclusion.RegisterCount

open IOA
open SharedMemory.LocalReplay (Signature)

variable {n : Nat} {M : Signature n}

/-! ### Reusable atomic read/write discipline and single-writer ownership -/

inductive AccessKind where
  | read | write
  deriving DecidableEq

/-- Classification of access operations into atomic reads and atomic writes.
Reads preserve the accessed cell; writes can replay the same local transition
and written payload from any previous cell value. Writes are classified by
`kind`, not by whether the heap changed. -/
structure ReadWrite (A : Machine M) where
  kind : {i : Fin n} → {x : M.Var} → M.Access i x → AccessKind
  read_preserves : ∀ {i x} {a : M.Access i x} {p v q w},
    kind a = .read → A.outcome a p v q w → w = v
  write_oblivious : ∀ {i x} {a : M.Access i x} {p v v' q w},
    kind a = .write → A.outcome a p v q w → A.outcome a p v' q w

def WritesVar {A : Machine M} (rw : ReadWrite A) (a : Label M) (x : M.Var) : Prop :=
  match a.2 with
  | .access y op => y = x ∧ rw.kind op = .write
  | _ => False

def IsWrite {A : Machine M} (rw : ReadWrite A) (a : Label M) : Prop :=
  ∃ x, WritesVar rw a x

/-- Fixed single-writer ownership: every write-class access to `x` belongs to `owner x`. -/
structure SingleWriter {A : Machine M} (rw : ReadWrite A) where
  owner : M.Var → Fin n
  write_owner : ∀ {i x} {op : M.Access i x}, rw.kind op = .write → owner x = i

theorem writesVar_owner {A : Machine M} {rw : ReadWrite A} (sw : SingleWriter rw)
    {a : Label M} {x : M.Var} (hw : WritesVar rw a x) :
    sw.owner x = a.1 := by
  obtain ⟨i, op⟩ := a
  cases op with
  | access y acc =>
    obtain ⟨rfl, hk⟩ := hw
    exact sw.write_owner hk
  | port _ _ | internal _ | user _ =>
    exact False.elim hw

/-! ### Canonical maximally permissive cyclic user collection -/

/-- The canonical maximally permissive cyclic user: state is `Region` only,
all well-formed `tryEntry`/`release` requests are enabled, and replies are
receptive. -/
@[reducible] def cyclic (M : Signature n) : Collection M where
  User _ := Region
  region r := r
  start r := r = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal _ u v := v = u
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent h := h

def Idle (U : Collection M) (s : Config U) : Prop :=
  ∀ j : Fin n, regionAt U s j = .remainder

def toCyclic (U : Collection M) (s : Config U) : Config (cyclic M) :=
  (s.1, fun i => regionAt U s i)

theorem toCyclic_step {A : Machine M} {U : Collection M} {s t : Config U} {a : Label M}
    (st : (closed A U).step s a t) :
    (closed A (cyclic M)).step (toCyclic U s) a (toCyclic U t) := by
  obtain ⟨i, op⟩ := a
  obtain ⟨sys, usr, away⟩ := st
  refine ⟨sys, ?_, fun j ne => congrArg U.region (away j ne)⟩
  cases op with
  | port d b =>
    cases d with
    | input => exact U.sends usr
    | output => exact U.receives usr
  | user _ => exact U.silent usr
  | internal _ => exact congrArg U.region usr
  | access _ _ => exact congrArg U.region usr

theorem toCyclic_exec {A : Machine M} {U : Collection M} {s t : Config U} {as : List (Label M)}
    (exec : Execution (closed A U) s as t) :
    Execution (closed A (cyclic M)) (toCyclic U s) as (toCyclic U t) := by
  induction exec with
  | nil => exact .nil _
  | cons st _ ih => exact .cons (toCyclic_step st) ih

theorem toCyclic_reachable {A : Machine M} {U : Collection M} {s : Config U}
    (hreach : Reachable A U s) : Reachable A (cyclic M) (toCyclic U s) := by
  obtain ⟨z, as, hinit, exec⟩ := hreach
  exact ⟨toCyclic U z, as, ⟨hinit.1, fun i => U.remainder (hinit.2 i)⟩, toCyclic_exec exec⟩

theorem toCyclic_copyState (s : Config (cyclic M)) (flags : Fin n → Bool) :
    toCyclic (returning M) (copyState (cyclic M) s flags) = s := rfl

theorem try_step_cyclic (A : Machine M) {s : Config (cyclic M)} {i : Fin n}
    (hrem : regionAt (cyclic M) s i = .remainder) :
    ∃ t : Config (cyclic M),
      (closed A (cyclic M)).step s ⟨i, .port .input .tryEntry⟩ t ∧
      regionAt (cyclic M) t i = .trying ∧
      (∀ j, j ≠ i → regionAt (cyclic M) t j = regionAt (cyclic M) s j) ∧
      t.1.heap = s.1.heap := by
  obtain ⟨q, hq⟩ := A.procInput (i := i) .tryEntry (s.1.proc i)
  let t : Config (cyclic M) :=
    (⟨Function.update s.1.proc i q, s.1.heap⟩, Function.update s.2 i .trying)
  have hstep : (closed A (cyclic M)).step s ⟨i, .port .input .tryEntry⟩ t := by
    refine ⟨⟨⟨?_, rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
      ⟨hrem, Function.update_self ..⟩, fun _ ne => Function.update_of_ne ne ..⟩
    simpa [t] using hq
  exact ⟨t, hstep, Function.update_self .., fun _ ne => Function.update_of_ne ne .., rfl⟩

/-! ### Framing, write-free heap preservation, and write replay -/

theorem step_frame_other {A : Machine M} {U : Collection M}
    {s t : Config U} {a : Label M} {j : Fin n}
    (st : (closed A U).step s a t) (hne : a.1 ≠ j) :
    t.1.proc j = s.1.proc j ∧ t.2 j = s.2 j :=
  ⟨st.1.2 j hne.symm, st.2.2 j hne.symm⟩

theorem exec_frame_other {A : Machine M} {U : Collection M}
    {s t : Config U} {as : List (Label M)} {j : Fin n}
    (exec : Execution (closed A U) s as t) (hno : ∀ a ∈ as, a.1 ≠ j) :
    t.1.proc j = s.1.proc j ∧ t.2 j = s.2 j := by
  induction exec with
  | nil => exact ⟨rfl, rfl⟩
  | cons st _ ih =>
    have ⟨hp1, hu1⟩ := step_frame_other st (hno _ List.mem_cons_self)
    have ⟨hp2, hu2⟩ := ih (fun a ha => hno a (List.mem_cons_of_mem _ ha))
    exact ⟨hp2.trans hp1, hu2.trans hu1⟩

theorem step_heap_eq_of_not_write {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {s t : Config U} {a : Label M}
    (st : (closed A U).step s a t) (hnw : ¬ IsWrite rw a) :
    t.1.heap = s.1.heap := by
  obtain ⟨i, op⟩ := a
  cases op with
  | port _ _ => exact st.1.1.2
  | internal _ => exact st.1.1.2
  | user _ => exact st.1.1.2
  | access x acc =>
    have hread : rw.kind acc = .read := by
      cases hk : rw.kind acc with
      | read => rfl
      | write => exact False.elim (hnw ⟨x, rfl, hk⟩)
    funext y
    by_cases hy : y = x
    · subst y
      exact rw.read_preserves hread st.1.1.2.1
    · exact st.1.1.2.2 y hy

theorem exec_heap_eq_of_no_write {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {s t : Config U} {as : List (Label M)}
    (exec : Execution (closed A U) s as t) (hno : ∀ a ∈ as, ¬ IsWrite rw a) :
    t.1.heap = s.1.heap := by
  induction exec with
  | nil => rfl
  | cons st _ ih =>
    have h1 := step_heap_eq_of_not_write rw st (hno _ List.mem_cons_self)
    have h2 := ih (fun a ha => hno a (List.mem_cons_of_mem _ ha))
    exact h2.trans h1

/-- Replay an atomic write step from any configuration agreeing on the writer's
local process and user state, regardless of the old cell value at `x`. -/
theorem replay_write_step {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {s t u : Config U} {i : Fin n} {x : M.Var} {op : M.Access i x}
    (hk : rw.kind op = .write)
    (st : (closed A U).step s ⟨i, .access x op⟩ t)
    (hproc : u.1.proc i = s.1.proc i) (husr : u.2 i = s.2 i) :
    ∃ v : Config U, (closed A U).step u ⟨i, .access x op⟩ v ∧
      v.1.proc i = t.1.proc i ∧ v.2 i = t.2 i ∧
      v.1.heap x = t.1.heap x ∧ (∀ y, y ≠ x → v.1.heap y = u.1.heap y) ∧
      ∀ j, j ≠ i → v.1.proc j = u.1.proc j ∧ v.2 j = u.2 j := by
  classical
  let v : Config U :=
    (⟨Function.update u.1.proc i (t.1.proc i), Function.update u.1.heap x (t.1.heap x)⟩, u.2)
  have hready : A.ready op (u.1.proc i) := by
    rw [hproc]
    exact st.1.1.1
  have hout : A.outcome op (u.1.proc i) (u.1.heap x) (t.1.proc i) (t.1.heap x) := by
    rw [hproc]
    exact rw.write_oblivious hk st.1.1.2.1
  have hvStep : (closed A U).step u ⟨i, .access x op⟩ v := by
    refine ⟨⟨⟨hready, ?_, fun _ ne => Function.update_of_ne ne ..⟩,
      fun _ ne => Function.update_of_ne ne ..⟩, rfl, fun _ _ => rfl⟩
    change A.outcome op (u.1.proc i) (u.1.heap x) (v.1.proc i) (v.1.heap x)
    rw [show v.1.proc i = t.1.proc i from Function.update_self ..,
      show v.1.heap x = t.1.heap x from Function.update_self ..]
    exact hout
  refine ⟨v, hvStep, Function.update_self .., husr.trans st.2.1.symm,
    Function.update_self .., fun _ ne => Function.update_of_ne ne ..,
    fun _ ne => ⟨Function.update_of_ne ne .., rfl⟩⟩

/-- A write whose payload matches the old cell value
produces a step with `tEq.1.heap = sEq.1.heap` yet still satisfies `WritesVar`,
while the same write outcome replays on any modified view `u` to overwrite `x`
with the same payload and local state. -/
theorem write_noop_and_modified_replay {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {s t u : Config U} {i : Fin n} {x : M.Var} {op : M.Access i x}
    (hk : rw.kind op = .write)
    (st : (closed A U).step s ⟨i, .access x op⟩ t)
    (hproc : u.1.proc i = s.1.proc i) (husr : u.2 i = s.2 i) :
    WritesVar rw ⟨i, .access x op⟩ x ∧
    (∃ sEq tEq : Config U,
      sEq.1.proc = s.1.proc ∧ sEq.2 = s.2 ∧ sEq.1.heap x = t.1.heap x ∧
      (closed A U).step sEq ⟨i, .access x op⟩ tEq ∧
      tEq.1.heap = sEq.1.heap ∧ tEq.1.proc i = t.1.proc i ∧ tEq.2 i = t.2 i) ∧
    (∃ v : Config U,
      (closed A U).step u ⟨i, .access x op⟩ v ∧
      v.1.heap x = t.1.heap x ∧ (∀ y, y ≠ x → v.1.heap y = u.1.heap y) ∧
      v.1.proc i = t.1.proc i ∧ v.2 i = t.2 i) := by
  classical
  refine ⟨⟨rfl, hk⟩, ?_, ?_⟩
  · let sEq : Config U := (⟨s.1.proc, Function.update s.1.heap x (t.1.heap x)⟩, s.2)
    obtain ⟨tEq, hstEq, hpEq, huEq, hxEq, hrestEq, _⟩ :=
      replay_write_step rw hk st (u := sEq) rfl rfl
    have hheapEq : tEq.1.heap = sEq.1.heap := by
      funext y
      by_cases hy : y = x
      · subst y
        exact hxEq.trans (Function.update_self ..).symm
      · exact hrestEq y hy
    exact ⟨sEq, tEq, rfl, rfl, Function.update_self .., hstEq, hheapEq, hpEq, huEq⟩
  · obtain ⟨v, hstV, hpV, huV, hxV, hrestV, _⟩ :=
      replay_write_step rw hk st hproc husr
    exact ⟨v, hstV, hxV, hrestV, hpV, huV⟩

/-! ### Replay on a subset of actors and Lemma 10.30 -/

def AgreeOn (U : Collection M) (P : Fin n → Prop) (s u : Config U) : Prop :=
  (∀ j, P j → s.1.proc j = u.1.proc j ∧ s.2 j = u.2 j) ∧ s.1.heap = u.1.heap

def SameView (U : Collection M) (i : Fin n) (s u : Config U) : Prop :=
  s.1.proc i = u.1.proc i ∧ s.2 i = u.2 i ∧ s.1.heap = u.1.heap

theorem replay_step_on {A : Machine M} {U : Collection M} {P : Fin n → Prop}
    {s t u : Config U} {a : Label M}
    (agree : AgreeOn U P s u) (st : (closed A U).step s a t) (ha : P a.1) :
    ∃ v : Config U, (closed A U).step u a v ∧ AgreeOn U P t v ∧
      ∀ j, ¬ P j → v.1.proc j = u.1.proc j ∧ v.2 j = u.2 j := by
  obtain ⟨i, op⟩ := a
  have ⟨hproc, husr⟩ := agree.1 i ha
  have hheap : s.1.heap = u.1.heap := agree.2
  let v : Config U :=
    (⟨Function.update u.1.proc i (t.1.proc i), t.1.heap⟩, Function.update u.2 i (t.2 i))
  have hvStep : (closed A U).step u ⟨i, op⟩ v := by
    refine ⟨⟨?_, fun _ ne => Function.update_of_ne ne ..⟩, ?_,
      fun _ ne => Function.update_of_ne ne ..⟩
    · simpa [v, ← hproc, ← hheap] using st.1.1
    · simpa [v, ← husr] using st.2.1
  refine ⟨v, hvStep, ⟨?_, rfl⟩, ?_⟩
  · intro j hj
    by_cases eq : j = i
    · subst j
      exact ⟨(Function.update_self ..).symm, (Function.update_self ..).symm⟩
    · have ⟨hp, hu⟩ := agree.1 j hj
      exact ⟨(st.1.2 j eq).trans (hp.trans (Function.update_of_ne eq ..).symm),
        (st.2.2 j eq).trans (hu.trans (Function.update_of_ne eq ..).symm)⟩
  · intro j hnp
    have ne : j ≠ i := fun eq => hnp (eq ▸ ha)
    exact ⟨Function.update_of_ne ne .., Function.update_of_ne ne ..⟩

theorem replay_exec_on {A : Machine M} {U : Collection M} {P : Fin n → Prop}
    {s t u : Config U} {as : List (Label M)}
    (agree : AgreeOn U P s u) (exec : Execution (closed A U) s as t)
    (actors : ∀ a ∈ as, P a.1) :
    ∃ v : Config U, Execution (closed A U) u as v ∧ AgreeOn U P t v ∧
      ∀ j, ¬ P j → v.1.proc j = u.1.proc j ∧ v.2 j = u.2 j := by
  induction exec generalizing u with
  | nil =>
    exact ⟨u, .nil u, agree, fun _ _ => ⟨rfl, rfl⟩⟩
  | cons st _ ih =>
    obtain ⟨u₁, st', agree₁, frame₁⟩ :=
      replay_step_on agree st (actors _ List.mem_cons_self)
    obtain ⟨v, exec', agree₂, frame₂⟩ :=
      ih agree₁ (fun b hb => actors b (List.mem_cons_of_mem _ hb))
    refine ⟨v, .cons st' exec', agree₂, fun j hnp => ?_⟩
    exact ⟨(frame₂ j hnp).1.trans (frame₁ j hnp).1, (frame₂ j hnp).2.trans (frame₁ j hnp).2⟩

/-- Local replay for Lynch Lemma 10.30 (p. 301): a finite solo execution of process `i` replays
with the exact same action list from any state with the same `i`-process state,
`i`-user state, and shared heap, while leaving all other processes and users
unchanged. -/
theorem replay_solo {A : Machine M} {U : Collection M} {s t u : Config U}
    {as : List (Label M)} {i : Fin n}
    (same : SameView U i s u)
    (exec : Execution (closed A U) s as t)
    (solo : ∀ a ∈ as, a.1 = i) :
    ∃ v : Config U,
      Execution (closed A U) u as v ∧
      SameView U i t v ∧
      ∀ j, j ≠ i → v.1.proc j = u.1.proc j ∧ v.2 j = u.2 j := by
  have hagree : AgreeOn U (· = i) s u := by
    refine ⟨?_, same.2.2⟩
    intro j eq
    subst j
    exact ⟨same.1, same.2.1⟩
  obtain ⟨v, exec', hagree', hframe⟩ := replay_exec_on hagree exec solo
  have hvI := hagree'.1 i rfl
  exact ⟨v, exec', ⟨hvI.1, hvI.2, hagree'.2⟩, hframe⟩

/-! ### Path segments and retired-remainder freezing -/

private theorem execAppend {S Act : Type} {B : Automaton S Act} {s t u : S} {as bs : List Act}
    (e1 : Execution B s as t) (e2 : Execution B t bs u) :
    Execution B s (as ++ bs) u := by
  induction e1 with
  | nil => exact e2
  | cons st _ ih => exact .cons st (ih e2)

private theorem path_segment {S Act : Type} {B : Automaton S Act} {r : Path S Act}
    (legal : r.Legal B) {k l : Nat} (le : k ≤ l) :
    ∃ as, Execution B (r.stateAt k) as (r.stateAt l) ∧
      ∀ a ∈ as, ∃ m t, k ≤ m ∧ m < l ∧ r.events.get? m = some (a, t) := by
  induction le with
  | refl =>
    exact ⟨[], .nil _, fun _ h => by cases h⟩
  | step hle ih =>
    rename_i m
    obtain ⟨as, exec, hmem⟩ := ih
    cases h : r.events.get? m with
    | none =>
      refine ⟨as, ?_, ?_⟩
      · simpa only [Path.stateAt, h] using exec
      · intro a ha
        obtain ⟨j, t, hj1, hj2, hj3⟩ := hmem a ha
        exact ⟨j, t, hj1, Nat.lt_succ_of_lt hj2, hj3⟩
    | some e =>
      obtain ⟨b, t⟩ := e
      refine ⟨as ++ [b], ?_, ?_⟩
      · simpa only [Path.stateAt, h] using exec.snoc (legal m b t h)
      · intro a ha
        cases List.mem_append.mp ha with
        | inl ha =>
          obtain ⟨j, u, hj1, hj2, hj3⟩ := hmem a ha
          exact ⟨j, u, hj1, Nat.lt_succ_of_lt hj2, hj3⟩
        | inr ha =>
          have hab : a = b := List.mem_singleton.mp ha
          subst a
          exact ⟨m, t, hle, Nat.lt_succ_self m, h⟩

private theorem no_step_when_retired_remainder {A : Machine M} (sol : Solves A)
    {s t : Config (returning M)} {a : Label M} {j : Fin n}
    (hreach : Reachable A (returning M) s)
    (hret : Retired s)
    (hrem : regionAt (returning M) s j = .remainder)
    (st : (closed A (returning M)).step s a t) :
    a.1 ≠ j := by
  intro ha
  obtain ⟨i, op⟩ := a
  dsimp only at ha
  subst i
  have hna : ¬ Active (regionAt (returning M) s j) := by
    rw [hrem]
    rintro (h | h) <;> cases h
  cases op with
  | port d b =>
    cases d with
    | input =>
      cases b with
      | tryEntry =>
        exact Bool.noConfusion ((hret j).symm.trans (st.2.1.2.2.1 rfl))
      | release =>
        have hcrit : regionAt (returning M) s j = .critical := st.2.1.1
        rw [hrem] at hcrit
        cases hcrit
    | output =>
      exact sol.quiescent (returning M) s hreach j hna ⟨⟨j, .port .output b⟩, t, ⟨rfl, rfl⟩, st⟩
  | internal b =>
    exact sol.quiescent (returning M) s hreach j hna ⟨⟨j, .internal b⟩, t, ⟨rfl, rfl⟩, st⟩
  | access x b =>
    exact sol.quiescent (returning M) s hreach j hna ⟨⟨j, .access x b⟩, t, ⟨rfl, rfl⟩, st⟩
  | user b =>
    exact Bool.noConfusion ((hret j).symm.trans st.2.1.1)

private theorem retired_remainder_frozen {A : Machine M} (sol : Solves A)
    {r : Path (Config (returning M)) (Label M)}
    (run : r.IsExecution (closed A (returning M)))
    {k : Nat} (hret : Retired (r.stateAt k)) {j : Fin n}
    (hrem : At r k j = .remainder) {m : Nat} (hm : k ≤ m) :
    At r m j = .remainder ∧ ∀ a t, r.events.get? m = some (a, t) → a.1 ≠ j := by
  have hAt : ∀ {m : Nat}, k ≤ m → At r m j = .remainder := by
    intro m hm
    induction hm with
    | refl => exact hrem
    | step hle ih =>
      rename_i m'
      cases he : r.events.get? m' with
      | none =>
        simpa only [At, Path.stateAt, he] using ih
      | some e =>
        obtain ⟨a, t⟩ := e
        have st := run.2 m' a t he
        have hne : a.1 ≠ j :=
          no_step_when_retired_remainder sol (reachable_at run m')
            (retired_suffix run.2 hret hle) ih st
        have hreg : regionAt (returning M) t j = regionAt (returning M) (r.stateAt m') j :=
          congrArg (returning M).region (st.2.2 j hne.symm)
        simpa only [At, Path.stateAt, he] using hreg.trans ih
  refine ⟨hAt hm, ?_⟩
  intro a t he
  exact no_step_when_retired_remainder sol (reachable_at run m)
    (retired_suffix run.2 hret hm) (hAt hm) (run.2 m a t he)

/-! ### Lemma 10.29: solo grant from any reachable idle state -/

/-- Lynch Lemma 10.29 (p. 301): from any reachable idle state of the canonical
permissive cyclic user collection, any process `i` has a finite solo execution
emitting `grant` and reaching its critical region. -/
theorem lemma_10_29 {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    (hreach : Reachable A (cyclic M) s) (hidle : Idle (cyclic M) s) (i : Fin n) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧
      (∀ a ∈ as, a.1 = i) ∧
      ⟨i, .port .output .grant⟩ ∈ as ∧
      regionAt (cyclic M) t i = .critical := by
  obtain ⟨z, pref, hinit, execPref⟩ := hreach
  obtain ⟨s₁, stTry, hTryI, hRest, _⟩ := try_step_cyclic A (hidle i)
  have run₁ : InitialExecution (closed A (cyclic M)) z
      (pref ++ [⟨i, .port .input .tryEntry⟩]) s₁ :=
    ⟨hinit, execPref.snoc stTry⟩
  obtain ⟨r, k, hfair, hatk, _⟩ := returning_extension run₁
  have hret : Retired (r.stateAt k) := by
    intro j
    rw [hatk]
    rfl
  have hAtI : At r k i = .trying := by
    change regionAt (returning M) (r.stateAt k) i = .trying
    rw [hatk]
    exact hTryI
  have hAtOther : ∀ j, j ≠ i → At r k j = .remainder := by
    intro j ne
    change regionAt (returning M) (r.stateAt k) j = .remainder
    rw [hatk]
    exact (hRest j ne).trans (hidle j)
  have hNoCrit : ∀ j, At r k j ≠ .critical := by
    intro j
    by_cases eq : j = i
    · subst j
      rw [hAtI]
      intro h; cases h
    · rw [hAtOther j eq]
      intro h; cases h
  obtain ⟨l, hkl, j, t, he⟩ :=
    sol.entryProgress (returning M) (tasks A (returning M))
      (tasks_process A (returning M)) r hfair k ⟨i, hAtI⟩ hNoCrit
  have hSoloEvent : ∀ {m : Nat}, k ≤ m → ∀ a u, r.events.get? m = some (a, u) → a.1 = i := by
    intro m hm a u hmu
    by_contra hne
    exact (retired_remainder_frozen sol hfair.1 hret (hAtOther a.1 hne) hm).2 a u hmu rfl
  have hji : j = i := hSoloEvent hkl ⟨j, .port .output .grant⟩ t he
  subst j
  obtain ⟨bs₀, execRet₀, hmem₀⟩ := path_segment hfair.1.2 hkl
  have hstGrant := hfair.1.2 l ⟨i, .port .output .grant⟩ t he
  have execRet : Execution (closed A (returning M)) (r.stateAt k)
      (bs₀ ++ [⟨i, .port .output .grant⟩]) t :=
    execRet₀.snoc hstGrant
  have hSoloBs : ∀ a ∈ bs₀ ++ [⟨i, .port .output .grant⟩], a.1 = i := by
    intro a ha
    cases List.mem_append.mp ha with
    | inl h =>
      obtain ⟨m, u, hkm, _, hmu⟩ := hmem₀ a h
      exact hSoloEvent hkm a u hmu
    | inr h =>
      exact congrArg Sigma.fst (List.mem_singleton.mp h)
  have hCritRet : regionAt (returning M) t i = .critical :=
    (returning M).receives hstGrant.2.1
  have execCyclic : Execution (closed A (cyclic M)) s₁
      (bs₀ ++ [⟨i, .port .output .grant⟩]) (toCyclic (returning M) t) := by
    have h := toCyclic_exec execRet
    rw [hatk, toCyclic_copyState] at h
    exact h
  refine ⟨⟨i, .port .input .tryEntry⟩ :: (bs₀ ++ [⟨i, .port .output .grant⟩]),
    toCyclic (returning M) t, .cons stTry execCyclic, ?_,
    List.mem_cons_of_mem _ (List.mem_append.mpr (Or.inr List.mem_cons_self)), hCritRet⟩
  intro a ha
  cases List.mem_cons.mp ha with
  | inl eq => exact congrArg Sigma.fst eq
  | inr mem => exact hSoloBs a mem

/-- Lynch Lemma 10.30: an idle view suffices for a solo entry.
The replay uses the same finite action list as the genuinely idle execution. -/
theorem lemma_10_30 {A : Machine M} (sol : Solves A)
    {s idle : Config (cyclic M)} {i : Fin n}
    (idleReach : Reachable A (cyclic M) idle) (idleState : Idle (cyclic M) idle)
    (same : SameView (cyclic M) i idle s) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧
      (∀ a ∈ as, a.1 = i) ∧ ⟨i, .port .output .grant⟩ ∈ as ∧
      regionAt (cyclic M) t i = .critical := by
  obtain ⟨as, u, path, solo, grant, critical⟩ := lemma_10_29 sol idleReach idleState i
  obtain ⟨t, replay, finalView, _⟩ := replay_solo same path solo
  exact ⟨as, t, replay, solo, grant, finalView.2.1.symm.trans critical⟩

/-! ### Lemma 10.31: solo entry from remainder must contain a write -/

private theorem exists_other_fin {n : Nat} (hn : 2 ≤ n) (i : Fin n) : ∃ j : Fin n, j ≠ i := by
  by_cases h0 : i.val = 0
  · refine ⟨⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩, ?_⟩
    intro eq
    exact Nat.noConfusion ((congrArg Fin.val eq).trans h0)
  · refine ⟨⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩, ?_⟩
    intro eq
    exact h0 (congrArg Fin.val eq).symm

private theorem peer_from_trying {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    {i : Fin n} (hreach : Reachable A (cyclic M) s)
    (hrem : regionAt (cyclic M) s i = .remainder)
    (hNoCrit : ∀ j, regionAt (cyclic M) s j ≠ .critical)
    (hTry : ∃ j, regionAt (cyclic M) s j = .trying) :
    ∃ (j : Fin n) (bs : List (Label M)) (u : Config (cyclic M)),
      j ≠ i ∧ Execution (closed A (cyclic M)) s bs u ∧
      (∀ b ∈ bs, b.1 ≠ i) ∧ regionAt (cyclic M) u j = .critical := by
  obtain ⟨z, pref, run⟩ := hreach
  obtain ⟨r, k, hfair, hatk, _⟩ := returning_extension run
  have hret : Retired (r.stateAt k) := fun j => by rw [hatk]; rfl
  have hAtI : At r k i = .remainder := by
    change regionAt (returning M) (r.stateAt k) i = .remainder
    rw [hatk]
    exact hrem
  have hAtTry : ∃ j, At r k j = .trying := by
    obtain ⟨j, hj⟩ := hTry
    refine ⟨j, ?_⟩
    change regionAt (returning M) (r.stateAt k) j = .trying
    rw [hatk]
    exact hj
  have hAtNoCrit : ∀ j, At r k j ≠ .critical := by
    intro j
    change regionAt (returning M) (r.stateAt k) j ≠ .critical
    rw [hatk]
    exact hNoCrit j
  obtain ⟨l, hkl, j, t, he⟩ :=
    sol.entryProgress (returning M) (tasks A (returning M))
      (tasks_process A (returning M)) r hfair k hAtTry hAtNoCrit
  have hNoI : ∀ {m : Nat}, k ≤ m → ∀ a u, r.events.get? m = some (a, u) → a.1 ≠ i :=
    fun hm => (retired_remainder_frozen sol hfair.1 hret hAtI hm).2
  have hji : j ≠ i := hNoI hkl ⟨j, .port .output .grant⟩ t he
  obtain ⟨bs, execRet, hmem⟩ := path_segment hfair.1.2 (Nat.le_succ_of_le hkl)
  have hNoIBs : ∀ b ∈ bs, b.1 ≠ i := by
    intro b hb
    obtain ⟨m, u, hkm, _, hmu⟩ := hmem b hb
    exact hNoI hkm b u hmu
  have hCritRet : regionAt (returning M) (r.stateAt (l + 1)) j = .critical := by
    have hst := hfair.1.2 l ⟨j, .port .output .grant⟩ t he
    have hrec : regionAt (returning M) t j = .critical := (returning M).receives hst.2.1
    simpa only [Path.stateAt, he] using hrec
  have execCyclic : Execution (closed A (cyclic M)) s bs
      (toCyclic (returning M) (r.stateAt (l + 1))) := by
    have h := toCyclic_exec execRet
    rw [hatk, toCyclic_copyState] at h
    exact h
  exact ⟨j, bs, toCyclic (returning M) (r.stateAt (l + 1)), hji, execCyclic, hNoIBs, hCritRet⟩

private theorem peer_from_non_all_exit {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    {i : Fin n} (hreach : Reachable A (cyclic M) s)
    (hrem : regionAt (cyclic M) s i = .remainder)
    (hpeer : ∃ j, j ≠ i ∧ regionAt (cyclic M) s j ≠ .exit) :
    ∃ (j : Fin n) (bs : List (Label M)) (u : Config (cyclic M)),
      j ≠ i ∧ Execution (closed A (cyclic M)) s bs u ∧
      (∀ b ∈ bs, b.1 ≠ i) ∧ regionAt (cyclic M) u j = .critical := by
  by_cases hcrit : ∃ j, regionAt (cyclic M) s j = .critical
  · obtain ⟨j, hj⟩ := hcrit
    have hji : j ≠ i := by
      intro eq
      subst j
      rw [hrem] at hj
      cases hj
    exact ⟨j, [], s, hji, .nil s, (fun _ h => by cases h), hj⟩
  · have hNoCrit : ∀ j, regionAt (cyclic M) s j ≠ .critical := fun j hj => hcrit ⟨j, hj⟩
    by_cases htry : ∃ j, regionAt (cyclic M) s j = .trying
    · exact peer_from_trying sol hreach hrem hNoCrit htry
    · have hNoTry : ∀ j, regionAt (cyclic M) s j ≠ .trying := fun j hj => htry ⟨j, hj⟩
      obtain ⟨j, hji, hneExit⟩ := hpeer
      have hremJ : regionAt (cyclic M) s j = .remainder := by
        cases hr : regionAt (cyclic M) s j with
        | remainder => rfl
        | trying => exact False.elim (hNoTry j hr)
        | critical => exact False.elim (hNoCrit j hr)
        | exit => exact False.elim (hneExit hr)
      obtain ⟨z, pref, hinit, execPref⟩ := hreach
      obtain ⟨s₁, stTry, hTryJ, hRest, _⟩ := try_step_cyclic A hremJ
      have hreach₁ : Reachable A (cyclic M) s₁ :=
        ⟨z, pref ++ [⟨j, .port .input .tryEntry⟩], hinit, execPref.snoc stTry⟩
      have hrem₁ : regionAt (cyclic M) s₁ i = .remainder :=
        (hRest i hji.symm).trans hrem
      have hNoCrit₁ : ∀ k, regionAt (cyclic M) s₁ k ≠ .critical := by
        intro k
        by_cases eq : k = j
        · subst k
          rw [hTryJ]
          intro h; cases h
        · rw [hRest k eq]
          exact hNoCrit k
      obtain ⟨j₁, bs, u, hji₁, exec₁, hNoI₁, hcrit₁⟩ :=
        peer_from_trying sol hreach₁ hrem₁ hNoCrit₁ ⟨j, hTryJ⟩
      refine ⟨j₁, ⟨j, .port .input .tryEntry⟩ :: bs, u, hji₁, .cons stTry exec₁, ?_, hcrit₁⟩
      intro b hb
      cases List.mem_cons.mp hb with
      | inl eq =>
        rw [eq]
        exact hji
      | inr mem => exact hNoI₁ b mem

private theorem exists_peer_to_critical {A : Machine M} (hn : 2 ≤ n) (sol : Solves A)
    {s : Config (cyclic M)} {i : Fin n}
    (hreach : Reachable A (cyclic M) s)
    (hrem : regionAt (cyclic M) s i = .remainder) :
    ∃ (j : Fin n) (bs : List (Label M)) (u : Config (cyclic M)),
      j ≠ i ∧ Execution (closed A (cyclic M)) s bs u ∧
      (∀ b ∈ bs, b.1 ≠ i) ∧ regionAt (cyclic M) u j = .critical := by
  by_cases hpeer : ∃ j, j ≠ i ∧ regionAt (cyclic M) s j ≠ .exit
  · exact peer_from_non_all_exit sol hreach hrem hpeer
  · obtain ⟨j₀, hj₀⟩ := exists_other_fin hn i
    have hExitJ₀ : regionAt (cyclic M) s j₀ = .exit := by
      by_contra hne
      exact hpeer ⟨j₀, hj₀, hne⟩
    obtain ⟨z, pref, hinit, execPref⟩ := hreach
    obtain ⟨r, k, hfair, hatk, _⟩ := returning_extension ⟨hinit, execPref⟩
    have hret : Retired (r.stateAt k) := fun j => by rw [hatk]; rfl
    have hAtI : At r k i = .remainder := by
      change regionAt (returning M) (r.stateAt k) i = .remainder
      rw [hatk]
      exact hrem
    have hAtExit : At r k j₀ = .exit := by
      change regionAt (returning M) (r.stateAt k) j₀ = .exit
      rw [hatk]
      exact hExitJ₀
    obtain ⟨l, hkl, j₁, t₁, he⟩ :=
      sol.exitProgress (returning M) (tasks A (returning M))
        (tasks_process A (returning M)) r hfair k ⟨j₀, hAtExit⟩
    have hFrozen : ∀ {m : Nat}, k ≤ m →
        At r m i = .remainder ∧ ∀ a u, r.events.get? m = some (a, u) → a.1 ≠ i :=
      fun hm => retired_remainder_frozen sol hfair.1 hret hAtI hm
    have hj₁i : j₁ ≠ i := (hFrozen hkl).2 ⟨j₁, .port .output .done⟩ t₁ he
    obtain ⟨bs₁, execRet, hmem₁⟩ := path_segment hfair.1.2 (Nat.le_succ_of_le hkl)
    have hNoI₁ : ∀ b ∈ bs₁, b.1 ≠ i := by
      intro b hb
      obtain ⟨m, u, hkm, _, hmu⟩ := hmem₁ b hb
      exact (hFrozen hkm).2 b u hmu
    let s₁ : Config (cyclic M) := toCyclic (returning M) (r.stateAt (l + 1))
    have exec₁ : Execution (closed A (cyclic M)) s bs₁ s₁ := by
      have h := toCyclic_exec execRet
      rw [hatk, toCyclic_copyState] at h
      exact h
    have hreach₁ : Reachable A (cyclic M) s₁ :=
      ⟨z, pref ++ bs₁, hinit, execAppend execPref exec₁⟩
    have hrem₁ : regionAt (cyclic M) s₁ i = .remainder :=
      (hFrozen (Nat.le_succ_of_le hkl)).1
    have hremJ₁ : regionAt (cyclic M) s₁ j₁ = .remainder := by
      have hst := hfair.1.2 l ⟨j₁, .port .output .done⟩ t₁ he
      have hrec : regionAt (returning M) t₁ j₁ = .remainder := (returning M).receives hst.2.1
      change regionAt (returning M) (r.stateAt (l + 1)) j₁ = .remainder
      simpa only [Path.stateAt, he] using hrec
    have hpeer₁ : ∃ j, j ≠ i ∧ regionAt (cyclic M) s₁ j ≠ .exit :=
      ⟨j₁, hj₁i, by rw [hremJ₁]; intro h; cases h⟩
    obtain ⟨j₂, bs₂, u, hj₂i, exec₂, hNoI₂, hcrit₂⟩ :=
      peer_from_non_all_exit sol hreach₁ hrem₁ hpeer₁
    refine ⟨j₂, bs₁ ++ bs₂, u, hj₂i, execAppend exec₁ exec₂, ?_, hcrit₂⟩
    intro b hb
    cases List.mem_append.mp hb with
    | inl h => exact hNoI₁ b h
    | inr h => exact hNoI₂ b h

/-- Lynch Lemma 10.31 (p. 301): for `n ≥ 2`, from any reachable state where
process `i` is in its remainder region, any finite solo execution of `i` that
reaches its critical region contains a write access. -/
theorem lemma_10_31 {A : Machine M} {U : Collection M} (hn : 2 ≤ n) (sol : Solves A)
    (rw : ReadWrite A) {s t : Config U} {as : List (Label M)} {i : Fin n}
    (hreach : Reachable A U s)
    (hrem : regionAt U s i = .remainder)
    (execI : Execution (closed A U) s as t)
    (hsolo : ∀ a ∈ as, a.1 = i)
    (hcrit : regionAt U t i = .critical) :
    ∃ a ∈ as, IsWrite rw a := by
  by_contra hno
  have hnoW : ∀ a ∈ as, ¬ IsWrite rw a := fun a ha hw => hno ⟨a, ha, hw⟩
  let sC : Config (cyclic M) := toCyclic U s
  let tC : Config (cyclic M) := toCyclic U t
  have hreachC : Reachable A (cyclic M) sC := toCyclic_reachable hreach
  have execIC : Execution (closed A (cyclic M)) sC as tC := toCyclic_exec execI
  have hheap : tC.1.heap = sC.1.heap := exec_heap_eq_of_no_write rw execIC hnoW
  have hagree : AgreeOn (cyclic M) (· ≠ i) sC tC := by
    refine ⟨?_, hheap.symm⟩
    intro j hji
    have hnoJ : ∀ a ∈ as, a.1 ≠ j := fun a ha eq => hji ((hsolo a ha).symm.trans eq).symm
    have ⟨hp, hu⟩ := exec_frame_other execIC hnoJ
    exact ⟨hp.symm, hu.symm⟩
  obtain ⟨j, bs, u, hji, execPeer, hnoI, hcritJ⟩ :=
    exists_peer_to_critical hn sol hreachC hrem
  obtain ⟨v, execReplay, hagreeUV, hframeI⟩ :=
    replay_exec_on hagree execPeer hnoI
  obtain ⟨z, pref, hinit, execPref⟩ := hreachC
  have hreachV : Reachable A (cyclic M) v :=
    ⟨z, pref ++ (as ++ bs), hinit, execAppend execPref (execAppend execIC execReplay)⟩
  have hcritVi : regionAt (cyclic M) v i = .critical := by
    have hi : v.2 i = tC.2 i := (hframeI i (fun h => h rfl)).2
    exact (congrArg (cyclic M).region hi).trans hcrit
  have hcritVj : regionAt (cyclic M) v j = .critical := by
    have hj : u.2 j = v.2 j := (hagreeUV.1 j hji).2
    exact (congrArg (cyclic M).region hj.symm).trans hcritJ
  exact hji (sol.mutex (cyclic M) v hreachV i j hcritVi hcritVj).symm

/-! ### Theorem 10.32: single-writer register count lower bound -/

/-- Lynch Theorem 10.32 (p. 302): any mutual exclusion algorithm for
`n ≥ 2` processes using atomic single-writer read/write registers requires at
least `n` shared registers. -/
theorem theorem_10_32 [Fintype M.Var] (hn : 2 ≤ n) (A : Machine M) (sol : Solves A)
    (rw : ReadWrite A) (sw : SingleWriter rw) :
    n ≤ Fintype.card M.Var := by
  obtain ⟨s₀, hs₀⟩ := (closed A (cyclic M)).initialized
  have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hs₀, .nil s₀⟩
  have hidle₀ : Idle (cyclic M) s₀ := fun j => hs₀.2 j
  have hex : ∀ i : Fin n, ∃ x : M.Var, sw.owner x = i := by
    intro i
    obtain ⟨as, t, execI, hsolo, _, hcrit⟩ := lemma_10_29 sol hreach₀ hidle₀ i
    obtain ⟨a, haMem, x, hwx⟩ :=
      lemma_10_31 hn sol rw hreach₀ (hidle₀ i) execI hsolo hcrit
    exact ⟨x, (writesVar_owner sw hwx).trans (hsolo a haMem)⟩
  obtain ⟨reg, hreg⟩ := Classical.skolem.mp hex
  have hinj : Function.Injective reg := by
    intro i j hij
    rw [← hreg i, ← hreg j, hij]
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card M.Var := Fintype.card_le_of_injective reg hinj

/-! ### Multi-writer atomic read/write register lower bound (Burns–Lynch 1993, §5; Lynch §10.8) -/


/-- From a reachable state, the active users can finish without starting new
requests. A user already in remainder takes no steps on this continuation. -/
theorem drain_to_idle {A : Machine M} (sol : Solves A) {s : Config (cyclic M)}
    (reachable : Reachable A (cyclic M) s) :
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧ Idle (cyclic M) t ∧
        ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder := by
  obtain ⟨z, pref, run⟩ := reachable
  obtain ⟨r, k, fair, boundary, _⟩ := returning_extension run
  have retired : Retired (r.stateAt k) := by
    intro i
    rw [boundary]
    rfl
  obtain ⟨l, le, idle⟩ := finite_drain sol fair retired
  obtain ⟨as, segment, origin⟩ := path_segment fair.1.2 le
  have cyclicSegment := toCyclic_exec segment
  rw [boundary, toCyclic_copyState] at cyclicSegment
  refine ⟨as, toCyclic (returning M) (r.stateAt l), cyclicSegment, idle, ?_⟩
  intro a ha hRem
  obtain ⟨m, t, hm, _, event⟩ := origin a ha
  have hAt : At r k a.1 = .remainder := by
    change regionAt (returning M) (r.stateAt k) a.1 = .remainder
    rw [boundary]
    exact hRem
  exact (retired_remainder_frozen sol fair.1 retired hAt hm).2 a t event rfl

/-! #### Covering writes and block replay -/

/-- Witness that process `i` is poised in configuration `q` to execute an atomic
write-class access `op` to shared variable `x`. -/
structure PoisedWrite (A : Machine M) (rw : ReadWrite A)
    (q : Config (cyclic M)) (i : Fin n) (x : M.Var) where
  op : M.Access i x
  kind : rw.kind op = .write
  next : Config (cyclic M)
  step : (closed A (cyclic M)).step q ⟨i, .access x op⟩ next

/-- Transport a poised write to any configuration agreeing on the writer's
local process and user state (regardless of the cell's current value). -/
noncomputable def PoisedWrite.transport {A : Machine M} {rw : ReadWrite A}
    {q u : Config (cyclic M)} {i : Fin n} {x : M.Var}
    (pw : PoisedWrite A rw q i x)
    (hproc : u.1.proc i = q.1.proc i) (husr : u.2 i = q.2 i) :
    PoisedWrite A rw u i x := by
  have hex := replay_write_step rw pw.kind pw.step hproc husr
  exact ⟨pw.op, pw.kind, Classical.choose hex, (Classical.choose_spec hex).1⟩

/-- Operational cover certificate for the prefix of processes `{i : Fin n | i.val < k}`:
each process in the prefix is poised to write a distinct register `cell i`. -/
structure PrefixCover (A : Machine M) (rw : ReadWrite A)
    (k : Nat) (q : Config (cyclic M)) where
  cell : (i : Fin n) → i.val < k → M.Var
  inj : ∀ {i j : Fin n} (hi : i.val < k) (hj : j.val < k),
    cell i hi = cell j hj → i = j
  poised : ∀ (i : Fin n) (hi : i.val < k), PoisedWrite A rw q i (cell i hi)

def PrefixCover.covered {A : Machine M} {rw : ReadWrite A}
    {k : Nat} {q : Config (cyclic M)} (c : PrefixCover A rw k q) (x : M.Var) : Prop :=
  ∃ (i : Fin n) (hi : i.val < k), c.cell i hi = x

private theorem step_heap_eq_outside {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {C : M.Var → Prop} {s t : Config U} {a : Label M}
    (st : (closed A U).step s a t)
    (hcov : ∀ y, WritesVar rw a y → C y) :
    ∀ y, ¬ C y → t.1.heap y = s.1.heap y := by
  intro y hny
  by_cases hw : IsWrite rw a
  · obtain ⟨x, hwx⟩ := hw
    have hne : y ≠ x := fun eq => hny (eq ▸ hcov x hwx)
    obtain ⟨i, op⟩ := a
    cases op with
    | access z acc =>
      obtain ⟨rfl, _⟩ := hwx
      exact st.1.1.2.2 y hne
    | port _ _ | internal _ | user _ =>
      exact False.elim hwx
  · exact congrFun (step_heap_eq_of_not_write rw st hw) y

private theorem exec_heap_eq_outside {A : Machine M} {U : Collection M} (rw : ReadWrite A)
    {C : M.Var → Prop} {s t : Config U} {as : List (Label M)}
    (exec : Execution (closed A U) s as t)
    (hcov : ∀ a ∈ as, ∀ y, WritesVar rw a y → C y) :
    ∀ y, ¬ C y → t.1.heap y = s.1.heap y := by
  induction exec with
  | nil =>
    intro _ _
    rfl
  | cons st _ ih =>
    intro y hny
    have h1 := step_heap_eq_outside rw st (hcov _ List.mem_cons_self) y hny
    have h2 := ih (fun a ha => hcov a (List.mem_cons_of_mem _ ha)) y hny
    exact h2.trans h1

private theorem split_first_uncovered_write {A : Machine M} (rw : ReadWrite A)
    {C : M.Var → Prop} {s t : Config (cyclic M)} {as : List (Label M)}
    (exec : Execution (closed A (cyclic M)) s as t)
    (hhas : ∃ a ∈ as, ∃ x, WritesVar rw a x ∧ ¬ C x) :
    ∃ (pref : List (Label M)) (mid next : Config (cyclic M))
      (i : Fin n) (x : M.Var) (op : M.Access i x),
      Execution (closed A (cyclic M)) s pref mid ∧
      (∀ a ∈ pref, a ∈ as) ∧
      (∀ a ∈ pref, ∀ y, WritesVar rw a y → C y) ∧
      ⟨i, .access x op⟩ ∈ as ∧
      rw.kind op = .write ∧
      ¬ C x ∧
      (closed A (cyclic M)).step mid ⟨i, .access x op⟩ next := by
  induction as generalizing s with
  | nil =>
    obtain ⟨_, ha, _⟩ := hhas
    cases ha
  | cons a as' ih =>
    cases exec with
    | cons st exec' =>
      by_cases hcur : ∃ x, WritesVar rw a x ∧ ¬ C x
      · obtain ⟨x, hwx, hnx⟩ := hcur
        obtain ⟨i, op⟩ := a
        cases op with
        | access z acc =>
          obtain ⟨rfl, hk⟩ := hwx
          exact ⟨[], s, _, i, z, acc, .nil s,
            (fun _ h => by cases h), (fun _ h => by cases h),
            List.mem_cons_self, hk, hnx, st⟩
        | port _ _ | internal _ | user _ =>
          exact False.elim hwx
      · have hhas' : ∃ b ∈ as', ∃ x, WritesVar rw b x ∧ ¬ C x := by
          obtain ⟨b, hb, x, hwx, hnx⟩ := hhas
          cases List.mem_cons.mp hb with
          | inl eq =>
            subst b
            exact False.elim (hcur ⟨x, hwx, hnx⟩)
          | inr mem =>
            exact ⟨b, mem, x, hwx, hnx⟩
        obtain ⟨pref, mid, next, i, x, op, execPref, hsub, hcovPref, hmemOp, hk, hnx, hst⟩ :=
          ih exec' hhas'
        refine ⟨a :: pref, mid, next, i, x, op, .cons st execPref, ?_, ?_,
          List.mem_cons_of_mem _ hmemOp, hk, hnx, hst⟩
        · intro b hb
          cases List.mem_cons.mp hb with
          | inl eq =>
            rw [eq]
            exact List.mem_cons_self
          | inr mem =>
            exact List.mem_cons_of_mem _ (hsub b mem)
        · intro b hb y hwy
          cases List.mem_cons.mp hb with
          | inl eq =>
            rw [eq] at hwy
            by_contra hny
            exact hcur ⟨y, hwy, hny⟩
          | inr mem =>
            exact hcovPref b mem y hwy

/-- Replay the first `m ≤ k` covering writes of a `PrefixCover` from any configuration `u`
that agrees with `q` on the local process and user states of `{i | i.val < m}`,
regardless of the heap in `u`. Each covered cell receives the exact payload of its
baseline poised write, while all other cells and all non-participating processes
are left unchanged. -/
private theorem replay_prefix_block {A : Machine M} (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q : Config (cyclic M)} (c : PrefixCover A rw k q) :
    ∀ (m : Nat) (hm : m ≤ k) {u : Config (cyclic M)},
      (∀ (i : Fin n), i.val < m → u.1.proc i = q.1.proc i ∧ u.2 i = q.2 i) →
      ∃ (bs : List (Label M)) (v : Config (cyclic M)),
        Execution (closed A (cyclic M)) u bs v ∧
        (∀ b ∈ bs, b.1.val < m) ∧
        (∀ (i : Fin n) (hi : i.val < m),
          v.1.proc i = (c.poised i (Nat.lt_of_lt_of_le hi hm)).next.1.proc i ∧
          v.2 i = (c.poised i (Nat.lt_of_lt_of_le hi hm)).next.2 i) ∧
        (∀ (j : Fin n), m ≤ j.val → v.1.proc j = u.1.proc j ∧ v.2 j = u.2 j) ∧
        (∀ (i : Fin n) (hi : i.val < m),
          v.1.heap (c.cell i (Nat.lt_of_lt_of_le hi hm)) =
            (c.poised i (Nat.lt_of_lt_of_le hi hm)).next.1.heap
              (c.cell i (Nat.lt_of_lt_of_le hi hm))) ∧
        (∀ y : M.Var,
          (∀ (i : Fin n) (hi : i.val < m), c.cell i (Nat.lt_of_lt_of_le hi hm) ≠ y) →
          v.1.heap y = u.1.heap y) := by
  intro m
  induction m with
  | zero =>
    intro _ u _
    exact ⟨[], u, .nil u, (fun _ h => by cases h),
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi)),
      (fun _ _ => ⟨rfl, rfl⟩),
      (fun _ hi => False.elim (Nat.not_lt_zero _ hi)),
      (fun _ _ => rfl)⟩
  | succ m ih =>
    intro hm u hlocal
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    obtain ⟨bs₁, v₁, exec₁, hact₁, hprocCov₁, hprocOut₁, hheapCov₁, hheapOut₁⟩ :=
      ih hm' (fun i hi => hlocal i (Nat.lt_succ_of_lt hi))
    have hmLtN : m < n := Nat.lt_of_lt_of_le hm hk
    let im : Fin n := ⟨m, hmLtN⟩
    have himK : im.val < k := hm
    have hv₁Im : v₁.1.proc im = q.1.proc im ∧ v₁.2 im = q.2 im := by
      have h1 := hprocOut₁ im (Nat.le_refl m)
      have h2 := hlocal im (Nat.lt_succ_self m)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    let pw := c.poised im himK
    obtain ⟨v₂, st₂, hpIm, huIm, hhIm, hhOther, hframe₂⟩ :=
      replay_write_step rw pw.kind pw.step hv₁Im.1 hv₁Im.2
    refine ⟨bs₁ ++ [⟨im, .access (c.cell im himK) pw.op⟩], v₂, exec₁.snoc st₂,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro b hb
      cases List.mem_append.mp hb with
      | inl h => exact Nat.lt_succ_of_lt (hact₁ b h)
      | inr h =>
        rw [List.mem_singleton.mp h]
        exact Nat.lt_succ_self m
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hiLt | hiEq
      · have hne : i ≠ im := fun eq => Nat.ne_of_lt hiLt (congrArg Fin.val eq)
        have hfr := hframe₂ i hne
        have hih := hprocCov₁ i hiLt
        exact ⟨hfr.1.trans hih.1, hfr.2.trans hih.2⟩
      · have hiEq' : i = im := Fin.ext hiEq
        subst i
        exact ⟨hpIm, huIm⟩
    · intro j hj
      have hne : j ≠ im := fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hj) (congrArg Fin.val eq).symm
      have hfr := hframe₂ j hne
      have hih := hprocOut₁ j (Nat.le_of_succ_le hj)
      exact ⟨hfr.1.trans hih.1, hfr.2.trans hih.2⟩
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hiLt | hiEq
      · have hne : i ≠ im := fun eq => Nat.ne_of_lt hiLt (congrArg Fin.val eq)
        have hcellNe : c.cell i (Nat.lt_of_lt_of_le hi hm) ≠ c.cell im himK :=
          fun eq => hne (c.inj (Nat.lt_of_lt_of_le hi hm) himK eq)
        exact (hhOther _ hcellNe).trans (hheapCov₁ i hiLt)
      · have hiEq' : i = im := Fin.ext hiEq
        subst i
        exact hhIm
    · intro y hnc
      have hne : y ≠ c.cell im himK := (hnc im (Nat.lt_succ_self m)).symm
      have h1 := hhOther y hne
      have h2 := hheapOut₁ y (fun i hi => hnc i (Nat.lt_succ_of_lt hi))
      exact h1.trans h2

/-- Replaying a covering block from `q` and from `u` (which agrees with `q` on the
covering actors and on all uncovered cells) erases all heap differences on covered
cells and yields `AgreeOn` for every actor set `P` on which `q` and `u` agreed. -/
theorem block_erases_covered_diff {A : Machine M} (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q u : Config (cyclic M)} (c : PrefixCover A rw k q)
    {P : Fin n → Prop}
    (hlocal : ∀ (i : Fin n), i.val < k → u.1.proc i = q.1.proc i ∧ u.2 i = q.2 i)
    (hother : ∀ (j : Fin n), k ≤ j.val → P j → q.1.proc j = u.1.proc j ∧ q.2 j = u.2 j)
    (hheap : ∀ y, ¬ c.covered y → u.1.heap y = q.1.heap y) :
    ∃ (bsQ bsU : List (Label M)) (qBlk uBlk : Config (cyclic M)),
      Execution (closed A (cyclic M)) q bsQ qBlk ∧
      (∀ b ∈ bsQ, b.1.val < k) ∧
      Execution (closed A (cyclic M)) u bsU uBlk ∧
      (∀ b ∈ bsU, b.1.val < k) ∧
      AgreeOn (cyclic M) P qBlk uBlk ∧
      (∀ (j : Fin n), k ≤ j.val → qBlk.1.proc j = q.1.proc j ∧ qBlk.2 j = q.2 j) ∧
      (∀ (j : Fin n), k ≤ j.val → uBlk.1.proc j = u.1.proc j ∧ uBlk.2 j = u.2 j) := by
  obtain ⟨bsQ, qBlk, execQ, actQ, qProcCov, qProcOut, qHeapCov, qHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := q) (fun _ _ => ⟨rfl, rfl⟩)
  obtain ⟨bsU, uBlk, execU, actU, uProcCov, uProcOut, uHeapCov, uHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := u) hlocal
  refine ⟨bsQ, bsU, qBlk, uBlk, execQ, actQ, execU, actU, ?_, qProcOut, uProcOut⟩
  refine ⟨?_, ?_⟩
  · intro j hpj
    by_cases hjk : j.val < k
    · have h1 := qProcCov j hjk
      have h2 := uProcCov j hjk
      exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
    · have hge : k ≤ j.val := Nat.le_of_not_lt hjk
      have h1 := qProcOut j hge
      have h2 := uProcOut j hge
      have h3 := hother j hge hpj
      exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
  · funext y
    by_cases hcov : c.covered y
    · obtain ⟨i, hi, rfl⟩ := hcov
      exact (qHeapCov i hi).trans (uHeapCov i hi).symm
    · have h1 := qHeapOut y (fun i hi eq => hcov ⟨i, hi, eq⟩)
      have h2 := uHeapOut y (fun i hi eq => hcov ⟨i, hi, eq⟩)
      have h3 := hheap y hcov
      exact h1.trans (h3.symm.trans h2.symm)

/-- Scope control: a covering block cannot erase a memory difference on an
uncovered cell `y`. -/
theorem block_preserves_uncovered_diff {A : Machine M} (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q u : Config (cyclic M)} (c : PrefixCover A rw k q)
    (hlocal : ∀ (i : Fin n), i.val < k → u.1.proc i = q.1.proc i ∧ u.2 i = q.2 i)
    {y : M.Var} (hnc : ¬ c.covered y) (hdiff : u.1.heap y ≠ q.1.heap y) :
    ∃ (bsQ bsU : List (Label M)) (qBlk uBlk : Config (cyclic M)),
      Execution (closed A (cyclic M)) q bsQ qBlk ∧
      Execution (closed A (cyclic M)) u bsU uBlk ∧
      uBlk.1.heap y ≠ qBlk.1.heap y := by
  obtain ⟨bsQ, qBlk, execQ, _, _, _, _, qHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := q) (fun _ _ => ⟨rfl, rfl⟩)
  obtain ⟨bsU, uBlk, execU, _, _, _, _, uHeapOut⟩ :=
    replay_prefix_block rw hk c k (Nat.le_refl k) (u := u) hlocal
  refine ⟨bsQ, bsU, qBlk, uBlk, execQ, execU, ?_⟩
  rw [uHeapOut y (fun i hi eq => hnc ⟨i, hi, eq⟩),
      qHeapOut y (fun i hi eq => hnc ⟨i, hi, eq⟩)]
  exact hdiff

/-- Finite consequences of progress used by the paired covering argument.
The spliced executions are untimed. Timing or fairness is needed only when
obtaining these continuations of reachable states. -/
structure CoveringSteps (A : Machine M) : Prop where
  mutex : ∀ s, Reachable A (cyclic M) s → ∀ i j,
    regionAt (cyclic M) s i = .critical → regionAt (cyclic M) s j = .critical → i = j
  solo : ∀ {s : Config (cyclic M)}, Reachable A (cyclic M) s → Idle (cyclic M) s → ∀ i,
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧ (∀ a ∈ as, a.1 = i) ∧
      regionAt (cyclic M) t i = .critical
  peer : ∀ {s : Config (cyclic M)} {i : Fin n}, Reachable A (cyclic M) s →
    regionAt (cyclic M) s i = .remainder →
    ∃ (j : Fin n) (as : List (Label M)) (t : Config (cyclic M)),
      j ≠ i ∧ Execution (closed A (cyclic M)) s as t ∧ (∀ a ∈ as, a.1 ≠ i) ∧
      regionAt (cyclic M) t j = .critical
  drain : ∀ {s : Config (cyclic M)}, Reachable A (cyclic M) s →
    ∃ (as : List (Label M)) (t : Config (cyclic M)),
      Execution (closed A (cyclic M)) s as t ∧ Idle (cyclic M) t ∧
      ∀ a ∈ as, regionAt (cyclic M) s a.1 ≠ .remainder

private theorem coveringSteps_of_solves {A : Machine M} (hn : 2 ≤ n)
    (sol : Solves A) : CoveringSteps A where
  mutex := sol.mutex (cyclic M)
  solo reach idle i := by
    obtain ⟨as, t, exec, actors, _, critical⟩ := lemma_10_29 sol reach idle i
    exact ⟨as, t, exec, actors, critical⟩
  peer := exists_peer_to_critical hn sol
  drain := drain_to_idle sol

/-! #### Solo outside-cover write lemma -/

private theorem exists_poised_outside_cover_of_steps {A : Machine M}
    (steps : CoveringSteps A) (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q shadow : Config (cyclic M)}
    (hreachQ : Reachable A (cyclic M) q)
    (hreachH : Reachable A (cyclic M) shadow)
    (hidleH : Idle (cyclic M) shadow)
    (hagree : AgreeOn (cyclic M) (fun m => k ≤ m.val) shadow q)
    (c : PrefixCover A rw k q)
    (p : Fin n) (hp : k ≤ p.val) :
    ∃ (pref : List (Label M)) (q' : Config (cyclic M)) (x : M.Var)
      (_pw : PoisedWrite A rw q' p x),
      Execution (closed A (cyclic M)) q pref q' ∧
      (∀ a ∈ pref, a.1 = p) ∧
      (∀ y, ¬ c.covered y → q'.1.heap y = q.1.heap y) ∧
      ¬ c.covered x := by
  have hsame : SameView (cyclic M) p shadow q :=
    ⟨(hagree.1 p hp).1, (hagree.1 p hp).2, hagree.2⟩
  obtain ⟨as, _, soloExec, hsoloP, hcrit⟩ := steps.solo hreachH hidleH p
  obtain ⟨tP, execP, finalView, _⟩ := replay_solo hsame soloExec hsoloP
  have hcritP : regionAt (cyclic M) tP p = .critical := finalView.2.1.symm.trans hcrit
  have hhas : ∃ a ∈ as, ∃ x, WritesVar rw a x ∧ ¬ c.covered x := by
    by_contra hno
    have hallCov : ∀ a ∈ as, ∀ x, WritesVar rw a x → c.covered x := by
      intro a ha x hwx
      by_contra hnc
      exact hno ⟨a, ha, x, hwx, hnc⟩
    have hheapP : ∀ y, ¬ c.covered y → tP.1.heap y = q.1.heap y :=
      exec_heap_eq_outside rw execP hallCov
    have hframeP : ∀ j, j ≠ p → tP.1.proc j = q.1.proc j ∧ tP.2 j = q.2 j := by
      intro j hjp
      exact exec_frame_other execP (fun a ha eq => hjp ((hsoloP a ha).symm.trans eq).symm)
    have hlocalP : ∀ (i : Fin n), i.val < k →
        tP.1.proc i = q.1.proc i ∧ tP.2 i = q.2 i := by
      intro i hi
      exact hframeP i (fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le hi hp) (congrArg Fin.val eq))
    obtain ⟨bsQ, bsT, qBlk, tBlk, execQBlk, _, execTBlk, _, hagreeBlk, qProcOut, tProcOut⟩ :=
      block_erases_covered_diff rw hk c (P := (· ≠ p)) hlocalP
        (fun j _ hjp => ⟨(hframeP j hjp).1.symm, (hframeP j hjp).2.symm⟩) hheapP
    obtain ⟨z, prefQ, hinitQ, execPrefQ⟩ := hreachQ
    have hreachQBlk : Reachable A (cyclic M) qBlk :=
      ⟨z, prefQ ++ bsQ, hinitQ, execAppend execPrefQ execQBlk⟩
    have hremQBlk : regionAt (cyclic M) qBlk p = .remainder :=
      (congrArg (cyclic M).region ((qProcOut p hp).2.trans (hagree.1 p hp).2.symm)).trans
        (hidleH p)
    obtain ⟨j, bsPeer, uPeer, hjp, execPeer, hnoP, hcritJ⟩ :=
      steps.peer hreachQBlk hremQBlk
    obtain ⟨v, execReplay, hagreeUV, hframeV⟩ :=
      replay_exec_on hagreeBlk execPeer hnoP
    have hreachV : Reachable A (cyclic M) v :=
      ⟨z, prefQ ++ (as ++ (bsT ++ bsPeer)), hinitQ,
        execAppend execPrefQ (execAppend execP (execAppend execTBlk execReplay))⟩
    have hcritVp : regionAt (cyclic M) v p = .critical := by
      have hp1 : v.2 p = tBlk.2 p := (hframeV p (fun h => h rfl)).2
      have hp2 : tBlk.2 p = tP.2 p := (tProcOut p hp).2
      exact (congrArg (cyclic M).region (hp1.trans hp2)).trans hcritP
    have hcritVj : regionAt (cyclic M) v j = .critical := by
      have hj : uPeer.2 j = v.2 j := (hagreeUV.1 j hjp).2
      exact (congrArg (cyclic M).region hj.symm).trans hcritJ
    exact hjp (steps.mutex v hreachV p j hcritVp hcritVj).symm
  obtain ⟨pref, q', next, i, x, op, execPref, hsub, hcovPref, hmemOp, hkind, hnx, hstep⟩ :=
    split_first_uncovered_write rw execP hhas
  have hip : i = p := hsoloP ⟨i, .access x op⟩ hmemOp
  subst i
  exact ⟨pref, q', x, ⟨op, hkind, next, hstep⟩, execPref,
    fun a ha => hsoloP a (hsub a ha),
    exec_heap_eq_outside rw execPref hcovPref, hnx⟩

/-- In a cover state with an idle view for an outside process, that process
can reach its first poised write to an uncovered register. -/
theorem exists_poised_outside_cover {A : Machine M} (hn : 2 ≤ n)
    (sol : Solves A) (rw : ReadWrite A)
    {k : Nat} (hk : k ≤ n) {q shadow : Config (cyclic M)}
    (hreachQ : Reachable A (cyclic M) q)
    (hreachH : Reachable A (cyclic M) shadow)
    (hidleH : Idle (cyclic M) shadow)
    (hagree : AgreeOn (cyclic M) (fun m => k ≤ m.val) shadow q)
    (c : PrefixCover A rw k q)
    (p : Fin n) (hp : k ≤ p.val) :
    ∃ (pref : List (Label M)) (q' : Config (cyclic M)) (x : M.Var)
      (_pw : PoisedWrite A rw q' p x),
      Execution (closed A (cyclic M)) q pref q' ∧
      (∀ a ∈ pref, a.1 = p) ∧
      (∀ y, ¬ c.covered y → q'.1.heap y = q.1.heap y) ∧
      ¬ c.covered x :=
  exists_poised_outside_cover_of_steps (coveringSteps_of_solves hn sol) rw
    hk hreachQ hreachH hidleH hagree c p hp

/-! #### Paired covering induction and multi-writer space bound -/

private theorem exists_lt_eq_of_card_lt [Fintype M.Var]
    (f : Fin (Fintype.card M.Var + 1) → M.Var) :
    ∃ a b : Fin (Fintype.card M.Var + 1), a.val < b.val ∧ f a = f b := by
  have hnotinj : ¬ Function.Injective f := by
    intro hinj
    have hle := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hle
    exact Nat.not_succ_le_self _ hle
  have hne : ∃ a b, f a = f b ∧ a ≠ b := by
    by_contra h
    apply hnotinj
    intro a b hab
    by_contra hne
    exact h ⟨a, b, hab, hne⟩
  obtain ⟨a, b, hab, hne⟩ := hne
  rcases Nat.lt_or_ge a.val b.val with hlt | hge
  · exact ⟨a, b, hlt, hab⟩
  · rcases Nat.lt_or_eq_of_le hge with hgt | heq
    · exact ⟨b, a, hgt, hab.symm⟩
    · exact False.elim (hne (Fin.ext heq.symm))

/-- Two executions of the same process prefix, one reaching a cover and the
other reaching an idle state with the same view for every outside process. -/
def PairedCover (A : Machine M) (rw : ReadWrite A) (k : Nat)
    (s : Config (cyclic M)) : Prop :=
  ∃ (asQ asH : List (Label M)) (q shadow : Config (cyclic M)),
    Execution (closed A (cyclic M)) s asQ q ∧
    (∀ a ∈ asQ, a.1.val < k) ∧
    Execution (closed A (cyclic M)) s asH shadow ∧
    (∀ a ∈ asH, a.1.val < k) ∧
    Idle (cyclic M) shadow ∧
    AgreeOn (cyclic M) (fun m => k ≤ m.val) shadow q ∧
    Nonempty (PrefixCover A rw k q)

private structure Stage (A : Machine M) (rw : ReadWrite A) (k : Nat) (p : Fin n) where
  start : Config (cyclic M)
  startReach : Reachable A (cyclic M) start
  startIdle : Idle (cyclic M) start
  asQ : List (Label M)
  q : Config (cyclic M)
  execQ : Execution (closed A (cyclic M)) start asQ q
  actorsQ : ∀ a ∈ asQ, a.1.val < k
  asH : List (Label M)
  shadow : Config (cyclic M)
  execH : Execution (closed A (cyclic M)) start asH shadow
  actorsH : ∀ a ∈ asH, a.1.val < k
  idleH : Idle (cyclic M) shadow
  agreeHQ : AgreeOn (cyclic M) (fun m => k ≤ m.val) shadow q
  cover : PrefixCover A rw k q
  prefP : List (Label M)
  qPoised : Config (cyclic M)
  execP : Execution (closed A (cyclic M)) q prefP qPoised
  soloP : ∀ a ∈ prefP, a.1 = p
  heapP : ∀ y, ¬ cover.covered y → qPoised.1.heap y = q.1.heap y
  cellP : M.Var
  notCovP : ¬ cover.covered cellP
  poisedP : PoisedWrite A rw qPoised p cellP
  asBlk : List (Label M)
  qBlk : Config (cyclic M)
  execBlk : Execution (closed A (cyclic M)) q asBlk qBlk
  actorsBlk : ∀ a ∈ asBlk, a.1.val < k
  blkProcCov : ∀ (i : Fin n) (hi : i.val < k),
    qBlk.1.proc i = (cover.poised i hi).next.1.proc i ∧
    qBlk.2 i = (cover.poised i hi).next.2 i
  blkProcOut : ∀ (j : Fin n), k ≤ j.val →
    qBlk.1.proc j = q.1.proc j ∧ qBlk.2 j = q.2 j
  blkHeapCov : ∀ (i : Fin n) (hi : i.val < k),
    qBlk.1.heap (cover.cell i hi) = (cover.poised i hi).next.1.heap (cover.cell i hi)
  blkHeapOut : ∀ y, ¬ cover.covered y → qBlk.1.heap y = q.1.heap y
  asDrain : List (Label M)
  nextStart : Config (cyclic M)
  execDrain : Execution (closed A (cyclic M)) qBlk asDrain nextStart
  actorsDrain : ∀ a ∈ asDrain, a.1.val < k
  nextReach : Reachable A (cyclic M) nextStart
  nextIdle : Idle (cyclic M) nextStart

theorem covering_induction_of_steps [Fintype M.Var] {A : Machine M}
    (steps : CoveringSteps A) (rw : ReadWrite A) :
    ∀ (k : Nat), k ≤ n →
    ∀ {s : Config (cyclic M)},
      Reachable A (cyclic M) s →
      Idle (cyclic M) s →
      PairedCover A rw k s := by
  intro k
  induction k with
  | zero =>
    intro _ s _ hidle
    refine ⟨[], [], s, s, .nil s, (fun _ h => by cases h),
      .nil s, (fun _ h => by cases h), hidle, ⟨fun _ _ => ⟨rfl, rfl⟩, rfl⟩, ⟨?_⟩⟩
    exact
      { cell := fun _ hi => False.elim (Nat.not_lt_zero _ hi)
        inj := fun hi _ _ => False.elim (Nat.not_lt_zero _ hi)
        poised := fun _ hi => False.elim (Nat.not_lt_zero _ hi) }
  | succ k ih =>
    intro hkSucc s hreachS hidleS
    have hkLt : k < n := hkSucc
    have hkLe : k ≤ n := Nat.le_of_lt hkLt
    let p : Fin n := ⟨k, hkLt⟩
    have ihK : ∀ {u : Config (cyclic M)},
        Reachable A (cyclic M) u → Idle (cyclic M) u → PairedCover A rw k u :=
      fun hru hiu => ih hkLe hru hiu
    have hmkStage : ∀ (u : Config (cyclic M)),
        Reachable A (cyclic M) u → Idle (cyclic M) u →
        ∃ st : Stage A rw k p, st.start = u := by
      intro u hru hiu
      obtain ⟨asQ, asH, q, shadow, execQ, actorsQ, execH, actorsH, idleH, agreeHQ, ⟨cov⟩⟩ :=
        ihK hru hiu
      obtain ⟨z, prefU, hinitU, execPrefU⟩ := hru
      have hreachQ : Reachable A (cyclic M) q :=
        ⟨z, prefU ++ asQ, hinitU, execAppend execPrefU execQ⟩
      have hreachH : Reachable A (cyclic M) shadow :=
        ⟨z, prefU ++ asH, hinitU, execAppend execPrefU execH⟩
      obtain ⟨prefP, qPoised, cellP, pwP, execP, soloP, heapP, notCovP⟩ :=
        exists_poised_outside_cover_of_steps steps rw hkLe hreachQ hreachH idleH agreeHQ cov p
          (Nat.le_refl k)
      obtain ⟨asBlk, qBlk, execBlk, actorsBlk, blkProcCov, blkProcOut, blkHeapCov, blkHeapOut'⟩ :=
        replay_prefix_block rw hkLe cov k (Nat.le_refl k) (u := q) (fun _ _ => ⟨rfl, rfl⟩)
      have blkHeapOut : ∀ y, ¬ cov.covered y → qBlk.1.heap y = q.1.heap y :=
        fun y hnc => blkHeapOut' y (fun i hi eq => hnc ⟨i, hi, eq⟩)
      have hreachQBlk : Reachable A (cyclic M) qBlk :=
        ⟨z, (prefU ++ asQ) ++ asBlk, hinitU,
          execAppend (execAppend execPrefU execQ) execBlk⟩
      obtain ⟨asDrain, nextStart, execDrain, nextIdle, actorsDrainRaw⟩ :=
        steps.drain hreachQBlk
      have actorsDrain : ∀ a ∈ asDrain, a.1.val < k := by
        intro a ha
        by_contra hge
        have hle : k ≤ a.1.val := Nat.le_of_not_lt hge
        have hrem : regionAt (cyclic M) qBlk a.1 = .remainder :=
          (congrArg (cyclic M).region
            ((blkProcOut a.1 hle).2.trans (agreeHQ.1 a.1 hle).2.symm)).trans
            (idleH a.1)
        exact actorsDrainRaw a ha hrem
      have nextReach : Reachable A (cyclic M) nextStart :=
        ⟨z, ((prefU ++ asQ) ++ asBlk) ++ asDrain, hinitU,
          execAppend (execAppend (execAppend execPrefU execQ) execBlk) execDrain⟩
      exact ⟨{
        start := u
        startReach := ⟨z, prefU, hinitU, execPrefU⟩
        startIdle := hiu
        asQ := asQ
        q := q
        execQ := execQ
        actorsQ := actorsQ
        asH := asH
        shadow := shadow
        execH := execH
        actorsH := actorsH
        idleH := idleH
        agreeHQ := agreeHQ
        cover := cov
        prefP := prefP
        qPoised := qPoised
        execP := execP
        soloP := soloP
        heapP := heapP
        cellP := cellP
        notCovP := notCovP
        poisedP := pwP
        asBlk := asBlk
        qBlk := qBlk
        execBlk := execBlk
        actorsBlk := actorsBlk
        blkProcCov := blkProcCov
        blkProcOut := blkProcOut
        blkHeapCov := blkHeapCov
        blkHeapOut := blkHeapOut
        asDrain := asDrain
        nextStart := nextStart
        execDrain := execDrain
        actorsDrain := actorsDrain
        nextReach := nextReach
        nextIdle := nextIdle
      }, rfl⟩
    let st0 : Stage A rw k p := Classical.choose (hmkStage s hreachS hidleS)
    have hst0 : st0.start = s := Classical.choose_spec (hmkStage s hreachS hidleS)
    let advance : Stage A rw k p → Stage A rw k p :=
      fun st => Classical.choose (hmkStage st.nextStart st.nextReach st.nextIdle)
    have hadv : ∀ st, (advance st).start = st.nextStart :=
      fun st => Classical.choose_spec (hmkStage st.nextStart st.nextReach st.nextIdle)
    let chain : Nat → Stage A rw k p := fun r => Nat.rec st0 (fun _ prev => advance prev) r
    have hchainStart : ∀ r : Nat,
        ∃ as, Execution (closed A (cyclic M)) s as (chain r).start ∧
          ∀ a ∈ as, a.1.val < k := by
      intro r
      induction r with
      | zero =>
        refine ⟨[], ?_, fun _ h => by cases h⟩
        change Execution (closed A (cyclic M)) s [] st0.start
        rw [hst0]
        exact .nil s
      | succ r ihr =>
        obtain ⟨as₀, exec₀, act₀⟩ := ihr
        have hstep : Execution (closed A (cyclic M)) (chain r).start
            (((chain r).asQ ++ (chain r).asBlk) ++ (chain r).asDrain)
            (chain (r + 1)).start := by
          have h := execAppend (execAppend (chain r).execQ (chain r).execBlk) (chain r).execDrain
          have heq : (chain (r + 1)).start = (chain r).nextStart := hadv (chain r)
          rw [heq]
          exact h
        refine ⟨as₀ ++ (((chain r).asQ ++ (chain r).asBlk) ++ (chain r).asDrain),
          execAppend exec₀ hstep, ?_⟩
        intro a ha
        cases List.mem_append.mp ha with
        | inl h => exact act₀ a h
        | inr h =>
          cases List.mem_append.mp h with
          | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl h2 => exact (chain r).actorsQ a h2
            | inr h2 => exact (chain r).actorsBlk a h2
          | inr h1 => exact (chain r).actorsDrain a h1
    have hchainMid : ∀ (r d : Nat),
        ∃ as, Execution (closed A (cyclic M)) (chain r).qBlk as (chain (r + 1 + d)).start ∧
          ∀ a ∈ as, a.1.val < k := by
      intro r d
      induction d with
      | zero =>
        refine ⟨(chain r).asDrain, ?_, (chain r).actorsDrain⟩
        have heq : (chain (r + 1 + 0)).start = (chain r).nextStart := hadv (chain r)
        rw [heq]
        exact (chain r).execDrain
      | succ d ihd =>
        obtain ⟨as₀, exec₀, act₀⟩ := ihd
        let m := r + 1 + d
        have hstep : Execution (closed A (cyclic M)) (chain m).start
            (((chain m).asQ ++ (chain m).asBlk) ++ (chain m).asDrain)
            (chain (r + 1 + (d + 1))).start := by
          have h := execAppend (execAppend (chain m).execQ (chain m).execBlk) (chain m).execDrain
          have heq : (chain (r + 1 + (d + 1))).start = (chain m).nextStart := hadv (chain m)
          rw [heq]
          exact h
        refine ⟨as₀ ++ (((chain m).asQ ++ (chain m).asBlk) ++ (chain m).asDrain),
          execAppend exec₀ hstep, ?_⟩
        intro a ha
        cases List.mem_append.mp ha with
        | inl h => exact act₀ a h
        | inr h =>
          cases List.mem_append.mp h with
          | inl h1 =>
            cases List.mem_append.mp h1 with
            | inl h2 => exact (chain m).actorsQ a h2
            | inr h2 => exact (chain m).actorsBlk a h2
          | inr h1 => exact (chain m).actorsDrain a h1
    obtain ⟨aIdx, bIdx, hab, hcellEq⟩ :=
      exists_lt_eq_of_card_lt (fun r : Fin (Fintype.card M.Var + 1) => (chain r.val).cellP)
    let stA := chain aIdx.val
    let stB := chain bIdx.val
    have hcellEq' : stA.cellP = stB.cellP := hcellEq
    obtain ⟨asToAStart, execToAStart, actToAStart⟩ := hchainStart aIdx.val
    obtain ⟨asToBStart, execToBStart, actToBStart⟩ := hchainStart bIdx.val
    have hbd : aIdx.val + 1 + (bIdx.val - (aIdx.val + 1)) = bIdx.val :=
      Nat.add_sub_of_le hab
    obtain ⟨asMidStart, execMidStart', actMidStart⟩ :=
      hchainMid aIdx.val (bIdx.val - (aIdx.val + 1))
    have execMidStart : Execution (closed A (cyclic M)) stA.qBlk asMidStart stB.start := by
      rw [hbd] at execMidStart'
      exact execMidStart'
    have execMid : Execution (closed A (cyclic M)) stA.qBlk (asMidStart ++ stB.asQ) stB.q :=
      execAppend execMidStart stB.execQ
    have actMid : ∀ a ∈ asMidStart ++ stB.asQ, a.1.val < k := by
      intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact actMidStart a h
      | inr h => exact stB.actorsQ a h
    have hpoisedFrame : ∀ (j : Fin n), j ≠ p →
        stA.qPoised.1.proc j = stA.q.1.proc j ∧ stA.qPoised.2 j = stA.q.2 j := by
      intro j hjp
      exact exec_frame_other stA.execP (fun a ha eq => hjp ((stA.soloP a ha).symm.trans eq).symm)
    have hpoisedLocal : ∀ (i : Fin n), i.val < k →
        stA.qPoised.1.proc i = stA.q.1.proc i ∧ stA.qPoised.2 i = stA.q.2 i := by
      intro i hi
      exact hpoisedFrame i (fun eq => Nat.ne_of_lt hi (congrArg Fin.val eq))
    obtain ⟨asBlkU, uBlk, execBlkU, actBlkU, uProcCov, uProcOut, uHeapCov, uHeapOut'⟩ :=
      replay_prefix_block rw hkLe stA.cover k (Nat.le_refl k) (u := stA.qPoised) hpoisedLocal
    have hagreeBlk : AgreeOn (cyclic M) (· ≠ p) stA.qBlk uBlk := by
      refine ⟨?_, ?_⟩
      · intro j hjp
        by_cases hjk : j.val < k
        · have h1 := stA.blkProcCov j hjk
          have h2 := uProcCov j hjk
          exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
        · have hge : k ≤ j.val := Nat.le_of_not_lt hjk
          have h1 := stA.blkProcOut j hge
          have h2 := uProcOut j hge
          have h3 := hpoisedFrame j hjp
          exact ⟨h1.1.trans (h3.1.symm.trans h2.1.symm),
            h1.2.trans (h3.2.symm.trans h2.2.symm)⟩
      · funext y
        by_cases hcov : stA.cover.covered y
        · obtain ⟨i, hi, rfl⟩ := hcov
          exact (stA.blkHeapCov i hi).trans (uHeapCov i hi).symm
        · have h1 := stA.blkHeapOut y hcov
          have h2 := uHeapOut' y (fun i hi eq => hcov ⟨i, hi, eq⟩)
          have h3 := stA.heapP y hcov
          exact h1.trans (h3.symm.trans h2.symm)
    have actMidNeP : ∀ a ∈ asMidStart ++ stB.asQ, a.1 ≠ p :=
      fun a ha eq => Nat.ne_of_lt (actMid a ha) (congrArg Fin.val eq)
    obtain ⟨qFinal, execMidU, hagreeFinal, hframePFinal⟩ :=
      replay_exec_on hagreeBlk execMid actMidNeP
    have hpFinal : qFinal.1.proc p = stA.qPoised.1.proc p ∧
        qFinal.2 p = stA.qPoised.2 p := by
      have h1 := hframePFinal p (fun h => h rfl)
      have h2 := uProcOut p (Nat.le_refl k)
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    let cellFinal : (i : Fin n) → i.val < k + 1 → M.Var :=
      fun i _ => if h : i.val < k then stB.cover.cell i h else stB.cellP
    have covFinal : PrefixCover A rw (k + 1) qFinal :=
      { cell := cellFinal
        inj := by
          intro i j hi hj heq
          dsimp only [cellFinal] at heq
          by_cases hik : i.val < k <;> by_cases hjk : j.val < k
          · rw [dite_eq_left hik, dite_eq_left hjk] at heq
            exact stB.cover.inj hik hjk heq
          · rw [dite_eq_left hik, dite_eq_right hjk] at heq
            exact False.elim (stB.notCovP ⟨i, hik, heq⟩)
          · rw [dite_eq_right hik, dite_eq_left hjk] at heq
            exact False.elim (stB.notCovP ⟨j, hjk, heq.symm⟩)
          · have hiEq : i.val = k :=
              Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik)
            have hjEq : j.val = k :=
              Nat.le_antisymm (Nat.le_of_lt_succ hj) (Nat.le_of_not_lt hjk)
            exact Fin.ext (hiEq.trans hjEq.symm)
        poised := fun i hi => by
          dsimp only [cellFinal]
          by_cases hik : i.val < k
          · rw [dite_eq_left hik]
            have hne : i ≠ p := fun eq => Nat.ne_of_lt hik (congrArg Fin.val eq)
            have hagr := hagreeFinal.1 i hne
            exact (stB.cover.poised i hik).transport hagr.1.symm hagr.2.symm
          · rw [dite_eq_right hik]
            have hiEq : i = p :=
              Fin.ext (Nat.le_antisymm (Nat.le_of_lt_succ hi) (Nat.le_of_not_lt hik))
            rw [hiEq, ← hcellEq']
            exact stA.poisedP.transport hpFinal.1 hpFinal.2 }
    let asQFinal : List (Label M) :=
      (((asToAStart ++ stA.asQ) ++ stA.prefP) ++ asBlkU) ++ (asMidStart ++ stB.asQ)
    have execQFinal : Execution (closed A (cyclic M)) s asQFinal qFinal :=
      execAppend
        (execAppend
          (execAppend
            (execAppend execToAStart stA.execQ)
            stA.execP)
          execBlkU)
        execMidU
    have actQFinal : ∀ a ∈ asQFinal, a.1.val < k + 1 := by
      intro a ha
      cases List.mem_append.mp ha with
      | inr h => exact Nat.lt_succ_of_lt (actMid a h)
      | inl h1 =>
        cases List.mem_append.mp h1 with
        | inr h => exact Nat.lt_succ_of_lt (actBlkU a h)
        | inl h2 =>
          cases List.mem_append.mp h2 with
          | inr h =>
            rw [stA.soloP a h]
            exact Nat.lt_succ_self k
          | inl h3 =>
            cases List.mem_append.mp h3 with
            | inl h => exact Nat.lt_succ_of_lt (actToAStart a h)
            | inr h => exact Nat.lt_succ_of_lt (stA.actorsQ a h)
    let asHFinal : List (Label M) := asToBStart ++ stB.asH
    have execHFinal : Execution (closed A (cyclic M)) s asHFinal stB.shadow :=
      execAppend execToBStart stB.execH
    have actHFinal : ∀ a ∈ asHFinal, a.1.val < k + 1 := by
      intro a ha
      cases List.mem_append.mp ha with
      | inl h => exact Nat.lt_succ_of_lt (actToBStart a h)
      | inr h => exact Nat.lt_succ_of_lt (stB.actorsH a h)
    have hagreeShadowFinal : AgreeOn (cyclic M) (fun m => k + 1 ≤ m.val) stB.shadow qFinal := by
      refine ⟨?_, stB.agreeHQ.2.trans hagreeFinal.2⟩
      intro m hm
      have hmk : k ≤ m.val := Nat.le_of_succ_le hm
      have hmp : m ≠ p := fun eq =>
        Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hm) (congrArg Fin.val eq).symm
      have h1 := stB.agreeHQ.1 m hmk
      have h2 := hagreeFinal.1 m hmp
      exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    exact ⟨asQFinal, asHFinal, qFinal, stB.shadow, execQFinal, actQFinal,
      execHFinal, actHFinal, stB.idleH, hagreeShadowFinal, ⟨covFinal⟩⟩

/-- From any reachable idle state, the first `k` processes can cover distinct
registers while leaving outsiders with the view of a reachable idle state. -/
theorem covering_induction [Fintype M.Var] (hn : 2 ≤ n) {A : Machine M}
    (sol : Solves A) (rw : ReadWrite A) :
    ∀ (k : Nat), k ≤ n →
    ∀ {s : Config (cyclic M)},
      Reachable A (cyclic M) s →
      Idle (cyclic M) s →
      PairedCover A rw k s :=
  covering_induction_of_steps (coveringSteps_of_solves hn sol) rw

/-- The covering construction injects the processes into the registers. -/
theorem multi_writer_register_count_of_steps [Fintype M.Var]
    (A : Machine M) (steps : CoveringSteps A) (rw : ReadWrite A) :
    n ≤ Fintype.card M.Var := by
  obtain ⟨s₀, hs₀⟩ := (closed A (cyclic M)).initialized
  have hreach₀ : Reachable A (cyclic M) s₀ := ⟨s₀, [], hs₀, .nil s₀⟩
  have hidle₀ : Idle (cyclic M) s₀ := fun j => hs₀.2 j
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨cov⟩⟩ :=
    covering_induction_of_steps steps rw n (Nat.le_refl n) hreach₀ hidle₀
  let reg : Fin n → M.Var := fun i => cov.cell i i.isLt
  have hinj : Function.Injective reg := fun i j hij => cov.inj i.isLt j.isLt hij
  calc
    n = Fintype.card (Fin n) := (Fintype.card_fin n).symm
    _ ≤ Fintype.card M.Var := Fintype.card_le_of_injective reg hinj

/-- Lynch §10.8 / Burns–Lynch (1993) multi-writer register lower bound:
any mutual exclusion algorithm for `n ≥ 2` processes using atomic multi-writer
read/write registers requires at least `n` shared registers. -/
theorem multi_writer_register_count [Fintype M.Var] (hn : 2 ≤ n)
    (A : Machine M) (sol : Solves A) (rw : ReadWrite A) :
    n ≤ Fintype.card M.Var :=
  multi_writer_register_count_of_steps A (coveringSteps_of_solves hn sol) rw

end DistributedAlgorithms.MutualExclusion.RegisterCount
