import Mathlib.Data.List.Nodup
import DistributedAlgorithms.SharedMemory.WeaklySynchronousCover
import DistributedAlgorithms.SharedMemory.FlattenActorBlocks

/-!
# Operational Refinement: Single-Writer Atomic Snapshots to Weakly Synchronous Blocks

This module formalizes the operational refinement from a deterministic single-writer
atomic-snapshot program on `Fin n` to a deterministic protocol in the Saks–Zaharoglou
weakly synchronous block model (`WeaklySynchronous.Protocol`), supporting Lynch
Theorem 12.13 (and the Saks–Zaharoglou §§2.2–2.3 reduction).

## Overview of the Translation and Read Visibility

Each actor `i : Fin n` executes one of four local operations (`Op`):
* `Op.put val next`: writes `val` to its own snapshot slot `i` and moves to `next`.
* `Op.read cont`: atomically reads the complete owner-slot snapshot `Fin n → Shared`
  and moves to `cont snapshot`.
* `Op.decide val next`: publishes decision `val` tagged with owner `i` and moves to `next`.
* `Op.noop`: performs no state, memory, or decision change.

In `toWeaklySynchronous P`, every active actor appends one tagged `Entry (Option Shared) V`
to its own public record on each active round:
* `put val _` appends `.msg (some val)`,
* `read _` and `noop` append `.msg none`,
* `decide val _` appends `.decide val`.

On the transition sub-phase, `put`, `decide`, and `noop` update their private state
independently of the public record, while `read cont` decodes each owner's slot by
folding that owner's append-only record from first entry to last with `P.initMemory`
as fallback, ignoring `.msg none` and `.decide _` entries.

## Why Within-Block Read Visibility Is Valid and What Is Preserved

Given an aligned starting pair `(cs, cw)` and a nonempty block `B`, we linearize `B`
into a `Nodup` actor list `linearizeBlock P cw.state B` consisting of:
1. `writerOrder P cw.state B`: all actors `i ∈ B.actors` whose start-of-block operation
   is `Op.put`, in strictly increasing actor order.
2. `nonWriterOrder P cw.state B`: all remaining actors in `B.actors` (`read`, `decide`,
   `noop`), in strictly increasing actor order.

* **Writer phase:** distinct owners write to disjoint private states and disjoint memory
  slots (`snapshotStep_comm_writers`), emit no decisions, and leave every non-writer's
  private state untouched. After all active writers execute, the snapshot memory equals
  `decodeMemory P.initMemory (writePhase (toWeaklySynchronous P) cw B)` — the exact
  post-write decoded public record.
* **Non-writer phase:** `read`, `decide`, and `noop` never mutate shared memory. Thus
  every `read` in `B` observes the exact post-write snapshot, matching the simultaneous
  post-write scan in `WeaklySynchronous.step`.
* **Preserved invariants (`Aligned`):** equality of all per-actor private states,
  equality of snapshot memory with decoded public memory, and equality of per-owner
  emitted decision lists (hence exact equivalence of decision occurrences
  `EmittedDecision.mk i v ∈ cs.decisions ↔ hasDecided cw.record i v`), with no
  `DecidableEq` assumption on `Shared` or `V`.
-/

namespace DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous

open ReadWriteWaitFree (Schedule Cofinal)
open WeaklySynchronous (Block BlockSchedule activeActors Entry Record
  publishedDecisions hasDecided Protocol Config writePhase)

universe u v w x

/-! ## Pointwise Update Helper -/

section SetAt

variable {n : Nat}

/-- Pointwise update of a function on `Fin n` at index `i`. -/
def setAt {α : Type u} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

@[simp] theorem setAt_self {α : Type u} (f : Fin n → α) (i : Fin n) (a : α) :
    setAt f i a i = a := by
  simp [setAt]

@[simp] theorem setAt_ne {α : Type u} (f : Fin n → α) {i j : Fin n} (h : j ≠ i) (a : α) :
    setAt f i a j = f j := by
  simp [setAt, h]

theorem setAt_same {α : Type u} (f : Fin n → α) (i : Fin n) :
    setAt f i (f i) = f := by
  funext j
  by_cases h : j = i
  · subst h
    simp
  · simp [h]

theorem setAt_comm {α : Type u} (f : Fin n → α) {i j : Fin n} (h : i ≠ j) (a b : α) :
    setAt (setAt f i a) j b = setAt (setAt f j b) i a := by
  funext k
  by_cases hki : k = i
  · subst hki
    simp [h]
  · by_cases hkj : k = j
    · subst hkj
      simp [h.symm]
    · simp [hki, hkj]

end SetAt

/-! ## Single-Writer Atomic-Snapshot Programs and Execution -/

/-- Local operation requested by an actor in a deterministic single-writer
atomic-snapshot program. -/
inductive Op (n : Nat) (Local : Type u) (Shared : Type v) (V : Type w) where
  | put (val : Shared) (next : Local)
  | read (cont : (Fin n → Shared) → Local)
  | decide (val : V) (next : Local)
  | noop

/-- A deterministic single-writer atomic-snapshot program for `n` actors. -/
structure SnapshotProgram (n : Nat) (Input : Type x) (Local : Type u)
    (Shared : Type v) (V : Type w) where
  initState : Fin n → Input → Local
  initMemory : Fin n → Shared
  op : Fin n → Local → Op n Local Shared V

/-- A decision emitted during a snapshot execution, tagged with its deciding actor.
Does not require `DecidableEq V`. -/
@[ext]
structure EmittedDecision (n : Nat) (V : Type w) where
  actor : Fin n
  value : V

/-- Configuration of a single-writer atomic-snapshot execution: per-actor local states,
single-writer shared memory, and the list of emitted decisions with owners. -/
structure SnapshotConfig (n : Nat) (Local : Type u) (Shared : Type v) (V : Type w) where
  state : Fin n → Local
  memory : Fin n → Shared
  decisions : List (EmittedDecision n V)

section SnapshotExecution

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

/-- Initial snapshot configuration for input vector `inputs`. -/
def SnapshotConfig.init (P : SnapshotProgram n Input Local Shared V)
    (inputs : Fin n → Input) : SnapshotConfig n Local Shared V where
  state := fun i => P.initState i (inputs i)
  memory := P.initMemory
  decisions := []

/-- Execute one ordinary actor step by actor `i` in snapshot program `P`. -/
def snapshotStep (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (i : Fin n) :
    SnapshotConfig n Local Shared V :=
  match P.op i (c.state i) with
  | .put val next =>
      { state := setAt c.state i next
        memory := setAt c.memory i val
        decisions := c.decisions }
  | .read cont =>
      { state := setAt c.state i (cont c.memory)
        memory := c.memory
        decisions := c.decisions }
  | .decide val next =>
      { state := setAt c.state i next
        memory := c.memory
        decisions := c.decisions ++ [⟨i, val⟩] }
  | .noop =>
      c

/-- Finite list runner for an ordinary sequence of actor steps. -/
def snapshotRun (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) :
    List (Fin n) → SnapshotConfig n Local Shared V
  | [] => c
  | i :: σ => snapshotRun P (snapshotStep P c i) σ

@[simp] theorem snapshotRun_nil (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) :
    snapshotRun P c [] = c := rfl

@[simp] theorem snapshotRun_cons (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (i : Fin n) (σ : List (Fin n)) :
    snapshotRun P c (i :: σ) = snapshotRun P (snapshotStep P c i) σ := rfl

theorem snapshotRun_append (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (σ₁ σ₂ : List (Fin n)) :
    snapshotRun P c (σ₁ ++ σ₂) = snapshotRun P (snapshotRun P c σ₁) σ₂ := by
  induction σ₁ generalizing c with
  | nil => rfl
  | cons i σ₁ ih => exact ih (snapshotStep P c i)

/-- The sequence of decision values emitted by owner `i` in a list of emitted decisions. -/
def ownerDecisions (ds : List (EmittedDecision n V)) (i : Fin n) : List V :=
  ds.filterMap fun d => if d.actor = i then some d.value else none

@[simp] theorem ownerDecisions_nil (i : Fin n) :
    ownerDecisions ([] : List (EmittedDecision n V)) i = [] := rfl

@[simp] theorem ownerDecisions_append (ds₁ ds₂ : List (EmittedDecision n V)) (i : Fin n) :
    ownerDecisions (ds₁ ++ ds₂) i = ownerDecisions ds₁ i ++ ownerDecisions ds₂ i := by
  simp only [ownerDecisions, List.filterMap_append]

theorem ownerDecisions_singleton (d : EmittedDecision n V) (i : Fin n) :
    ownerDecisions [d] i = if d.actor = i then [d.value] else [] := by
  unfold ownerDecisions
  by_cases h : d.actor = i
  · simp [h]
  · simp [h]

theorem mem_ownerDecisions_iff (ds : List (EmittedDecision n V)) (i : Fin n) (v : V) :
    v ∈ ownerDecisions ds i ↔ EmittedDecision.mk i v ∈ ds := by
  unfold ownerDecisions
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, val⟩, hd, hsome⟩
    dsimp at hsome
    by_cases heq : a = i
    · rw [ite_eq_left heq] at hsome
      cases hsome
      subst heq
      exact hd
    · rw [ite_eq_right heq] at hsome
      cases hsome
  · intro hmem
    refine ⟨⟨i, v⟩, hmem, ?_⟩
    simp

theorem snapshotStep_decisions_prefix (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (i : Fin n) :
    List.IsPrefix c.decisions (snapshotStep P c i).decisions := by
  unfold snapshotStep
  cases P.op i (c.state i) with
  | put _ _ => exact ⟨[], List.append_nil _⟩
  | read _ => exact ⟨[], List.append_nil _⟩
  | decide val _ => exact ⟨[⟨i, val⟩], rfl⟩
  | noop => exact ⟨[], List.append_nil _⟩

theorem snapshotRun_decisions_prefix (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (σ : List (Fin n)) :
    List.IsPrefix c.decisions (snapshotRun P c σ).decisions := by
  induction σ generalizing c with
  | nil => exact ⟨[], List.append_nil _⟩
  | cons i σ ih =>
      rcases snapshotStep_decisions_prefix P c i with ⟨t₁, ht₁⟩
      rcases ih (snapshotStep P c i) with ⟨t₂, ht₂⟩
      exact ⟨t₁ ++ t₂, by rw [← List.append_assoc, ht₁, ht₂, snapshotRun_cons]⟩

theorem snapshotRun_mem_decisions_of_mem (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (σ : List (Fin n))
    {d : EmittedDecision n V} (hd : d ∈ c.decisions) :
    d ∈ (snapshotRun P c σ).decisions := by
  rcases snapshotRun_decisions_prefix P c σ with ⟨t, ht⟩
  rw [← ht]
  exact List.mem_append.2 (Or.inl hd)

end SnapshotExecution

/-! ## Decoding Append-Only Public Records and Translation to `WeaklySynchronous.Protocol` -/

section Translation

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

/-- Single-entry decoding step for an owner's append-only public log.
Only `.msg (some val)` entries (written by `Op.put`) update the owner's snapshot slot;
`.msg none` (from `read`/`noop`) and `.decide _` entries leave memory unchanged. -/
def decodeEntry (cur : Shared) : Entry (Option Shared) V → Shared
  | .msg (some val) => val
  | .msg none => cur
  | .decide _ => cur

/-- Decode an owner's snapshot slot by folding its public record from first to last,
falling back to `init` when no `put` has occurred. -/
def decodeOwner (init : Shared) (entries : List (Entry (Option Shared) V)) : Shared :=
  entries.foldl decodeEntry init

/-- Decode the full shared snapshot memory from a weakly synchronous public record. -/
def decodeMemory (initMemory : Fin n → Shared)
    (r : Record n (Option Shared) V) : Fin n → Shared :=
  fun i => decodeOwner (initMemory i) (r i)

@[simp] theorem decodeOwner_nil (init : Shared) :
    decodeOwner init ([] : List (Entry (Option Shared) V)) = init := rfl

theorem decodeOwner_append (init : Shared)
    (xs ys : List (Entry (Option Shared) V)) :
    decodeOwner init (xs ++ ys) = decodeOwner (decodeOwner init xs) ys := by
  simp only [decodeOwner, List.foldl_append]

theorem decodeOwner_append_singleton (init : Shared)
    (xs : List (Entry (Option Shared) V)) (e : Entry (Option Shared) V) :
    decodeOwner init (xs ++ [e]) = decodeEntry (decodeOwner init xs) e := by
  rw [decodeOwner_append]
  rfl

@[simp] theorem decodeOwner_append_msg_some (init : Shared)
    (xs : List (Entry (Option Shared) V)) (val : Shared) :
    decodeOwner init (xs ++ [Entry.msg (some val)]) = val := by
  rw [decodeOwner_append_singleton]
  rfl

@[simp] theorem decodeOwner_append_msg_none (init : Shared)
    (xs : List (Entry (Option Shared) V)) :
    decodeOwner init (xs ++ [Entry.msg none]) = decodeOwner init xs := by
  rw [decodeOwner_append_singleton]
  rfl

@[simp] theorem decodeOwner_append_decide (init : Shared)
    (xs : List (Entry (Option Shared) V)) (d : V) :
    decodeOwner init (xs ++ [Entry.decide d]) = decodeOwner init xs := by
  rw [decodeOwner_append_singleton]
  rfl

/-- Translate a deterministic single-writer atomic-snapshot program into a deterministic
protocol in the weakly synchronous block model. -/
def toWeaklySynchronous (P : SnapshotProgram n Input Local Shared V) :
    Protocol n Local (Option Shared) V where
  write i s :=
    match P.op i s with
    | .put val _ => .msg (some val)
    | .read _ => .msg none
    | .decide val _ => .decide val
    | .noop => .msg none
  transition i s r' :=
    match P.op i s with
    | .put _ next => next
    | .read cont => cont (decodeMemory P.initMemory r')
    | .decide _ next => next
    | .noop => s

theorem mem_publishedDecisions_iff {Msg : Type v} {Dec : Type w}
    (r : Record n Msg Dec) (i : Fin n) (d : Dec) :
    d ∈ publishedDecisions r i ↔ hasDecided r i d := by
  unfold publishedDecisions hasDecided
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, hsome⟩
    cases e with
    | msg _ => cases hsome
    | decide d' =>
        dsimp [Entry.toDecision?] at hsome
        cases hsome
        exact he
  · intro hmem
    exact ⟨Entry.decide d, hmem, rfl⟩

theorem publishedDecisions_step_of_mem {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∈ B.actors) :
    publishedDecisions (WeaklySynchronous.step P c B).record i =
      publishedDecisions c.record i ++ [P.write i (c.state i)].filterMap Entry.toDecision? := by
  unfold publishedDecisions
  rw [WeaklySynchronous.step_record_of_mem P c B hi, List.filterMap_append]

theorem publishedDecisions_step_of_not_mem {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (B : Block n) {i : Fin n} (hi : i ∉ B.actors) :
    publishedDecisions (WeaklySynchronous.step P c B).record i =
      publishedDecisions c.record i := by
  unfold publishedDecisions
  rw [WeaklySynchronous.step_record_of_not_mem P c B hi]

theorem ws_run_append {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c : Config n Local Msg Dec)
    (σ₁ σ₂ : BlockSchedule n) :
    WeaklySynchronous.run P c (σ₁ ++ σ₂) =
      WeaklySynchronous.run P (WeaklySynchronous.run P c σ₁) σ₂ := by
  induction σ₁ generalizing c with
  | nil => rfl
  | cons B σ₁ ih => exact ih (WeaklySynchronous.step P c B)

/-- Alignment invariant between a snapshot configuration and a weakly synchronous
configuration: identical per-actor local states, identical shared memory (via
`decodeMemory`), and identical per-owner emitted decision lists. -/
structure Aligned (P : SnapshotProgram n Input Local Shared V)
    (cs : SnapshotConfig n Local Shared V)
    (cw : Config n Local (Option Shared) V) : Prop where
  state_eq : cs.state = cw.state
  memory_eq : cs.memory = decodeMemory P.initMemory cw.record
  decisions_eq : ∀ i : Fin n, ownerDecisions cs.decisions i = publishedDecisions cw.record i

theorem aligned_init (P : SnapshotProgram n Input Local Shared V)
    (inputs : Fin n → Input) :
    Aligned P
      (SnapshotConfig.init P inputs)
      (Config.init (fun i => P.initState i (inputs i))) where
  state_eq := rfl
  memory_eq := by
    funext i
    rfl
  decisions_eq := fun _ => rfl

theorem Aligned.hasDecided_iff {P : SnapshotProgram n Input Local Shared V}
    {cs : SnapshotConfig n Local Shared V}
    {cw : Config n Local (Option Shared) V}
    (h : Aligned P cs cw) (i : Fin n) (v : V) :
    EmittedDecision.mk i v ∈ cs.decisions ↔ hasDecided cw.record i v := by
  rw [← mem_ownerDecisions_iff, h.decisions_eq i, mem_publishedDecisions_iff]

end Translation

/-! ## Ordered Actor Lists and Block Linearization -/

section OrderedLinearization

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

private theorem pairwise_imp {α : Type u} {R S : α → α → Prop}
    (h : ∀ {a b}, R a b → S a b) {l : List α} (hl : l.Pairwise R) :
    l.Pairwise S := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | cons ha _ ih => exact List.Pairwise.cons (fun b hb => h (ha b hb)) ih

private theorem pairwise_append_singleton {α : Type u} {R : α → α → Prop}
    {l : List α} {x : α} (hl : l.Pairwise R) (hx : ∀ a ∈ l, R a x) :
    (l ++ [x]).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil
  | cons a t ih =>
      cases hl with
      | cons ha ht =>
          refine List.Pairwise.cons ?_ (ih ht (fun b hb => hx b (List.Mem.tail a hb)))
          intro b hb
          rcases List.mem_append.mp hb with hbt | hbx
          · exact ha b hbt
          · cases hbx with
            | head => exact hx a (List.Mem.head t)
            | tail _ h => cases h

private theorem pairwise_filter {α : Type u} {R : α → α → Prop}
    (p : α → Bool) {l : List α} (hl : l.Pairwise R) :
    (l.filter p).Pairwise R := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
      cases hl with
      | cons ha ht =>
          cases hp : p a with
          | false =>
              have hfilt : (a :: t).filter p = t.filter p := by simp [hp]
              rw [hfilt]
              exact ih ht
          | true =>
              have hfilt : (a :: t).filter p = a :: t.filter p := by simp [hp]
              rw [hfilt]
              refine List.Pairwise.cons ?_ (ih ht)
              intro b hb
              exact ha b (List.mem_filter.mp hb).1

private theorem nodup_append {α : Type u} {l₁ l₂ : List α}
    (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) (hd : ∀ x ∈ l₁, x ∉ l₂) :
    (l₁ ++ l₂).Nodup := by
  induction l₁ with
  | nil => exact h₂
  | cons a t ih =>
      cases h₁ with
      | cons ha ht =>
          refine List.Pairwise.cons ?_ (ih ht (fun x hx => hd x (List.Mem.tail a hx)))
          intro b hb
          rcases List.mem_append.mp hb with hbt | hb₂
          · exact ha b hbt
          · intro hab
            exact hd a (List.Mem.head t) (hab ▸ hb₂)

private theorem pairwise_lt_ofFn {m : Nat} (f : Fin m → Fin n)
    (hf : ∀ i j : Fin m, i < j → f i < f j) :
    (List.ofFn f).Pairwise (· < ·) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
      rw [List.ofFn_succ_last]
      refine pairwise_append_singleton ?_ ?_
      · exact ih (fun i => f i.castSucc) (fun i j hij => hf i.castSucc j.castSucc hij)
      · intro a ha
        obtain ⟨k, hk, hka⟩ := List.mem_iff_getElem.mp ha
        have hkm : k < m := by rwa [List.length_ofFn] at hk
        rw [List.getElem_ofFn] at hka
        rw [← hka]
        exact hf (Fin.castSucc ⟨k, hkm⟩) (Fin.last m) hkm

private theorem count_eq_one_of_nodup_mem {l : List (Fin n)} {i : Fin n}
    (hnd : l.Nodup) (hm : i ∈ l) : l.count i = 1 :=
  Nat.le_antisymm (List.nodup_iff_count_le_one.mp hnd i)
    (List.count_pos_iff.mpr hm)

/-- All actors `0, 1, ..., n - 1` in strictly increasing order. -/
def allActors (n : Nat) : List (Fin n) :=
  List.ofFn id

theorem mem_allActors (i : Fin n) : i ∈ allActors n := by
  rw [allActors, List.mem_iff_getElem]
  refine ⟨i.val, ?_, ?_⟩
  · rw [List.length_ofFn]
    exact i.isLt
  · rw [List.getElem_ofFn]
    rfl

theorem pairwise_lt_allActors (n : Nat) : (allActors n).Pairwise (· < ·) :=
  pairwise_lt_ofFn id (fun _ _ h => h)

/-- List the elements of a finite actor set `S` in strictly increasing order. -/
def orderedActors (S : Finset (Fin n)) : List (Fin n) :=
  (allActors n).filter (fun i => decide (i ∈ S))

theorem mem_orderedActors {S : Finset (Fin n)} {i : Fin n} :
    i ∈ orderedActors S ↔ i ∈ S := by
  rw [orderedActors, List.mem_filter]
  constructor
  · intro h
    exact of_decide_eq_true h.2
  · intro hi
    exact ⟨mem_allActors i, decide_eq_true hi⟩

theorem pairwise_lt_orderedActors (S : Finset (Fin n)) :
    (orderedActors S).Pairwise (· < ·) :=
  pairwise_filter _ (pairwise_lt_allActors n)

theorem nodup_orderedActors (S : Finset (Fin n)) :
    (orderedActors S).Nodup :=
  (pairwise_lt_orderedActors S).imp (fun hlt => ne_of_lt hlt)

/-- Whether a local operation is a shared-memory write (`Op.put`). -/
def Op.isPut : Op n Local Shared V → Bool
  | .put _ _ => true
  | .read _ => false
  | .decide _ _ => false
  | .noop => false

/-- Whether actor `i` in state vector `s` performs a shared-memory write (`Op.put`). -/
def isWriter (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (i : Fin n) : Bool :=
  (P.op i (s i)).isPut

/-- Partition of `B.actors`: actors whose start-of-block operation is `Op.put`. -/
def blockWriters (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) : Finset (Fin n) :=
  B.actors.filter (fun i => isWriter P s i = true)

/-- Partition of `B.actors`: actors whose start-of-block operation is not `Op.put`. -/
def blockNonWriters (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) : Finset (Fin n) :=
  B.actors.filter (fun i => isWriter P s i = false)

/-- Active writers of `B` in strictly increasing actor order. -/
def writerOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) : List (Fin n) :=
  orderedActors (blockWriters P s B)

/-- Active non-writers of `B` in strictly increasing actor order. -/
def nonWriterOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) : List (Fin n) :=
  orderedActors (blockNonWriters P s B)

/-- Linearization of a weakly synchronous round block `B` from start-of-block states `s`:
all active writers in increasing actor order, followed by all other active actors in
increasing actor order. -/
def linearizeBlock (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) : List (Fin n) :=
  writerOrder P s B ++ nonWriterOrder P s B

theorem mem_writerOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) (i : Fin n) :
    i ∈ writerOrder P s B ↔ i ∈ B.actors ∧ isWriter P s i = true := by
  rw [writerOrder, mem_orderedActors, blockWriters, Finset.mem_filter]

theorem mem_nonWriterOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) (i : Fin n) :
    i ∈ nonWriterOrder P s B ↔ i ∈ B.actors ∧ isWriter P s i = false := by
  rw [nonWriterOrder, mem_orderedActors, blockNonWriters, Finset.mem_filter]

theorem pairwise_lt_writerOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    (writerOrder P s B).Pairwise (· < ·) :=
  pairwise_lt_orderedActors (blockWriters P s B)

theorem pairwise_lt_nonWriterOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    (nonWriterOrder P s B).Pairwise (· < ·) :=
  pairwise_lt_orderedActors (blockNonWriters P s B)

theorem nodup_writerOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    (writerOrder P s B).Nodup :=
  nodup_orderedActors (blockWriters P s B)

theorem nodup_nonWriterOrder (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    (nonWriterOrder P s B).Nodup :=
  nodup_orderedActors (blockNonWriters P s B)

theorem mem_linearizeBlock (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) (i : Fin n) :
    i ∈ linearizeBlock P s B ↔ i ∈ B.actors := by
  rw [linearizeBlock, List.mem_append, mem_writerOrder, mem_nonWriterOrder]
  cases isWriter P s i <;> simp

theorem nodup_linearizeBlock (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    (linearizeBlock P s B).Nodup := by
  refine nodup_append (nodup_writerOrder P s B) (nodup_nonWriterOrder P s B) ?_
  intro x hxW hxNW
  have h1 : isWriter P s x = true := ((mem_writerOrder P s B x).1 hxW).2
  have h2 : isWriter P s x = false := ((mem_nonWriterOrder P s B x).1 hxNW).2
  rw [h1] at h2
  cases h2

theorem count_linearizeBlock (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) (i : Fin n) :
    (linearizeBlock P s B).count i = if i ∈ B.actors then 1 else 0 := by
  by_cases hi : i ∈ B.actors
  · rw [ite_eq_left hi]
    exact count_eq_one_of_nodup_mem (nodup_linearizeBlock P s B)
      ((mem_linearizeBlock P s B i).2 hi)
  · rw [ite_eq_right hi]
    exact List.count_eq_zero.mpr (fun hm => hi ((mem_linearizeBlock P s B i).1 hm))

theorem linearizeBlock_ne_nil (P : SnapshotProgram n Input Local Shared V)
    (s : Fin n → Local) (B : Block n) :
    linearizeBlock P s B ≠ [] := by
  intro h
  rcases B.nonempty with ⟨i, hi⟩
  have hm : i ∈ linearizeBlock P s B := (mem_linearizeBlock P s B i).2 hi
  rw [h] at hm
  cases hm

end OrderedLinearization

/-! ## Finite Core: Writer Phase, Non-Writer Phase, and Single-Block Refinement -/

section SingleBlockRefinement

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

/-- Distinct owner `put` steps commute because they update disjoint private states and
disjoint single-writer memory slots, and neither emits a decision. -/
theorem snapshotStep_comm_writers
    (P : SnapshotProgram n Input Local Shared V)
    {c : SnapshotConfig n Local Shared V}
    {i j : Fin n} (hij : i ≠ j)
    (hi : isWriter P c.state i = true) (hj : isWriter P c.state j = true) :
    snapshotStep P (snapshotStep P c i) j = snapshotStep P (snapshotStep P c j) i := by
  cases hopi : P.op i (c.state i) with
  | read _ => simp [isWriter, Op.isPut, hopi] at hi
  | decide _ _ => simp [isWriter, Op.isPut, hopi] at hi
  | noop => simp [isWriter, Op.isPut, hopi] at hi
  | put vi ni =>
      cases hopj : P.op j (c.state j) with
      | read _ => simp [isWriter, Op.isPut, hopj] at hj
      | decide _ _ => simp [isWriter, Op.isPut, hopj] at hj
      | noop => simp [isWriter, Op.isPut, hopj] at hj
      | put vj nj =>
          have hji : j ≠ i := Ne.symm hij
          simp only [snapshotStep, hopi, hopj, setAt_ne _ hji, setAt_ne _ hij]
          congr 1
          · exact setAt_comm c.state hij ni nj
          · exact setAt_comm c.memory hij vi vj

/-- Post-step local state of an actor performing a `put` (identity otherwise). -/
def writerNextState (P : SnapshotProgram n Input Local Shared V)
    (i : Fin n) (s : Local) : Local :=
  match P.op i s with
  | .put _ next => next
  | _ => s

/-- Post-step memory slot value of an actor performing a `put` (identity otherwise). -/
def writerNextMem (P : SnapshotProgram n Input Local Shared V)
    (i : Fin n) (s : Local) (m : Shared) : Shared :=
  match P.op i s with
  | .put val _ => val
  | _ => m

/-- Post-step local state of a non-writer reading snapshot `m` (or deciding/idling). -/
def nonWriterNextState (P : SnapshotProgram n Input Local Shared V)
    (i : Fin n) (s : Local) (m : Fin n → Shared) : Local :=
  match P.op i s with
  | .read cont => cont m
  | .decide _ next => next
  | _ => s

/-- Decision list (empty or singleton) emitted by a non-writer actor. -/
def nonWriterDecision (P : SnapshotProgram n Input Local Shared V)
    (i : Fin n) (s : Local) : List V :=
  match P.op i s with
  | .decide val _ => [val]
  | _ => []

/-- Phase 1 (writer phase): running any duplicate-free list `ws` of writers updates
exactly the private states and memory slots of actors in `ws` according to their
start-of-phase operations, leaves all other actors untouched, and emits no decisions. -/
theorem snapshotRun_writers
    (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (ws : List (Fin n))
    (hnd : ws.Nodup) (hw : ∀ j ∈ ws, isWriter P c.state j = true) :
    (snapshotRun P c ws).decisions = c.decisions ∧
    (∀ i : Fin n, (snapshotRun P c ws).state i =
      if i ∈ ws then writerNextState P i (c.state i) else c.state i) ∧
    (∀ i : Fin n, (snapshotRun P c ws).memory i =
      if i ∈ ws then writerNextMem P i (c.state i) (c.memory i) else c.memory i) := by
  induction ws generalizing c with
  | nil =>
      refine ⟨rfl, fun _ => ?_, fun _ => ?_⟩ <;> simp
  | cons j ws' ih =>
      cases hnd with
      | cons hj hnd' =>
          have hj_not : j ∉ ws' := fun hm => hj j hm rfl
          have hjw : isWriter P c.state j = true := hw j (List.Mem.head ws')
          have hput : ∃ val next, P.op j (c.state j) = .put val next := by
            cases hop : P.op j (c.state j) with
            | put val next => exact ⟨val, next, rfl⟩
            | read _ => simp [isWriter, Op.isPut, hop] at hjw
            | decide _ _ => simp [isWriter, Op.isPut, hop] at hjw
            | noop => simp [isWriter, Op.isPut, hop] at hjw
          rcases hput with ⟨val, next, hop⟩
          let c' := snapshotStep P c j
          have hc'_state : c'.state = setAt c.state j next := by
            simp [c', snapshotStep, hop]
          have hc'_mem : c'.memory = setAt c.memory j val := by
            simp [c', snapshotStep, hop]
          have hc'_dec : c'.decisions = c.decisions := by
            simp [c', snapshotStep, hop]
          have hw' : ∀ k ∈ ws', isWriter P c'.state k = true := by
            intro k hk
            have hkj : k ≠ j := (hj k hk).symm
            rw [isWriter, hc'_state, setAt_ne _ hkj]
            exact hw k (List.Mem.tail j hk)
          have hrec := ih c' hnd' hw'
          refine ⟨?_, ?_, ?_⟩
          · rw [snapshotRun_cons]
            exact hrec.1.trans hc'_dec
          · intro i
            rw [snapshotRun_cons]
            have hst := hrec.2.1 i
            change (snapshotRun P c' ws').state i = _
            rw [hst]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_right hj_not, hc'_state, setAt_self, ite_eq_left (show i ∈ i :: ws' from by simp)]
              simp [writerNextState, hop]
            · by_cases hiw : i ∈ ws'
              · rw [ite_eq_left hiw, ite_eq_left (show i ∈ j :: ws' from List.mem_cons_of_mem j hiw), hc'_state, setAt_ne _ hij]
              · have hnot : i ∉ j :: ws' := by simp [hij, hiw]
                rw [ite_eq_right hiw, ite_eq_right hnot, hc'_state, setAt_ne _ hij]
          · intro i
            rw [snapshotRun_cons]
            have hmem := hrec.2.2 i
            change (snapshotRun P c' ws').memory i = _
            rw [hmem]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_right hj_not, hc'_mem, setAt_self, ite_eq_left (show i ∈ i :: ws' from by simp)]
              simp [writerNextMem, hop]
            · by_cases hiw : i ∈ ws'
              · rw [ite_eq_left hiw, ite_eq_left (show i ∈ j :: ws' from List.mem_cons_of_mem j hiw),
                  hc'_state, setAt_ne _ hij, hc'_mem, setAt_ne _ hij]
              · have hnot : i ∉ j :: ws' := by simp [hij, hiw]
                rw [ite_eq_right hiw, ite_eq_right hnot, hc'_mem, setAt_ne _ hij]

/-- Phase 2 (non-writer phase): running any duplicate-free list `nws` of non-writers
leaves shared memory completely unchanged — so every `read` in `nws` observes the exact
same snapshot `c.memory` — updates each actor in `nws` using that snapshot, and appends
each actor's decision (if any) to its per-owner decision list. -/
theorem snapshotRun_nonWriters
    (P : SnapshotProgram n Input Local Shared V)
    (c : SnapshotConfig n Local Shared V) (nws : List (Fin n))
    (hnd : nws.Nodup) (hnw : ∀ j ∈ nws, isWriter P c.state j = false) :
    (snapshotRun P c nws).memory = c.memory ∧
    (∀ i : Fin n, (snapshotRun P c nws).state i =
      if i ∈ nws then nonWriterNextState P i (c.state i) c.memory else c.state i) ∧
    (∀ i : Fin n, ownerDecisions (snapshotRun P c nws).decisions i =
      ownerDecisions c.decisions i ++
        if i ∈ nws then nonWriterDecision P i (c.state i) else []) := by
  induction nws generalizing c with
  | nil =>
      refine ⟨rfl, fun _ => ?_, fun _ => ?_⟩ <;> simp
  | cons j nws' ih =>
      cases hnd with
      | cons hj hnd' =>
          have hj_not : j ∉ nws' := fun hm => hj j hm rfl
          have hjnw : isWriter P c.state j = false := hnw j (List.Mem.head nws')
          let c' := snapshotStep P c j
          have hc'_mem : c'.memory = c.memory := by
            cases hop : P.op j (c.state j) with
            | put _ _ => simp [isWriter, Op.isPut, hop] at hjnw
            | read _ => simp [c', snapshotStep, hop]
            | decide _ _ => simp [c', snapshotStep, hop]
            | noop => simp [c', snapshotStep, hop]
          have hc'_state : c'.state =
              setAt c.state j (nonWriterNextState P j (c.state j) c.memory) := by
            cases hop : P.op j (c.state j) with
            | put _ _ => simp [isWriter, Op.isPut, hop] at hjnw
            | read _ => simp [c', snapshotStep, nonWriterNextState, hop]
            | decide _ _ => simp [c', snapshotStep, nonWriterNextState, hop]
            | noop => simp [c', snapshotStep, nonWriterNextState, hop, setAt_same]
          have hc'_dec : ∀ i : Fin n,
              ownerDecisions c'.decisions i =
                ownerDecisions c.decisions i ++
                  if i = j then nonWriterDecision P j (c.state j) else [] := by
            cases hop : P.op j (c.state j) with
            | put _ _ => simp [isWriter, Op.isPut, hop] at hjnw
            | read _ =>
                intro i
                simp [c', snapshotStep, nonWriterDecision, hop]
            | decide val next =>
                intro i
                simp only [c', snapshotStep, hop, ownerDecisions_append,
                  ownerDecisions_singleton, nonWriterDecision]
                by_cases hij : i = j
                · subst hij
                  simp
                · have hji : j ≠ i := Ne.symm hij
                  simp [hij, hji]
            | noop =>
                intro i
                simp [c', snapshotStep, nonWriterDecision, hop]
          have hnw' : ∀ k ∈ nws', isWriter P c'.state k = false := by
            intro k hk
            have hkj : k ≠ j := (hj k hk).symm
            rw [isWriter, hc'_state, setAt_ne _ hkj]
            exact hnw k (List.Mem.tail j hk)
          have hrec := ih c' hnd' hnw'
          refine ⟨?_, ?_, ?_⟩
          · rw [snapshotRun_cons]
            exact hrec.1.trans hc'_mem
          · intro i
            rw [snapshotRun_cons]
            have hst := hrec.2.1 i
            change (snapshotRun P c' nws').state i = _
            rw [hst, hc'_mem]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_right hj_not, hc'_state, setAt_self, ite_eq_left (show i ∈ i :: nws' from by simp)]
            · by_cases hin : i ∈ nws'
              · rw [ite_eq_left hin, ite_eq_left (show i ∈ j :: nws' from List.mem_cons_of_mem j hin), hc'_state, setAt_ne _ hij]
              · have hnot : i ∉ j :: nws' := by simp [hij, hin]
                rw [ite_eq_right hin, ite_eq_right hnot, hc'_state, setAt_ne _ hij]
          · intro i
            rw [snapshotRun_cons]
            have hdec := hrec.2.2 i
            change ownerDecisions (snapshotRun P c' nws').decisions i = _
            rw [hdec, hc'_dec i]
            by_cases hij : i = j
            · subst hij
              rw [ite_eq_left rfl, ite_eq_right hj_not, ite_eq_left (show i ∈ i :: nws' from by simp), List.append_nil]
            · rw [ite_eq_right hij, List.append_nil]
              by_cases hin : i ∈ nws'
              · rw [ite_eq_left hin, ite_eq_left (show i ∈ j :: nws' from List.mem_cons_of_mem j hin), hc'_state, setAt_ne _ hij]
              · have hnot : i ∉ j :: nws' := by simp [hij, hin]
                rw [ite_eq_right hin, ite_eq_right hnot]

/-- Post-write decoded memory after `writePhase (toWeaklySynchronous P) cw B`:
only active writers in `B` change their decoded slot; active non-writers (`read`,
`decide`, `noop`) and inactive actors leave their decoded slot unchanged. -/
theorem decodeMemory_writePhase
    (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (B : Block n) (i : Fin n) :
    decodeMemory P.initMemory (writePhase (toWeaklySynchronous P) cw B) i =
      if i ∈ writerOrder P cw.state B then
        writerNextMem P i (cw.state i) (decodeMemory P.initMemory cw.record i)
      else
        decodeMemory P.initMemory cw.record i := by
  by_cases hiB : i ∈ B.actors
  · have hr : writePhase (toWeaklySynchronous P) cw B i =
        cw.record i ++ [(toWeaklySynchronous P).write i (cw.state i)] := by
      simp [writePhase, hiB]
    unfold decodeMemory
    rw [hr, decodeOwner_append_singleton]
    cases hop : P.op i (cw.state i) with
    | put val next =>
        have hiw : i ∈ writerOrder P cw.state B :=
          (mem_writerOrder P cw.state B i).2 ⟨hiB, by simp [isWriter, Op.isPut, hop]⟩
        rw [ite_eq_left hiw]
        simp [toWeaklySynchronous, decodeEntry, writerNextMem, hop]
    | read cont =>
        have hniw : i ∉ writerOrder P cw.state B := by
          rw [mem_writerOrder]
          simp [isWriter, Op.isPut, hop]
        rw [ite_eq_right hniw]
        simp [toWeaklySynchronous, decodeEntry, hop]
    | decide val next =>
        have hniw : i ∉ writerOrder P cw.state B := by
          rw [mem_writerOrder]
          simp [isWriter, Op.isPut, hop]
        rw [ite_eq_right hniw]
        simp [toWeaklySynchronous, decodeEntry, hop]
    | noop =>
        have hniw : i ∉ writerOrder P cw.state B := by
          rw [mem_writerOrder]
          simp [isWriter, Op.isPut, hop]
        rw [ite_eq_right hniw]
        simp [toWeaklySynchronous, decodeEntry, hop]
  · have hr : writePhase (toWeaklySynchronous P) cw B i = cw.record i := by
      simp [writePhase, hiB]
    have hniw : i ∉ writerOrder P cw.state B := fun hm =>
      hiB ((mem_writerOrder P cw.state B i).1 hm).1
    rw [ite_eq_right hniw]
    unfold decodeMemory
    rw [hr]

/-- Single-block operational refinement: starting from any aligned pair `(cs, cw)`,
executing `linearizeBlock P cw.state B` in the snapshot model produces a configuration
aligned with `WeaklySynchronous.step (toWeaklySynchronous P) cw B`. -/
theorem aligned_step_linearizeBlock
    (P : SnapshotProgram n Input Local Shared V)
    {cs : SnapshotConfig n Local Shared V}
    {cw : Config n Local (Option Shared) V}
    (h : Aligned P cs cw) (B : Block n) :
    Aligned P
      (snapshotRun P cs (linearizeBlock P cw.state B))
      (WeaklySynchronous.step (toWeaklySynchronous P) cw B) := by
  let W := writerOrder P cw.state B
  let NW := nonWriterOrder P cw.state B
  let c₁ := snapshotRun P cs W
  let c₂ := snapshotRun P c₁ NW
  let r' := writePhase (toWeaklySynchronous P) cw B
  have hW_nd : W.Nodup := nodup_writerOrder P cw.state B
  have hW_wr : ∀ j ∈ W, isWriter P cs.state j = true := by
    intro j hj
    rw [h.state_eq]
    exact ((mem_writerOrder P cw.state B j).1 hj).2
  have h1 := snapshotRun_writers P cs W hW_nd hW_wr
  have hc₁_dec : c₁.decisions = cs.decisions := h1.1
  have hc₁_st : ∀ i : Fin n, c₁.state i =
      if i ∈ W then writerNextState P i (cs.state i) else cs.state i := h1.2.1
  have hc₁_mem : ∀ i : Fin n, c₁.memory i =
      if i ∈ W then writerNextMem P i (cs.state i) (cs.memory i) else cs.memory i := h1.2.2
  have hc₁_mem_eq : c₁.memory = decodeMemory P.initMemory r' := by
    funext i
    rw [hc₁_mem i, h.state_eq, h.memory_eq, decodeMemory_writePhase P cw B i]
  have hNW_nd : NW.Nodup := nodup_nonWriterOrder P cw.state B
  have hNW_disj : ∀ j ∈ NW, j ∉ W := by
    intro j hjNW hjW
    have htw := ((mem_writerOrder P cw.state B j).1 hjW).2
    have htnw := ((mem_nonWriterOrder P cw.state B j).1 hjNW).2
    rw [htw] at htnw
    cases htnw
  have hNW_nw : ∀ j ∈ NW, isWriter P c₁.state j = false := by
    intro j hj
    rw [isWriter, hc₁_st j, ite_eq_right (hNW_disj j hj), h.state_eq]
    exact ((mem_nonWriterOrder P cw.state B j).1 hj).2
  have h2 := snapshotRun_nonWriters P c₁ NW hNW_nd hNW_nw
  have hc₂_mem : c₂.memory = c₁.memory := h2.1
  have hc₂_st : ∀ i : Fin n, c₂.state i =
      if i ∈ NW then nonWriterNextState P i (c₁.state i) c₁.memory else c₁.state i := h2.2.1
  have hc₂_dec : ∀ i : Fin n, ownerDecisions c₂.decisions i =
      ownerDecisions c₁.decisions i ++
        if i ∈ NW then nonWriterDecision P i (c₁.state i) else [] := h2.2.2
  have hrun_eq : snapshotRun P cs (linearizeBlock P cw.state B) = c₂ :=
    snapshotRun_append P cs W NW
  rw [hrun_eq]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [hc₂_st i, hc₁_mem_eq]
    by_cases hiB : i ∈ B.actors
    · rw [WeaklySynchronous.step_state_of_mem (toWeaklySynchronous P) cw B hiB]
      cases hw : isWriter P cw.state i with
      | true =>
          have hiW : i ∈ W := (mem_writerOrder P cw.state B i).2 ⟨hiB, hw⟩
          have hniNW : i ∉ NW := fun hm => hNW_disj i hm hiW
          rw [ite_eq_right hniNW, hc₁_st i, ite_eq_left hiW, h.state_eq]
          cases hop : P.op i (cw.state i) with
          | put val next => simp [writerNextState, toWeaklySynchronous, hop]
          | read _ => simp [isWriter, Op.isPut, hop] at hw
          | decide _ _ => simp [isWriter, Op.isPut, hop] at hw
          | noop => simp [isWriter, Op.isPut, hop] at hw
      | false =>
          have hiNW : i ∈ NW := (mem_nonWriterOrder P cw.state B i).2 ⟨hiB, hw⟩
          have hniW : i ∉ W := hNW_disj i hiNW
          rw [ite_eq_left hiNW, hc₁_st i, ite_eq_right hniW, h.state_eq]
          cases hop : P.op i (cw.state i) with
          | put _ _ => simp [isWriter, Op.isPut, hop] at hw
          | read cont => simp [nonWriterNextState, toWeaklySynchronous, hop, r']
          | decide val next => simp [nonWriterNextState, toWeaklySynchronous, hop]
          | noop => simp [nonWriterNextState, toWeaklySynchronous, hop]
    · rw [WeaklySynchronous.step_state_of_not_mem (toWeaklySynchronous P) cw B hiB]
      have hniW : i ∉ W := fun hm => hiB ((mem_writerOrder P cw.state B i).1 hm).1
      have hniNW : i ∉ NW := fun hm => hiB ((mem_nonWriterOrder P cw.state B i).1 hm).1
      rw [ite_eq_right hniNW, hc₁_st i, ite_eq_right hniW, h.state_eq]
  · rw [hc₂_mem, hc₁_mem_eq, WeaklySynchronous.step_record]
  · intro i
    rw [hc₂_dec i, hc₁_dec, h.decisions_eq i]
    by_cases hiB : i ∈ B.actors
    · rw [publishedDecisions_step_of_mem (toWeaklySynchronous P) cw B hiB]
      congr 1
      cases hw : isWriter P cw.state i with
      | true =>
          have hiW : i ∈ W := (mem_writerOrder P cw.state B i).2 ⟨hiB, hw⟩
          have hniNW : i ∉ NW := fun hm => hNW_disj i hm hiW
          rw [ite_eq_right hniNW]
          cases hop : P.op i (cw.state i) with
          | put val next => simp [toWeaklySynchronous, Entry.toDecision?, hop]
          | read _ => simp [isWriter, Op.isPut, hop] at hw
          | decide _ _ => simp [isWriter, Op.isPut, hop] at hw
          | noop => simp [isWriter, Op.isPut, hop] at hw
      | false =>
          have hiNW : i ∈ NW := (mem_nonWriterOrder P cw.state B i).2 ⟨hiB, hw⟩
          have hniW : i ∉ W := hNW_disj i hiNW
          rw [ite_eq_left hiNW, hc₁_st i, ite_eq_right hniW, h.state_eq]
          cases hop : P.op i (cw.state i) with
          | put _ _ => simp [isWriter, Op.isPut, hop] at hw
          | read cont =>
              simp [nonWriterDecision, toWeaklySynchronous, Entry.toDecision?, hop]
          | decide val next =>
              simp [nonWriterDecision, toWeaklySynchronous, Entry.toDecision?, hop]
          | noop =>
              simp [nonWriterDecision, toWeaklySynchronous, Entry.toDecision?, hop]
    · rw [publishedDecisions_step_of_not_mem (toWeaklySynchronous P) cw B hiB]
      have hniNW : i ∉ NW := fun hm => hiB ((mem_nonWriterOrder P cw.state B i).1 hm).1
      rw [ite_eq_right hniNW, List.append_nil]

end SingleBlockRefinement

/-! ## Finite Block-Schedule Correspondence -/

section FiniteBlockSchedule

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

/-- Concatenate per-block linearizations along a finite weakly synchronous block schedule. -/
def linearizeSchedule (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) : BlockSchedule n → List (Fin n)
  | [] => []
  | B :: σ =>
      linearizeBlock P cw.state B ++
        linearizeSchedule P (WeaklySynchronous.step (toWeaklySynchronous P) cw B) σ

/-- The per-block linearized actor lists along a finite weakly synchronous block schedule. -/
def linearizeScheduleBlocks (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) : BlockSchedule n → List (List (Fin n))
  | [] => []
  | B :: σ =>
      linearizeBlock P cw.state B ::
        linearizeScheduleBlocks P (WeaklySynchronous.step (toWeaklySynchronous P) cw B) σ

@[simp] theorem linearizeSchedule_nil (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) :
    linearizeSchedule P cw [] = [] := rfl

@[simp] theorem linearizeSchedule_cons (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (B : Block n) (σ : BlockSchedule n) :
    linearizeSchedule P cw (B :: σ) =
      linearizeBlock P cw.state B ++
        linearizeSchedule P (WeaklySynchronous.step (toWeaklySynchronous P) cw B) σ := rfl

@[simp] theorem linearizeSchedule_singleton (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (B : Block n) :
    linearizeSchedule P cw [B] = linearizeBlock P cw.state B :=
  List.append_nil _

theorem linearizeSchedule_append (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (σ₁ σ₂ : BlockSchedule n) :
    linearizeSchedule P cw (σ₁ ++ σ₂) =
      linearizeSchedule P cw σ₁ ++
        linearizeSchedule P (WeaklySynchronous.run (toWeaklySynchronous P) cw σ₁) σ₂ := by
  induction σ₁ generalizing cw with
  | nil => rfl
  | cons B σ₁ ih =>
      simp only [List.cons_append, linearizeSchedule_cons, WeaklySynchronous.run,
        List.append_assoc]
      rw [ih (WeaklySynchronous.step (toWeaklySynchronous P) cw B)]

@[simp] theorem linearizeScheduleBlocks_length
    (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (σ : BlockSchedule n) :
    (linearizeScheduleBlocks P cw σ).length = σ.length := by
  induction σ generalizing cw with
  | nil => rfl
  | cons B σ ih => simp [linearizeScheduleBlocks, ih]

theorem linearizeSchedule_eq_flatten
    (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (σ : BlockSchedule n) :
    linearizeSchedule P cw σ = (linearizeScheduleBlocks P cw σ).flatten := by
  induction σ generalizing cw with
  | nil => rfl
  | cons B σ ih => simp [linearizeSchedule, linearizeScheduleBlocks, ih]

/-- In every block `k` of `σ`, the `k`-th linearized actor block is duplicate-free,
contains exactly the actors of `σ[k]`, and counts each active actor once and each
inactive actor zero times. -/
theorem linearizeScheduleBlocks_getElem_spec
    (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (σ : BlockSchedule n)
    (k : Nat) (hk : k < σ.length) :
    let b := (linearizeScheduleBlocks P cw σ)[k]'(by rw [linearizeScheduleBlocks_length]; exact hk)
    b.Nodup ∧
      (∀ i : Fin n, i ∈ b ↔ i ∈ σ[k].actors) ∧
      (∀ i : Fin n, b.count i = if i ∈ σ[k].actors then 1 else 0) := by
  induction σ generalizing cw k with
  | nil => cases hk
  | cons B σ ih =>
      cases k with
      | zero =>
          dsimp only
          simp only [linearizeScheduleBlocks, List.getElem_cons_zero]
          exact ⟨nodup_linearizeBlock P cw.state B,
            mem_linearizeBlock P cw.state B,
            count_linearizeBlock P cw.state B⟩
      | succ k =>
          dsimp only
          simp only [linearizeScheduleBlocks, List.getElem_cons_succ]
          exact ih (WeaklySynchronous.step (toWeaklySynchronous P) cw B) k
            (Nat.lt_of_succ_lt_succ hk)

theorem mem_linearizeSchedule (P : SnapshotProgram n Input Local Shared V)
    (cw : Config n Local (Option Shared) V) (σ : BlockSchedule n) (i : Fin n) :
    i ∈ linearizeSchedule P cw σ ↔ i ∈ activeActors σ := by
  induction σ generalizing cw with
  | nil => simp [linearizeSchedule, activeActors]
  | cons B σ ih =>
      simp only [linearizeSchedule_cons, List.mem_append, mem_linearizeBlock,
        ih, WeaklySynchronous.activeActors_cons, Finset.mem_union]

/-- Finite block-prefix refinement: every finite weakly synchronous block schedule `σ`
starting from an aligned pair `(cs, cw)` is simulated by the concatenated ordered actor
execution `linearizeSchedule P cw σ`. -/
theorem aligned_run_linearizeSchedule
    (P : SnapshotProgram n Input Local Shared V)
    {cs : SnapshotConfig n Local Shared V}
    {cw : Config n Local (Option Shared) V}
    (h : Aligned P cs cw) (σ : BlockSchedule n) :
    Aligned P
      (snapshotRun P cs (linearizeSchedule P cw σ))
      (WeaklySynchronous.run (toWeaklySynchronous P) cw σ) := by
  induction σ generalizing cs cw with
  | nil => exact h
  | cons B σ ih =>
      rw [linearizeSchedule_cons, snapshotRun_append, WeaklySynchronous.run]
      exact ih (aligned_step_linearizeBlock P h B)

/-- Initial-configuration finite block-prefix refinement. -/
theorem aligned_run_init
    (P : SnapshotProgram n Input Local Shared V)
    (inputs : Fin n → Input) (σ : BlockSchedule n) :
    Aligned P
      (snapshotRun P (SnapshotConfig.init P inputs)
        (linearizeSchedule P (Config.init (fun i => P.initState i (inputs i))) σ))
      (WeaklySynchronous.run (toWeaklySynchronous P)
        (Config.init (fun i => P.initState i (inputs i))) σ) :=
  aligned_run_linearizeSchedule P (aligned_init P inputs) σ

/-- Exact safety/decision correspondence on every finite block schedule: an actor has
published decision `v` in the weakly synchronous run iff it emitted `⟨i, v⟩` in the
corresponding linearized snapshot execution. -/
theorem hasDecided_run_iff_linearizeSchedule
    (P : SnapshotProgram n Input Local Shared V)
    (inputs : Fin n → Input) (σ : BlockSchedule n) (i : Fin n) (v : V) :
    hasDecided
        (WeaklySynchronous.run (toWeaklySynchronous P)
          (Config.init (fun j => P.initState j (inputs j))) σ).record i v ↔
      EmittedDecision.mk i v ∈
        (snapshotRun P (SnapshotConfig.init P inputs)
          (linearizeSchedule P (Config.init (fun j => P.initState j (inputs j))) σ)).decisions :=
  ((aligned_run_init P inputs σ).hasDecided_iff i v).symm

end FiniteBlockSchedule

/-! ## Infinite Scheduled Correspondence and Wait-Free Progress Transfer -/

section InfiniteBridge

variable {n : Nat} {Input : Type x} {Local : Type u} {Shared : Type v} {V : Type w}

/-- An infinite weakly synchronous block schedule: one nonempty round block per round. -/
abbrev InfBlockSchedule (n : Nat) := Nat → Block n

/-- The finite prefix consisting of the first `r` blocks of an infinite block schedule. -/
def infBlockPrefix (β : InfBlockSchedule n) : Nat → BlockSchedule n
  | 0 => []
  | r + 1 => infBlockPrefix β r ++ [β r]

/-- Weakly synchronous configuration reached after executing the first `r` blocks of `β`. -/
def infConfig {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c₀ : Config n Local Msg Dec)
    (β : InfBlockSchedule n) (r : Nat) : Config n Local Msg Dec :=
  WeaklySynchronous.run P c₀ (infBlockPrefix β r)

@[simp] theorem infConfig_zero {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c₀ : Config n Local Msg Dec)
    (β : InfBlockSchedule n) :
    infConfig P c₀ β 0 = c₀ := rfl

theorem infConfig_succ {Msg : Type v} {Dec : Type w}
    (P : Protocol n Local Msg Dec) (c₀ : Config n Local Msg Dec)
    (β : InfBlockSchedule n) (r : Nat) :
    infConfig P c₀ β (r + 1) = WeaklySynchronous.step P (infConfig P c₀ β r) (β r) := by
  unfold infConfig
  rw [infBlockPrefix, ws_run_append]
  rfl

/-- The linearized actor list for round `r` of infinite block schedule `β`. -/
def infLinearizedBlock (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    List (Fin n) :=
  linearizeBlock P (infConfig (toWeaklySynchronous P) cw₀ β r).state (β r)

theorem infLinearizedBlock_ne_nil (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    infLinearizedBlock P cw₀ β r ≠ [] :=
  linearizeBlock_ne_nil P _ (β r)

theorem mem_infLinearizedBlock (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n)
    (r : Nat) (i : Fin n) :
    i ∈ infLinearizedBlock P cw₀ β r ↔ i ∈ (β r).actors :=
  mem_linearizeBlock P _ (β r) i

theorem nodup_infLinearizedBlock (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    (infLinearizedBlock P cw₀ β r).Nodup :=
  nodup_linearizeBlock P _ (β r)

theorem count_infLinearizedBlock (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n)
    (r : Nat) (i : Fin n) :
    (infLinearizedBlock P cw₀ β r).count i = if i ∈ (β r).actors then 1 else 0 :=
  count_linearizeBlock P _ (β r) i

/-- Flatten an infinite weakly synchronous block schedule `β` into an ordinary infinite
actor schedule via `flattenActorBlocks`. -/
noncomputable def flattenBlockSchedule (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) : Schedule n :=
  flattenActorBlocks (infLinearizedBlock P cw₀ β) (infLinearizedBlock_ne_nil P cw₀ β)

/-- Step index in `flattenBlockSchedule P cw₀ β` corresponding to the boundary after
round `r`. -/
def blockBoundary (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) : Nat :=
  IOA.Word.blockOffset (infLinearizedBlock P cw₀ β) r

private theorem schedule_take_add (σ : Schedule n) (a k : Nat) :
    Schedule.take σ (a + k) =
      Schedule.take σ a ++ List.ofFn (fun j : Fin k => σ (a + j.val)) := by
  induction k with
  | zero =>
      change Schedule.take σ a = Schedule.take σ a ++ []
      exact (List.append_nil _).symm
  | succ k ih =>
      rw [Nat.add_succ, Schedule.take, ih, List.ofFn_succ_last, List.append_assoc]
      rfl

private theorem schedule_take_prefix_of_le (σ : Schedule n) {k₁ k₂ : Nat} (h : k₁ ≤ k₂) :
    ∃ rest : List (Fin n), Schedule.take σ k₂ = Schedule.take σ k₁ ++ rest := by
  have hk : k₂ = k₁ + (k₂ - k₁) := by omega
  rw [hk]
  exact ⟨List.ofFn (fun j : Fin (k₂ - k₁) => σ (k₁ + j.val)),
    schedule_take_add σ k₁ (k₂ - k₁)⟩

private theorem blockOffset_zero (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) :
    IOA.Word.blockOffset blocks 0 = 0 := by
  obtain ⟨t, j, _, h0⟩ := IOA.Word.blockOffset_exists_index nonempty 0
  have hle : IOA.Word.blockOffset blocks 0 ≤ IOA.Word.blockOffset blocks t :=
    IOA.Word.blockOffset_mono blocks (Nat.zero_le t)
  omega

private theorem flattenActorBlocks_take_succ (blocks : Nat → List (Fin n))
    (nonempty : ∀ k, blocks k ≠ []) (r : Nat) :
    Schedule.take (flattenActorBlocks blocks nonempty) (IOA.Word.blockOffset blocks (r + 1)) =
      Schedule.take (flattenActorBlocks blocks nonempty) (IOA.Word.blockOffset blocks r) ++
        blocks r := by
  rw [IOA.Word.blockOffset_succ, schedule_take_add]
  congr 1
  apply List.ext_getElem
  · rw [List.length_ofFn]
  · intro j hj _
    have hj' : j < (blocks r).length := by rwa [List.length_ofFn] at hj
    rw [List.getElem_ofFn]
    exact flattenActorBlocks_at blocks nonempty r j hj'

theorem blockBoundary_zero (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) :
    blockBoundary P cw₀ β 0 = 0 :=
  blockOffset_zero (infLinearizedBlock P cw₀ β) (infLinearizedBlock_ne_nil P cw₀ β)

theorem blockBoundary_lt_succ (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    blockBoundary P cw₀ β r < blockBoundary P cw₀ β (r + 1) := by
  unfold blockBoundary
  rw [IOA.Word.blockOffset_succ]
  have hne : infLinearizedBlock P cw₀ β r ≠ [] := infLinearizedBlock_ne_nil P cw₀ β r
  cases h : infLinearizedBlock P cw₀ β r with
  | nil => exact absurd h hne
  | cons _ _ =>
      simp only [List.length_cons]
      omega

/-- Block boundary indices in the flattened actor schedule strictly increase. -/
theorem blockBoundary_strictMono (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n)
    {a b : Nat} (hab : a < b) :
    blockBoundary P cw₀ β a < blockBoundary P cw₀ β b := by
  have h1 : blockBoundary P cw₀ β a < blockBoundary P cw₀ β (a + 1) :=
    blockBoundary_lt_succ P cw₀ β a
  have h2 : blockBoundary P cw₀ β (a + 1) ≤ blockBoundary P cw₀ β b :=
    IOA.Word.blockOffset_mono (infLinearizedBlock P cw₀ β) (Nat.succ_le_of_lt hab)
  exact Nat.lt_of_lt_of_le h1 h2

theorem le_blockBoundary (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    r ≤ blockBoundary P cw₀ β r :=
  IOA.Word.le_blockOffset (infLinearizedBlock_ne_nil P cw₀ β) r

/-- Taking the flattened infinite schedule up to `blockBoundary P cw₀ β r` produces the
exact finite linearization of the first `r` blocks of `β`. -/
theorem flattenBlockSchedule_take_boundary
    (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V) (β : InfBlockSchedule n) (r : Nat) :
    Schedule.take (flattenBlockSchedule P cw₀ β) (blockBoundary P cw₀ β r) =
      linearizeSchedule P cw₀ (infBlockPrefix β r) := by
  induction r with
  | zero =>
      rw [blockBoundary_zero, infBlockPrefix, linearizeSchedule_nil]
      rfl
  | succ r ih =>
      unfold flattenBlockSchedule blockBoundary
      rw [flattenActorBlocks_take_succ]
      change Schedule.take (flattenBlockSchedule P cw₀ β) (blockBoundary P cw₀ β r) ++
          infLinearizedBlock P cw₀ β r =
        linearizeSchedule P cw₀ (infBlockPrefix β r ++ [β r])
      rw [ih, linearizeSchedule_append, linearizeSchedule_singleton]
      rfl

/-- Finite boundary alignment: at every block boundary `r`, the snapshot execution along
`flattenBlockSchedule P cw₀ β` is aligned with `infConfig (toWeaklySynchronous P) cw₀ β r`. -/
theorem aligned_infBlockPrefix
    (P : SnapshotProgram n Input Local Shared V)
    {cs₀ : SnapshotConfig n Local Shared V}
    {cw₀ : Config n Local (Option Shared) V}
    (h₀ : Aligned P cs₀ cw₀) (β : InfBlockSchedule n) (r : Nat) :
    Aligned P
      (snapshotRun P cs₀
        (Schedule.take (flattenBlockSchedule P cw₀ β) (blockBoundary P cw₀ β r)))
      (infConfig (toWeaklySynchronous P) cw₀ β r) := by
  rw [flattenBlockSchedule_take_boundary]
  exact aligned_run_linearizeSchedule P h₀ (infBlockPrefix β r)

/-- Actor `i` appears cofinally (infinitely often) in infinite block schedule `β`. -/
def BlockCofinal (β : InfBlockSchedule n) (i : Fin n) : Prop :=
  ∀ r : Nat, ∃ t ≥ r, i ∈ (β t).actors

/-- Bidirectional cofinality transfer between an infinite weakly synchronous block
schedule and its flattened ordinary actor schedule. -/
theorem cofinal_flattenBlockSchedule_iff
    (P : SnapshotProgram n Input Local Shared V)
    (cw₀ : Config n Local (Option Shared) V)
    (β : InfBlockSchedule n) (i : Fin n) :
    Cofinal (flattenBlockSchedule P cw₀ β) i ↔ BlockCofinal β i := by
  rw [flattenBlockSchedule, flattenActorBlocks_cofinal_iff]
  constructor
  · intro h r
    rcases h r with ⟨t, ht, hi⟩
    exact ⟨t, ht, (mem_infLinearizedBlock P cw₀ β t i).1 hi⟩
  · intro h r
    rcases h r with ⟨t, ht, hi⟩
    exact ⟨t, ht, (mem_infLinearizedBlock P cw₀ β t i).2 hi⟩

/-- Wait-free progress for a deterministic single-writer atomic-snapshot program:
on every input vector and every infinite actor schedule, every actor scheduled cofinally
eventually emits a decision. -/
def WaitFreeProgress (P : SnapshotProgram n Input Local Shared V) : Prop :=
  ∀ (inputs : Fin n → Input) (σ : Schedule n) (i : Fin n),
    Cofinal σ i →
      ∃ k : Nat, ∃ v : V,
        EmittedDecision.mk i v ∈
          (snapshotRun P (SnapshotConfig.init P inputs) (Schedule.take σ k)).decisions

/-- If actor `i` has emitted decision `v` by step `k` of the flattened actor schedule,
then actor `i` has publicly decided `v` in the weakly synchronous protocol by round `k`
(since `k ≤ blockBoundary P cw₀ β k` and emitted decisions are persistent). -/
theorem hasDecided_of_snapshot_decided
    (P : SnapshotProgram n Input Local Shared V)
    {cs₀ : SnapshotConfig n Local Shared V}
    {cw₀ : Config n Local (Option Shared) V}
    (h₀ : Aligned P cs₀ cw₀) (β : InfBlockSchedule n)
    {k : Nat} {i : Fin n} {v : V}
    (hd : EmittedDecision.mk i v ∈
      (snapshotRun P cs₀ (Schedule.take (flattenBlockSchedule P cw₀ β) k)).decisions) :
    hasDecided (infConfig (toWeaklySynchronous P) cw₀ β k).record i v := by
  have hle : k ≤ blockBoundary P cw₀ β k := le_blockBoundary P cw₀ β k
  obtain ⟨rest, htake⟩ := schedule_take_prefix_of_le (flattenBlockSchedule P cw₀ β) hle
  have hmem : EmittedDecision.mk i v ∈
      (snapshotRun P cs₀
        (Schedule.take (flattenBlockSchedule P cw₀ β) (blockBoundary P cw₀ β k))).decisions := by
    rw [htake, snapshotRun_append]
    exact snapshotRun_mem_decisions_of_mem P _ rest hd
  exact ((aligned_infBlockPrefix P h₀ β k).hasDecided_iff i v).1 hmem

/-- Per-actor wait-free progress transfer: if `P` has wait-free progress, then in every
infinite weakly synchronous block schedule `β`, every cofinally active actor publishes a
public decision in `toWeaklySynchronous P`. -/
theorem waitFree_actor_public_decision
    (P : SnapshotProgram n Input Local Shared V)
    (hprog : WaitFreeProgress P)
    (inputs : Fin n → Input) (β : InfBlockSchedule n)
    {i : Fin n} (hcof : BlockCofinal β i) :
    ∃ r : Nat, ∃ v : V,
      hasDecided
        (infConfig (toWeaklySynchronous P)
          (Config.init (fun j => P.initState j (inputs j))) β r).record i v := by
  let cw₀ : Config n Local (Option Shared) V := Config.init (fun j => P.initState j (inputs j))
  have hcof' : Cofinal (flattenBlockSchedule P cw₀ β) i :=
    (cofinal_flattenBlockSchedule_iff P cw₀ β i).2 hcof
  obtain ⟨k, v, hd⟩ := hprog inputs (flattenBlockSchedule P cw₀ β) i hcof'
  exact ⟨k, v, hasDecided_of_snapshot_decided P (aligned_init P inputs) β hd⟩

/-- Final progress transfer theorem: if a single-writer atomic-snapshot program `P`
satisfies wait-free progress, then for every input vector and every infinite weakly
synchronous block schedule `β`, the translated protocol `toWeaklySynchronous P` reaches
a public decision in finitely many rounds. -/
theorem waitFree_public_decision
    (P : SnapshotProgram n Input Local Shared V)
    (hprog : WaitFreeProgress P)
    (inputs : Fin n → Input) (β : InfBlockSchedule n) :
    ∃ r : Nat, ∃ i : Fin n, ∃ v : V,
      hasDecided
        (infConfig (toWeaklySynchronous P)
          (Config.init (fun j => P.initState j (inputs j))) β r).record i v := by
  obtain ⟨i, hcof⟩ := WeaklySynchronous.exists_cofinalBlock β
  obtain ⟨r, v, hdec⟩ := waitFree_actor_public_decision P hprog inputs β hcof
  exact ⟨r, i, v, hdec⟩

end InfiniteBridge

end DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous
