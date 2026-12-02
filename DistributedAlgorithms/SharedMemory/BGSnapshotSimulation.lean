import DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous
import DistributedAlgorithms.SharedMemory.SafeAgreement

namespace DistributedAlgorithms.SharedMemory.BGSnapshotSimulation

open DistributedAlgorithms.SharedMemory.SnapshotToWeaklySynchronous
open DistributedAlgorithms.SharedMemory

/-!
# Concrete BG Atomic-Snapshot Simulation (BGLR §§4–6, Corollary 8.3)

This module implements the concrete atomic-snapshot Borowsky–Gafni (BG) simulation of an
`n`-actor deterministic single-writer atomic-snapshot target program `T` by `k + 1`
physical simulators, using the exact `SnapshotProgram`, `Op`, `SnapshotConfig`,
`snapshotStep`, and `SafeAgreement` definitions.

It proves:
1. Single-writer owned-row coherence (`OwnRowInvariant` and `snapshotStep_memory_ne`).
2. Single-instance projection to `SafeAgreement.State` with exact stutter/step simulation
   (`projectInstance_step`, `projectInstance_reachableFrom`, `projectInstance_reachable`,
   `projectInstance_agreement`, `projectInstance_freeze`).
3. Global unsafe predicate (`IsUnsafeAt`) over actual private state and owned slots, and
   the locking / unsafe-uniqueness invariant (`unsafe_unique_key`, plus non-locking of
   preliminary scan snapshots `not_unsafe_of_readyToPublish`).
4. Tagged payload integrity (`PayloadInvariant`, `slot_payload_valid`,
   `input_slot_eq_physical_input`, `read_slot_is_scanVal`).
5. Non-skipping versioned virtual writes (`WriteVersionInvariant`,
   `writeVersion_step_no_skip`, `sampleWrites_source`, `sampleWrites_max`,
   `sampleWrites_zero_eq_init`).
6. At-most-one physical decision emission per simulator (`DecisionInvariant`,
   `decisionCount_le_one`, `emittedDecision_unique`).
7. Follow-up interface for virtual trace extraction and progress: settled replay coherence
   (`Settled`, `VirtReplay`, `VirtWriteAt`, `VirtDecisionAt`), physical sample-time
   provenance without clocks (`scan_provenance`, `slot_scan_provenance`), and bounded
   unsafe-exit / round-robin progress step lemmas.
-/

/-! ## Local Helpers -/

/-- Pointwise function update at a single decidable key. -/
def upd {α : Type u} {β : Type v} [DecidableEq α] (f : α → β) (a : α) (b : β) : α → β :=
  fun x => if x = a then b else f x

@[simp] theorem upd_self {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) (a : α) (b : β) :
    upd f a b a = b := by
  simp [upd]

@[simp] theorem upd_ne {α : Type u} {β : Type v} [DecidableEq α]
    (f : α → β) {a x : α} (b : β) (h : x ≠ a) :
    upd f a b x = f x := by
  simp [upd, h]

private theorem setAt_self_eq {m : Nat} {α : Type u} (f : Fin m → α) (i : Fin m) (x : α) :
    setAt f i x i = x := by
  simp [setAt]

private theorem setAt_ne_eq {m : Nat} {α : Type u} (f : Fin m → α) {i j : Fin m} (x : α)
    (h : j ≠ i) :
    setAt f i x j = f j := by
  have h' : i ≠ j := Ne.symm h
  simp [setAt, h, h']

private theorem updateFin_self_eq {m : Nat} {α : Type} (f : Fin m → α) (i : Fin m) (x : α) :
    SafeAgreement.updateFin f i x i = x := by
  simp [SafeAgreement.updateFin]

private theorem updateFin_ne_eq {m : Nat} {α : Type} (f : Fin m → α) {i j : Fin m} (x : α)
    (h : j ≠ i) :
    SafeAgreement.updateFin f i x j = f j := by
  have h' : i ≠ j := Ne.symm h
  simp [SafeAgreement.updateFin, h, h']

private theorem eq_updateFin_iff {m : Nat} {α : Type} {f f' : Fin m → α} {p : Fin m} {x : α}
    (hself : f' p = x) (hne : ∀ q, q ≠ p → f' q = f q) :
    f' = SafeAgreement.updateFin f p x := by
  funext q
  by_cases hq : q = p
  · subst hq; rw [hself, updateFin_self_eq]
  · rw [hne q hq, updateFin_ne_eq f x hq]

/-- Every `snapshotStep` by actor `p` leaves every other actor's local state unchanged. -/
theorem snapshotStep_state_ne {m : Nat} {Input Local Shared V : Type}
    (P : SnapshotProgram m Input Local Shared V)
    (c : SnapshotConfig m Local Shared V) {p q : Fin m} (hq : q ≠ p) :
    (snapshotStep P c p).state q = c.state q := by
  unfold snapshotStep
  cases P.op p (c.state p) <;> simp [setAt_ne_eq _ _ hq]

/-- Single-writer property: every `snapshotStep` by actor `p` touches at most `p`'s own
shared-memory row. -/
theorem snapshotStep_memory_ne {m : Nat} {Input Local Shared V : Type}
    (P : SnapshotProgram m Input Local Shared V)
    (c : SnapshotConfig m Local Shared V) {p q : Fin m} (hq : q ≠ p) :
    (snapshotStep P c p).memory q = c.memory q := by
  unfold snapshotStep
  cases P.op p (c.state p) <;> simp [setAt_ne_eq _ _ hq]

theorem snapshotRun_append_eq {m : Nat} {Input Local Shared V : Type}
    (P : SnapshotProgram m Input Local Shared V)
    (c : SnapshotConfig m Local Shared V) (σ₁ σ₂ : List (Fin m)) :
    snapshotRun P c (σ₁ ++ σ₂) = snapshotRun P (snapshotRun P c σ₁) σ₂ := by
  induction σ₁ generalizing c with
  | nil => rfl
  | cons i σ₁ ih => exact ih (snapshotStep P c i)

private theorem list_snoc_ind {α : Type u} {motive : List α → Prop}
    (hnil : motive [])
    (hsnoc : ∀ (l : List α) (a : α), motive l → motive (l ++ [a])) :
    ∀ l : List α, motive l := by
  intro l
  suffices h : ∀ r : List α, motive r.reverse by
    simpa [List.reverse_reverse] using h l.reverse
  intro r
  induction r with
  | nil => exact hnil
  | cons a r ih =>
      simpa [List.reverse_cons] using hsnoc r.reverse a ih

private theorem take_append_of_le {α : Type u} :
    ∀ (l₁ l₂ : List α) (t : Nat), t ≤ l₁.length → (l₁ ++ l₂).take t = l₁.take t
  | [], _, 0, _ => rfl
  | [], _, t + 1, h => by simp at h
  | _ :: _, _, 0, _ => rfl
  | _ :: l₁, l₂, t + 1, h => by
      simp only [List.cons_append, List.take_succ_cons]
      congr 1
      exact take_append_of_le l₁ l₂ t (Nat.le_of_succ_le_succ h)

private theorem take_length_eq {α : Type u} : ∀ (l : List α), l.take l.length = l
  | [] => rfl
  | _ :: l => by
      simp only [List.length_cons, List.take_succ_cons]
      congr 1
      exact take_length_eq l

private theorem getElem_append_left_eq {α : Type u} :
    ∀ (l₁ l₂ : List α) (t : Nat) (ht : t < l₁.length),
      (l₁ ++ l₂)[t]'(by simp; omega) = l₁[t]'ht
  | [], _, _, ht => by cases ht
  | _ :: _, _, 0, _ => rfl
  | _ :: l₁, l₂, t + 1, ht => getElem_append_left_eq l₁ l₂ t (Nat.lt_of_succ_lt_succ ht)

private theorem getElem_snoc_last {α : Type u} :
    ∀ (l : List α) (a : α), (l ++ [a])[l.length]'(by simp) = a
  | [], _ => rfl
  | _ :: l, a => getElem_snoc_last l a

private theorem list_eq_of_length_le_one {α : Type u} {l : List α} (hlen : l.length ≤ 1)
    {x y : α} (hx : x ∈ l) (hy : y ∈ l) : x = y := by
  cases l with
  | nil => cases hx
  | cons a t =>
      cases t with
      | nil =>
          simp only [List.mem_singleton] at hx hy
          rw [hx, hy]
      | cons b t' =>
          simp at hlen

private theorem probe_of_probeVal_eq_some {m : Nat} {α : Type}
    {slots : Fin m → SafeAgreement.Slot α} {v : α}
    (h : SafeAgreement.probeVal slots = some v) :
    ∃ w : Fin m, SafeAgreement.probe slots = some (w, v) := by
  unfold SafeAgreement.probeVal at h
  cases hp : SafeAgreement.probe slots with
  | none =>
      rw [hp] at h
      cases h
  | some p =>
      rcases p with ⟨w, v'⟩
      rw [hp] at h
      dsimp only at h
      injection h with hv
      subst hv
      exact ⟨w, rfl⟩

/-- Transitivity of `SafeAgreement.ReachableFrom`. -/
theorem reachableFrom_trans {m : Nat} {α : Type} {s₁ s₂ s₃ : SafeAgreement.State m α}
    (h₁₂ : SafeAgreement.ReachableFrom s₁ s₂)
    (h₂₃ : SafeAgreement.ReachableFrom s₂ s₃) :
    SafeAgreement.ReachableFrom s₁ s₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ hstep ih => exact SafeAgreement.ReachableFrom.step ih hstep

/-! ## Data Types for the Concrete BG Simulator -/

/-- Safe-agreement instance key `(vproc, opIdx)`:
- `opIdx = 0` is input safe agreement for virtual actor `vproc`.
- `opIdx = stepIdx + 1` is safe agreement for virtual step `stepIdx` of `vproc`
  (used when virtual step `stepIdx` is a virtual atomic-snapshot `read`). -/
structure InstanceKey (n : Nat) where
  vproc : Fin n
  opIdx : Nat
  deriving DecidableEq, Repr

/-- Versioned virtual write entry stored in a physical simulator's row for one virtual owner.
Version `0` holds the virtual initial memory value; each simulated virtual `.put`
increments `version` by `1` without skipping versions. -/
structure WriteEntry (Shared : Type) where
  version : Nat
  value : Shared

/-- One virtual owner's sampled write record captured during a virtual scan, retaining
its virtual write version, value, and the physical simulator row `source` from which
it was observed. -/
structure SampledWrite (k : Nat) (Shared : Type) where
  version : Nat
  value : Shared
  source : Fin (k + 1)

/-- Tagged safe-agreement payload.
- `.inputVal inp` is proposed exclusively at `opIdx = 0` (input agreement).
- `.scanVal snap` is proposed exclusively at `opIdx > 0` (virtual atomic-snapshot read). -/
inductive AgreementVal (n k : Nat) (Input Shared : Type) where
  | inputVal (inp : Input)
  | scanVal (snap : Fin n → SampledWrite k Shared)

/-- Single-writer shared-memory row owned by one physical simulator `p : Fin (k + 1)`.
Stores `p`'s local copy of the latest virtual write for every virtual actor `j : Fin n`,
and `p`'s own `SafeAgreement.Slot` for every safe-agreement instance key. -/
structure SimRow (n k : Nat) (Input Shared : Type) where
  writes : Fin n → WriteEntry Shared
  slots : InstanceKey n → SafeAgreement.Slot (AgreementVal n k Input Shared)

/-- Local simulated state of a single virtual actor `j : Fin n` inside a physical simulator. -/
inductive VirtState (Local : Type) where
  /-- Waiting for input safe agreement at key `⟨j, 0⟩`. -/
  | uninitialized
  /-- Running at virtual local state `vlocal`, after `stepIdx` completed virtual steps
  and `writeCount` completed virtual `.put` writes. -/
  | running (vlocal : Local) (stepIdx : Nat) (writeCount : Nat)

/-- Local control mode of a physical simulator:
- `dispatch`: not unsafe at any safe-agreement instance; inspects `cursor`.
- `readyToPublish key val`: captured a virtual-scan snapshot `val` for `key` while still
  `idle` at `key` (hence NOT unsafe); next step publishes `val` at `key`.
- `inPropose key`: currently inside the unsafe propose subroutine for `key`
  (`saPhase key` is `published` or `snapshotted`); must scan and finalize `key` before
  returning to `dispatch`. -/
inductive ControlMode (n k : Nat) (Input Shared : Type) where
  | dispatch
  | readyToPublish (key : InstanceKey n) (val : AgreementVal n k Input Shared)
  | inPropose (key : InstanceKey n)

/-- Private local state of one physical simulator `p : Fin (k + 1)`. -/
structure SimLocal (n k : Nat) (Input Local Shared : Type) where
  /-- Actual physical input received by this simulator. -/
  input : Input
  /-- Round-robin cursor selecting the current virtual actor to simulate. -/
  cursor : Fin n
  /-- Control mode enforcing at most one active unsafe propose subroutine. -/
  mode : ControlMode n k Input Shared
  /-- Local copy of this simulator's owned shared-memory row. -/
  ownRow : SimRow n k Input Shared
  /-- Local safe-agreement protocol phase per instance key. -/
  saPhase : InstanceKey n → SafeAgreement.LocalPhase (AgreementVal n k Input Shared)
  /-- Local simulated state of every virtual actor `j : Fin n`. -/
  vstate : Fin n → VirtState Local
  /-- Whether this physical simulator has already emitted its single physical decision. -/
  emittedDecision : Bool

/-- Configuration abbreviation for the BG atomic-snapshot simulator. -/
abbrev SimConfig (n k : Nat) (Input Local Shared V : Type) :=
  SnapshotConfig (k + 1) (SimLocal n k Input Local Shared) (SimRow n k Input Shared) V

/-! ## Virtual-Memory Sampling -/

/-- Pick the simulator row in `{0, ..., m}` (for `m ≤ k`) with maximum virtual write
version for virtual actor `j`, breaking ties in favor of the smaller simulator index. -/
def maxWriteUpTo {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) (j : Fin n) :
    (m : Nat) → (hm : m ≤ k) → SampledWrite k Shared
  | 0, hm =>
      let idx : Fin (k + 1) := ⟨0, Nat.lt_succ_of_le hm⟩
      let w := (mem idx).writes j
      ⟨w.version, w.value, idx⟩
  | m + 1, hm =>
      let best := maxWriteUpTo mem j m (Nat.le_of_succ_le hm)
      let idx : Fin (k + 1) := ⟨m + 1, Nat.lt_succ_of_le hm⟩
      let w := (mem idx).writes j
      if best.version < w.version then
        ⟨w.version, w.value, idx⟩
      else
        best

/-- Sample the current physical rows for all virtual actors, taking for each virtual
owner `j` the maximum virtual write version together with its value and source row. -/
def sampleWrites {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) :
    Fin n → SampledWrite k Shared :=
  fun j => maxWriteUpTo mem j k (Nat.le_refl k)

theorem maxWriteUpTo_source {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) (j : Fin n) :
    ∀ (m : Nat) (hm : m ≤ k),
      (mem (maxWriteUpTo mem j m hm).source).writes j =
        ⟨(maxWriteUpTo mem j m hm).version, (maxWriteUpTo mem j m hm).value⟩
  | 0, _ => rfl
  | m + 1, hm => by
      dsimp only [maxWriteUpTo]
      split
      · rfl
      · exact maxWriteUpTo_source mem j m (Nat.le_of_succ_le hm)

theorem maxWriteUpTo_ge {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) (j : Fin n) :
    ∀ (m : Nat) (hm : m ≤ k) (q : Fin (k + 1)), q.val ≤ m →
      ((mem q).writes j).version ≤ (maxWriteUpTo mem j m hm).version
  | 0, hm, q, hq => by
      have hq0 : q = ⟨0, Nat.lt_succ_of_le hm⟩ := Fin.ext (Nat.eq_zero_of_le_zero hq)
      subst hq0
      exact Nat.le_refl _
  | m + 1, hm, q, hq => by
      dsimp only [maxWriteUpTo]
      by_cases hlt : (maxWriteUpTo mem j m (Nat.le_of_succ_le hm)).version <
          ((mem ⟨m + 1, Nat.lt_succ_of_le hm⟩).writes j).version
      · rw [if_pos hlt]
        by_cases hqm : q.val ≤ m
        · exact Nat.le_trans (maxWriteUpTo_ge mem j m (Nat.le_of_succ_le hm) q hqm)
            (Nat.le_of_lt hlt)
        · have hqeq : q = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext (by change q.val = m + 1; omega)
          subst hqeq
          exact Nat.le_refl _
      · rw [if_neg hlt]
        by_cases hqm : q.val ≤ m
        · exact maxWriteUpTo_ge mem j m (Nat.le_of_succ_le hm) q hqm
        · have hqeq : q = ⟨m + 1, Nat.lt_succ_of_le hm⟩ := Fin.ext (by change q.val = m + 1; omega)
          subst hqeq
          omega

/-- The sampled entry for virtual owner `j` actually resides in its recorded `source` row. -/
theorem sampleWrites_source {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) (j : Fin n) :
    (mem (sampleWrites mem j).source).writes j =
      ⟨(sampleWrites mem j).version, (sampleWrites mem j).value⟩ :=
  maxWriteUpTo_source mem j k (Nat.le_refl k)

/-- The sampled entry for virtual owner `j` maximizes the virtual write version across
all `k + 1` physical simulator rows. -/
theorem sampleWrites_max {n k : Nat} {Input Shared : Type}
    (mem : Fin (k + 1) → SimRow n k Input Shared) (j : Fin n) (q : Fin (k + 1)) :
    ((mem q).writes j).version ≤ (sampleWrites mem j).version :=
  maxWriteUpTo_ge mem j k (Nat.le_refl k) q (Nat.le_of_lt_succ q.isLt)

/-! ## Concrete BG Simulation Program -/

/-- Round-robin advancement of the virtual-actor cursor. -/
def nextCursor {n : Nat} (hn : 0 < n) (cur : Fin n) : Fin n :=
  ⟨(cur.val + 1) % n, Nat.mod_lt _ hn⟩

/-- Initial shared-memory row of every physical simulator:
version-0 virtual initial memory for all virtual owners, and `idle` slots for all keys. -/
def initRow {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) : SimRow n k Input Shared where
  writes := fun j => ⟨0, T.initMemory j⟩
  slots := fun _ => .idle

/-- Initial private local state of a physical simulator with physical input `inp`. -/
def initSimLocal {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n) (inp : Input) :
    SimLocal n k Input Local Shared where
  input := inp
  cursor := ⟨0, hn⟩
  mode := .dispatch
  ownRow := initRow T
  saPhase := fun _ => .idle
  vstate := fun _ => .uninitialized
  emittedDecision := false

/-- Update one safe-agreement slot in a simulator's own row, leaving writes and other keys intact. -/
def rowSetSlot {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (key : InstanceKey n)
    (slot : SafeAgreement.Slot (AgreementVal n k Input Shared)) :
    SimRow n k Input Shared where
  writes := row.writes
  slots := upd row.slots key slot

/-- Update one virtual owner's write entry in a simulator's own row, leaving all slots intact. -/
def rowSetWrite {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (j : Fin n) (entry : WriteEntry Shared) :
    SimRow n k Input Shared where
  writes := upd row.writes j entry
  slots := row.slots

@[simp] theorem rowSetSlot_writes {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (key : InstanceKey n)
    (slot : SafeAgreement.Slot (AgreementVal n k Input Shared)) :
    (rowSetSlot row key slot).writes = row.writes := rfl

@[simp] theorem rowSetSlot_slots {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (key : InstanceKey n)
    (slot : SafeAgreement.Slot (AgreementVal n k Input Shared)) :
    (rowSetSlot row key slot).slots = upd row.slots key slot := rfl

@[simp] theorem rowSetWrite_writes {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (j : Fin n) (entry : WriteEntry Shared) :
    (rowSetWrite row j entry).writes = upd row.writes j entry := rfl

@[simp] theorem rowSetWrite_slots {n k : Nat} {Input Shared : Type}
    (row : SimRow n k Input Shared) (j : Fin n) (entry : WriteEntry Shared) :
    (rowSetWrite row j entry).slots = row.slots := rfl

/-- One atomic-snapshot step of a physical simulator in the BG simulation of `T`. -/
def simOp {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (st : SimLocal n k Input Local Shared) :
    Op (k + 1) (SimLocal n k Input Local Shared) (SimRow n k Input Shared) V :=
  match st.mode with
  | .readyToPublish key val =>
      match st.saPhase key with
      | .idle =>
          let newRow := rowSetSlot st.ownRow key (.offered val)
          .put newRow
            { st with
              mode := .inPropose key
              ownRow := newRow
              saPhase := upd st.saPhase key (.published val) }
      | _ => .noop
  | .inPropose key =>
      match st.saPhase key with
      | .published val =>
          .read fun mem =>
            let saw := SafeAgreement.anyCommitted (fun q => (mem q).slots key)
            { st with
              saPhase := upd st.saPhase key (.snapshotted val saw) }
      | .snapshotted val saw =>
          let finalSlot :=
            match saw with
            | true => SafeAgreement.Slot.backedOff val
            | false => SafeAgreement.Slot.committed val
          let newRow := rowSetSlot st.ownRow key finalSlot
          .put newRow
            { st with
              mode := .dispatch
              ownRow := newRow
              saPhase := upd st.saPhase key (.finalized val) }
      | _ => .noop
  | .dispatch =>
      match st.vstate st.cursor with
      | .uninitialized =>
          match st.saPhase ⟨st.cursor, 0⟩ with
          | .idle =>
              let val : AgreementVal n k Input Shared := .inputVal st.input
              let newRow := rowSetSlot st.ownRow ⟨st.cursor, 0⟩ (.offered val)
              .put newRow
                { st with
                  mode := .inPropose ⟨st.cursor, 0⟩
                  ownRow := newRow
                  saPhase := upd st.saPhase ⟨st.cursor, 0⟩ (.published val) }
          | .finalized _ =>
              .read fun mem =>
                match SafeAgreement.probeVal (fun q => (mem q).slots ⟨st.cursor, 0⟩) with
                | none =>
                    { st with cursor := nextCursor hn st.cursor }
                | some (.inputVal inp) =>
                    { st with
                      cursor := nextCursor hn st.cursor
                      vstate := upd st.vstate st.cursor (.running (T.initState st.cursor inp) 0 0) }
                | some (.scanVal _) =>
                    { st with cursor := nextCursor hn st.cursor }
          | _ => .noop
      | .running vlocal stepIdx writeCount =>
          match T.op st.cursor vlocal with
          | .put val next =>
              let newRow := rowSetWrite st.ownRow st.cursor ⟨writeCount + 1, val⟩
              .put newRow
                { st with
                  cursor := nextCursor hn st.cursor
                  ownRow := newRow
                  vstate := upd st.vstate st.cursor (.running next (stepIdx + 1) (writeCount + 1)) }
          | .read cont =>
              match st.saPhase ⟨st.cursor, stepIdx + 1⟩ with
              | .idle =>
                  .read fun mem =>
                    { st with
                      mode := .readyToPublish ⟨st.cursor, stepIdx + 1⟩ (.scanVal (sampleWrites mem)) }
              | .finalized _ =>
                  .read fun mem =>
                    match SafeAgreement.probeVal (fun q => (mem q).slots ⟨st.cursor, stepIdx + 1⟩) with
                    | none =>
                        { st with cursor := nextCursor hn st.cursor }
                    | some (.scanVal snap) =>
                        { st with
                          cursor := nextCursor hn st.cursor
                          vstate := upd st.vstate st.cursor
                            (.running (cont (fun u => (snap u).value)) (stepIdx + 1) writeCount) }
                    | some (.inputVal _) =>
                        { st with cursor := nextCursor hn st.cursor }
              | _ => .noop
          | .decide val next =>
              let nextSt : SimLocal n k Input Local Shared :=
                { st with
                  cursor := nextCursor hn st.cursor
                  vstate := upd st.vstate st.cursor (.running next (stepIdx + 1) writeCount)
                  emittedDecision := true }
              match st.emittedDecision with
              | false => .decide val nextSt
              | true => .read (fun _ => nextSt)
          | .noop =>
              .read fun _ => { st with cursor := nextCursor hn st.cursor }

/-- Concrete BG atomic-snapshot simulation program: `k + 1` physical simulators
simulating the `n`-actor target atomic-snapshot program `T`. -/
def bgSimProgram {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n) :
    SnapshotProgram (k + 1) Input (SimLocal n k Input Local Shared) (SimRow n k Input Shared) V where
  initState := fun _ inp => initSimLocal T hn inp
  initMemory := fun _ => initRow T
  op := fun _ st => simOp T hn st

/-- Initial configuration of the BG simulation for physical input vector `inputs`. -/
def simInit {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    SimConfig n k Input Local Shared V :=
  SnapshotConfig.init (bgSimProgram T hn) inputs

/-- Execute one physical simulator step by simulator `p`. -/
def simStep {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1)) :
    SimConfig n k Input Local Shared V :=
  snapshotStep (bgSimProgram T hn) c p

/-- Execute a finite sequence of physical simulator steps. -/
def simRun {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (σ : List (Fin (k + 1))) :
    SimConfig n k Input Local Shared V :=
  snapshotRun (bgSimProgram T hn) c σ

/-- Configuration after the first `t` steps of a finite run `σ`. -/
def configAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : List (Fin (k + 1))) (t : Nat) :
    SimConfig n k Input Local Shared V :=
  simRun T hn (simInit T hn inputs) (σ.take t)

/-- Reachability from `simInit T hn inputs` under finite step schedules. -/
def SimReachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (c : SimConfig n k Input Local Shared V) : Prop :=
  ∃ σ : List (Fin (k + 1)), simRun T hn (simInit T hn inputs) σ = c

@[simp] theorem simRun_nil {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) :
    simRun T hn c [] = c := rfl

@[simp] theorem simRun_cons {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1)) (σ : List (Fin (k + 1))) :
    simRun T hn c (p :: σ) = simRun T hn (simStep T hn c p) σ := rfl

@[simp] theorem simRun_singleton {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1)) :
    simRun T hn c [p] = simStep T hn c p := rfl

theorem simRun_append {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (c : SimConfig n k Input Local Shared V) (σ₁ σ₂ : List (Fin (k + 1))) :
    simRun T hn c (σ₁ ++ σ₂) = simRun T hn (simRun T hn c σ₁) σ₂ :=
  snapshotRun_append_eq (bgSimProgram T hn) c σ₁ σ₂

theorem simReachable_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    SimReachable T hn inputs (simInit T hn inputs) :=
  ⟨[], rfl⟩

theorem simReachable_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (h : SimReachable T hn inputs c) (p : Fin (k + 1)) :
    SimReachable T hn inputs (simStep T hn c p) := by
  rcases h with ⟨σ, rfl⟩
  exact ⟨σ ++ [p], by rw [simRun_append, simRun_singleton]⟩

theorem simReachable_run {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (h : SimReachable T hn inputs c) (σ : List (Fin (k + 1))) :
    SimReachable T hn inputs (simRun T hn c σ) := by
  rcases h with ⟨σ₀, rfl⟩
  exact ⟨σ₀ ++ σ, by rw [simRun_append]⟩

theorem simReachable_ind {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input)
    {P : SimConfig n k Input Local Shared V → Prop}
    (hinit : P (simInit T hn inputs))
    (hstep : ∀ c p, SimReachable T hn inputs c → P c → P (simStep T hn c p))
    {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) : P c := by
  rcases hreach with ⟨σ, rfl⟩
  refine list_snoc_ind (motive := fun σ => P (simRun T hn (simInit T hn inputs) σ)) hinit ?_ σ
  intro σ p ih
  rw [simRun_append, simRun_singleton]
  exact hstep (simRun T hn (simInit T hn inputs) σ) p ⟨σ, rfl⟩ ih

/-! ## Level 1 Invariants: Owned Row, Control Mode, Physical Inputs, Emitted Decisions -/

/-- Every physical simulator's locally stored `ownRow` matches its actual shared-memory row. -/
def OwnRowInvariant {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ p : Fin (k + 1), (c.state p).ownRow = c.memory p

theorem ownRowInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    OwnRowInvariant (simInit T hn inputs) :=
  fun _ => rfl

theorem ownRowInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (h : OwnRowInvariant c)
    (p : Fin (k + 1)) :
    OwnRowInvariant (simStep T hn c p) := by
  intro q
  by_cases hq : q = p
  · subst hq
    have hp := h q
    simp only [simStep, snapshotStep, bgSimProgram, simOp]
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hph : (c.state q).saPhase key <;> simp only [hph] <;> simp [setAt_self_eq, hp]
    | inPropose key =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hph : (c.state q).saPhase key <;> simp only [hph] <;> simp [setAt_self_eq, hp]
    | dispatch =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [setAt_self_eq]
            | published _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [hp]
            | snapshotted _ _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [hp]
            | finalized _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                try dsimp only
                rw [setAt_self_eq]
                cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none => exact hp
                | some res => cases res <;> exact hp
        | running vlocal stepIdx wc =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                simp [setAt_self_eq]
            | read cont =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ with
                | idle =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [setAt_self_eq, hp]
                | published _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [hp]
                | snapshotted _ _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [hp]
                | finalized _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    try dsimp only
                    rw [setAt_self_eq]
                    cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                    | none => exact hp
                    | some res => cases res <;> exact hp
            | decide val next =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases (c.state q).emittedDecision <;> simp [setAt_self_eq, hp]
            | noop =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                simp [setAt_self_eq, hp]
  · rw [simStep, snapshotStep_state_ne _ _ hq, snapshotStep_memory_ne _ _ hq]
    exact h q

theorem ownRowInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    OwnRowInvariant c :=
  simReachable_ind T hn inputs (ownRowInvariant_init T hn inputs)
    (fun _ p _ hc => ownRowInvariant_step T hn hc p) hreach

/-- Per-simulator control-mode invariant linking `mode` and `saPhase`:
- In `dispatch`, no key has an unsafe local phase.
- In `readyToPublish key _`, `saPhase key = .idle` and no key has an unsafe local phase.
- In `inPropose key`, `saPhase key` is unsafe and every other key `key' ≠ key` is non-unsafe. -/
def ModeInvariantAt {n k : Nat} {Input Local Shared : Type}
    (st : SimLocal n k Input Local Shared) : Prop :=
  match st.mode with
  | .dispatch =>
      ∀ key, (st.saPhase key).isUnsafePhase = false
  | .readyToPublish key _ =>
      st.saPhase key = .idle ∧ ∀ key', (st.saPhase key').isUnsafePhase = false
  | .inPropose key =>
      (st.saPhase key).isUnsafePhase = true ∧
      ∀ key', key' ≠ key → (st.saPhase key').isUnsafePhase = false

/-- Global control-mode invariant across all physical simulators. -/
def ModeInvariant {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ p : Fin (k + 1), ModeInvariantAt (c.state p)

theorem modeInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    ModeInvariant (simInit T hn inputs) :=
  fun _ _ => rfl

theorem modeInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (h : ModeInvariant c)
    (p : Fin (k + 1)) :
    ModeInvariant (simStep T hn c p) := by
  intro q
  by_cases hq : q = p
  · subst hq
    have hm := h q
    simp only [simStep, snapshotStep, bgSimProgram, simOp]
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        simp only [ModeInvariantAt, hmode] at hm
        rcases hm with ⟨hidle, hnone⟩
        try dsimp only
        rw [hidle]
        dsimp only [ModeInvariantAt]
        rw [setAt_self_eq]
        refine ⟨by simp [SafeAgreement.LocalPhase.isUnsafePhase], ?_⟩
        intro key' hne
        simp [hne, hnone key']
    | inPropose key =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        simp only [ModeInvariantAt, hmode] at hm
        rcases hm with ⟨hunsafe, hother⟩
        try dsimp only
        cases hph : (c.state q).saPhase key with
        | idle =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
            rw [hph] at hunsafe; cases hunsafe
        | finalized _ =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
            rw [hph] at hunsafe; cases hunsafe
        | published val =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
            dsimp only [ModeInvariantAt]
            rw [setAt_self_eq]
            refine ⟨by simp [SafeAgreement.LocalPhase.isUnsafePhase], ?_⟩
            intro key' hne
            simp [hne, hother key' hne]
        | snapshotted val saw =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
            dsimp only [ModeInvariantAt]
            rw [setAt_self_eq]
            intro key'
            by_cases hk : key' = key
            · subst hk; simp [SafeAgreement.LocalPhase.isUnsafePhase]
            · simp [hk, hother key' hk]
    | dispatch =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        simp only [ModeInvariantAt, hmode] at hm
        try dsimp only
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                dsimp only [ModeInvariantAt]
                rw [setAt_self_eq]
                refine ⟨by simp [SafeAgreement.LocalPhase.isUnsafePhase], ?_⟩
                intro key' hne
                simp [hne, hm key']
            | published _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simpa [ModeInvariantAt, hmode] using hm
            | snapshotted _ _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simpa [ModeInvariantAt, hmode] using hm
            | finalized _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                dsimp only [ModeInvariantAt]
                rw [setAt_self_eq]
                cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none => exact hm
                | some res => cases res <;> exact hm
        | running vlocal stepIdx wc =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                dsimp only [ModeInvariantAt]
                rw [setAt_self_eq]
                exact hm
            | read cont =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ with
                | idle =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    dsimp only [ModeInvariantAt]
                    rw [setAt_self_eq]
                    exact ⟨hph, hm⟩
                | published _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simpa [ModeInvariantAt, hmode] using hm
                | snapshotted _ _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simpa [ModeInvariantAt, hmode] using hm
                | finalized _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    dsimp only [ModeInvariantAt]
                    rw [setAt_self_eq]
                    cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                    | none => exact hm
                    | some res => cases res <;> exact hm
            | decide val next =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases (c.state q).emittedDecision with
                | false =>
                    dsimp only [ModeInvariantAt]
                    rw [setAt_self_eq]
                    exact hm
                | true =>
                    dsimp only [ModeInvariantAt]
                    rw [setAt_self_eq]
                    exact hm
            | noop =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                dsimp only [ModeInvariantAt]
                rw [setAt_self_eq]
                exact hm
  · rw [simStep, snapshotStep_state_ne _ _ hq]
    exact h q

theorem modeInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    ModeInvariant c :=
  simReachable_ind T hn inputs (modeInvariant_init T hn inputs)
    (fun _ p _ hc => modeInvariant_step T hn hc p) hreach

theorem ModeInvariantAt.unsafePhase_iff_inPropose {n k : Nat} {Input Local Shared : Type}
    {st : SimLocal n k Input Local Shared} (hm : ModeInvariantAt st) (key : InstanceKey n) :
    (st.saPhase key).isUnsafePhase = true ↔ st.mode = .inPropose key := by
  constructor
  · intro hu
    cases hmode : st.mode with
    | dispatch =>
        simp only [ModeInvariantAt, hmode] at hm
        have hf := hm key
        rw [hf] at hu; cases hu
    | readyToPublish k₀ val =>
        simp only [ModeInvariantAt, hmode] at hm
        have hf := hm.2 key
        rw [hf] at hu; cases hu
    | inPropose k₀ =>
        simp only [ModeInvariantAt, hmode] at hm
        by_cases hk : key = k₀
        · subst hk; rfl
        · have hf := hm.2 key hk
          rw [hf] at hu; cases hu
  · intro hmode
    simp only [ModeInvariantAt, hmode] at hm
    exact hm.1

/-- Every simulator's private `input` field stays equal to its actual physical input. -/
def InputInvariant {n k : Nat} {Input Local Shared V : Type}
    (inputs : Fin (k + 1) → Input) (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ p : Fin (k + 1), (c.state p).input = inputs p

theorem inputInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    InputInvariant inputs (simInit T hn inputs) :=
  fun _ => rfl

theorem inputInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {inputs : Fin (k + 1) → Input} {c : SimConfig n k Input Local Shared V}
    (h : InputInvariant inputs c) (p : Fin (k + 1)) :
    InputInvariant inputs (simStep T hn c p) := by
  intro q
  by_cases hq : q = p
  · subst hq
    have hp := h q
    simp only [simStep, snapshotStep, bgSimProgram, simOp]
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hph : (c.state q).saPhase key <;> simp only [hph] <;> simp [setAt_self_eq, hp]
    | inPropose key =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hph : (c.state q).saPhase key <;> simp only [hph] <;> simp [setAt_self_eq, hp]
    | dispatch =>
        try simp (config := { decide := false, failIfUnchanged := false }) only [hmode]
        try dsimp only
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [setAt_self_eq, hp]
            | published _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [hp]
            | snapshotted _ _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                simp [hp]
            | finalized _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                try dsimp only
                rw [setAt_self_eq]
                cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none => exact hp
                | some res => cases res <;> exact hp
        | running vlocal stepIdx wc =>
            try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
            try dsimp only
            cases hop : T.op (c.state q).cursor vlocal with
            | put _ _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                simp [setAt_self_eq, hp]
            | read _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ with
                | idle =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [setAt_self_eq, hp]
                | published _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [hp]
                | snapshotted _ _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    simp [hp]
                | finalized _ =>
                    try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                    try dsimp only
                    rw [setAt_self_eq]
                    cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                    | none => exact hp
                    | some res => cases res <;> exact hp
            | decide _ _ =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                try dsimp only
                cases (c.state q).emittedDecision <;> simp [setAt_self_eq, hp]
            | noop =>
                try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
                simp [setAt_self_eq, hp]
  · rw [simStep, snapshotStep_state_ne _ _ hq]
    exact h q

theorem inputInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    InputInvariant inputs c :=
  simReachable_ind T hn inputs (inputInvariant_init T hn inputs)
    (fun _ p _ hc => inputInvariant_step T hn hc p) hreach

/-- Number of emitted decisions in `ds` tagged with physical simulator `p`. -/
def decisionCount {m : Nat} {V : Type} (ds : List (EmittedDecision m V)) (p : Fin m) : Nat :=
  (ds.filter (fun d => decide (d.actor = p))).length

private theorem decisionCount_append_singleton {m : Nat} {V : Type}
    (ds : List (EmittedDecision m V)) (p q : Fin m) (val : V) :
    decisionCount (ds ++ [⟨p, val⟩]) q =
      decisionCount ds q + if p = q then 1 else 0 := by
  unfold decisionCount
  rw [List.filter_append, List.length_append]
  by_cases h : p = q
  · subst h; simp
  · simp [h]

/-- Exact decision-count invariant: each simulator emits `1` decision iff its
`emittedDecision` flag is `true`, and `0` otherwise. -/
def DecisionInvariant {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ p : Fin (k + 1),
    decisionCount c.decisions p = match (c.state p).emittedDecision with | true => 1 | false => 0

theorem decisionInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    DecisionInvariant (simInit T hn inputs) :=
  fun _ => rfl

theorem decisionInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (h : DecisionInvariant c)
    (p : Fin (k + 1)) :
    DecisionInvariant (simStep T hn c p) := by
  intro q
  have hq0 := h q
  cases hmode : (c.state p).mode with
  | readyToPublish key val =>
      try simp (config := { decide := false, failIfUnchanged := false }) only [simStep, snapshotStep, bgSimProgram, simOp, hmode]
      try dsimp only
      cases hph : (c.state p).saPhase key with
      | idle =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          by_cases hqp : q = p
          · subst hqp; simp [setAt_self_eq, hq0]
          · simp [setAt_ne_eq _ _ hqp, hq0]
      | published _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          exact hq0
      | snapshotted _ _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          exact hq0
      | finalized _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          exact hq0
  | inPropose key =>
      try simp (config := { decide := false, failIfUnchanged := false }) only [simStep, snapshotStep, bgSimProgram, simOp, hmode]
      try dsimp only
      cases hph : (c.state p).saPhase key with
      | published _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          by_cases hqp : q = p
          · subst hqp; simp [setAt_self_eq, hq0]
          · simp [setAt_ne_eq _ _ hqp, hq0]
      | snapshotted _ _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          by_cases hqp : q = p
          · subst hqp; simp [setAt_self_eq, hq0]
          · simp [setAt_ne_eq _ _ hqp, hq0]
      | idle =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          exact hq0
      | finalized _ =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
          exact hq0
  | dispatch =>
      try simp (config := { decide := false, failIfUnchanged := false }) only [simStep, snapshotStep, bgSimProgram, simOp, hmode]
      try dsimp only
      cases hv : (c.state p).vstate (c.state p).cursor with
      | uninitialized =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
          try dsimp only
          cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
          | idle =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
              by_cases hqp : q = p
              · subst hqp; simp [setAt_self_eq, hq0]
              · simp [setAt_ne_eq _ _ hqp, hq0]
          | finalized _ =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
              try dsimp only
              by_cases hqp : q = p
              · subst hqp
                rw [setAt_self_eq]
                cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none => exact hq0
                | some res => cases res <;> exact hq0
              · rw [setAt_ne_eq _ _ hqp]
                exact hq0
          | published _ =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
              exact hq0
          | snapshotted _ _ =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
              exact hq0
      | running vlocal stepIdx wc =>
          try simp (config := { decide := false, failIfUnchanged := false }) only [hv]
          try dsimp only
          cases hop : T.op (c.state p).cursor vlocal with
          | put _ _ =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
              by_cases hqp : q = p
              · subst hqp; simp [setAt_self_eq, hq0]
              · simp [setAt_ne_eq _ _ hqp, hq0]
          | read _ =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
              try dsimp only
              cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ with
              | idle =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                  by_cases hqp : q = p
                  · subst hqp; simp [setAt_self_eq, hq0]
                  · simp [setAt_ne_eq _ _ hqp, hq0]
              | finalized _ =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                  try dsimp only
                  by_cases hqp : q = p
                  · subst hqp
                    rw [setAt_self_eq]
                    cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                    | none => exact hq0
                    | some res => cases res <;> exact hq0
                  · rw [setAt_ne_eq _ _ hqp]
                    exact hq0
              | published _ =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                  exact hq0
              | snapshotted _ _ =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hph]
                  exact hq0
          | decide val next =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
              try dsimp only
              cases hem : (c.state p).emittedDecision with
              | false =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hem]
                  try dsimp only
                  rw [decisionCount_append_singleton]
                  by_cases hqp : q = p
                  · subst hqp
                    rw [setAt_self_eq, hq0, hem]
                    simp
                  · have hpq : p ≠ q := Ne.symm hqp
                    rw [setAt_ne_eq _ _ hqp, hq0, if_neg hpq]
                    simp
              | true =>
                  try simp (config := { decide := false, failIfUnchanged := false }) only [hem]
                  try dsimp only
                  by_cases hqp : q = p
                  · subst hqp
                    rw [setAt_self_eq, hq0, hem]
                  · rw [setAt_ne_eq _ _ hqp]
                    exact hq0
          | noop =>
              try simp (config := { decide := false, failIfUnchanged := false }) only [hop]
              by_cases hqp : q = p
              · subst hqp; simp [setAt_self_eq, hq0]
              · simp [setAt_ne_eq _ _ hqp, hq0]

theorem decisionInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    DecisionInvariant c :=
  simReachable_ind T hn inputs (decisionInvariant_init T hn inputs)
    (fun _ p _ hc => decisionInvariant_step T hn hc p) hreach

/-- Every physical simulator emits at most one decision in any reachable configuration. -/
theorem decisionCount_le_one {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) :
    decisionCount c.decisions p ≤ 1 := by
  have hd := decisionInvariant_reachable T hn inputs hreach p
  rw [hd]
  cases (c.state p).emittedDecision <;> simp

/-- If a physical simulator emits two decisions in a reachable configuration, their values coincide. -/
theorem emittedDecision_unique {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {v₁ v₂ : V}
    (h₁ : EmittedDecision.mk p v₁ ∈ c.decisions)
    (h₂ : EmittedDecision.mk p v₂ ∈ c.decisions) :
    v₁ = v₂ := by
  have hlen := decisionCount_le_one T hn inputs hreach p
  have hm₁ : EmittedDecision.mk p v₁ ∈ c.decisions.filter (fun d => decide (d.actor = p)) :=
    List.mem_filter.mpr ⟨h₁, by simp⟩
  have hm₂ : EmittedDecision.mk p v₂ ∈ c.decisions.filter (fun d => decide (d.actor = p)) :=
    List.mem_filter.mpr ⟨h₂, by simp⟩
  exact congrArg EmittedDecision.value (list_eq_of_length_le_one hlen hm₁ hm₂)

/-! ## Level 2: Single-Instance Safe-Agreement Projection -/

/-- Component projection of the BG simulator configuration onto a single safe-agreement
instance `key : InstanceKey n`. -/
def projectInstance {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) (key : InstanceKey n) :
    SafeAgreement.State (k + 1) (AgreementVal n k Input Shared) where
  slots := fun p => (c.memory p).slots key
  locals := fun p => (c.state p).saPhase key

theorem projectInstance_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (key : InstanceKey n) :
    projectInstance (simInit T hn inputs) key =
      SafeAgreement.State.init (k + 1) (AgreementVal n k Input Shared) :=
  rfl

private theorem projectInstance_stutter {n k : Nat} {Input Local Shared V : Type}
    {c c' : SimConfig n k Input Local Shared V} {p : Fin (k + 1)} {key : InstanceKey n}
    (hmem_self : (c'.memory p).slots key = (c.memory p).slots key)
    (hmem_ne : ∀ q, q ≠ p → c'.memory q = c.memory q)
    (hst_self : (c'.state p).saPhase key = (c.state p).saPhase key)
    (hst_ne : ∀ q, q ≠ p → c'.state q = c.state q) :
    projectInstance c' key = projectInstance c key := by
  have hslots : (fun q => (c'.memory q).slots key) = (fun q => (c.memory q).slots key) := by
    funext q
    by_cases hq : q = p
    · subst hq; exact hmem_self
    · rw [hmem_ne q hq]
  have hlocals : (fun q => (c'.state q).saPhase key) = (fun q => (c.state q).saPhase key) := by
    funext q
    by_cases hq : q = p
    · subst hq; exact hst_self
    · rw [hst_ne q hq]
  unfold projectInstance
  rw [hslots, hlocals]

private theorem projectInstance_publish_or_stutter {n k : Nat} {Input Local Shared V : Type}
    {c c' : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {key₀ key : InstanceKey n} {val : AgreementVal n k Input Shared}
    (hown : (c.state p).ownRow = c.memory p)
    (hidle : (c.state p).saPhase key₀ = .idle)
    (hmem_self : c'.memory p = rowSetSlot (c.state p).ownRow key₀ (.offered val))
    (hmem_ne : ∀ q, q ≠ p → c'.memory q = c.memory q)
    (hst_self : (c'.state p).saPhase = upd (c.state p).saPhase key₀ (.published val))
    (hst_ne : ∀ q, q ≠ p → c'.state q = c.state q) :
    projectInstance c' key = projectInstance c key ∨
    ∃ a : SafeAgreement.Action (k + 1) (AgreementVal n k Input Shared),
      a.port = p ∧ SafeAgreement.Step (projectInstance c key) a (projectInstance c' key) := by
  by_cases hk : key = key₀
  · subst hk
    have hslots : (fun q => (c'.memory q).slots key) =
        SafeAgreement.updateFin (fun q => (c.memory q).slots key) p (.offered val) :=
      eq_updateFin_iff (by rw [hmem_self]; simp) (fun q hq => by rw [hmem_ne q hq])
    have hlocals : (fun q => (c'.state q).saPhase key) =
        SafeAgreement.updateFin (fun q => (c.state q).saPhase key) p (.published val) :=
      eq_updateFin_iff (by rw [hst_self]; simp) (fun q hq => by rw [hst_ne q hq])
    exact Or.inr ⟨.publish p val, rfl, hidle, by unfold projectInstance; rw [hslots, hlocals]⟩
  · refine Or.inl (projectInstance_stutter ?_ hmem_ne ?_ hst_ne)
    · rw [hmem_self, rowSetSlot_slots, upd_ne _ _ hk, hown]
    · rw [hst_self, upd_ne _ _ hk]

private theorem projectInstance_snapshot_or_stutter {n k : Nat} {Input Local Shared V : Type}
    {c c' : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {key₀ key : InstanceKey n} {val : AgreementVal n k Input Shared}
    (hpub : (c.state p).saPhase key₀ = .published val)
    (hmem : c'.memory = c.memory)
    (hst_self : (c'.state p).saPhase =
      upd (c.state p).saPhase key₀
        (.snapshotted val (SafeAgreement.anyCommitted (fun q => (c.memory q).slots key₀))))
    (hst_ne : ∀ q, q ≠ p → c'.state q = c.state q) :
    projectInstance c' key = projectInstance c key ∨
    ∃ a : SafeAgreement.Action (k + 1) (AgreementVal n k Input Shared),
      a.port = p ∧ SafeAgreement.Step (projectInstance c key) a (projectInstance c' key) := by
  by_cases hk : key = key₀
  · subst hk
    have hlocals : (fun q => (c'.state q).saPhase key) =
        SafeAgreement.updateFin (fun q => (c.state q).saPhase key) p
          (.snapshotted val (SafeAgreement.anyCommitted (fun q => (c.memory q).slots key))) :=
      eq_updateFin_iff (by rw [hst_self]; simp) (fun q hq => by rw [hst_ne q hq])
    exact Or.inr ⟨.abstractSnapshot p, rfl, val, hpub,
      by unfold projectInstance; rw [hmem, hlocals]⟩
  · refine Or.inl (projectInstance_stutter (by rw [hmem]) (fun q _ => by rw [hmem]) ?_ hst_ne)
    rw [hst_self, upd_ne _ _ hk]

private def finalizedSlot {α : Type} (saw : Bool) (val : α) : SafeAgreement.Slot α :=
  match saw with
  | true => .backedOff val
  | false => .committed val

private theorem projectInstance_finalize_or_stutter {n k : Nat} {Input Local Shared V : Type}
    {c c' : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {key₀ key : InstanceKey n} {val : AgreementVal n k Input Shared} {saw : Bool}
    (hown : (c.state p).ownRow = c.memory p)
    (hsnap : (c.state p).saPhase key₀ = .snapshotted val saw)
    (hmem_self : c'.memory p =
      rowSetSlot (c.state p).ownRow key₀
        (finalizedSlot saw val))
    (hmem_ne : ∀ q, q ≠ p → c'.memory q = c.memory q)
    (hst_self : (c'.state p).saPhase = upd (c.state p).saPhase key₀ (.finalized val))
    (hst_ne : ∀ q, q ≠ p → c'.state q = c.state q) :
    projectInstance c' key = projectInstance c key ∨
    ∃ a : SafeAgreement.Action (k + 1) (AgreementVal n k Input Shared),
      a.port = p ∧ SafeAgreement.Step (projectInstance c key) a (projectInstance c' key) := by
  by_cases hk : key = key₀
  · subst hk
    have hslots : (fun q => (c'.memory q).slots key) =
        SafeAgreement.updateFin (fun q => (c.memory q).slots key) p
          (finalizedSlot saw val) :=
      eq_updateFin_iff (by simp only [hmem_self, rowSetSlot_slots, upd_self]) (fun q hq => by rw [hmem_ne q hq])
    have hlocals : (fun q => (c'.state q).saPhase key) =
        SafeAgreement.updateFin (fun q => (c.state q).saPhase key) p (.finalized val) :=
      eq_updateFin_iff (by rw [hst_self]; simp) (fun q hq => by rw [hst_ne q hq])
    exact Or.inr ⟨.finalize p, rfl, val, saw, hsnap,
      by cases saw <;> (unfold projectInstance; rw [hslots, hlocals]; rfl)⟩
  · refine Or.inl (projectInstance_stutter ?_ hmem_ne ?_ hst_ne)
    · simp only [hmem_self, rowSetSlot_slots, upd_ne _ _ hk, hown]
    · rw [hst_self, upd_ne _ _ hk]

/-- Component projection step theorem: in any configuration satisfying `OwnRowInvariant`,
one physical `simStep` by simulator `p` either leaves `projectInstance c key` unchanged
(stutter) or performs a valid `SafeAgreement.Step` by port `p`. -/
theorem projectInstance_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (hown : OwnRowInvariant c)
    (p : Fin (k + 1)) (key : InstanceKey n) :
    projectInstance (simStep T hn c p) key = projectInstance c key ∨
    ∃ a : SafeAgreement.Action (k + 1) (AgreementVal n k Input Shared),
      a.port = p ∧
      SafeAgreement.Step (projectInstance c key) a (projectInstance (simStep T hn c p) key) := by
  have hmem_ne : ∀ q, q ≠ p → (simStep T hn c p).memory q = c.memory q :=
    fun q hq => snapshotStep_memory_ne (bgSimProgram T hn) c hq
  have hst_ne : ∀ q, q ≠ p → (simStep T hn c p).state q = c.state q :=
    fun q hq => snapshotStep_state_ne (bgSimProgram T hn) c hq
  cases hmode : (c.state p).mode with
  | readyToPublish key₀ val =>
      cases hph : (c.state p).saPhase key₀ with
      | idle =>
          refine projectInstance_publish_or_stutter (val := val) (hown p) hph ?_ hmem_ne ?_ hst_ne
          · unfold simStep snapshotStep bgSimProgram simOp
            simp [hmode, hph, setAt_self_eq]
          · unfold simStep snapshotStep bgSimProgram simOp
            simp [hmode, hph, setAt_self_eq]
      | published _ =>
          left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
      | snapshotted _ _ =>
          left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
      | finalized _ =>
          left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
  | inPropose key₀ =>
      cases hph : (c.state p).saPhase key₀ with
      | published val =>
          refine projectInstance_snapshot_or_stutter hph ?_ ?_ hst_ne
          · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
          · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq]
      | snapshotted val saw =>
          refine projectInstance_finalize_or_stutter (hown p) hph ?_ hmem_ne ?_ hst_ne
          · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq, finalizedSlot]
          · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq]
      | idle =>
          left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
      | finalized _ =>
          left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph]
  | dispatch =>
      cases hv : (c.state p).vstate (c.state p).cursor with
      | uninitialized =>
          cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
          | idle =>
              refine projectInstance_publish_or_stutter (val := .inputVal (c.state p).input) (hown p) hph ?_ hmem_ne ?_ hst_ne
              · unfold simStep snapshotStep bgSimProgram simOp
                simp [hmode, hv, hph, setAt_self_eq]
              · unfold simStep snapshotStep bgSimProgram simOp
                simp [hmode, hv, hph, setAt_self_eq]
          | finalized _ =>
              left
              refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
              · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hph]
              · unfold simStep snapshotStep bgSimProgram simOp
                simp only [hmode, hv, hph, setAt_self_eq]
                cases SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, 0⟩) with
                | none => rfl
                | some res => cases res <;> rfl
          | published _ =>
              left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hph]
          | snapshotted _ _ =>
              left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hph]
      | running vlocal stepIdx wc =>
          cases hop : T.op (c.state p).cursor vlocal with
          | put val next =>
              left
              refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
              · unfold simStep snapshotStep bgSimProgram simOp
                simp [hmode, hv, hop, setAt_self_eq, hown p]
              · unfold simStep snapshotStep bgSimProgram simOp
                simp [hmode, hv, hop, setAt_self_eq]
          | read cont =>
              cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ with
              | idle =>
                  left
                  refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
                  · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph]
                  · unfold simStep snapshotStep bgSimProgram simOp
                    simp [hmode, hv, hop, hph, setAt_self_eq]
              | finalized _ =>
                  left
                  refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
                  · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph]
                  · unfold simStep snapshotStep bgSimProgram simOp
                    simp only [hmode, hv, hop, hph, setAt_self_eq]
                    cases SafeAgreement.probeVal (fun q => (c.memory q).slots ⟨(c.state p).cursor, stepIdx + 1⟩) with
                    | none => rfl
                    | some res => cases res <;> rfl
              | published _ =>
                  left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph]
              | snapshotted _ _ =>
                  left; unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph]
          | decide val next =>
              left
              refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
              · unfold simStep snapshotStep bgSimProgram simOp
                cases he : (c.state p).emittedDecision <;> simp [hmode, hv, hop, he]
              · unfold simStep snapshotStep bgSimProgram simOp
                cases he : (c.state p).emittedDecision <;> simp [hmode, hv, hop, he, setAt_self_eq]
          | noop =>
              left
              refine projectInstance_stutter ?_ hmem_ne ?_ hst_ne
              · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop]
              · unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, setAt_self_eq]

/-- Multi-step projection reachability via `SafeAgreement.ReachableFrom`. -/
theorem projectInstance_reachableFrom {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (hown : OwnRowInvariant c)
    (σ : List (Fin (k + 1))) (key : InstanceKey n) :
    SafeAgreement.ReachableFrom (projectInstance c key)
      (projectInstance (simRun T hn c σ) key) := by
  induction σ generalizing c with
  | nil => exact SafeAgreement.ReachableFrom.refl
  | cons p σ ih =>
      have hown' := ownRowInvariant_step T hn hown p
      have hrest := ih hown'
      rw [simRun_cons]
      rcases projectInstance_step T hn hown p key with hstut | ⟨a, _, hstep⟩
      · rw [← hstut]; exact hrest
      · exact reachableFrom_trans
          (SafeAgreement.ReachableFrom.step SafeAgreement.ReachableFrom.refl hstep) hrest

/-- Every reachable BG configuration projects to a `SafeAgreement.Reachable` state
at every instance key `key`. -/
theorem projectInstance_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (key : InstanceKey n) :
    SafeAgreement.Reachable (projectInstance c key) := by
  rcases hreach with ⟨σ, rfl⟩
  unfold SafeAgreement.Reachable
  rw [← projectInstance_init T hn inputs key]
  exact projectInstance_reachableFrom T hn (ownRowInvariant_init T hn inputs) σ key

/-- Every reachable BG configuration projects to a `SafeAgreement.WellFormed` state
at every instance key `key`. -/
theorem projectInstance_wellFormed {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (key : InstanceKey n) :
    SafeAgreement.WellFormed (projectInstance c key) :=
  SafeAgreement.Reachable.wellFormed (projectInstance_reachable T hn inputs hreach key)

/-- Direct per-instance agreement obtained by reusing `SafeAgreement.ReachableFrom.agreement`
on projected states. -/
theorem projectInstance_agreement {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (σ : List (Fin (k + 1))) (key : InstanceKey n)
    {w₁ w₂ : Fin (k + 1)} {v₁ v₂ : AgreementVal n k Input Shared}
    (hp₁ : SafeAgreement.probe (projectInstance c key).slots = some (w₁, v₁))
    (hp₂ : SafeAgreement.probe (projectInstance (simRun T hn c σ) key).slots = some (w₂, v₂)) :
    w₁ = w₂ ∧ v₁ = v₂ :=
  SafeAgreement.ReachableFrom.agreement
    (projectInstance_wellFormed T hn inputs hreach key)
    hp₁ hp₂
    (projectInstance_reachableFrom T hn (ownRowInvariant_reachable T hn inputs hreach) σ key)

/-- Direct per-instance freeze obtained by reusing `SafeAgreement.ReachableFrom.freeze`
on projected states. -/
theorem projectInstance_freeze {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (σ : List (Fin (k + 1))) (key : InstanceKey n)
    {w : Fin (k + 1)} {v : AgreementVal n k Input Shared}
    (hp : SafeAgreement.probe (projectInstance c key).slots = some (w, v)) :
    SafeAgreement.leastCommitted (projectInstance (simRun T hn c σ) key).slots = some (w, v) :=
  (SafeAgreement.ReachableFrom.freeze
    (projectInstance_wellFormed T hn inputs hreach key)
    hp
    (projectInstance_reachableFrom T hn (ownRowInvariant_reachable T hn inputs hreach) σ key)).2

/-! ## Global Unsafe Predicate and Locking Invariants -/

/-- Global 'unsafe at key' predicate for physical simulator `p` and safe-agreement
instance `key`, defined over actual private protocol phase and actual owned shared-memory slot. -/
def IsUnsafeAt {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1)) (key : InstanceKey n) : Prop :=
  ((c.state p).saPhase key).isUnsafePhase = true ∨
  ((c.memory p).slots key).isUnsafe = true

theorem isUnsafeAt_iff_phase {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) (key : InstanceKey n) :
    IsUnsafeAt c p key ↔ ((c.state p).saPhase key).isUnsafePhase = true := by
  have hiff := (projectInstance_wellFormed T hn inputs hreach key).unsafe_iff_unsafePhase p
  constructor
  · intro h
    cases h with
    | inl hp => exact hp
    | inr hs => exact hiff.mp hs
  · exact Or.inl

theorem isUnsafeAt_iff_slot {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) (key : InstanceKey n) :
    IsUnsafeAt c p key ↔ ((c.memory p).slots key).isUnsafe = true := by
  have hiff := (projectInstance_wellFormed T hn inputs hreach key).unsafe_iff_unsafePhase p
  rw [isUnsafeAt_iff_phase T hn inputs hreach p key]
  exact hiff.symm

theorem isUnsafeAt_iff_mode {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) (key : InstanceKey n) :
    IsUnsafeAt c p key ↔ (c.state p).mode = .inPropose key := by
  rw [isUnsafeAt_iff_phase T hn inputs hreach p key]
  exact (modeInvariant_reachable T hn inputs hreach p).unsafePhase_iff_inPropose key

/-- Locking / unsafe-uniqueness invariant: in any reachable BG simulation configuration,
a physical simulator `p` cannot be simultaneously unsafe at two distinct safe-agreement
instances `k₁` and `k₂`. -/
theorem unsafe_unique_key {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c)
    {p : Fin (k + 1)} {k₁ k₂ : InstanceKey n}
    (h₁ : IsUnsafeAt c p k₁) (h₂ : IsUnsafeAt c p k₂) :
    k₁ = k₂ := by
  have hm₁ := (isUnsafeAt_iff_mode T hn inputs hreach p k₁).mp h₁
  have hm₂ := (isUnsafeAt_iff_mode T hn inputs hreach p k₂).mp h₂
  rw [hm₁] at hm₂
  injection hm₂

/-- A simulator in `dispatch` mode is not unsafe at any safe-agreement instance. -/
theorem not_unsafe_of_dispatch {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)}
    (hm : (c.state p).mode = .dispatch) (key : InstanceKey n) :
    ¬ IsUnsafeAt c p key := by
  intro hu
  have hmode := (isUnsafeAt_iff_mode T hn inputs hreach p key).mp hu
  rw [hm] at hmode
  cases hmode

/-- A simulator delayed in `readyToPublish` (after taking a preliminary virtual-scan
snapshot and before publishing) is not unsafe at any safe-agreement instance. -/
theorem not_unsafe_of_readyToPublish {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)}
    {k₀ : InstanceKey n} {val : AgreementVal n k Input Shared}
    (hm : (c.state p).mode = .readyToPublish k₀ val) (key : InstanceKey n) :
    ¬ IsUnsafeAt c p key := by
  intro hu
  have hmode := (isUnsafeAt_iff_mode T hn inputs hreach p key).mp hu
  rw [hm] at hmode
  cases hmode

/-- If a safe-agreement instance currently has any unsafe slot, some physical simulator
satisfies `IsUnsafeAt` at that instance. -/
theorem anyUnsafe_implies_exists_isUnsafeAt {n k : Nat} {Input Local Shared V : Type}
    {c : SimConfig n k Input Local Shared V} {key : InstanceKey n}
    (h : SafeAgreement.anyUnsafe (projectInstance c key).slots = true) :
    ∃ p : Fin (k + 1), IsUnsafeAt c p key := by
  rcases (SafeAgreement.anyUnsafe_eq_true_iff _).mp h with ⟨p, hp⟩
  exact ⟨p, Or.inr hp⟩

theorem exists_isUnsafeAt_implies_anyUnsafe {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {key : InstanceKey n}
    (hu : IsUnsafeAt c p key) :
    SafeAgreement.anyUnsafe (projectInstance c key).slots = true := by
  have hslot := (isUnsafeAt_iff_slot T hn inputs hreach p key).mp hu
  exact (SafeAgreement.anyUnsafe_eq_true_iff _).mpr ⟨p, hslot⟩

/-! ## Payload Tag Integrity and Input Validity -/

/-- Valid payload tag for a safe-agreement instance key `key` and proposing simulator `p`:
- Input agreement (`opIdx = 0`) carries exclusively `.inputVal (inputs p)`.
- Virtual-read agreement (`opIdx > 0`) carries exclusively `.scanVal snap`. -/
def ValidPayloadFor {n k : Nat} {Input Shared : Type}
    (inputs : Fin (k + 1) → Input) (p : Fin (k + 1)) (key : InstanceKey n)
    (val : AgreementVal n k Input Shared) : Prop :=
  match key.opIdx with
  | 0 => val = .inputVal (inputs p)
  | _ + 1 => ∃ snap, val = .scanVal snap

/-- Tag and input-validity invariant on every simulator's local protocol phases and
pending `readyToPublish` buffer. -/
def PayloadInvariant {n k : Nat} {Input Local Shared V : Type}
    (inputs : Fin (k + 1) → Input) (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ p : Fin (k + 1),
    (∀ key val, ((c.state p).saPhase key).val? = some val →
      ValidPayloadFor inputs p key val) ∧
    (∀ key val, (c.state p).mode = .readyToPublish key val →
      ValidPayloadFor inputs p key val)

theorem payloadInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    PayloadInvariant inputs (simInit T hn inputs) := by
  intro p
  constructor
  · intro key val h
    change none = some val at h
    cases h
  · intro key val h
    change ControlMode.dispatch = ControlMode.readyToPublish key val at h
    cases h

theorem payloadInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {inputs : Fin (k + 1) → Input} {c : SimConfig n k Input Local Shared V}
    (hinp : InputInvariant inputs c) (hpay : PayloadInvariant inputs c)
    (p : Fin (k + 1)) :
    PayloadInvariant inputs (simStep T hn c p) := by
  intro q
  by_cases hq : q = p
  · subst hq
    rcases hpay q with ⟨hph_ok, hbuf_ok⟩
    cases hmode : (c.state q).mode with
    | readyToPublish key₀ val₀ =>
        have hval₀ : ValidPayloadFor inputs q key₀ val₀ := hbuf_ok key₀ val₀ hmode
        cases hph : (c.state q).saPhase key₀ with
        | idle =>
            constructor
            · intro key val hv
              unfold simStep snapshotStep bgSimProgram simOp at hv
              simp only [hmode, hph, setAt_self_eq] at hv
              by_cases hk : key = key₀
              · subst hk
                simp only [upd_self, SafeAgreement.LocalPhase.val?] at hv
                injection hv with hveq
                subst hveq
                exact hval₀
              · simp only [upd_ne _ _ hk] at hv
                exact hph_ok key val hv
            · intro key val hm
              unfold simStep snapshotStep bgSimProgram simOp at hm
              simp only [hmode, hph, setAt_self_eq] at hm
              cases hm
        | published _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hph] using And.intro hph_ok hbuf_ok
        | snapshotted _ _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hph] using And.intro hph_ok hbuf_ok
        | finalized _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hph] using And.intro hph_ok hbuf_ok
    | inPropose key₀ =>
        cases hph : (c.state q).saPhase key₀ with
        | published val₀ =>
            have hval₀ : ValidPayloadFor inputs q key₀ val₀ :=
              hph_ok key₀ val₀ (by rw [hph]; rfl)
            constructor
            · intro key val hv
              unfold simStep snapshotStep bgSimProgram simOp at hv
              simp only [hmode, hph, setAt_self_eq] at hv
              by_cases hk : key = key₀
              · subst hk
                simp only [upd_self, SafeAgreement.LocalPhase.val?] at hv
                injection hv with hveq
                subst hveq
                exact hval₀
              · simp only [upd_ne _ _ hk] at hv
                exact hph_ok key val hv
            · intro key val hm
              unfold simStep snapshotStep bgSimProgram simOp at hm
              simp only [hmode, hph, setAt_self_eq] at hm
              cases hm
        | snapshotted val₀ saw =>
            have hval₀ : ValidPayloadFor inputs q key₀ val₀ :=
              hph_ok key₀ val₀ (by rw [hph]; rfl)
            constructor
            · intro key val hv
              unfold simStep snapshotStep bgSimProgram simOp at hv
              simp only [hmode, hph, setAt_self_eq] at hv
              by_cases hk : key = key₀
              · subst hk
                simp only [upd_self, SafeAgreement.LocalPhase.val?] at hv
                injection hv with hveq
                subst hveq
                exact hval₀
              · simp only [upd_ne _ _ hk] at hv
                exact hph_ok key val hv
            · intro key val hm
              unfold simStep snapshotStep bgSimProgram simOp at hm
              simp only [hmode, hph, setAt_self_eq] at hm
              cases hm
        | idle =>
            unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hph] using And.intro hph_ok hbuf_ok
        | finalized _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hph] using And.intro hph_ok hbuf_ok
    | dispatch =>
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                constructor
                · intro key val hval
                  unfold simStep snapshotStep bgSimProgram simOp at hval
                  simp only [hmode, hv, hph, setAt_self_eq] at hval
                  by_cases hk : key = ⟨(c.state q).cursor, 0⟩
                  · subst hk
                    simp only [upd_self, SafeAgreement.LocalPhase.val?] at hval
                    injection hval with hveq
                    subst hveq
                    dsimp only [ValidPayloadFor]
                    rw [hinp q]
                  · simp only [upd_ne _ _ hk] at hval
                    exact hph_ok key val hval
                · intro key val hm
                  unfold simStep snapshotStep bgSimProgram simOp at hm
                  simp only [hmode, hv, hph, setAt_self_eq] at hm
                  cases hm
            | finalized _ =>
                constructor
                · intro key val hval
                  unfold simStep snapshotStep bgSimProgram simOp at hval
                  simp only [hmode, hv, hph, setAt_self_eq] at hval
                  cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                  | none => rw [hpv] at hval; exact hph_ok key val hval
                  | some res =>
                      rw [hpv] at hval
                      cases res <;> exact hph_ok key val hval
                · intro key val hm
                  unfold simStep snapshotStep bgSimProgram simOp at hm
                  simp only [hmode, hv, hph, setAt_self_eq] at hm
                  cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                  | none => simp [hpv] at hm
                  | some res =>
                      cases res <;> simp [hpv] at hm
            | published _ =>
                unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hv, hph] using And.intro hph_ok hbuf_ok
            | snapshotted _ _ =>
                unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hv, hph] using And.intro hph_ok hbuf_ok
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                constructor
                · intro key val' hval
                  unfold simStep snapshotStep bgSimProgram simOp at hval
                  simp only [hmode, hv, hop, setAt_self_eq] at hval
                  exact hph_ok key val' hval
                · intro key val' hm
                  unfold simStep snapshotStep bgSimProgram simOp at hm
                  simp only [hmode, hv, hop, setAt_self_eq] at hm
                  cases hm
            | read cont =>
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ with
                | idle =>
                    constructor
                    · intro key val hval
                      unfold simStep snapshotStep bgSimProgram simOp at hval
                      simp only [hmode, hv, hop, hph, setAt_self_eq] at hval
                      exact hph_ok key val hval
                    · intro key val hm
                      unfold simStep snapshotStep bgSimProgram simOp at hm
                      simp only [hmode, hv, hop, hph, setAt_self_eq] at hm
                      injection hm with hk hval
                      subst hk; subst hval
                      exact ⟨sampleWrites c.memory, rfl⟩
                | finalized _ =>
                    constructor
                    · intro key val hval
                      unfold simStep snapshotStep bgSimProgram simOp at hval
                      simp only [hmode, hv, hop, hph, setAt_self_eq] at hval
                      cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                      | none => rw [hpv] at hval; exact hph_ok key val hval
                      | some res =>
                          rw [hpv] at hval
                          cases res <;> exact hph_ok key val hval
                    · intro key val hm
                      unfold simStep snapshotStep bgSimProgram simOp at hm
                      simp only [hmode, hv, hop, hph, setAt_self_eq] at hm
                      cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                      | none => simp [hpv] at hm
                      | some res =>
                          cases res <;> simp [hpv] at hm
                | published _ =>
                    unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hv, hop, hph] using And.intro hph_ok hbuf_ok
                | snapshotted _ _ =>
                    unfold simStep snapshotStep bgSimProgram simOp; simpa only [hmode, hv, hop, hph] using And.intro hph_ok hbuf_ok
            | decide val next =>
                constructor
                · intro key val' hval
                  unfold simStep snapshotStep bgSimProgram simOp at hval
                  cases hem : (c.state q).emittedDecision <;>
                    (simp only [hmode, hv, hop, hem, setAt_self_eq] at hval; exact hph_ok key val' hval)
                · intro key val' hm
                  unfold simStep snapshotStep bgSimProgram simOp at hm
                  cases hem : (c.state q).emittedDecision <;>
                    (simp only [hmode, hv, hop, hem, setAt_self_eq] at hm; cases hm)
            | noop =>
                constructor
                · intro key val hval
                  unfold simStep snapshotStep bgSimProgram simOp at hval
                  simp only [hmode, hv, hop, setAt_self_eq] at hval
                  exact hph_ok key val hval
                · intro key val hm
                  unfold simStep snapshotStep bgSimProgram simOp at hm
                  simp only [hmode, hv, hop, setAt_self_eq] at hm
                  cases hm
  · rw [simStep, snapshotStep_state_ne _ _ hq]
    exact hpay q

theorem payloadInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    PayloadInvariant inputs c :=
  simReachable_ind T hn inputs (payloadInvariant_init T hn inputs)
    (fun c' p hr hc => payloadInvariant_step T hn (inputInvariant_reachable T hn inputs hr) hc p)
    hreach

/-- Every non-idle shared-memory slot `(c.memory p).slots key` in a reachable configuration
carries a valid tagged payload for `(p, key)`. -/
theorem slot_payload_valid {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {key : InstanceKey n}
    {val : AgreementVal n k Input Shared}
    (hslot : ((c.memory p).slots key).val? = some val) :
    ValidPayloadFor inputs p key val := by
  have hmatch := (projectInstance_wellFormed T hn inputs hreach key).slotMatch p
  dsimp only [projectInstance] at hmatch
  have hph : ((c.state p).saPhase key).val? = some val := by
    cases hloc : (c.state p).saPhase key with
    | idle =>
        rw [hloc] at hmatch
        rw [hmatch] at hslot
        cases hslot
    | published v =>
        rw [hloc] at hmatch
        rw [hmatch] at hslot
        exact hslot
    | snapshotted v saw =>
        rw [hloc] at hmatch
        rw [hmatch] at hslot
        exact hslot
    | finalized v =>
        rw [hloc] at hmatch
        cases hmatch with
        | inl hb => rw [hb] at hslot; exact hslot
        | inr hc => rw [hc] at hslot; exact hslot
  exact (payloadInvariant_reachable T hn inputs hreach p).1 key val hph

/-- Every non-idle slot in an input-agreement instance (`opIdx = 0`) holds `.inputVal (inputs p)`. -/
theorem input_slot_eq_physical_input {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {j : Fin n}
    {val : AgreementVal n k Input Shared}
    (hslot : ((c.memory p).slots ⟨j, 0⟩).val? = some val) :
    val = .inputVal (inputs p) :=
  slot_payload_valid T hn inputs hreach hslot

/-- Every non-idle slot in a virtual-read instance (`opIdx = s + 1`) holds a `.scanVal`. -/
theorem read_slot_is_scanVal {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {j : Fin n} {s : Nat}
    {val : AgreementVal n k Input Shared}
    (hslot : ((c.memory p).slots ⟨j, s + 1⟩).val? = some val) :
    ∃ snap, val = .scanVal snap :=
  slot_payload_valid T hn inputs hreach hslot

/-! ## Versioned Virtual Writes: Coherence and No-Skipping Monotonicity -/

/-- Coherence between each simulator's local virtual actor state `vstate j` and the
versioned write entry published in its own shared-memory row `writes j`. -/
def WriteVersionInvariant {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ (p : Fin (k + 1)) (j : Fin n),
    match (c.state p).vstate j with
    | .uninitialized =>
        (c.memory p).writes j = ⟨0, T.initMemory j⟩
    | .running _ _ wc =>
        ((c.memory p).writes j).version = wc ∧
        (wc = 0 → ((c.memory p).writes j).value = T.initMemory j)

theorem writeVersionInvariant_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) :
    WriteVersionInvariant T (simInit T hn inputs) :=
  fun _ _ => rfl

theorem writeVersionInvariant_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V}
    (hown : OwnRowInvariant c) (hw : WriteVersionInvariant T c)
    (p : Fin (k + 1)) :
    WriteVersionInvariant T (simStep T hn c p) := by
  intro q j
  by_cases hq : q = p
  · subst hq
    have hqj := hw q j
    have hownq := hown q
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        cases hph : (c.state q).saPhase key with
        | idle =>
            unfold simStep snapshotStep bgSimProgram simOp
            simp only [hmode, hph, setAt_self_eq, rowSetSlot_writes, hownq]
            exact hqj
        | published _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hph]; exact hqj
        | snapshotted _ _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hph]; exact hqj
        | finalized _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hph]; exact hqj
    | inPropose key =>
        cases hph : (c.state q).saPhase key with
        | published _ =>
            unfold simStep snapshotStep bgSimProgram simOp
            simp only [hmode, hph, setAt_self_eq]
            exact hqj
        | snapshotted _ _ =>
            unfold simStep snapshotStep bgSimProgram simOp
            simp only [hmode, hph, setAt_self_eq, rowSetSlot_writes, hownq]
            exact hqj
        | idle =>
            unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hph]; exact hqj
        | finalized _ =>
            unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hph]; exact hqj
    | dispatch =>
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                unfold simStep snapshotStep bgSimProgram simOp
                simp only [hmode, hv, hph, setAt_self_eq, rowSetSlot_writes, hownq]
                exact hqj
            | finalized _ =>
                unfold simStep snapshotStep bgSimProgram simOp
                simp only [hmode, hv, hph, setAt_self_eq]
                cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none => exact hqj
                | some res =>
                    cases res with
                    | scanVal _ => exact hqj
                    | inputVal inp =>
                        by_cases hj : j = (c.state q).cursor
                        · subst hj
                          simp only [upd_self]
                          rw [hv] at hqj
                          rw [hqj]
                          exact ⟨rfl, fun _ => rfl⟩
                        · simp only [upd_ne _ _ hj]
                          exact hqj
            | published _ =>
                unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hv, hph]; exact hqj
            | snapshotted _ _ =>
                unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hv, hph]; exact hqj
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                unfold simStep snapshotStep bgSimProgram simOp
                simp only [hmode, hv, hop, setAt_self_eq, rowSetWrite_writes]
                by_cases hj : j = (c.state q).cursor
                · subst hj
                  simp only [upd_self]
                  exact ⟨True.intro, fun h0 => by cases h0⟩
                · simp only [upd_ne _ _ hj, hownq]
                  exact hqj
            | read cont =>
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ with
                | idle =>
                    unfold simStep snapshotStep bgSimProgram simOp
                    simp only [hmode, hv, hop, hph, setAt_self_eq]
                    exact hqj
                | finalized _ =>
                    unfold simStep snapshotStep bgSimProgram simOp
                    simp only [hmode, hv, hop, hph, setAt_self_eq]
                    cases SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, stepIdx + 1⟩) with
                    | none => exact hqj
                    | some res =>
                        cases res with
                        | inputVal _ => exact hqj
                        | scanVal snap =>
                            by_cases hj : j = (c.state q).cursor
                            · subst hj
                              simp only [upd_self]
                              rw [hv] at hqj
                              exact hqj
                            · simp only [upd_ne _ _ hj]
                              exact hqj
                | published _ =>
                    unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hv, hop, hph]; exact hqj
                | snapshotted _ _ =>
                    unfold simStep snapshotStep bgSimProgram simOp; simp only [hmode, hv, hop, hph]; exact hqj
            | decide val next =>
                unfold simStep snapshotStep bgSimProgram simOp
                cases hem : (c.state q).emittedDecision <;>
                · simp only [hmode, hv, hop, hem, setAt_self_eq]
                  by_cases hj : j = (c.state q).cursor
                  · subst hj
                    simp only [upd_self]
                    rw [hv] at hqj
                    exact hqj
                  · simp only [upd_ne _ _ hj]
                    exact hqj
            | noop =>
                unfold simStep snapshotStep bgSimProgram simOp
                simp only [hmode, hv, hop, setAt_self_eq]
                exact hqj
  · rw [simStep, snapshotStep_state_ne _ _ hq, snapshotStep_memory_ne _ _ hq]
    exact hw q j

theorem writeVersionInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    WriteVersionInvariant T c :=
  simReachable_ind T hn inputs (writeVersionInvariant_init T hn inputs)
    (fun _ p hr hc => writeVersionInvariant_step T hn (ownRowInvariant_reachable T hn inputs hr) hc p)
    hreach

/-- Version `0` in `sampleWrites` always yields the virtual initial memory value `T.initMemory j`. -/
theorem sampleWrites_zero_eq_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    {c : SimConfig n k Input Local Shared V} (hw : WriteVersionInvariant T c)
    (j : Fin n) (h0 : (sampleWrites c.memory j).version = 0) :
    (sampleWrites c.memory j).value = T.initMemory j := by
  have hsrc := sampleWrites_source c.memory j
  have hws := hw (sampleWrites c.memory j).source j
  cases hv : (c.state (sampleWrites c.memory j).source).vstate j with
  | uninitialized =>
      rw [hv] at hws
      rw [hsrc] at hws
      exact congrArg WriteEntry.value hws
  | running _ _ wc =>
      rw [hv] at hws
      rcases hws with ⟨hver, hval⟩
      rw [hsrc, h0] at hver
      have hwc0 : wc = 0 := hver.symm
      have hval' := hval hwc0
      rw [hsrc] at hval'
      exact hval'

/-- No virtual write version is ever skipped: in a single physical step by `p`, every row's
entry for virtual actor `j` is either unchanged or (`q = p`) increments its version by `1`. -/
theorem writeVersion_step_no_skip {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V}
    (hown : OwnRowInvariant c) (hw : WriteVersionInvariant T c)
    (p q : Fin (k + 1)) (j : Fin n) :
    ((simStep T hn c p).memory q).writes j = (c.memory q).writes j ∨
    (q = p ∧
     (((simStep T hn c p).memory p).writes j).version = ((c.memory p).writes j).version + 1) := by
  by_cases hq : q = p
  · subst hq
    have hownq := hown q
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        left
        cases hph : (c.state q).saPhase key <;>
          (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq, hownq])
    | inPropose key =>
        left
        cases hph : (c.state q).saPhase key <;>
          (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq, hownq])
    | dispatch =>
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            left
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ <;>
              (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hph, setAt_self_eq, hownq])
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                by_cases hj : j = (c.state q).cursor
                · subst hj
                  right
                  refine ⟨rfl, ?_⟩
                  have hwc := hw q (c.state q).cursor
                  rw [hv] at hwc
                  unfold simStep snapshotStep bgSimProgram simOp
                  simp only [hmode, hv, hop, setAt_self_eq, rowSetWrite_writes, upd_self]
                  exact congrArg (· + 1) hwc.1.symm
                · left
                  unfold simStep snapshotStep bgSimProgram simOp
                  simp [hmode, hv, hop, setAt_self_eq, rowSetWrite_writes, upd_ne _ _ hj, hownq]
            | read _ =>
                left
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ <;>
                  (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph])
            | decide _ _ =>
                left
                cases hem : (c.state q).emittedDecision <;>
                  (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hem])
            | noop =>
                left
                unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop]
  · left
    rw [simStep, snapshotStep_memory_ne _ _ hq]

/-- Virtual write versions in every simulator's row are monotonically non-decreasing along runs. -/
theorem writeVersion_run_mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V}
    (hown : OwnRowInvariant c) (hw : WriteVersionInvariant T c)
    (σ : List (Fin (k + 1))) (q : Fin (k + 1)) (j : Fin n) :
    ((c.memory q).writes j).version ≤ (((simRun T hn c σ).memory q).writes j).version := by
  induction σ generalizing c with
  | nil => exact Nat.le_refl _
  | cons p σ ih =>
      have hown' := ownRowInvariant_step T hn hown p
      have hw' := writeVersionInvariant_step T hn hown hw p
      have hstep : ((c.memory q).writes j).version ≤ (((simStep T hn c p).memory q).writes j).version := by
        rcases writeVersion_step_no_skip T hn hown hw p q j with heq | ⟨rfl, hinc⟩
        · rw [heq]
        · omega
      exact Nat.le_trans hstep (ih hown' hw')

/-! ## Settled Agreement and Coherent Virtual Replay -/

/-- A safe-agreement instance state `s` is *settled* at value `v` if some earlier
well-formed state `s₀` probed to `(w, v)` and `s` is reachable from `s₀`. By
`SafeAgreement.ReachableFrom.freeze`, the settled value is immutable and unique. -/
def Settled {m : Nat} {α : Type} (s : SafeAgreement.State m α) (v : α) : Prop :=
  ∃ (s₀ : SafeAgreement.State m α) (w : Fin m),
    SafeAgreement.WellFormed s₀ ∧
    SafeAgreement.probe s₀.slots = some (w, v) ∧
    SafeAgreement.ReachableFrom s₀ s

theorem Settled.of_probe {m : Nat} {α : Type} {s : SafeAgreement.State m α}
    {w : Fin m} {v : α}
    (wf : SafeAgreement.WellFormed s) (hp : SafeAgreement.probe s.slots = some (w, v)) :
    Settled s v :=
  ⟨s, w, wf, hp, SafeAgreement.ReachableFrom.refl⟩

theorem Settled.of_probeVal {m : Nat} {α : Type} {s : SafeAgreement.State m α} {v : α}
    (wf : SafeAgreement.WellFormed s) (hp : SafeAgreement.probeVal s.slots = some v) :
    Settled s v := by
  rcases probe_of_probeVal_eq_some hp with ⟨w, hpw⟩
  exact Settled.of_probe wf hpw

theorem Settled.mono {m : Nat} {α : Type} {s₁ s₂ : SafeAgreement.State m α} {v : α}
    (hs : Settled s₁ v) (hr : SafeAgreement.ReachableFrom s₁ s₂) :
    Settled s₂ v := by
  rcases hs with ⟨s₀, w, wf₀, hp₀, hr₀⟩
  exact ⟨s₀, w, wf₀, hp₀, reachableFrom_trans hr₀ hr⟩

theorem Settled.leastCommitted {m : Nat} {α : Type} {s : SafeAgreement.State m α} {v : α}
    (hs : Settled s v) :
    ∃ w : Fin m, SafeAgreement.leastCommitted s.slots = some (w, v) := by
  rcases hs with ⟨s₀, w, wf₀, hp₀, hr₀⟩
  exact ⟨w, (SafeAgreement.ReachableFrom.freeze wf₀ hp₀ hr₀).2⟩

theorem Settled.unique {m : Nat} {α : Type} {s : SafeAgreement.State m α} {v₁ v₂ : α}
    (h₁ : Settled s v₁) (h₂ : Settled s v₂) :
    v₁ = v₂ := by
  rcases h₁.leastCommitted with ⟨w₁, hl₁⟩
  rcases h₂.leastCommitted with ⟨w₂, hl₂⟩
  rw [hl₁] at hl₂
  injection hl₂ with hp
  exact congrArg Prod.snd hp

/-- Deterministic virtual replay relation for virtual actor `j` in configuration `c`:
`VirtReplay T c j stepIdx vlocal wc` holds when `j`'s input agreement `⟨j, 0⟩` and
all virtual-read agreements used along the first `stepIdx` steps of `j` are `Settled`
in `c`, and executing `T` deterministically reaches `(vlocal, wc)`. -/
inductive VirtReplay {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    (c : SimConfig n k Input Local Shared V) (j : Fin n) :
    Nat → Local → Nat → Prop where
  | init {inp : Input} :
      Settled (projectInstance c ⟨j, 0⟩) (.inputVal inp) →
      VirtReplay T c j 0 (T.initState j inp) 0
  | put {stepIdx wc : Nat} {vlocal next : Local} {val : Shared} :
      VirtReplay T c j stepIdx vlocal wc →
      T.op j vlocal = .put val next →
      VirtReplay T c j (stepIdx + 1) next (wc + 1)
  | read {stepIdx wc : Nat} {vlocal : Local} {cont : (Fin n → Shared) → Local}
      {snap : Fin n → SampledWrite k Shared} :
      VirtReplay T c j stepIdx vlocal wc →
      T.op j vlocal = .read cont →
      Settled (projectInstance c ⟨j, stepIdx + 1⟩) (.scanVal snap) →
      VirtReplay T c j (stepIdx + 1) (cont (fun u => (snap u).value)) wc
  | decide {stepIdx wc : Nat} {vlocal next : Local} {val : V} :
      VirtReplay T c j stepIdx vlocal wc →
      T.op j vlocal = .decide val next →
      VirtReplay T c j (stepIdx + 1) next wc

theorem VirtReplay.mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (hown : OwnRowInvariant c)
    (σ : List (Fin (k + 1))) {j : Fin n} {stepIdx wc : Nat} {vlocal : Local}
    (hr : VirtReplay T c j stepIdx vlocal wc) :
    VirtReplay T (simRun T hn c σ) j stepIdx vlocal wc := by
  induction hr with
  | init hs =>
      exact .init (hs.mono (projectInstance_reachableFrom T hn hown σ ⟨j, 0⟩))
  | put _ hop ih =>
      exact .put ih hop
  | read _ hop hs ih =>
      exact .read ih hop (hs.mono (projectInstance_reachableFrom T hn hown σ _))
  | decide _ hop ih =>
      exact .decide ih hop

theorem VirtReplay.unique {n k : Nat} {Input Local Shared V : Type}
    {T : SnapshotProgram n Input Local Shared V}
    {c : SimConfig n k Input Local Shared V} {j : Fin n} :
    ∀ {stepIdx : Nat} {v₁ v₂ : Local} {wc₁ wc₂ : Nat},
      VirtReplay T c j stepIdx v₁ wc₁ →
      VirtReplay T c j stepIdx v₂ wc₂ →
      v₁ = v₂ ∧ wc₁ = wc₂
  | 0, _, _, _, _, .init hs₁, .init hs₂ => by
      have heq := Settled.unique hs₁ hs₂
      injection heq with hinp
      subst hinp
      exact ⟨rfl, rfl⟩
  | _ + 1, _, _, _, _, h₁, h₂ => by
      cases h₁ with
      | put hp₁ hop₁ =>
          cases h₂ with
          | put hp₂ hop₂ =>
              have ⟨hv, hwc⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; subst hwc
              rw [hop₁] at hop₂
              injection hop₂ with _ hnext
              subst hnext
              exact ⟨rfl, rfl⟩
          | read hp₂ hop₂ _ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
          | decide hp₂ hop₂ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
      | read hp₁ hop₁ hs₁ =>
          cases h₂ with
          | put hp₂ hop₂ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
          | read hp₂ hop₂ hs₂ =>
              have ⟨hv, hwc⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; subst hwc
              rw [hop₁] at hop₂
              injection hop₂ with hcont
              subst hcont
              have hsnap := Settled.unique hs₁ hs₂
              injection hsnap with hsnap'
              subst hsnap'
              exact ⟨rfl, rfl⟩
          | decide hp₂ hop₂ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
      | decide hp₁ hop₁ =>
          cases h₂ with
          | put hp₂ hop₂ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
          | read hp₂ hop₂ _ =>
              have ⟨hv, _⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; rw [hop₁] at hop₂; cases hop₂
          | decide hp₂ hop₂ =>
              have ⟨hv, hwc⟩ := VirtReplay.unique hp₁ hp₂
              subst hv; subst hwc
              rw [hop₁] at hop₂
              injection hop₂ with _ hnext
              subst hnext
              exact ⟨rfl, rfl⟩

theorem VirtReplay.wc_le_of_step_le {n k : Nat} {Input Local Shared V : Type}
    {T : SnapshotProgram n Input Local Shared V}
    {c : SimConfig n k Input Local Shared V} {j : Fin n}
    {s₁ s₂ : Nat} {v₁ v₂ : Local} {wc₁ wc₂ : Nat}
    (h₁ : VirtReplay T c j s₁ v₁ wc₁)
    (h₂ : VirtReplay T c j s₂ v₂ wc₂)
    (hle : s₁ ≤ s₂) :
    wc₁ ≤ wc₂ := by
  induction h₂ with
  | init hs =>
      have hs0 : s₁ = 0 := Nat.eq_zero_of_le_zero hle
      subst hs0
      exact Nat.le_of_eq (VirtReplay.unique h₁ (.init hs)).2
  | @put s' wc' v' next val hp hop ih =>
      by_cases hlt : s₁ ≤ s'
      · exact Nat.le_trans (ih hlt) (Nat.le_succ wc')
      · have heq : s₁ = s' + 1 := by omega
        subst heq
        exact Nat.le_of_eq (VirtReplay.unique h₁ (.put hp hop)).2
  | @read s' wc' v' cont snap hp hop hs ih =>
      by_cases hlt : s₁ ≤ s'
      · exact ih hlt
      · have heq : s₁ = s' + 1 := by omega
        subst heq
        exact Nat.le_of_eq (VirtReplay.unique h₁ (.read hp hop hs)).2
  | @decide s' wc' v' next val hp hop ih =>
      by_cases hlt : s₁ ≤ s'
      · exact ih hlt
      · have heq : s₁ = s' + 1 := by omega
        subst heq
        exact Nat.le_of_eq (VirtReplay.unique h₁ (.decide hp hop)).2

/-- Every simulator's local virtual-actor state `vstate j` follows the unique settled
deterministic replay `VirtReplay`. -/
def VirtReplayInvariant {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    (c : SimConfig n k Input Local Shared V) : Prop :=
  ∀ (p : Fin (k + 1)) (j : Fin n) (vlocal : Local) (stepIdx wc : Nat),
    (c.state p).vstate j = .running vlocal stepIdx wc →
    VirtReplay T c j stepIdx vlocal wc

theorem virtReplayInvariant_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) :
    VirtReplayInvariant T c := by
  refine simReachable_ind T hn inputs (fun _ _ _ _ _ h => by cases h) ?_ hreach
  intro c p hrc ih q j vlocal stepIdx wc hvq
  have hown := ownRowInvariant_reachable T hn inputs hrc
  by_cases hq : q = p
  · subst hq
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        have hvold : (c.state q).vstate j = .running vlocal stepIdx wc := by
          unfold simStep snapshotStep bgSimProgram simOp at hvq
          cases hph : (c.state q).saPhase key <;> simpa [hmode, hph, setAt_self_eq] using hvq
        exact (ih q j vlocal stepIdx wc hvold).mono T hn hown [q]
    | inPropose key =>
        have hvold : (c.state q).vstate j = .running vlocal stepIdx wc := by
          unfold simStep snapshotStep bgSimProgram simOp at hvq
          cases hph : (c.state q).saPhase key <;> simpa [hmode, hph, setAt_self_eq] using hvq
        exact (ih q j vlocal stepIdx wc hvold).mono T hn hown [q]
    | dispatch =>
        cases hvcur : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ with
            | idle =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hph, setAt_self_eq] at hvq
                exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
            | published _ =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hph] at hvq
                exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
            | snapshotted _ _ =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hph] at hvq
                exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
            | finalized _ =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hph, setAt_self_eq] at hvq
                cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, 0⟩) with
                | none =>
                    rw [hpv] at hvq
                    exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                | some res =>
                    rw [hpv] at hvq
                    cases res with
                    | scanVal _ =>
                        exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                    | inputVal inp =>
                        by_cases hj : j = (c.state q).cursor
                        · subst hj
                          simp only [upd_self] at hvq
                          injection hvq with hvl hs hwc
                          subst hvl; subst hs; subst hwc
                          have wf := projectInstance_wellFormed T hn inputs hrc ⟨(c.state q).cursor, 0⟩
                          have hset : Settled (projectInstance c ⟨(c.state q).cursor, 0⟩) (.inputVal inp) :=
                            Settled.of_probeVal wf hpv
                          exact .init (hset.mono (projectInstance_reachableFrom T hn hown [q] _))
                        · simp only [upd_ne _ _ hj] at hvq
                          exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
        | running vl₀ s₀ wc₀ =>
            cases hop : T.op (c.state q).cursor vl₀ with
            | put val next =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hop, setAt_self_eq] at hvq
                by_cases hj : j = (c.state q).cursor
                · subst hj
                  simp only [upd_self] at hvq
                  injection hvq with hvl hs hwc
                  subst hvl; subst hs; subst hwc
                  exact .put ((ih q (c.state q).cursor vl₀ s₀ wc₀ hvcur).mono T hn hown [q]) hop
                · simp only [upd_ne _ _ hj] at hvq
                  exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
            | read cont =>
                cases hph : (c.state q).saPhase ⟨(c.state q).cursor, s₀ + 1⟩ with
                | idle =>
                    unfold simStep snapshotStep bgSimProgram simOp at hvq
                    simp only [hmode, hvcur, hop, hph, setAt_self_eq] at hvq
                    exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                | published _ =>
                    unfold simStep snapshotStep bgSimProgram simOp at hvq
                    simp only [hmode, hvcur, hop, hph] at hvq
                    exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                | snapshotted _ _ =>
                    unfold simStep snapshotStep bgSimProgram simOp at hvq
                    simp only [hmode, hvcur, hop, hph] at hvq
                    exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                | finalized _ =>
                    unfold simStep snapshotStep bgSimProgram simOp at hvq
                    simp only [hmode, hvcur, hop, hph, setAt_self_eq] at hvq
                    cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state q).cursor, s₀ + 1⟩) with
                    | none =>
                        rw [hpv] at hvq
                        exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                    | some res =>
                        rw [hpv] at hvq
                        cases res with
                        | inputVal _ =>
                            exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
                        | scanVal snap =>
                            by_cases hj : j = (c.state q).cursor
                            · subst hj
                              simp only [upd_self] at hvq
                              injection hvq with hvl hs hwc
                              subst hvl; subst hs; subst hwc
                              have wf := projectInstance_wellFormed T hn inputs hrc ⟨(c.state q).cursor, s₀ + 1⟩
                              have hset : Settled (projectInstance c ⟨(c.state q).cursor, s₀ + 1⟩) (.scanVal snap) :=
                                Settled.of_probeVal wf hpv
                              exact .read
                                ((ih q (c.state q).cursor vl₀ s₀ wc₀ hvcur).mono T hn hown [q])
                                hop
                                (hset.mono (projectInstance_reachableFrom T hn hown [q] _))
                            · simp only [upd_ne _ _ hj] at hvq
                              exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
            | decide val next =>
                have hvq' : upd (c.state q).vstate (c.state q).cursor (.running next (s₀ + 1) wc₀) j =
                    .running vlocal stepIdx wc := by
                  unfold simStep snapshotStep bgSimProgram simOp at hvq
                  cases hem : (c.state q).emittedDecision <;>
                    simpa [hmode, hvcur, hop, hem, setAt_self_eq] using hvq
                by_cases hj : j = (c.state q).cursor
                · subst hj
                  simp only [upd_self] at hvq'
                  injection hvq' with hvl hs hwc
                  subst hvl; subst hs; subst hwc
                  exact .decide ((ih q (c.state q).cursor vl₀ s₀ wc₀ hvcur).mono T hn hown [q]) hop
                · simp only [upd_ne _ _ hj] at hvq'
                  exact (ih q j vlocal stepIdx wc hvq').mono T hn hown [q]
            | noop =>
                unfold simStep snapshotStep bgSimProgram simOp at hvq
                simp only [hmode, hvcur, hop, setAt_self_eq] at hvq
                exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [q]
  · rw [simStep, snapshotStep_state_ne _ _ hq] at hvq
    exact (ih q j vlocal stepIdx wc hvq).mono T hn hown [p]

/-- Any two physical simulators at the same virtual step `stepIdx` of virtual actor `j`
agree on `j`'s virtual local state and write count. -/
theorem same_virtual_step_same_state {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p₁ p₂ : Fin (k + 1)} {j : Fin n}
    {stepIdx wc₁ wc₂ : Nat} {v₁ v₂ : Local}
    (h₁ : (c.state p₁).vstate j = .running v₁ stepIdx wc₁)
    (h₂ : (c.state p₂).vstate j = .running v₂ stepIdx wc₂) :
    v₁ = v₂ ∧ wc₁ = wc₂ :=
  VirtReplay.unique
    (virtReplayInvariant_reachable T hn inputs hreach p₁ j v₁ stepIdx wc₁ h₁)
    (virtReplayInvariant_reachable T hn inputs hreach p₂ j v₂ stepIdx wc₂ h₂)

/-- The `w`-th virtual write value of virtual actor `j` along `VirtReplay`. -/
inductive VirtWriteAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    (c : SimConfig n k Input Local Shared V) (j : Fin n) :
    Nat → Shared → Prop where
  | zero : VirtWriteAt T c j 0 (T.initMemory j)
  | put {stepIdx wc : Nat} {vlocal next : Local} {val : Shared} :
      VirtReplay T c j stepIdx vlocal wc →
      T.op j vlocal = .put val next →
      VirtWriteAt T c j (wc + 1) val

theorem VirtWriteAt.mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (hown : OwnRowInvariant c)
    (σ : List (Fin (k + 1))) {j : Fin n} {w : Nat} {val : Shared}
    (hw : VirtWriteAt T c j w val) :
    VirtWriteAt T (simRun T hn c σ) j w val := by
  cases hw with
  | zero => exact .zero
  | put hr hop => exact .put (hr.mono T hn hown σ) hop

/-- Every virtual write version `w` of virtual actor `j` has a unique value across the simulation. -/
theorem VirtWriteAt.unique {n k : Nat} {Input Local Shared V : Type}
    {T : SnapshotProgram n Input Local Shared V}
    {c : SimConfig n k Input Local Shared V} {j : Fin n}
    {w : Nat} {val₁ val₂ : Shared}
    (h₁ : VirtWriteAt T c j w val₁) (h₂ : VirtWriteAt T c j w val₂) :
    val₁ = val₂ := by
  cases h₁ with
  | zero =>
      cases h₂; rfl
  | @put s₁ wc v₁ next₁ val₁ hr₁ hop₁ =>
      cases h₂ with
      | @put s₂ _ v₂ next₂ val₂ hr₂ hop₂ =>
          have hs : s₁ = s₂ := by
            by_cases hlt : s₁ < s₂
            · have hle := VirtReplay.wc_le_of_step_le (.put hr₁ hop₁) hr₂ (Nat.succ_le_of_lt hlt)
              omega
            · by_cases hgt : s₂ < s₁
              · have hle := VirtReplay.wc_le_of_step_le (.put hr₂ hop₂) hr₁ (Nat.succ_le_of_lt hgt)
                omega
              · omega
          subst hs
          have ⟨hv, _⟩ := VirtReplay.unique hr₁ hr₂
          subst hv
          rw [hop₁] at hop₂
          injection hop₂

/-- Every virtual write published in any physical simulator's row matches `VirtWriteAt`. -/
theorem writeAt_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) (p : Fin (k + 1)) (j : Fin n) :
    VirtWriteAt T c j ((c.memory p).writes j).version ((c.memory p).writes j).value := by
  revert p j
  refine simReachable_ind T hn inputs
    (P := fun c => ∀ p j, VirtWriteAt T c j ((c.memory p).writes j).version ((c.memory p).writes j).value)
    (fun _ _ => VirtWriteAt.zero) ?_ hreach
  intro c p hrc ih q j
  have hown := ownRowInvariant_reachable T hn inputs hrc
  by_cases hq : q = p
  · subst hq
    have hownq := hown q
    cases hmode : (c.state q).mode with
    | readyToPublish key val =>
        have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
          cases hph : (c.state q).saPhase key <;>
            (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq, hownq])
        rw [hsame]; exact (ih q j).mono T hn hown [q]
    | inPropose key =>
        have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
          cases hph : (c.state q).saPhase key <;>
            (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hph, setAt_self_eq, hownq])
        rw [hsame]; exact (ih q j).mono T hn hown [q]
    | dispatch =>
        cases hv : (c.state q).vstate (c.state q).cursor with
        | uninitialized =>
            have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
              cases hph : (c.state q).saPhase ⟨(c.state q).cursor, 0⟩ <;>
                (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hph, setAt_self_eq, hownq])
            rw [hsame]; exact (ih q j).mono T hn hown [q]
        | running vlocal stepIdx wc =>
            cases hop : T.op (c.state q).cursor vlocal with
            | put val next =>
                by_cases hj : j = (c.state q).cursor
                · subst hj
                  unfold simStep snapshotStep bgSimProgram simOp
                  simp only [hmode, hv, hop, setAt_self_eq, rowSetWrite_writes, upd_self]
                  have hr := virtReplayInvariant_reachable T hn inputs hrc q (c.state q).cursor vlocal stepIdx wc hv
                  have hr' := hr.mono T hn hown [q]
                  simp only [simRun_singleton, simStep, snapshotStep, bgSimProgram, simOp, hmode, hv, hop] at hr'
                  exact .put hr' hop
                · have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
                    unfold simStep snapshotStep bgSimProgram simOp
                    simp [hmode, hv, hop, setAt_self_eq, rowSetWrite_writes, upd_ne _ _ hj, hownq]
                  rw [hsame]; exact (ih q j).mono T hn hown [q]
            | read _ =>
                have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
                  cases hph : (c.state q).saPhase ⟨(c.state q).cursor, stepIdx + 1⟩ <;>
                    (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hph])
                rw [hsame]; exact (ih q j).mono T hn hown [q]
            | decide _ _ =>
                have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
                  cases hem : (c.state q).emittedDecision <;>
                    (unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop, hem])
                rw [hsame]; exact (ih q j).mono T hn hown [q]
            | noop =>
                have hsame : ((simStep T hn c q).memory q).writes j = (c.memory q).writes j := by
                  unfold simStep snapshotStep bgSimProgram simOp; simp [hmode, hv, hop]
                rw [hsame]; exact (ih q j).mono T hn hown [q]
  · rw [simStep, snapshotStep_memory_ne _ _ hq]
    exact (ih q j).mono T hn hown [p]

/-- A decision value `v` is witnessed by some virtual actor's settled replay in `c`. -/
def VirtDecisionAt {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V)
    (c : SimConfig n k Input Local Shared V) (v : V) : Prop :=
  ∃ (j : Fin n) (stepIdx wc : Nat) (vlocal next : Local),
    VirtReplay T c j stepIdx vlocal wc ∧ T.op j vlocal = .decide v next

theorem VirtDecisionAt.mono {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} (hown : OwnRowInvariant c)
    (σ : List (Fin (k + 1))) {v : V}
    (hd : VirtDecisionAt T c v) :
    VirtDecisionAt T (simRun T hn c σ) v := by
  rcases hd with ⟨j, stepIdx, wc, vlocal, next, hr, hop⟩
  exact ⟨j, stepIdx, wc, vlocal, next, hr.mono T hn hown σ, hop⟩

/-- Every decision emitted by any physical simulator in a reachable configuration is a
genuine virtual decision along the coherent settled replay. -/
theorem decisionAt_reachable {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {d : EmittedDecision (k + 1) V}
    (hd : d ∈ c.decisions) :
    VirtDecisionAt T c d.value := by
  revert d
  refine simReachable_ind T hn inputs (P := fun c => ∀ {d : EmittedDecision (k + 1) V}, d ∈ c.decisions → VirtDecisionAt T c d.value) (fun {_} h => by cases h) ?_ hreach
  intro c p hrc ih d hd
  have hown := ownRowInvariant_reachable T hn inputs hrc
  cases hmode : (c.state p).mode with
  | readyToPublish key val =>
      have hd' : d ∈ c.decisions := by
        cases hph : (c.state p).saPhase key <;>
          (unfold simStep snapshotStep bgSimProgram simOp at hd; simpa [hmode, hph] using hd)
      exact (ih hd').mono T hn hown [p]
  | inPropose key =>
      have hd' : d ∈ c.decisions := by
        cases hph : (c.state p).saPhase key <;>
          (unfold simStep snapshotStep bgSimProgram simOp at hd; simpa [hmode, hph] using hd)
      exact (ih hd').mono T hn hown [p]
  | dispatch =>
      cases hv : (c.state p).vstate (c.state p).cursor with
      | uninitialized =>
          have hd' : d ∈ c.decisions := by
            cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ <;>
              (unfold simStep snapshotStep bgSimProgram simOp at hd; simpa [hmode, hv, hph] using hd)
          exact (ih hd').mono T hn hown [p]
      | running vlocal stepIdx wc =>
          cases hop : T.op (c.state p).cursor vlocal with
          | put _ _ =>
              have hd' : d ∈ c.decisions := by
                unfold simStep snapshotStep bgSimProgram simOp at hd
                simpa [hmode, hv, hop] using hd
              exact (ih hd').mono T hn hown [p]
          | read _ =>
              have hd' : d ∈ c.decisions := by
                cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ <;>
                  (unfold simStep snapshotStep bgSimProgram simOp at hd; simpa [hmode, hv, hop, hph] using hd)
              exact (ih hd').mono T hn hown [p]
          | noop =>
              have hd' : d ∈ c.decisions := by
                unfold simStep snapshotStep bgSimProgram simOp at hd
                simpa [hmode, hv, hop] using hd
              exact (ih hd').mono T hn hown [p]
          | decide val next =>
              cases hem : (c.state p).emittedDecision with
              | true =>
                  have hd' : d ∈ c.decisions := by
                    unfold simStep snapshotStep bgSimProgram simOp at hd
                    simpa [hmode, hv, hop, hem] using hd
                  exact (ih hd').mono T hn hown [p]
              | false =>
                  unfold simStep snapshotStep bgSimProgram simOp at hd
                  simp only [hmode, hv, hop, hem] at hd
                  rcases List.mem_append.mp hd with hd' | hd'
                  · exact (ih hd').mono T hn hown [p]
                  · simp only [List.mem_singleton] at hd'
                    subst hd'
                    have hr := virtReplayInvariant_reachable T hn inputs hrc p (c.state p).cursor vlocal stepIdx wc hv
                    exact ⟨(c.state p).cursor, stepIdx, wc, vlocal, next, hr.mono T hn hown [p], hop⟩

/-! ## Physical Sample-Time Provenance (Without Clocks) -/

/-- Physical simulator `p` currently holds proposal `val` for safe-agreement instance `key`
in configuration `c` (either in its `readyToPublish` buffer or in `saPhase key`). -/
def HoldsProposal {n k : Nat} {Input Local Shared V : Type}
    (c : SimConfig n k Input Local Shared V) (p : Fin (k + 1))
    (key : InstanceKey n) (val : AgreementVal n k Input Shared) : Prop :=
  (c.state p).mode = .readyToPublish key val ∨
  ((c.state p).saPhase key).val? = some val

/-- Exact physical sample-time provenance for any virtual-scan proposal `.scanVal snap`
held by simulator `p` at key `key` after a finite run `σ`: there exists an actual step
index `t < σ.length` in `σ` where `p` sampled `snap = sampleWrites (configAt ... σ t).memory`
while in `dispatch` mode at virtual actor `key.vproc`, virtual step `stepIdx`
(`key.opIdx = stepIdx + 1`), with `saPhase key = .idle`. -/
theorem scan_provenance {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : List (Fin (k + 1)))
    {p : Fin (k + 1)} {key : InstanceKey n} {snap : Fin n → SampledWrite k Shared}
    (hhold : HoldsProposal (simRun T hn (simInit T hn inputs) σ) p key (.scanVal snap)) :
    ∃ (t : Nat) (ht : t < σ.length) (vlocal : Local) (stepIdx wc : Nat)
      (cont : (Fin n → Shared) → Local),
      σ[t]'ht = p ∧
      (configAt T hn inputs σ t |>.state p).mode = .dispatch ∧
      (configAt T hn inputs σ t |>.state p).cursor = key.vproc ∧
      (configAt T hn inputs σ t |>.state p).vstate key.vproc = .running vlocal stepIdx wc ∧
      key.opIdx = stepIdx + 1 ∧
      T.op key.vproc vlocal = .read cont ∧
      (configAt T hn inputs σ t |>.state p).saPhase key = .idle ∧
      snap = sampleWrites (configAt T hn inputs σ t).memory := by
  refine list_snoc_ind
    (motive := fun σ =>
      HoldsProposal (simRun T hn (simInit T hn inputs) σ) p key (.scanVal snap) →
      ∃ (t : Nat) (ht : t < σ.length) (vlocal : Local) (stepIdx wc : Nat)
        (cont : (Fin n → Shared) → Local),
        σ[t]'ht = p ∧
        (configAt T hn inputs σ t |>.state p).mode = .dispatch ∧
        (configAt T hn inputs σ t |>.state p).cursor = key.vproc ∧
        (configAt T hn inputs σ t |>.state p).vstate key.vproc = .running vlocal stepIdx wc ∧
        key.opIdx = stepIdx + 1 ∧
        T.op key.vproc vlocal = .read cont ∧
        (configAt T hn inputs σ t |>.state p).saPhase key = .idle ∧
        snap = sampleWrites (configAt T hn inputs σ t).memory)
    ?_ ?_ σ hhold
  · intro h0
    rcases h0 with hm | hph
    · cases hm
    · cases hph
  · intro σ q ih hhold'
    let c := simRun T hn (simInit T hn inputs) σ
    rw [simRun_append, simRun_singleton] at hhold'
    change HoldsProposal (simStep T hn c q) p key (.scanVal snap) at hhold'
    have lift : HoldsProposal c p key (.scanVal snap) →
        ∃ (t : Nat) (ht : t < (σ ++ [q]).length) (vlocal : Local) (stepIdx wc : Nat)
          (cont : (Fin n → Shared) → Local),
          (σ ++ [q])[t]'ht = p ∧
          (configAt T hn inputs (σ ++ [q]) t |>.state p).mode = .dispatch ∧
          (configAt T hn inputs (σ ++ [q]) t |>.state p).cursor = key.vproc ∧
          (configAt T hn inputs (σ ++ [q]) t |>.state p).vstate key.vproc = .running vlocal stepIdx wc ∧
          key.opIdx = stepIdx + 1 ∧
          T.op key.vproc vlocal = .read cont ∧
          (configAt T hn inputs (σ ++ [q]) t |>.state p).saPhase key = .idle ∧
          snap = sampleWrites (configAt T hn inputs (σ ++ [q]) t).memory := by
      intro hprev
      rcases ih hprev with ⟨t, ht, vlocal, stepIdx, wc, cont, hact, h1, h2, h3, h4, h5, h6, h7⟩
      have ht' : t < (σ ++ [q]).length := by simp; omega
      have htake : configAt T hn inputs (σ ++ [q]) t = configAt T hn inputs σ t := by
        unfold configAt
        rw [take_append_of_le σ [q] t (Nat.le_of_lt ht)]
      refine ⟨t, ht', vlocal, stepIdx, wc, cont, ?_, ?_, ?_, ?_, h4, h5, ?_, ?_⟩
      · rw [getElem_append_left_eq σ [q] t ht]; exact hact
      · rw [htake]; exact h1
      · rw [htake]; exact h2
      · rw [htake]; exact h3
      · rw [htake]; exact h6
      · rw [htake]; exact h7
    by_cases hqp : p = q
    · subst hqp
      cases hmode : (c.state p).mode with
      | readyToPublish key₀ val₀ =>
          cases hph : (c.state p).saPhase key₀ with
          | idle =>
              apply lift
              rcases hhold' with hm | hval
              · unfold simStep snapshotStep bgSimProgram simOp at hm
                simp only [hmode, hph, setAt_self_eq] at hm
                cases hm
              · unfold simStep snapshotStep bgSimProgram simOp at hval
                simp only [hmode, hph, setAt_self_eq] at hval
                by_cases hk : key = key₀
                · subst hk
                  simp only [upd_self, SafeAgreement.LocalPhase.val?] at hval
                  injection hval with hv
                  subst hv
                  exact Or.inl hmode
                · simp only [upd_ne _ _ hk] at hval
                  exact Or.inr hval
          | published _ =>
              apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
              simpa [hmode, hph] using hhold'
          | snapshotted _ _ =>
              apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
              simpa [hmode, hph] using hhold'
          | finalized _ =>
              apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
              simpa [hmode, hph] using hhold'
      | inPropose key₀ =>
          cases hph : (c.state p).saPhase key₀ with
          | published val₀ =>
              apply lift
              rcases hhold' with hm | hval
              · unfold simStep snapshotStep bgSimProgram simOp at hm
                simp only [hmode, hph, setAt_self_eq] at hm
                cases hm
              · unfold simStep snapshotStep bgSimProgram simOp at hval
                simp only [hmode, hph, setAt_self_eq] at hval
                by_cases hk : key = key₀
                · subst hk
                  simp only [upd_self, SafeAgreement.LocalPhase.val?] at hval
                  injection hval with hv
                  subst hv
                  exact Or.inr (by rw [hph]; rfl)
                · simp only [upd_ne _ _ hk] at hval
                  exact Or.inr hval
          | snapshotted val₀ saw =>
              apply lift
              rcases hhold' with hm | hval
              · unfold simStep snapshotStep bgSimProgram simOp at hm
                simp only [hmode, hph, setAt_self_eq] at hm
                cases hm
              · unfold simStep snapshotStep bgSimProgram simOp at hval
                simp only [hmode, hph, setAt_self_eq] at hval
                by_cases hk : key = key₀
                · subst hk
                  simp only [upd_self, SafeAgreement.LocalPhase.val?] at hval
                  injection hval with hv
                  subst hv
                  exact Or.inr (by rw [hph]; rfl)
                · simp only [upd_ne _ _ hk] at hval
                  exact Or.inr hval
          | idle =>
              apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
              simpa [hmode, hph] using hhold'
          | finalized _ =>
              apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
              simpa [hmode, hph] using hhold'
      | dispatch =>
          cases hv : (c.state p).vstate (c.state p).cursor with
          | uninitialized =>
              cases hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ with
              | idle =>
                  apply lift
                  rcases hhold' with hm | hval
                  · unfold simStep snapshotStep bgSimProgram simOp at hm
                    simp only [hmode, hv, hph, setAt_self_eq] at hm
                    cases hm
                  · unfold simStep snapshotStep bgSimProgram simOp at hval
                    simp only [hmode, hv, hph, setAt_self_eq] at hval
                    by_cases hk : key = ⟨(c.state p).cursor, 0⟩
                    · subst hk
                      simp only [upd_self, SafeAgreement.LocalPhase.val?] at hval
                      cases hval
                    · simp only [upd_ne _ _ hk] at hval
                      exact Or.inr hval
              | finalized _ =>
                  apply lift
                  unfold HoldsProposal at hhold' ⊢
                  unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  simp only [hmode, hv, hph, setAt_self_eq] at hhold'
                  cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state p).cursor, 0⟩) with
                  | none => simpa [hpv, hmode] using hhold'
                  | some res => cases res <;> simpa [hpv, hmode] using hhold'
              | published _ =>
                  apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  simpa [hmode, hv, hph] using hhold'
              | snapshotted _ _ =>
                  apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  simpa [hmode, hv, hph] using hhold'
          | running vlocal stepIdx wc =>
              cases hop : T.op (c.state p).cursor vlocal with
              | put _ _ =>
                  apply lift
                  unfold HoldsProposal at hhold' ⊢
                  unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  simpa [hmode, hv, hop, setAt_self_eq] using hhold'
              | decide _ _ =>
                  apply lift
                  unfold HoldsProposal at hhold' ⊢
                  unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  cases hem : (c.state p).emittedDecision <;>
                    simpa [hmode, hv, hop, hem, setAt_self_eq] using hhold'
              | noop =>
                  apply lift
                  unfold HoldsProposal at hhold' ⊢
                  unfold simStep snapshotStep bgSimProgram simOp at hhold'
                  simpa [hmode, hv, hop, setAt_self_eq] using hhold'
              | read cont =>
                  cases hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ with
                  | idle =>
                      rcases hhold' with hm | hval
                      · unfold simStep snapshotStep bgSimProgram simOp at hm
                        simp only [hmode, hv, hop, hph, setAt_self_eq] at hm
                        injection hm with hkeq hveq
                        injection hveq with hsnap
                        have hcfg : configAt T hn inputs (σ ++ [p]) σ.length = c := by
                          unfold configAt
                          rw [take_append_of_le σ [p] σ.length (Nat.le_refl _), take_length_eq]
                        have hcur : (c.state p).cursor = key.vproc := by
                          rw [← hkeq]
                        have hopIdx : key.opIdx = stepIdx + 1 := by
                          rw [← hkeq]
                        refine ⟨σ.length, by simp, vlocal, stepIdx, wc, cont,
                          getElem_snoc_last σ p, ?_, ?_, ?_, hopIdx, ?_, ?_, ?_⟩
                        · rw [hcfg]; exact hmode
                        · rw [hcfg]; exact hcur
                        · rw [hcfg, ← hcur]; exact hv
                        · rw [← hcur]; exact hop
                        · rw [hcfg, ← hkeq]; exact hph
                        · rw [hcfg]; exact hsnap.symm
                      · apply lift
                        unfold simStep snapshotStep bgSimProgram simOp at hval
                        simp only [hmode, hv, hop, hph, setAt_self_eq] at hval
                        exact Or.inr hval
                  | finalized _ =>
                      apply lift
                      unfold HoldsProposal at hhold' ⊢
                      unfold simStep snapshotStep bgSimProgram simOp at hhold'
                      simp only [hmode, hv, hop, hph, setAt_self_eq] at hhold'
                      cases hpv : SafeAgreement.probeVal (fun r => (c.memory r).slots ⟨(c.state p).cursor, stepIdx + 1⟩) with
                      | none => simpa [hpv, hmode] using hhold'
                      | some res => cases res <;> simpa [hpv, hmode] using hhold'
                  | published _ =>
                      apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
                      simpa [hmode, hv, hop, hph] using hhold'
                  | snapshotted _ _ =>
                      apply lift; unfold simStep snapshotStep bgSimProgram simOp at hhold'
                      simpa [hmode, hv, hop, hph] using hhold'
    · apply lift
      unfold HoldsProposal at hhold' ⊢
      rw [simStep, snapshotStep_state_ne _ _ hqp] at hhold'
      exact hhold'

/-- Physical sample-time provenance lifted to any non-idle shared-memory slot holding `.scanVal snap`. -/
theorem slot_scan_provenance {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) (σ : List (Fin (k + 1)))
    {p : Fin (k + 1)} {key : InstanceKey n} {snap : Fin n → SampledWrite k Shared}
    (hslot : (((simRun T hn (simInit T hn inputs) σ).memory p).slots key).val? =
      some (.scanVal snap)) :
    ∃ (t : Nat) (ht : t < σ.length) (vlocal : Local) (stepIdx wc : Nat)
      (cont : (Fin n → Shared) → Local),
      σ[t]'ht = p ∧
      (configAt T hn inputs σ t |>.state p).mode = .dispatch ∧
      (configAt T hn inputs σ t |>.state p).cursor = key.vproc ∧
      (configAt T hn inputs σ t |>.state p).vstate key.vproc = .running vlocal stepIdx wc ∧
      key.opIdx = stepIdx + 1 ∧
      T.op key.vproc vlocal = .read cont ∧
      (configAt T hn inputs σ t |>.state p).saPhase key = .idle ∧
      snap = sampleWrites (configAt T hn inputs σ t).memory := by
  have hmatch := (projectInstance_wellFormed T hn inputs ⟨σ, rfl⟩ key).slotMatch p
  dsimp only [projectInstance] at hmatch
  have hph : (((simRun T hn (simInit T hn inputs) σ).state p).saPhase key).val? =
      some (.scanVal snap) := by
    cases hloc : ((simRun T hn (simInit T hn inputs) σ).state p).saPhase key with
    | idle => rw [hloc] at hmatch; rw [hmatch] at hslot; cases hslot
    | published _ => rw [hloc] at hmatch; rw [hmatch] at hslot; exact hslot
    | snapshotted _ _ => rw [hloc] at hmatch; rw [hmatch] at hslot; exact hslot
    | finalized _ =>
        rw [hloc] at hmatch
        cases hmatch with
        | inl hb => rw [hb] at hslot; exact hslot
        | inr hc => rw [hc] at hslot; exact hslot
  exact scan_provenance T hn inputs σ (Or.inr hph)

/-! ## Progress Step Lemmas (Bounded Unsafe Exit and Round-Robin Advancement) -/

/-- Whenever simulator `p` is unsafe at `key` in a reachable configuration, it is in
`inPropose key` with local phase either `published` or `snapshotted`. -/
theorem inPropose_cases {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)} {key : InstanceKey n}
    (hu : IsUnsafeAt c p key) :
    (c.state p).mode = .inPropose key ∧
    ((∃ val, (c.state p).saPhase key = .published val) ∨
     (∃ val saw, (c.state p).saPhase key = .snapshotted val saw)) := by
  have hmode := (isUnsafeAt_iff_mode T hn inputs hreach p key).mp hu
  have hph := (isUnsafeAt_iff_phase T hn inputs hreach p key).mp hu
  refine ⟨hmode, ?_⟩
  cases h : (c.state p).saPhase key with
  | idle => rw [h] at hph; cases hph
  | finalized _ => rw [h] at hph; cases hph
  | published val => exact Or.inl ⟨val, rfl⟩
  | snapshotted val saw => exact Or.inr ⟨val, saw, rfl⟩

/-- From `readyToPublish key val` in a reachable configuration, one step of `p` publishes
`val` to `key` and enters `inPropose key`. -/
theorem readyToPublish_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (inputs : Fin (k + 1) → Input) {c : SimConfig n k Input Local Shared V}
    (hreach : SimReachable T hn inputs c) {p : Fin (k + 1)}
    {key : InstanceKey n} {val : AgreementVal n k Input Shared}
    (hm : (c.state p).mode = .readyToPublish key val) :
    ((simStep T hn c p).state p).mode = .inPropose key ∧
    ((simStep T hn c p).state p).saPhase key = .published val ∧
    ((simStep T hn c p).memory p).slots key = .offered val ∧
    ((simStep T hn c p).state p).cursor = (c.state p).cursor := by
  have hmi := modeInvariant_reachable T hn inputs hreach p
  simp only [ModeInvariantAt, hm] at hmi
  have hidle : (c.state p).saPhase key = .idle := hmi.1
  unfold simStep snapshotStep bgSimProgram simOp
  simp [hm, hidle, setAt_self_eq]

/-- First unsafe substep: from `inPropose key` in phase `published val`, one step of `p`
takes the abstract snapshot and transitions to `snapshotted`. -/
theorem inPropose_published_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {key : InstanceKey n} {val : AgreementVal n k Input Shared}
    (hm : (c.state p).mode = .inPropose key)
    (hph : (c.state p).saPhase key = .published val) :
    ((simStep T hn c p).state p).mode = .inPropose key ∧
    ((simStep T hn c p).state p).saPhase key =
      .snapshotted val (SafeAgreement.anyCommitted (projectInstance c key).slots) ∧
    ((simStep T hn c p).state p).cursor = (c.state p).cursor := by
  unfold simStep snapshotStep bgSimProgram simOp projectInstance
  simp [hm, hph, setAt_self_eq]

/-- Second unsafe substep: from `inPropose key` in phase `snapshotted val saw`, one step
of `p` finalizes `key` and returns `p` to `dispatch` (clearing `IsUnsafeAt` at all keys). -/
theorem inPropose_snapshotted_step {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {key : InstanceKey n} {val : AgreementVal n k Input Shared} {saw : Bool}
    (hm : (c.state p).mode = .inPropose key)
    (hph : (c.state p).saPhase key = .snapshotted val saw) :
    ((simStep T hn c p).state p).mode = .dispatch ∧
    ((simStep T hn c p).state p).saPhase key = .finalized val ∧
    ((simStep T hn c p).memory p).slots key =
      (finalizedSlot saw val) ∧
    ((simStep T hn c p).state p).cursor = (c.state p).cursor := by
  unfold simStep snapshotStep bgSimProgram simOp
  simp [hm, hph, finalizedSlot]

/-- Polling `none` on an input-agreement instance advances the round-robin cursor immediately. -/
theorem poll_none_advances_cursor_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)} {v : AgreementVal n k Input Shared}
    (hm : (c.state p).mode = .dispatch)
    (hv : (c.state p).vstate (c.state p).cursor = .uninitialized)
    (hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ = .finalized v)
    (hpv : SafeAgreement.probeVal (projectInstance c ⟨(c.state p).cursor, 0⟩).slots = none) :
    ((simStep T hn c p).state p).mode = .dispatch ∧
    ((simStep T hn c p).state p).cursor = nextCursor hn (c.state p).cursor ∧
    SafeAgreement.Step (projectInstance c ⟨(c.state p).cursor, 0⟩)
      (.abstractPoll p none) (projectInstance (simStep T hn c p) ⟨(c.state p).cursor, 0⟩) := by
  have hstut : projectInstance (simStep T hn c p) ⟨(c.state p).cursor, 0⟩ =
      projectInstance c ⟨(c.state p).cursor, 0⟩ := by
    refine projectInstance_stutter ?_ (fun q hq => snapshotStep_memory_ne _ _ hq) ?_
      (fun q hq => snapshotStep_state_ne _ _ hq)
    · unfold simStep snapshotStep bgSimProgram simOp; simp [hm, hv, hph]
    · unfold projectInstance at hpv
      unfold simStep snapshotStep bgSimProgram simOp
      simp [hm, hv, hph, hpv, setAt_self_eq]
  refine ⟨?_, ?_, ⟨v, hph⟩, hpv.symm, hstut⟩
  · unfold projectInstance at hpv
    unfold simStep snapshotStep bgSimProgram simOp
    simp [hm, hv, hph, hpv, setAt_self_eq]
  · unfold projectInstance at hpv
    unfold simStep snapshotStep bgSimProgram simOp
    simp [hm, hv, hph, hpv, setAt_self_eq]

/-- Polling `none` on a virtual-read safe-agreement instance advances the round-robin cursor immediately. -/
theorem poll_none_advances_cursor_read {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {vlocal : Local} {stepIdx wc : Nat} {cont : (Fin n → Shared) → Local}
    {v : AgreementVal n k Input Shared}
    (hm : (c.state p).mode = .dispatch)
    (hv : (c.state p).vstate (c.state p).cursor = .running vlocal stepIdx wc)
    (hop : T.op (c.state p).cursor vlocal = .read cont)
    (hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ = .finalized v)
    (hpv : SafeAgreement.probeVal (projectInstance c ⟨(c.state p).cursor, stepIdx + 1⟩).slots = none) :
    ((simStep T hn c p).state p).mode = .dispatch ∧
    ((simStep T hn c p).state p).cursor = nextCursor hn (c.state p).cursor ∧
    SafeAgreement.Step (projectInstance c ⟨(c.state p).cursor, stepIdx + 1⟩)
      (.abstractPoll p none)
      (projectInstance (simStep T hn c p) ⟨(c.state p).cursor, stepIdx + 1⟩) := by
  have hstut : projectInstance (simStep T hn c p) ⟨(c.state p).cursor, stepIdx + 1⟩ =
      projectInstance c ⟨(c.state p).cursor, stepIdx + 1⟩ := by
    refine projectInstance_stutter ?_ (fun q hq => snapshotStep_memory_ne _ _ hq) ?_
      (fun q hq => snapshotStep_state_ne _ _ hq)
    · unfold simStep snapshotStep bgSimProgram simOp; simp [hm, hv, hop, hph]
    · unfold projectInstance at hpv
      unfold simStep snapshotStep bgSimProgram simOp
      simp [hm, hv, hop, hph, hpv, setAt_self_eq]
  refine ⟨?_, ?_, ⟨v, hph⟩, hpv.symm, hstut⟩
  · unfold projectInstance at hpv
    unfold simStep snapshotStep bgSimProgram simOp
    simp [hm, hv, hop, hph, hpv, setAt_self_eq]
  · unfold projectInstance at hpv
    unfold simStep snapshotStep bgSimProgram simOp
    simp [hm, hv, hop, hph, hpv, setAt_self_eq]

/-- Polling `some (.inputVal inp)` on an input-agreement instance initializes the virtual actor
and advances the round-robin cursor. -/
theorem poll_some_advances_init {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {v : AgreementVal n k Input Shared} {inp : Input}
    (hm : (c.state p).mode = .dispatch)
    (hv : (c.state p).vstate (c.state p).cursor = .uninitialized)
    (hph : (c.state p).saPhase ⟨(c.state p).cursor, 0⟩ = .finalized v)
    (hpv : SafeAgreement.probeVal (projectInstance c ⟨(c.state p).cursor, 0⟩).slots =
      some (.inputVal inp)) :
    ((simStep T hn c p).state p).mode = .dispatch ∧
    ((simStep T hn c p).state p).cursor = nextCursor hn (c.state p).cursor ∧
    ((simStep T hn c p).state p).vstate (c.state p).cursor =
      .running (T.initState (c.state p).cursor inp) 0 0 := by
  unfold projectInstance at hpv
  unfold simStep snapshotStep bgSimProgram simOp
  simp [hm, hv, hph, hpv, setAt_self_eq]

/-- Polling `some (.scanVal snap)` on a virtual-read instance completes the virtual read
with the agreed snapshot values and advances the round-robin cursor. -/
theorem poll_some_advances_read {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    {c : SimConfig n k Input Local Shared V} {p : Fin (k + 1)}
    {vlocal : Local} {stepIdx wc : Nat} {cont : (Fin n → Shared) → Local}
    {v : AgreementVal n k Input Shared} {snap : Fin n → SampledWrite k Shared}
    (hm : (c.state p).mode = .dispatch)
    (hv : (c.state p).vstate (c.state p).cursor = .running vlocal stepIdx wc)
    (hop : T.op (c.state p).cursor vlocal = .read cont)
    (hph : (c.state p).saPhase ⟨(c.state p).cursor, stepIdx + 1⟩ = .finalized v)
    (hpv : SafeAgreement.probeVal (projectInstance c ⟨(c.state p).cursor, stepIdx + 1⟩).slots =
      some (.scanVal snap)) :
    ((simStep T hn c p).state p).mode = .dispatch ∧
    ((simStep T hn c p).state p).cursor = nextCursor hn (c.state p).cursor ∧
    ((simStep T hn c p).state p).vstate (c.state p).cursor =
      .running (cont (fun u => (snap u).value)) (stepIdx + 1) wc := by
  unfold projectInstance at hpv
  unfold simStep snapshotStep bgSimProgram simOp
  simp [hm, hv, hop, hph, hpv, setAt_self_eq]

end DistributedAlgorithms.SharedMemory.BGSnapshotSimulation
