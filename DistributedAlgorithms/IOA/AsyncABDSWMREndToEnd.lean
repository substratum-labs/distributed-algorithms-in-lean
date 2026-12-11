import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence
import DistributedAlgorithms.IOA.AsyncABDSWMR

/-!
# Chapter 17 — §17.3.2 End-to-End SWMR ABD Atomicity, Fault-Tolerant Liveness & Timing

This module closes all remaining end-to-end operational obligations for the Attiya–Bar-Noy–Dolev
(1995) SWMR atomic register (`ABDSWMR.network v0 writer` in `AsyncABDSWMR.lean`):

1. **Whole-Path Tag-Value Map (`abd_swmr_global_tagMap`)**:
   Constructs a single execution-wide function `valOfTag : Nat → Val` (with `valOfTag 0 = v0`)
   such that `TagMapInv v0 writer (r.stateAt k) valOfTag` holds at EVERY step `k` (including all
   replicas, client phases, outboxes, and in-flight wire messages).
2. **End-to-End Unconditional Atomicity (`abd_swmr_linearizable`)**:
   Proves the operational quorum and query-origin freshness invariants on `ABDSWMR.network v0 writer`,
   extracts an `ABDTagCertificate` directly from any completed well-formed execution prefix `N`,
   and applies `abd_tagCertificate_linearizable` to obtain an unconditional
   `AtomicHistory.Linearization registerStep v0 (prefixHistory r N) ops`.
3. **Wait-Free Fault-Tolerant Liveness (`abd_swmr_eventually_responds`)**:
   Under weak fairness (`IsFairExecution (tasks v0 writer)`) and any surviving strict majority
   `Alive` (`n < 2 * Alive.card`, i.e., `f < n / 2` crash-stop failures), every active operation
   at any `i ∈ Alive` eventually responds.
4. **Parallel `O(ℓ + d)` Elapsed Time Bounds (`abd_swmr_write_time_bound`, `abd_swmr_read_time_bound`)**:
   Under `Admissible (tasks v0 writer) bound time`, per-task deadline `ell`, `WireDeliveryCap d_wire`,
   and `OutboxDrainCap d_outbox`, every SWMR write responds within `2 * ell + 2 * d_wire + d_outbox`
   and every SWMR read responds within `3 * ell + 4 * d_wire + 2 * d_outbox`.
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence
open scoped NNReal

/-! ## §1. Step Extraction Helpers -/

lemma node_step_of_exec {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {a : ABDAct n Val} {cfg' : ABDConfig n Val}
    (hEv : r.events.get? k = some (a, cfg')) (i : Fin n) :
    (PointToPoint.role (completeTopo n) (.inl i) a = .absent ∧
      node cfg' i = node (r.stateAt k) i) ∨
    (PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent ∧
      (nodeAutomaton v0 writer i).step (node (r.stateAt k) i) a (node cfg' i)) := by
  have hStep := hExec.2 k a cfg' hEv
  have hI := hStep.2 (.inl i)
  by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
  · left; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hI
    exact hI
  · right; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hI
    exact hI

lemma wire_send_of_exec {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {e : Fin n × Fin n} {m : SWMRMsg Val} {cfg' : ABDConfig n Val}
    (hEv : r.events.get? k = some (.send e m, cfg')) :
    wire cfg' e = wire (r.stateAt k) e ++ [m] := by
  have hStep := hExec.2 k (.send e m) cfg' hEv
  have hE := hStep.2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
    ↓reduceIte, reduceCtorEq] at hE
  obtain ⟨p, hp, hW⟩ := hE
  cases hp
  simpa using hW

lemma wire_recv_of_exec {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {e : Fin n × Fin n} {m : SWMRMsg Val} {cfg' : ABDConfig n Val}
    (hEv : r.events.get? k = some (.receive e m, cfg')) :
    wire (r.stateAt k) e = m :: wire cfg' e := by
  have hStep := hExec.2 k (.receive e m) cfg' hEv
  have hE := hStep.2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
    ↓reduceIte, reduceCtorEq] at hE
  obtain ⟨p, hp, hW⟩ := hE
  cases hp
  exact hW.2

lemma wire_unchanged_of_exec {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {a : ABDAct n Val} {cfg' : ABDConfig n Val}
    (hEv : r.events.get? k = some (a, cfg')) {e : Fin n × Fin n}
    (hNoSend : ∀ m, a ≠ .send e m) (hNoRecv : ∀ m, a ≠ .receive e m) :
    wire cfg' e = wire (r.stateAt k) e := by
  have hStep := hExec.2 k a cfg' hEv
  have hE := hStep.2 (.inr e)
  have hAbs : (family (endpoints v0 writer) (.inr e)).role a = .absent := by
    cases a with
    | send e' m =>
      have hne : e' ≠ e := fun h => hNoSend m (h ▸ rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | receive e' m =>
      have hne : e' ≠ e := fun h => hNoRecv m (h ▸ rfl)
      simp [family, fifo, LabeledFIFO.channel, port, hne]
    | _ => simp [family, fifo, LabeledFIFO.channel, port]
  simp only [Participates, hAbs, ↓reduceIte] at hE
  exact hE

/-! ## §3. Whole-Path `valOfTag` Witness -/

/-- Predicate: step `k` is a write invocation at `writer` minting tag `t` with value `v`. -/
def MintsSWMRTag {n : Nat} {Val : Type} (writer : Fin n)
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (k : Nat) (v : Val) (t : Nat) : Prop :=
  ∃ cfg',
    r.events.get? k = some (.invoke writer (.write v), cfg') ∧
    (node (r.stateAt k) writer).stopped = false ∧
    (node (r.stateAt k) writer).phase = .idle ∧
    (node (r.stateAt k) writer).tag + 1 = t

/-- Execution-wide canonical tag-to-value map: maps `t` to the value `v` minted at tag `t`
if some step of `r` mints `t`, and to `v0` otherwise. -/
noncomputable def execValOfTag {n : Nat} {Val : Type} (v0 : Val) (writer : Fin n)
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (t : Nat) : Val :=
  open Classical in
  if h : ∃ k v, MintsSWMRTag writer r k v t then
    Classical.choose (Classical.choose_spec h)
  else
    v0

/-- Only an active `.invoke writer (.write v)` increments `writer.tag`, and it increments by `+ 1`.
(Uses `abd_swmr_tagMap_invariant` to rule out `writer.tag < t` on incoming `writeMsg`.) -/
lemma writer_tag_step {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    (k : Nat) :
    ((node (r.stateAt (k + 1)) writer).tag = (node (r.stateAt k) writer).tag) ∨
    (∃ v, MintsSWMRTag writer r k v ((node (r.stateAt k) writer).tag + 1) ∧
      (node (r.stateAt (k + 1)) writer).tag = (node (r.stateAt k) writer).tag + 1) := by
  cases hEv : r.events.get? k with
  | none => left; simp [Path.stateAt, hEv]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv writer with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · left; rw [hEq]
    · cases a with
      | invoke j inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) j).stopped <;>
          cases hPh : (node (r.stateAt k) j).phase <;>
          cases inp <;>
          simp only [hStop, hPh, ↓reduceIte] at hU
        · left; rw [hU]
        · right; refine ⟨_, ⟨cfg', hEv, hStop, hPh, rfl⟩, ?_⟩; rw [hU]
        all_goals (left; rw [hU])
      | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; left; rw [hU]
      | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; left; rw [hU]
        | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (left; rw [hU])
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
        | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
      | receive e m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) writer).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ => left; rw [hU]
          | writeMsg opId v t =>
            obtain ⟨_, hMap⟩ := abd_swmr_tagMap_invariant hExec k
            have hWire := wire_recv_of_exec hExec hEv
            have hMem : SWMRMsg.writeMsg opId v t ∈ wire (r.stateAt k) e := by
              rw [hWire]; exact List.mem_cons_self
            have hLe : t ≤ (node (r.stateAt k) writer).tag := (hMap.wireOk e _ hMem).1
            have hNotLt : ¬ ((node (r.stateAt k) writer).tag < t) := Nat.not_lt.mpr hLe
            left; rw [hU]; simp [hNotLt]
          | queryResp _ _ _ | writeAck _ =>
            cases hPh : (node (r.stateAt k) writer).phase <;> simp only [hPh] at hU
            all_goals first | (left; rw [hU]) | (split_ifs at hU <;> (left; rw [hU]))
        · simp only [hStop, ↓reduceIte] at hU; left; rw [hU]

/-- Each positive tag `t` is minted at most once in an execution of `ABDSWMR.network v0 writer`. -/
lemma mintsSWMRTag_unique {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k1 k2 : Nat} {v1 v2 : Val} {t : Nat}
    (h1 : MintsSWMRTag writer r k1 v1 t) (h2 : MintsSWMRTag writer r k2 v2 t) :
    k1 = k2 ∧ v1 = v2 := by
  have hStepTag : ∀ k v, MintsSWMRTag writer r k v t →
      (node (r.stateAt (k + 1)) writer).tag = t := by
    intro k v ⟨cfg', hEv, hStop, hPh, hTag⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv writer with ⟨hAbs, _⟩ | ⟨_, hSt⟩
    · simp [PointToPoint.role, PointToPoint.control, listener] at hAbs
    · obtain ⟨_, hU⟩ := hSt
      simp only [hStop, hPh, ↓reduceIte] at hU
      rw [hU]; exact hTag
  have hEqK : k1 = k2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hMono := abd_swmr_tag_monotone hExec (Nat.succ_le_of_lt hlt) writer
      rw [hStepTag k1 v1 h1] at hMono
      obtain ⟨_, _, _, _, hT2⟩ := h2
      omega
    · have hMono := abd_swmr_tag_monotone hExec (Nat.succ_le_of_lt hgt) writer
      rw [hStepTag k2 v2 h2] at hMono
      obtain ⟨_, _, _, _, hT1⟩ := h1
      omega
  subst hEqK
  obtain ⟨cfg1, hEv1, _, _, _⟩ := h1
  obtain ⟨cfg2, hEv2, _, _, _⟩ := h2
  rw [hEv1] at hEv2
  have hPair := Option.some.inj hEv2
  have hAct := congrArg Prod.fst hPair
  have hInp : Input.write v1 = Input.write v2 := by injection hAct
  exact ⟨rfl, by injection hInp⟩

lemma execValOfTag_zero {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) :
    execValOfTag v0 writer r 0 = v0 := by
  classical
  unfold execValOfTag
  split_ifs with h
  · obtain ⟨k, v, _, _, _, _, hT⟩ := h
    omega
  · rfl

lemma execValOfTag_of_mints {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {v : Val} {t : Nat}
    (hM : MintsSWMRTag writer r k v t) :
    execValOfTag v0 writer r t = v := by
  classical
  have hEx : ∃ k' v', MintsSWMRTag writer r k' v' t := ⟨k, v, hM⟩
  unfold execValOfTag
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec hEx)
  exact (mintsSWMRTag_unique hExec hSpec hM).2

/-- Every positive tag `t ≤ (node (r.stateAt k) writer).tag` was minted by some earlier write step `k' < k`. -/
lemma mintsSWMRTag_of_pos_le {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    (k : Nat) {t : Nat} (hPos : 0 < t) (hLe : t ≤ (node (r.stateAt k) writer).tag) :
    ∃ k' < k, ∃ v, MintsSWMRTag writer r k' v t := by
  induction k with
  | zero =>
    have h0 : node (r.stateAt 0) writer = initState v0 := hExec.1 (.inl writer)
    rw [h0] at hLe; simp [initState] at hLe; omega
  | succ k ih =>
    rcases writer_tag_step hExec k with hEq | ⟨v, hM, hInc⟩
    · rw [hEq] at hLe
      obtain ⟨k', hlt, v', hM'⟩ := ih hLe
      exact ⟨k', Nat.lt_succ_of_lt hlt, v', hM'⟩
    · rw [hInc] at hLe
      by_cases hEqT : t = (node (r.stateAt k) writer).tag + 1
      · subst hEqT
        exact ⟨k, Nat.lt_succ_self k, v, hM⟩
      · obtain ⟨k', hlt, v', hM'⟩ := ih (by omega)
        exact ⟨k', Nat.lt_succ_of_lt hlt, v', hM'⟩

/-- **Whole-Path SWMR Tag-Value Map Theorem**:
A SINGLE execution-wide function `valOfTag : Nat → Val` (`execValOfTag v0 writer r`) satisfies
`TagMapInv v0 writer (r.stateAt k) valOfTag` at EVERY step `k` of `r` (including all replicas,
client phases, outboxes, and in-transit wire messages). -/
theorem abd_swmr_global_tagMap {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) :
    ∀ k : Nat, TagMapInv v0 writer (r.stateAt k) (execValOfTag v0 writer r) := by
  intro k
  induction k with
  | zero =>
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hExec.1 (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    refine ⟨execValOfTag_zero r, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hNode0 i, hNode0 writer]; simp [initState, execValOfTag_zero]
    · intro i; rw [hNode0 i]; simp [initState]
    · intro i j m hm; rw [hNode0 i] at hm; simp [initState] at hm
    · intro e m hm; rw [hWire0 e] at hm; cases hm
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      have hWMono : (node (r.stateAt k) writer).tag ≤ (node cfg' writer).tag := by
        have hm := abd_swmr_tag_monotone hExec (Nat.le_succ k) writer
        simpa [Path.stateAt, hEv] using hm
      refine ⟨execValOfTag_zero r, ?_, ?_, ?_, ?_⟩
      · -- replicaOk
        intro i
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            all_goals try (rw [hU]; exact ⟨le_trans (ih.replicaOk j).1 hWMono, (ih.replicaOk j).2⟩)
            · by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU
                have hM : MintsSWMRTag j r k _ ((node (r.stateAt k) j).tag + 1) :=
                  ⟨cfg', hEv, hStop, hPh, rfl⟩
                rw [hU]; dsimp only
                exact ⟨le_rfl, (execValOfTag_of_mints hExec hM).symm⟩
              · simp only [hw, ↓reduceIte] at hU
                rw [hU]; exact ⟨le_trans (ih.replicaOk j).1 hWMono, (ih.replicaOk j).2⟩
          | respond _ _ =>
            obtain ⟨_, _, _, _, hU⟩ := hSt
            rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | stop _ =>
            obtain ⟨_, hU⟩ := hSt
            rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;>
                (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩)
            | queryResp _ _ _ =>
              obtain ⟨_, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
            | writeAck _ =>
              obtain ⟨_, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | receive e m =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ =>
                rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
              | writeMsg opId v t =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMem : SWMRMsg.writeMsg opId v t ∈ wire (r.stateAt k) e := by
                  rw [hWire]; exact List.mem_cons_self
                have hMsgOk := ih.wireOk e _ hMem
                rw [hU]; dsimp only
                by_cases hlt : (node (r.stateAt k) i).tag < t
                · simp only [hlt, ↓reduceIte]
                  exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                · simp only [hlt, ↓reduceIte]
                  exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals first
                  | (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩)
                  | (split_ifs at hU <;> (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩))
            · simp only [hStop, ↓reduceIte] at hU
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
      · -- phaseOk
        intro i
        have hKeep : (node cfg' i).phase = (node (r.stateAt k) i).phase →
            (i = writer → (node cfg' writer).tag = (node (r.stateAt k) writer).tag) →
            match (node cfg' i).phase with
            | .idle => True
            | .writing v t _ _ => i = writer ∧ 0 < t ∧ t = (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .readQuery _ _ bv bt => bt ≤ (node cfg' writer).tag ∧ bv = execValOfTag v0 writer r bt
            | .readWriteBack bv bt _ _ => bt ≤ (node cfg' writer).tag ∧ bv = execValOfTag v0 writer r bt
            | .ready out t =>
              t ≤ (node cfg' writer).tag ∧
              (out = .ack → i = writer ∧ 0 < t) ∧
              (∀ v, out = .value v → v = execValOfTag v0 writer r t) := by
          intro hPEq hWEq
          have hP := ih.phaseOk i
          rw [hPEq]
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
          · trivial
          · exact ⟨hP.1, hP.2.1, hP.2.2.1.trans (hWEq hP.1).symm, hP.2.2.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2.1, hP.2.2⟩
        have hWNoInc : ∀ (hNotInv : ∀ v, a ≠ .invoke writer (.write v)),
            (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
          intro hNotInv
          rcases writer_tag_step hExec k with hEq | ⟨v, ⟨cfg2, hEv2, _, _, _⟩, _⟩
          · simpa [Path.stateAt, hEv] using hEq
          · rw [hEv] at hEv2
            have hA := congrArg Prod.fst (Option.some.inj hEv2)
            exact absurd hA (hNotInv v)
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · apply hKeep (by rw [hEq])
          intro hi; subst hi; rw [hEq]
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · -- read from idle
              rw [hU]; dsimp only
              exact ⟨Nat.zero_le _, (execValOfTag_zero r).symm⟩
            · -- write from idle
              by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU
                have hM : MintsSWMRTag j r k _ ((node (r.stateAt k) j).tag + 1) :=
                  ⟨cfg', hEv, hStop, hPh, rfl⟩
                rw [hU]; dsimp only
                exact ⟨rfl, Nat.succ_pos _, rfl, (execValOfTag_of_mints hExec hM).symm⟩
              · simp only [hw, ↓reduceIte] at hU
                apply hKeep (by rw [hU]); intro h; exact absurd h hw
            all_goals (apply hKeep (by rw [hU]); intro hj; subst hj; rw [hU])
          | respond j out =>
            obtain ⟨rfl, _, _, _, hU⟩ := hSt
            rw [hU]; trivial
          | stop j =>
            obtain ⟨rfl, hU⟩ := hSt
            apply hKeep (by rw [hU]); intro hj; subst hj; rw [hU]
          | internal _ e => exact Empty.elim e
          | send e m =>
            obtain ⟨_, _, hM⟩ := hSt
            have hW := hWNoInc (fun _ h => by cases h)
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
              have hP := ih.phaseOk i; rw [hPh] at hP
              rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                rw [hU]; exact ⟨hP.1, hP.2.1, hP.2.2.1.trans hW.symm, hP.2.2.2⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
            | queryResp _ _ _ =>
              obtain ⟨_, _, hU⟩ := hM
              apply hKeep (by rw [hU]); intro _; exact hW
            | writeAck _ =>
              obtain ⟨_, _, hU⟩ := hM
              apply hKeep (by rw [hU]); intro _; exact hW
          | receive e m =>
            obtain ⟨_, hU⟩ := hSt
            have hW := hWNoInc (fun _ h => by cases h)
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ =>
                apply hKeep (by rw [hU]); intro _; exact hW
              | queryResp opId v t =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMem : SWMRMsg.queryResp opId v t ∈ wire (r.stateAt k) e := by
                  rw [hWire]; exact List.mem_cons_self
                have hMsgOk := ih.wireOk e _ hMem
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try (apply hKeep (by rw [hU]); intro _; exact hW)
                · rename_i toSend replied bv bt
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      by_cases hlt : bt < t
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      by_cases hlt : bt < t
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
              | writeAck opId =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try (apply hKeep (by rw [hU]); intro _; exact hW)
                · rename_i v t toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      refine ⟨hP.2.2.1 ▸ hWMono, fun _ => ⟨hP.1, hP.2.1⟩, fun _ h => by cases h⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; exact ⟨hP.1, hP.2.1, hP.2.2.1.trans hW.symm, hP.2.2.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
                · rename_i bv bt toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      refine ⟨le_trans hP.1 hWMono, ?_, ?_⟩
                      · intro h; cases h
                      · intro v hv; cases hv; exact hP.2
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
            · simp only [hStop, ↓reduceIte] at hU
              apply hKeep (by rw [hU]); intro _; exact hW
      · -- outboxOk
        intro i dst m hm
        have hOld : ∀ m ∈ (node (r.stateAt k) i).outbox dst,
            match m with
            | .queryResp _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .writeMsg _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | _ => True := by
          intro m' hm'
          have hO := ih.outboxOk i dst m' hm'
          cases m' with
          | queryResp _ _ _ => exact ⟨le_trans hO.1 hWMono, hO.2⟩
          | writeMsg _ _ _ => exact ⟨le_trans hO.1 hWMono, hO.2⟩
          | _ => trivial
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq] at hm; exact hOld m hm
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · rw [hU] at hm; exact hOld m hm
            · by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
              · simp only [hw, ↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
            all_goals (rw [hU] at hm; exact hOld m hm)
          | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU] at hm; exact hOld m hm
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm; exact hOld m hm
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU] at hm; exact hOld m hm
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm; exact hOld m hm)
            | queryResp _ _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm; dsimp only at hm
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm)
              · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
            | writeAck _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm; dsimp only at hm
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm)
              · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
          | receive e mr =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query opId =>
                rw [hU] at hm; dsimp only at hm
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hmOld | rfl
                  · exact hOld m hmOld
                  · exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
                · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
              | writeMsg opId _ _ =>
                rw [hU] at hm; dsimp only at hm
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hmOld | rfl
                  · exact hOld m hmOld
                  · trivial
                · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals first
                  | (rw [hU] at hm; exact hOld m hm)
                  | (split_ifs at hU <;> (rw [hU] at hm; exact hOld m hm))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
      · -- wireOk
        intro e m hm
        have hOld : ∀ m ∈ wire (r.stateAt k) e,
            match m with
            | .queryResp _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .writeMsg _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | _ => True := by
          intro m' hm'
          have hW := ih.wireOk e m' hm'
          cases m' with
          | queryResp _ _ _ => exact ⟨le_trans hW.1 hWMono, hW.2⟩
          | writeMsg _ _ _ => exact ⟨le_trans hW.1 hWMono, hW.2⟩
          | _ => trivial
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he
            have hW := wire_send_of_exec hExec hEv
            rw [hW, List.mem_append, List.mem_singleton] at hm
            rcases hm with hmOld | rfl
            · exact hOld m hmOld
            · rcases node_step_of_exec hExec hEv e'.1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                cases m with
                | query _ => trivial
                | writeAck _ => trivial
                | writeMsg _ v t =>
                  rcases hM with ⟨_, _, hPh, _, _, _⟩ | ⟨_, _, hPh, _, _, _⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    exact ⟨hP.2.2.1 ▸ hWMono, hP.2.2.2⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    exact ⟨le_trans hP.1 hWMono, hP.2⟩
                | queryResp opId v t =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  have hO := ih.outboxOk e'.1 e'.2 (.queryResp opId v t) (by rw [hOB]; exact List.mem_cons_self)
                  exact ⟨le_trans hO.1 hWMono, hO.2⟩
          · have hW := wire_unchanged_of_exec hExec hEv (fun _ h => he (by injection h)) (fun _ h => by cases h)
            rw [hW] at hm; exact hOld m hm
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            exact hOld m (by rw [hW]; exact List.mem_cons_of_mem _ hm)
          · have hW := wire_unchanged_of_exec hExec hEv (fun _ h => by cases h) (fun _ h => he (by injection h))
            rw [hW] at hm; exact hOld m hm
        | _ =>
          have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [hW] at hm; exact hOld m hm


/-! ## §4. Operational Quorum & Query-Origin Invariants + End-to-End Atomicity -/

/-- `opSeq` either stays unchanged or increments by `+ 1` on `.respond i out` (transitioning
`.ready out opTag → .idle`). -/
lemma opSeq_step {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) (i : Fin n) :
    ((node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq) ∨
    (∃ out cfg' opTag,
      r.events.get? k = some (.respond i out, cfg') ∧
      (node (r.stateAt k) i).phase = .ready out opTag ∧
      (node (r.stateAt (k + 1)) i).phase = .idle ∧
      (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq + 1) := by
  cases hEv : r.events.get? k with
  | none => left; simp [Path.stateAt, hEv]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · left; rw [hEq]
    · cases a with
      | invoke j inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) j).stopped <;>
          cases hPh : (node (r.stateAt k) j).phase <;>
          cases inp <;> simp only [hStop, hPh] at hU
        · left; rw [hU]
        · by_cases hw : j = writer
          · subst hw; simp only [↓reduceIte] at hU; left; rw [hU]
          · simp only [hw, ↓reduceIte] at hU; left; rw [hU]
        all_goals (left; rw [hU])
      | respond j out =>
        obtain ⟨rfl, _, opTag, hPh, hU⟩ := hSt
        right; exact ⟨out, cfg', opTag, rfl, hPh, by rw [hU], by rw [hU]⟩
      | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; left; rw [hU]
        | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (left; rw [hU])
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
        | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => left; rw [hU]
          | queryResp _ _ _ | writeAck _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals first | (left; rw [hU]) | (split_ifs at hU <;> (left; rw [hU]))
        · simp only [hStop, ↓reduceIte] at hU; left; rw [hU]

lemma opSeq_mono {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (i : Fin n) :
    (node (r.stateAt k1) i).opSeq ≤ (node (r.stateAt k2) i).opSeq := by
  induction k2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rcases opSeq_step hExec k i with hEq | ⟨_, _, _, _, _, _, hInc⟩
    · exact hEq ▸ ih
    · omega

/-- Helper: tag of a phase that is actively broadcasting or ready (`writing`/`readWriteBack`/`ready`). -/
def writePhaseTag {n : Nat} {Val : Type} : SWMRPhase n Val → Option Nat
  | .writing _ t _ _ => some t
  | .readWriteBack _ t _ _ => some t
  | .ready _ t => some t
  | _ => none

/-- Helper: predicate that `i` invoked `.read` at step `invK` with `opSeq = q`. -/
def ReadInvAt {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (i : Fin n) (q invK : Nat) : Prop :=
  (∃ cfg0, r.events.get? invK = some (.invoke i .read, cfg0)) ∧
  (node (r.stateAt invK) i).opSeq = q

/-- Combined operational invariant for SWMR ABD at step `k`:
tracks `opSeq` bounds on all wire/outbox messages, write-tag/ack quorum tags, and query freshness. -/
structure SWMROpInv {n : Nat} {Val : Type} (writer : Fin n)
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (k : Nat) : Prop where
  wireOk : ∀ e : Fin n × Fin n, ∀ m ∈ wire (r.stateAt k) e,
    match m with
    | .query opId =>
      opId ≤ (node (r.stateAt k) e.1).opSeq ∧
      (opId = (node (r.stateAt k) e.1).opSeq →
        (node (r.stateAt k) e.1).phase ≠ .idle ∧
        ∃ invK < k, ReadInvAt r e.1 opId invK)
    | .writeMsg opId _ t =>
      opId ≤ (node (r.stateAt k) e.1).opSeq ∧
      (opId = (node (r.stateAt k) e.1).opSeq →
        writePhaseTag (node (r.stateAt k) e.1).phase = some t)
    | .queryResp opId _ t =>
      opId ≤ (node (r.stateAt k) e.2).opSeq ∧
      (opId = (node (r.stateAt k) e.2).opSeq →
        (node (r.stateAt k) e.2).phase ≠ .idle ∧
        ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r e.2 opId invK ∧ (node (r.stateAt s) e.1).tag = t)
    | .writeAck opId =>
      opId ≤ (node (r.stateAt k) e.2).opSeq ∧
      (opId = (node (r.stateAt k) e.2).opSeq →
        ∃ tw, writePhaseTag (node (r.stateAt k) e.2).phase = some tw ∧ tw ≤ (node (r.stateAt k) e.1).tag)
  outboxOk : ∀ j dst : Fin n, ∀ m ∈ (node (r.stateAt k) j).outbox dst,
    match m with
    | .queryResp opId _ t =>
      opId ≤ (node (r.stateAt k) dst).opSeq ∧
      (opId = (node (r.stateAt k) dst).opSeq →
        (node (r.stateAt k) dst).phase ≠ .idle ∧
        ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r dst opId invK ∧ (node (r.stateAt s) j).tag = t)
    | .writeAck opId =>
      opId ≤ (node (r.stateAt k) dst).opSeq ∧
      (opId = (node (r.stateAt k) dst).opSeq →
        ∃ tw, writePhaseTag (node (r.stateAt k) dst).phase = some tw ∧ tw ≤ (node (r.stateAt k) j).tag)
    | _ => True
  phaseOk : ∀ i : Fin n,
    match (node (r.stateAt k) i).phase with
    | .idle => True
    | .writing v tw _ acked =>
      i = writer ∧
      (∃ invK < k, MintsSWMRTag writer r invK v tw ∧ (node (r.stateAt invK) i).opSeq = (node (r.stateAt k) i).opSeq) ∧
      (∀ j ∈ acked, tw ≤ (node (r.stateAt k) j).tag)
    | .readQuery _ replied _ bt =>
      (∃ invK < k, ReadInvAt r i (node (r.stateAt k) i).opSeq invK) ∧
      (∀ j ∈ replied, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r i (node (r.stateAt k) i).opSeq invK ∧
        (node (r.stateAt s) j).tag ≤ bt)
    | .readWriteBack _ bt _ acked =>
      (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
        ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r i (node (r.stateAt k) i).opSeq invK ∧
          (node (r.stateAt s) j).tag ≤ bt) ∧
      (∀ j ∈ acked, bt ≤ (node (r.stateAt k) j).tag)
    | .ready out opTag =>
      (∃ Q : Finset (Fin n), n < 2 * Q.card ∧ ∀ j ∈ Q, opTag ≤ (node (r.stateAt k) j).tag) ∧
      (out = .ack → i = writer ∧ ∃ invK < k, ∃ v, MintsSWMRTag writer r invK v opTag ∧
        (node (r.stateAt invK) i).opSeq = (node (r.stateAt k) i).opSeq) ∧
      (∀ v, out = .value v → ∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
        ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r i (node (r.stateAt k) i).opSeq invK ∧
          (node (r.stateAt s) j).tag ≤ opTag)

/-- Helper: if `opSeq` stays unchanged from `k` to `k + 1`, then `phase ≠ .idle` and `writePhaseTag`
are preserved by every transition except `.respond` (which increments `opSeq`). -/
lemma phase_preserved_of_opSeq_eq {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) (i : Fin n)
    (hSeq : (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq) :
    ((node (r.stateAt k) i).phase ≠ .idle → (node (r.stateAt (k + 1)) i).phase ≠ .idle) ∧
    (∀ tw, writePhaseTag (node (r.stateAt k) i).phase = some tw →
      writePhaseTag (node (r.stateAt (k + 1)) i).phase = some tw) := by
  cases hEv : r.events.get? k with
  | none => simp [Path.stateAt, hEv]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv] at hSeq ⊢
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · rw [hEq]; exact ⟨id, fun _ h => h⟩
    · cases a with
      | invoke j inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) j).stopped <;>
          cases hPh : (node (r.stateAt k) j).phase <;>
          cases inp <;> simp only [hStop, hPh] at hU
        · exact ⟨fun h => absurd rfl h, fun _ htw => by cases htw⟩
        · exact ⟨fun h => absurd rfl h, fun _ htw => by cases htw⟩
        all_goals (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
      | respond j out =>
        obtain ⟨rfl, _, _, _, hU⟩ := hSt
        rw [hU] at hSeq; simp at hSeq
      | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ⟨id, fun _ h => h⟩
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ =>
          obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
          rw [hU]; constructor
          · intro _ h; cases h
          · intro tw htw; rw [hPh] at htw; cases htw
        | writeMsg _ _ _ =>
          rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
          · rw [hU]; constructor
            · intro _ h; cases h
            · intro tw htw; rw [hPh] at htw; simpa [writePhaseTag] using htw
          · rw [hU]; constructor
            · intro _ h; cases h
            · intro tw htw; rw [hPh] at htw; simpa [writePhaseTag] using htw
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ⟨id, fun _ h => h⟩
        | writeAck _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ⟨id, fun _ h => h⟩
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => rw [hU]; exact ⟨id, fun _ h => h⟩
          | queryResp opId _ _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
            · split_ifs at hU <;>
                first
                | (rw [hU]; exact ⟨(fun _ h => by cases h), (fun _ htw => by cases htw)⟩)
                | (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
          | writeAck opId =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
            · split_ifs at hU <;>
                first
                | (rw [hU]; exact ⟨(fun _ h => by cases h), (fun _ htw => by simpa [writePhaseTag] using htw)⟩)
                | (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
            · split_ifs at hU <;>
                first
                | (rw [hU]; exact ⟨(fun _ h => by cases h), (fun _ htw => by simpa [writePhaseTag] using htw)⟩)
                | (rw [hU, hPh]; exact ⟨id, fun _ h => h⟩)
        · simp only [hStop, ↓reduceIte] at hU; rw [hU]; exact ⟨id, fun _ h => h⟩

set_option maxHeartbeats 400000 in
/-- **Operational SWMR Quorum & Query-Origin Invariant**: holds at every step `k` of `ABDSWMR.network`. -/
theorem abd_swmr_op_invariant {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) :
    SWMROpInv writer r k := by
  induction k with
  | zero =>
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hExec.1 (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    refine ⟨?_, ?_, ?_⟩
    · intro e m hm; rw [hWire0 e] at hm; cases hm
    · intro j dst m hm; rw [hNode0 j] at hm; simp [initState] at hm
    · intro i; rw [hNode0 i]; simp [initState]
  | succ k ih =>
    have hTagStep : ∀ j, (node (r.stateAt k) j).tag ≤ (node (r.stateAt (k + 1)) j).tag :=
      fun j => abd_swmr_tag_monotone hExec (Nat.le_succ k) j
    have hSeqStep : ∀ i, (node (r.stateAt k) i).opSeq ≤ (node (r.stateAt (k + 1)) i).opSeq :=
      fun i => opSeq_mono hExec (Nat.le_succ k) i
    have hLiftWire : ∀ (e : Fin n × Fin n) (m : SWMRMsg Val),
        (match m with
        | .query opId =>
          opId ≤ (node (r.stateAt k) e.1).opSeq ∧
          (opId = (node (r.stateAt k) e.1).opSeq →
            (node (r.stateAt k) e.1).phase ≠ .idle ∧ ∃ invK < k, ReadInvAt r e.1 opId invK)
        | .writeMsg opId _ t =>
          opId ≤ (node (r.stateAt k) e.1).opSeq ∧
          (opId = (node (r.stateAt k) e.1).opSeq → writePhaseTag (node (r.stateAt k) e.1).phase = some t)
        | .queryResp opId _ t =>
          opId ≤ (node (r.stateAt k) e.2).opSeq ∧
          (opId = (node (r.stateAt k) e.2).opSeq →
            (node (r.stateAt k) e.2).phase ≠ .idle ∧
            ∃ invK s, invK ≤ s ∧ s ≤ k ∧ ReadInvAt r e.2 opId invK ∧ (node (r.stateAt s) e.1).tag = t)
        | .writeAck opId =>
          opId ≤ (node (r.stateAt k) e.2).opSeq ∧
          (opId = (node (r.stateAt k) e.2).opSeq →
            ∃ tw, writePhaseTag (node (r.stateAt k) e.2).phase = some tw ∧ tw ≤ (node (r.stateAt k) e.1).tag)) →
        (match m with
        | .query opId =>
          opId ≤ (node (r.stateAt (k + 1)) e.1).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.1).opSeq →
            (node (r.stateAt (k + 1)) e.1).phase ≠ .idle ∧ ∃ invK < k + 1, ReadInvAt r e.1 opId invK)
        | .writeMsg opId _ t =>
          opId ≤ (node (r.stateAt (k + 1)) e.1).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.1).opSeq → writePhaseTag (node (r.stateAt (k + 1)) e.1).phase = some t)
        | .queryResp opId _ t =>
          opId ≤ (node (r.stateAt (k + 1)) e.2).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.2).opSeq →
            (node (r.stateAt (k + 1)) e.2).phase ≠ .idle ∧
            ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r e.2 opId invK ∧ (node (r.stateAt s) e.1).tag = t)
        | .writeAck opId =>
          opId ≤ (node (r.stateAt (k + 1)) e.2).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.2).opSeq →
            ∃ tw, writePhaseTag (node (r.stateAt (k + 1)) e.2).phase = some tw ∧ tw ≤ (node (r.stateAt (k + 1)) e.1).tag)) := by
      intro e m hm
      cases m with
      | query opId =>
        refine ⟨le_trans hm.1 (hSeqStep e.1), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
          have := hm.1; have := hSeqStep e.1; omega
        obtain ⟨hNe, invK, hlt, hRI⟩ := hm.2 (hEq.trans hSeqEq)
        exact ⟨(phase_preserved_of_opSeq_eq hExec k e.1 hSeqEq).1 hNe, invK, Nat.lt_succ_of_lt hlt, hRI⟩
      | writeMsg opId v t =>
        refine ⟨le_trans hm.1 (hSeqStep e.1), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
          have := hm.1; have := hSeqStep e.1; omega
        exact (phase_preserved_of_opSeq_eq hExec k e.1 hSeqEq).2 t (hm.2 (hEq.trans hSeqEq))
      | queryResp opId v t =>
        refine ⟨le_trans hm.1 (hSeqStep e.2), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.2).opSeq = (node (r.stateAt k) e.2).opSeq := by
          have := hm.1; have := hSeqStep e.2; omega
        obtain ⟨hNe, invK, s, h1, h2, hRI, hT⟩ := hm.2 (hEq.trans hSeqEq)
        exact ⟨(phase_preserved_of_opSeq_eq hExec k e.2 hSeqEq).1 hNe, invK, s, h1, Nat.le_succ_of_le h2, hRI, hT⟩
      | writeAck opId =>
        refine ⟨le_trans hm.1 (hSeqStep e.2), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.2).opSeq = (node (r.stateAt k) e.2).opSeq := by
          have := hm.1; have := hSeqStep e.2; omega
        obtain ⟨tw, hWT, hLe⟩ := hm.2 (hEq.trans hSeqEq)
        exact ⟨tw, (phase_preserved_of_opSeq_eq hExec k e.2 hSeqEq).2 tw hWT, le_trans hLe (hTagStep e.1)⟩
    cases hEv : r.events.get? k with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro e m hm
        have hm' : m ∈ wire (r.stateAt k) e := by simpa [Path.stateAt, hEv] using hm
        exact hLiftWire e m (ih.wireOk e m hm')
      · intro j dst m hm
        have hm' : m ∈ (node (r.stateAt k) j).outbox dst := by simpa [Path.stateAt, hEv] using hm
        have hO := ih.outboxOk j dst m hm'
        cases m with
        | queryResp opId v t => exact hLiftWire (j, dst) (.queryResp opId v t) hO
        | writeAck opId => exact hLiftWire (j, dst) (.writeAck opId) hO
        | _ => trivial
      · intro i
        have hP := ih.phaseOk i
        simp only [Path.stateAt, hEv] at hP ⊢
        cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
        · trivial
        · obtain ⟨hW, ⟨invK, hlt, hM, hS⟩, hAck⟩ := hP
          exact ⟨hW, ⟨invK, Nat.lt_succ_of_lt hlt, hM, hS⟩, hAck⟩
        · obtain ⟨⟨invK, hlt, hRI⟩, hRep⟩ := hP
          exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hRI⟩, fun j hj => by
            obtain ⟨iK, s, h1, h2, hR, hT⟩ := hRep j hj
            exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
        · obtain ⟨⟨Q1, hMaj, hQ1⟩, hAck⟩ := hP
          exact ⟨⟨Q1, hMaj, fun j hj => by
            obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
            exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩, hAck⟩
        · obtain ⟨hQ, hAck, hVal⟩ := hP
          refine ⟨hQ, fun hA => ?_, fun v hv => ?_⟩
          · obtain ⟨hW, invK, hlt, v, hM, hS⟩ := hAck hA
            exact ⟨hW, invK, Nat.lt_succ_of_lt hlt, v, hM, hS⟩
          · obtain ⟨Q1, hMaj, hQ1⟩ := hVal v hv
            exact ⟨Q1, hMaj, fun j hj => by
              obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
              exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      refine ⟨?_, ?_, ?_⟩
      · -- wireOk
        intro e m hm
        have hm' : m ∈ wire cfg' e := by simpa [Path.stateAt, hEv] using hm
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he
            have hW := wire_send_of_exec hExec hEv
            rw [hW, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with hmOld | rfl
            · exact hLiftWire e' m (ih.wireOk e' m hmOld)
            · rcases node_step_of_exec hExec hEv e'.1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                cases m with
                | query opId =>
                  obtain ⟨_, _, _, _, hPh, hOpId, _, hU⟩ := hM
                  have hP := ih.phaseOk e'.1; rw [hPh] at hP
                  obtain ⟨invK, hlt, hRI⟩ := hP.1
                  have hSeq1 : (node (r.stateAt (k + 1)) e'.1).opSeq = (node (r.stateAt k) e'.1).opSeq := by
                    simp only [Path.stateAt, hEv]; rw [hU]
                  have hPh1 : (node (r.stateAt (k + 1)) e'.1).phase ≠ .idle := by
                    simp only [Path.stateAt, hEv]; rw [hU]; intro h; cases h
                  refine ⟨by rw [hSeq1, hOpId], fun _ => ⟨hPh1, invK, Nat.lt_succ_of_lt hlt, hOpId ▸ hRI⟩⟩
                | writeMsg opId v t =>
                  rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
                    (have hSeq1 : (node (r.stateAt (k + 1)) e'.1).opSeq = (node (r.stateAt k) e'.1).opSeq := by
                       simp only [Path.stateAt, hEv]; rw [hU]
                     have hWT1 : writePhaseTag (node (r.stateAt (k + 1)) e'.1).phase = some t := by
                       simp only [Path.stateAt, hEv]; rw [hU]; rfl
                     exact ⟨by rw [hSeq1, hOpId], fun _ => hWT1⟩)
                | queryResp opId v t =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  exact hLiftWire e' (.queryResp opId v t)
                    (ih.outboxOk e'.1 e'.2 _ (by rw [hOB]; exact List.mem_cons_self))
                | writeAck opId =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  exact hLiftWire e' (.writeAck opId)
                    (ih.outboxOk e'.1 e'.2 _ (by rw [hOB]; exact List.mem_cons_self))
          · have hW := wire_unchanged_of_exec hExec hEv (e := e)
              (fun _ h => he (by injection h)) (fun _ h => by cases h)
            rw [hW] at hm'; exact hLiftWire e m (ih.wireOk e m hm')
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            exact hLiftWire e' m (ih.wireOk e' m (by rw [hW]; exact List.mem_cons_of_mem _ hm'))
          · have hW := wire_unchanged_of_exec hExec hEv (e := e)
              (fun _ h => by cases h) (fun _ h => he (by injection h))
            rw [hW] at hm'; exact hLiftWire e m (ih.wireOk e m hm')
        | _ =>
          have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [hW] at hm'; exact hLiftWire e m (ih.wireOk e m hm')
      · -- outboxOk
        intro j dst m hm
        have hm' : m ∈ (node cfg' j).outbox dst := by simpa [Path.stateAt, hEv] using hm
        have hOld : ∀ m ∈ (node (r.stateAt k) j).outbox dst,
            match m with
            | .queryResp opId _ t =>
              opId ≤ (node (r.stateAt (k + 1)) dst).opSeq ∧
              (opId = (node (r.stateAt (k + 1)) dst).opSeq →
                (node (r.stateAt (k + 1)) dst).phase ≠ .idle ∧
                ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r dst opId invK ∧ (node (r.stateAt s) j).tag = t)
            | .writeAck opId =>
              opId ≤ (node (r.stateAt (k + 1)) dst).opSeq ∧
              (opId = (node (r.stateAt (k + 1)) dst).opSeq →
                ∃ tw, writePhaseTag (node (r.stateAt (k + 1)) dst).phase = some tw ∧ tw ≤ (node (r.stateAt (k + 1)) j).tag)
            | _ => True := by
          intro m' hmOld
          have hO := ih.outboxOk j dst m' hmOld
          cases m' with
          | queryResp opId v t => exact hLiftWire (j, dst) (.queryResp opId v t) hO
          | writeAck opId => exact hLiftWire (j, dst) (.writeAck opId) hO
          | _ => trivial
        rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq] at hm'; exact hOld m hm'
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · rw [hU] at hm'; exact hOld m hm'
            · by_cases hw : u = writer
              · subst hw; simp only [↓reduceIte] at hU; rw [hU] at hm'; exact hOld m hm'
              · simp only [hw, ↓reduceIte] at hU; rw [hU] at hm'; exact hOld m hm'
            all_goals (rw [hU] at hm'; exact hOld m hm')
          | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU] at hm'; exact hOld m hm'
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact hOld m hm')
            | queryResp _ _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm'
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
            | writeAck _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm'
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
          | receive e mr =>
            obtain ⟨hDst, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query opId =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m hmOld
                  · have hWire := wire_recv_of_exec hExec hEv
                    have hWQ := ih.wireOk e (.query opId) (by rw [hWire]; exact List.mem_cons_self)
                    have hSeqDst : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
                      rcases opSeq_step hExec k e.1 with hEq | ⟨_, _, _, hEvR, _, _, _⟩
                      · exact hEq
                      · rw [hEv] at hEvR; cases hEvR
                    refine ⟨hSeqDst ▸ hWQ.1, fun hEq => ?_⟩
                    obtain ⟨hNe, invK, hlt, hRI⟩ := hWQ.2 (hEq.trans hSeqDst)
                    exact ⟨(phase_preserved_of_opSeq_eq hExec k e.1 hSeqDst).1 hNe,
                      invK, k, Nat.le_of_lt hlt, Nat.le_succ k, hRI, rfl⟩
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | writeMsg opId v t =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m hmOld
                  · have hWire := wire_recv_of_exec hExec hEv
                    have hWM := ih.wireOk e (.writeMsg opId v t) (by rw [hWire]; exact List.mem_cons_self)
                    have hSeqDst : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
                      rcases opSeq_step hExec k e.1 with hEq | ⟨_, _, _, hEvR, _, _, _⟩
                      · exact hEq
                      · rw [hEv] at hEvR; cases hEvR
                    refine ⟨hSeqDst ▸ hWM.1, fun hEq => ?_⟩
                    have hWT := (phase_preserved_of_opSeq_eq hExec k e.1 hSeqDst).2 t (hWM.2 (hEq.trans hSeqDst))
                    have hTagJ : t ≤ (node (r.stateAt (k + 1)) j).tag := by
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      split_ifs with hlt <;> omega
                    exact ⟨t, hWT, hTagJ⟩
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
                all_goals first
                  | (rw [hU] at hm'; exact hOld m hm')
                  | (split_ifs at hU <;> (rw [hU] at hm'; exact hOld m hm'))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm'; exact hOld m hm'
      · -- phaseOk
        intro i
        have hKeep : (node (r.stateAt (k + 1)) i).phase = (node (r.stateAt k) i).phase →
            (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq →
            match (node (r.stateAt (k + 1)) i).phase with
            | .idle => True
            | .writing v tw _ acked =>
              i = writer ∧
              (∃ invK < k + 1, MintsSWMRTag writer r invK v tw ∧ (node (r.stateAt invK) i).opSeq = (node (r.stateAt (k + 1)) i).opSeq) ∧
              (∀ j ∈ acked, tw ≤ (node (r.stateAt (k + 1)) j).tag)
            | .readQuery _ replied _ bt =>
              (∃ invK < k + 1, ReadInvAt r i (node (r.stateAt (k + 1)) i).opSeq invK) ∧
              (∀ j ∈ replied, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r i (node (r.stateAt (k + 1)) i).opSeq invK ∧
                (node (r.stateAt s) j).tag ≤ bt)
            | .readWriteBack _ bt _ acked =>
              (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
                ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r i (node (r.stateAt (k + 1)) i).opSeq invK ∧
                  (node (r.stateAt s) j).tag ≤ bt) ∧
              (∀ j ∈ acked, bt ≤ (node (r.stateAt (k + 1)) j).tag)
            | .ready out opTag =>
              (∃ Q : Finset (Fin n), n < 2 * Q.card ∧ ∀ j ∈ Q, opTag ≤ (node (r.stateAt (k + 1)) j).tag) ∧
              (out = .ack → i = writer ∧ ∃ invK < k + 1, ∃ v, MintsSWMRTag writer r invK v opTag ∧
                (node (r.stateAt invK) i).opSeq = (node (r.stateAt (k + 1)) i).opSeq) ∧
              (∀ v, out = .value v → ∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
                ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r i (node (r.stateAt (k + 1)) i).opSeq invK ∧
                  (node (r.stateAt s) j).tag ≤ opTag) := by
          intro hPhEq hSeqEq
          have hP := ih.phaseOk i
          rw [hPhEq, hSeqEq]
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
          · trivial
          · obtain ⟨hW, ⟨invK, hlt, hM, hS⟩, hAck⟩ := hP
            exact ⟨hW, ⟨invK, Nat.lt_succ_of_lt hlt, hM, hS⟩, fun j hj => le_trans (hAck j hj) (hTagStep j)⟩
          · obtain ⟨⟨invK, hlt, hRI⟩, hRep⟩ := hP
            exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hRI⟩, fun j hj => by
              obtain ⟨iK, s, h1, h2, hR, hT⟩ := hRep j hj
              exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
          · obtain ⟨⟨Q1, hMaj, hQ1⟩, hAck⟩ := hP
            exact ⟨⟨Q1, hMaj, fun j hj => by
              obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
              exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩,
              fun j hj => le_trans (hAck j hj) (hTagStep j)⟩
          · obtain ⟨⟨Q, hMaj, hQ⟩, hAck, hVal⟩ := hP
            refine ⟨⟨Q, hMaj, fun j hj => le_trans (hQ j hj) (hTagStep j)⟩, fun hA => ?_, fun v hv => ?_⟩
            · obtain ⟨hW, invK, hlt, v, hM, hS⟩ := hAck hA
              exact ⟨hW, invK, Nat.lt_succ_of_lt hlt, v, hM, hS⟩
            · obtain ⟨Q1, hMaj1, hQ1⟩ := hVal v hv
              exact ⟨Q1, hMaj1, fun j hj => by
                obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
                exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · exact hKeep (by simp only [Path.stateAt, hEv]; rw [hEq]) (by simp only [Path.stateAt, hEv]; rw [hEq])
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · -- read from idle
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
              exact ⟨⟨k, Nat.lt_succ_self k, ⟨cfg', hEv⟩, rfl⟩, fun _ hj => by cases hj⟩
            · -- write from idle
              by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                exact ⟨trivial, ⟨k, Nat.lt_succ_self k, ⟨cfg', hEv, hStop, hPh, rfl⟩, rfl⟩, fun _ hj => by cases hj⟩
              · simp only [hw, ↓reduceIte] at hU
                exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
            all_goals exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | respond j out =>
            obtain ⟨rfl, _, _, _, hU⟩ := hSt
            simp only [Path.stateAt, hEv]; rw [hU]; trivial
          | stop j =>
            obtain ⟨rfl, hU⟩ := hSt
            exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | internal _ e => exact Empty.elim e
          | send e m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
              have hP := ih.phaseOk i; rw [hPh] at hP
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
              obtain ⟨⟨invK, hlt, hRI⟩, hRep⟩ := hP
              exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hRI⟩, fun j hj => by
                obtain ⟨iK, s, h1, h2, hR, hT⟩ := hRep j hj
                exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                have hTagCfg : ∀ j, (node (r.stateAt k) j).tag ≤ (node cfg' j).tag := fun j => by
                  have := hTagStep j; simpa [Path.stateAt, hEv] using this
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨hW, ⟨invK, hlt, hM', hS⟩, hAck⟩ := hP
                exact ⟨hW, ⟨invK, Nat.lt_succ_of_lt hlt, hM', hS⟩, fun j hj => le_trans (hAck j hj) (hTagCfg j)⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                have hTagCfg : ∀ j, (node (r.stateAt k) j).tag ≤ (node cfg' j).tag := fun j => by
                  have := hTagStep j; simpa [Path.stateAt, hEv] using this
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨⟨Q1, hMaj, hQ1⟩, hAck⟩ := hP
                exact ⟨⟨Q1, hMaj, fun j hj => by
                  obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
                  exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩,
                  fun j hj => le_trans (hAck j hj) (hTagCfg j)⟩
            | queryResp _ _ _ =>
              obtain ⟨_, _, hU⟩ := hM
              exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
            | writeAck _ =>
              obtain ⟨_, _, hU⟩ := hM
              exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | receive e m =>
            obtain ⟨hDst, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ =>
                exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
              | queryResp opId v t =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · rename_i toSend replied bv bt
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    have hWire := wire_recv_of_exec hExec hEv
                    have hWQR := ih.wireOk e (.queryResp opId v t) (by rw [hWire]; exact List.mem_cons_self)
                    have hE2 : e.2 = i := hDst
                    obtain ⟨_, invK0, s0, h10, h20, hRI0, hT0⟩ := hWQR.2 (by rw [hE2]; exact hEqId)
                    have hAllRep : ∀ j ∈ insert e.1 replied,
                        ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ ReadInvAt r i (node (r.stateAt k) i).opSeq invK ∧
                          (node (r.stateAt s) j).tag ≤ (if bt < t then t else bt) := by
                      intro j hj
                      rcases Finset.mem_insert.mp hj with rfl | hjOld
                      · refine ⟨invK0, s0, h10, Nat.le_succ_of_le h20, ?_, ?_⟩
                        · rw [hE2, hEqId] at hRI0; exact hRI0
                        · rw [hT0]; split_ifs <;> omega
                      · obtain ⟨iK, s, h1, h2, hR, hT⟩ := hP.2 j hjOld
                        refine ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, ?_⟩
                        split_ifs <;> omega
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      exact ⟨⟨insert e.1 replied, hMaj, hAllRep⟩, fun _ hj => by cases hj⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨invK, hlt, hRI⟩ := hP.1
                      exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hRI⟩, hAllRep⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
              | writeAck opId =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · rename_i v tw toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    have hWire := wire_recv_of_exec hExec hEv
                    have hWWA := ih.wireOk e (.writeAck opId) (by rw [hWire]; exact List.mem_cons_self)
                    have hE2 : e.2 = i := hDst
                    obtain ⟨tw', hWT', hLeE1⟩ := hWWA.2 (by rw [hE2]; exact hEqId)
                    rw [hE2, hPh] at hWT'
                    have hTwEq : tw' = tw := by simpa [writePhaseTag] using hWT'.symm
                    subst hTwEq
                    have hAllAck : ∀ j ∈ insert e.1 acked, tw' ≤ (node cfg' j).tag := by
                      intro j hj
                      have hTagCfg : (node (r.stateAt k) j).tag ≤ (node cfg' j).tag := by
                        have := hTagStep j; simpa [Path.stateAt, hEv] using this
                      rcases Finset.mem_insert.mp hj with rfl | hjOld
                      · exact le_trans hLeE1 hTagCfg
                      · exact le_trans (hP.2.2 j hjOld) hTagCfg
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨hW, ⟨invK, hlt, hM', hS⟩, _⟩ := hP
                      refine ⟨⟨insert e.1 acked, hMaj, hAllAck⟩,
                        fun _ => ⟨hW, invK, Nat.lt_succ_of_lt hlt, v, hM', hS⟩,
                        fun _ hv => by cases hv⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨hW, ⟨invK, hlt, hM', hS⟩, _⟩ := hP
                      exact ⟨hW, ⟨invK, Nat.lt_succ_of_lt hlt, hM', hS⟩, hAllAck⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · rename_i bv bt toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    have hWire := wire_recv_of_exec hExec hEv
                    have hWWA := ih.wireOk e (.writeAck opId) (by rw [hWire]; exact List.mem_cons_self)
                    have hE2 : e.2 = i := hDst
                    obtain ⟨tw', hWT', hLeE1⟩ := hWWA.2 (by rw [hE2]; exact hEqId)
                    rw [hE2, hPh] at hWT'
                    have hTwEq : tw' = bt := by simpa [writePhaseTag] using hWT'.symm
                    subst hTwEq
                    have hAllAck : ∀ j ∈ insert e.1 acked, tw' ≤ (node cfg' j).tag := by
                      intro j hj
                      have hTagCfg : (node (r.stateAt k) j).tag ≤ (node cfg' j).tag := by
                        have := hTagStep j; simpa [Path.stateAt, hEv] using this
                      rcases Finset.mem_insert.mp hj with rfl | hjOld
                      · exact le_trans hLeE1 hTagCfg
                      · exact le_trans (hP.2 j hjOld) hTagCfg
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨Q1, hMaj1, hQ1⟩ := hP.1
                      refine ⟨⟨insert e.1 acked, hMaj, hAllAck⟩, ?_, ?_⟩
                      · intro h; cases h
                      · intro _ _
                        exact ⟨Q1, hMaj1, fun j hj => by
                          obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
                          exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨Q1, hMaj1, hQ1⟩ := hP.1
                      exact ⟨⟨Q1, hMaj1, fun j hj => by
                        obtain ⟨iK, s, h1, h2, hR, hT⟩ := hQ1 j hj
                        exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hR, hT⟩⟩, hAllAck⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
            · simp only [hStop, ↓reduceIte] at hU
              exact hKeep (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])


/-! ## §4.2 End-to-End SWMR Certificate Extraction & Unconditional Atomicity -/

/-- Step-index map from positions in `prefixHistory r N` back to execution step indices `< N`. -/
def histSteps {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    histSteps r k ++
      match r.events.get? k with
      | some (.invoke _ _, _) => [k]
      | some (.respond _ _, _) => [k]
      | _ => []

lemma histSteps_length {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat) :
    (histSteps r N).length = (prefixHistory r N).length := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [histSteps, prefixHistory, historyAt, List.length_append, ih]
    cases r.events.get? k with
    | none => rfl
    | some pair =>
      rcases pair with ⟨a, _⟩
      cases a <;> rfl

lemma histSteps_lt {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat) :
    ∀ s ∈ histSteps r N, s < N := by
  induction N with
  | zero => intro s hs; cases hs
  | succ k ih =>
    intro s hs
    simp only [histSteps, List.mem_append] at hs
    rcases hs with hOld | hNew
    · exact Nat.lt_succ_of_lt (ih s hOld)
    · cases hEv : r.events.get? k with
      | none => rw [hEv] at hNew; cases hNew
      | some pair =>
        rcases pair with ⟨a, _⟩
        rw [hEv] at hNew
        cases a <;> simp at hNew
        · subst s; exact Nat.lt_succ_self k
        · subst s; exact Nat.lt_succ_self k

lemma histSteps_strictMono {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat) :
    (histSteps r N).Pairwise (· < ·) := by
  induction N with
  | zero => exact .nil
  | succ k ih =>
    simp only [histSteps]
    apply List.pairwise_append.mpr
    refine ⟨ih, ?_, ?_⟩
    · cases r.events.get? k with
      | none => exact .nil
      | some pair =>
        rcases pair with ⟨a, _⟩
        cases a <;> simp
    · intro a ha b hb
      have haLt := histSteps_lt r k a ha
      cases hEv : r.events.get? k with
      | none => rw [hEv] at hb; cases hb
      | some pair =>
        rcases pair with ⟨act, _⟩
        rw [hEv] at hb
        cases act <;> simp at hb
        · subst hb; exact haLt
        · subst hb; exact haLt

/-- The step index corresponding to history index `idx : Fin (prefixHistory r N).length`. -/
def stepOfIdx {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat)
    (idx : Fin (prefixHistory r N).length) : Nat :=
  (histSteps r N).get (idx.cast (histSteps_length r N).symm)

lemma stepOfIdx_lt {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat)
    (idx : Fin (prefixHistory r N).length) :
    stepOfIdx r N idx < N :=
  histSteps_lt r N _ (List.get_mem _ _)

lemma stepOfIdx_strictMono {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat)
    {i j : Fin (prefixHistory r N).length} (hlt : i < j) :
    stepOfIdx r N i < stepOfIdx r N j := by
  have hPw := List.pairwise_iff_get.mp (histSteps_strictMono r N)
  exact hPw (i.cast (histSteps_length r N).symm) (j.cast (histSteps_length r N).symm) hlt

lemma histEvent_at_stepOfIdx {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (N : Nat) :
    ∀ idx : Fin (prefixHistory r N).length,
      (∀ i inp, (prefixHistory r N).get idx = .invoke i inp →
        ∃ (pi : Fin n) (cfg' : ABDConfig n Val),
          pi.val = i.process ∧ (node (r.stateAt (stepOfIdx r N idx)) pi).opSeq = i.id ∧
          r.events.get? (stepOfIdx r N idx) = some (.invoke pi inp, cfg')) ∧
      (∀ i out, (prefixHistory r N).get idx = .respond i out →
        ∃ (pi : Fin n) (cfg' : ABDConfig n Val),
          pi.val = i.process ∧ (node (r.stateAt (stepOfIdx r N idx)) pi).opSeq = i.id ∧
          r.events.get? (stepOfIdx r N idx) = some (.respond pi out, cfg')) := by
  induction N with
  | zero => intro idx; exact Fin.elim0 idx
  | succ k ih =>
    intro idx
    by_cases hlt : idx.val < (prefixHistory r k).length
    · have hGet : (prefixHistory r (k + 1)).get idx = (prefixHistory r k).get ⟨idx.val, hlt⟩ := by
        simp only [prefixHistory, List.get_eq_getElem]
        exact List.getElem_append_left hlt
      have hStep : stepOfIdx r (k + 1) idx = stepOfIdx r k ⟨idx.val, hlt⟩ := by
        simp only [stepOfIdx, histSteps, List.get_eq_getElem, Fin.val_cast]
        exact List.getElem_append_left (by rw [histSteps_length]; exact hlt)
      rw [hGet, hStep]; exact ih ⟨idx.val, hlt⟩
    · have hGe : (prefixHistory r k).length ≤ idx.val := Nat.le_of_not_lt hlt
      cases hEv : r.events.get? k with
      | none =>
        have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length := by
          simp [prefixHistory, historyAt, hEv]
        omega
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        cases a with
        | invoke pi inp =>
          have hIdxEq : idx.val = (prefixHistory r k).length := by
            have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
              simp [prefixHistory, historyAt, hEv]
            omega
          have hGet : (prefixHistory r (k + 1)).get idx =
              .invoke ⟨pi.val, (node (r.stateAt k) pi).opSeq⟩ inp := by
            rw [List.get_eq_getElem]
            simp only [prefixHistory, historyAt]
            rw [List.getElem_append_right hGe]
            simp [hEv, hIdxEq]
          have hStep : stepOfIdx r (k + 1) idx = k := by
            simp only [stepOfIdx, histSteps, List.get_eq_getElem]
            rw [List.getElem_append_right (by rw [histSteps_length]; exact hGe)]
            simp [hEv, histSteps_length]
          rw [hGet, hStep]
          constructor
          · intro key inp' hEq
            cases hEq
            exact ⟨pi, cfg', rfl, rfl, hEv⟩
          · intro _ _ hEq; cases hEq
        | respond pi out =>
          have hIdxEq : idx.val = (prefixHistory r k).length := by
            have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
              simp [prefixHistory, historyAt, hEv]
            omega
          have hGet : (prefixHistory r (k + 1)).get idx =
              .respond ⟨pi.val, (node (r.stateAt k) pi).opSeq⟩ out := by
            rw [List.get_eq_getElem]
            simp only [prefixHistory, historyAt]
            rw [List.getElem_append_right hGe]
            simp [hEv, hIdxEq]
          have hStep : stepOfIdx r (k + 1) idx = k := by
            simp only [stepOfIdx, histSteps, List.get_eq_getElem]
            rw [List.getElem_append_right (by rw [histSteps_length]; exact hGe)]
            simp [hEv, histSteps_length]
          rw [hGet, hStep]
          constructor
          · intro _ _ hEq; cases hEq
          · intro key out' hEq
            cases hEq
            exact ⟨pi, cfg', rfl, rfl, hEv⟩
        | _ =>
          have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length := by
            simp [prefixHistory, historyAt, hEv]
          omega

lemma exists_idx_of_invoke {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) {N k : Nat} (hlt : k < N)
    {pi : Fin n} {inp : RegInput Val} {cfg' : ABDConfig n Val}
    (hEv : r.events.get? k = some (.invoke pi inp, cfg')) :
    ∃ idx : Fin (prefixHistory r N).length,
      stepOfIdx r N idx = k ∧
      (prefixHistory r N).get idx = .invoke ⟨pi.val, (node (r.stateAt k) pi).opSeq⟩ inp := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hkm : k < m
    · obtain ⟨idx, hS, hG⟩ := ih hkm
      have hlt' : idx.val < (prefixHistory r (m + 1)).length := by
        simp only [prefixHistory, List.length_append]; omega
      refine ⟨⟨idx.val, hlt'⟩, ?_, ?_⟩
      · simp only [stepOfIdx, histSteps, List.get_eq_getElem]
        rw [List.getElem_append_left (by rw [histSteps_length]; exact idx.isLt)]
        exact hS
      · simp only [prefixHistory, List.get_eq_getElem]
        rw [List.getElem_append_left idx.isLt]
        exact hG
    · have hkEq : k = m := by omega
      subst hkEq
      have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
        simp [prefixHistory, historyAt, hEv]
      let idx : Fin (prefixHistory r (k + 1)).length := ⟨(prefixHistory r k).length, by omega⟩
      refine ⟨idx, ?_, ?_⟩
      · simp only [stepOfIdx, histSteps, idx, List.get_eq_getElem]
        rw [List.getElem_append_right (by rw [histSteps_length]; exact le_refl _)]
        simp [hEv, histSteps_length]
      · rw [List.get_eq_getElem]
        simp only [prefixHistory, historyAt, idx]
        rw [List.getElem_append_right (le_refl _)]
        simp [hEv]

/-- Under `SWMRWellFormedClient`, a node `pi` can invoke with a given `opSeq` at most once. -/
lemma invoke_opSeq_unique {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    (hWF : SWMRWellFormedClient writer r)
    {k1 k2 : Nat} {pi : Fin n} {inp1 inp2 : RegInput Val} {cfg1 cfg2 : ABDConfig n Val}
    (h1 : r.events.get? k1 = some (.invoke pi inp1, cfg1))
    (h2 : r.events.get? k2 = some (.invoke pi inp2, cfg2))
    (hSeq : (node (r.stateAt k1) pi).opSeq = (node (r.stateAt k2) pi).opSeq) :
    k1 = k2 := by
  have hNonIdle : ∀ k inp cfg',
      r.events.get? k = some (.invoke pi inp, cfg') →
      (node (r.stateAt (k + 1)) pi).phase ≠ .idle ∧
      (node (r.stateAt (k + 1)) pi).opSeq = (node (r.stateAt k) pi).opSeq := by
    intro k inp cfg' hEv
    obtain ⟨hPh, hStop, hWr⟩ := hWF k pi inp cfg' hEv
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
    · simp [PointToPoint.role, PointToPoint.control, listener] at hAbs
    · obtain ⟨_, hU⟩ := hSt
      cases inp with
      | read =>
        simp only [hStop, hPh] at hU; rw [hU]; exact ⟨(by intro h; cases h), rfl⟩
      | write v =>
        have hw := hWr v rfl
        subst hw
        simp only [hStop, hPh, ↓reduceIte] at hU; rw [hU]; exact ⟨(by intro h; cases h), rfl⟩
  have hStayNonIdle : ∀ k1 k2, k1 + 1 ≤ k2 →
      (node (r.stateAt (k1 + 1)) pi).phase ≠ .idle →
      (node (r.stateAt k2) pi).opSeq = (node (r.stateAt (k1 + 1)) pi).opSeq →
      (node (r.stateAt k2) pi).phase ≠ .idle := by
    intro a b hle hNe
    induction b, hle using Nat.le_induction with
    | base => intro _; exact hNe
    | succ m hm ih =>
      intro hEq
      have h1' := opSeq_mono hExec hm pi
      have h2' := opSeq_mono hExec (Nat.le_succ m) pi
      have hSeqM : (node (r.stateAt m) pi).opSeq = (node (r.stateAt (a + 1)) pi).opSeq :=
        le_antisymm (hEq ▸ h2') h1'
      have hSeqStep : (node (r.stateAt (m + 1)) pi).opSeq = (node (r.stateAt m) pi).opSeq :=
        hEq.trans hSeqM.symm
      exact (phase_preserved_of_opSeq_eq hExec m pi hSeqStep).1 (ih hSeqM)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hNe1, hS1⟩ := hNonIdle k1 inp1 cfg1 h1
    have hNe2 := hStayNonIdle k1 k2 (Nat.succ_le_of_lt hlt) hNe1 (by omega)
    exact hNe2 (hWF k2 pi inp2 cfg2 h2).1
  · obtain ⟨hNe2, hS2⟩ := hNonIdle k2 inp2 cfg2 h2
    have hNe1 := hStayNonIdle k2 k1 (Nat.succ_le_of_lt hgt) hNe2 (by omega)
    exact hNe1 (hWF k1 pi inp1 cfg1 h1).1

/-- Under `ABDSWMR.network`, a node `pi` can respond with a given `opSeq` at most once. -/
lemma respond_opSeq_unique {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k1 k2 : Nat} {pi : Fin n} {out1 out2 : RegOutput Val} {cfg1 cfg2 : ABDConfig n Val}
    (h1 : r.events.get? k1 = some (.respond pi out1, cfg1))
    (h2 : r.events.get? k2 = some (.respond pi out2, cfg2))
    (hSeq : (node (r.stateAt k1) pi).opSeq = (node (r.stateAt k2) pi).opSeq) :
    k1 = k2 := by
  have hInc : ∀ k out cfg',
      r.events.get? k = some (.respond pi out, cfg') →
      (node (r.stateAt (k + 1)) pi).opSeq = (node (r.stateAt k) pi).opSeq + 1 := by
    intro k out cfg' hEv
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
    · simp [PointToPoint.role, PointToPoint.control] at hAbs
    · obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hM := opSeq_mono hExec (Nat.succ_le_of_lt hlt) pi
    rw [hInc k1 out1 cfg1 h1] at hM; omega
  · have hM := opSeq_mono hExec (Nat.succ_le_of_lt hgt) pi
    rw [hInc k2 out2 cfg2 h2] at hM; omega

/-- Every completed operation in a well-formed prefix `prefixHistory r N` admits an `ABDTagCertificate`,
yielding **End-to-End Unconditional SWMR ABD Atomicity / Linearizability**! -/
theorem abd_swmr_linearizable {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    (hWF : SWMRWellFormedClient writer r)
    (N : Nat)
    (hSel : ∃ ops : List (Chosen (prefixHistory r N)),
      Selection (prefixHistory r N) ops ∧ AllCompleted (prefixHistory r N)) :
    ∃ ops : List (Chosen (prefixHistory r N)),
      Linearization registerStep v0 (prefixHistory r N) ops := by
  classical
  obtain ⟨ops, hSelection, hComp⟩ := hSel
  -- For every operation `a ∈ ops`, extract its unique completed response index `respIdx`,
  -- its step index `respK = stepOfIdx r N respIdx`, and its tag `opTag` from `.ready out opTag`.
  have hRespStep : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (opTag : Nat) (cfgR : ABDConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output opTag := by
    intro idx
    have hValid := hSelection.2.1 (ops.get idx) (List.get_mem _ _)
    have hInvEv := hValid.1
    obtain ⟨rIdx, hObs⟩ := hComp (ops.get idx).invocation (by rw [hInvEv]; rfl)
    -- Match `ops.get idx`'s response with `rIdx`
    cases hResp : (ops.get idx).response with
    | none =>
      have hNone := hValid.2
      rw [hResp] at hNone
      rw [hInvEv] at hObs
      exact absurd hObs (hNone rIdx)
    | some rIdx' =>
      have hValidR := hValid.2
      rw [hResp] at hValidR
      obtain ⟨pi, cfgR, hPi, hSeqR, hEvR⟩ := (histEvent_at_stepOfIdx r N rIdx').2 _ _ hValidR.2
      rcases node_step_of_exec hExec hEvR pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control] at hAbs
      · obtain ⟨_, _, opTag, hPh, _⟩ := hSt
        exact ⟨rIdx', pi, opTag, cfgR, rfl, hPi, hSeqR, hEvR, hPh⟩
  let opTagFn : Fin ops.length → Nat := fun idx =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
  have hOpTagSpec : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (cfgR : ABDConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output (opTagFn idx) := by
    intro idx
    let rIdx := Classical.choose (hRespStep idx)
    let pi := Classical.choose (Classical.choose_spec (hRespStep idx))
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
    obtain ⟨cfgR, h1, h2, h3, h4, h5⟩ := hSpec
    exact ⟨rIdx, pi, cfgR, h1, h2, h3, h4, h5⟩
  -- Build `ABDTagCertificate v0 (prefixHistory r N) ops`!
  have hCert : ABDTagCertificate v0 (prefixHistory r N) ops := {
    selection := hSelection
    allCompleted := hComp
    opTag := opTagFn
    writePos := by
      intro w v hWInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
      have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hWInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      -- `pi` invoked `.write v` at `invK`, so at `respK` its phase cannot be `.ready (.value _) _`
      -- because `.read` never invoked with the same `opSeq`!
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hP := hOpInv.phaseOk pi; rw [hPh] at hP
      cases hOut : (ops.get w).output with
      | ack =>
        obtain ⟨_, invK, _, v', hMint, _⟩ := hP.2.1 hOut
        obtain ⟨_, _, _, _, hT⟩ := hMint
        omega
      | value val =>
        obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
        have hQ1Ne : Q1.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          rw [hEmpty] at hMaj1; simp at hMaj1
        obtain ⟨j, hj⟩ := hQ1Ne
        obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
        have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvRead] at hEvI; cases hEvI
    writeAck := by
      intro w v hWInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
      have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hWInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hP := hOpInv.phaseOk pi; rw [hPh] at hP
      cases hOut : (ops.get w).output with
      | ack => rfl
      | value val =>
        obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
        have hQ1Ne : Q1.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          rw [hEmpty] at hMaj1; simp at hMaj1
        obtain ⟨j, hj⟩ := hQ1Ne
        obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
        have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvRead] at hEvI; cases hEvI
    writeDistinct := by
      intro w1 w2 v1 v2 hW1 hW2 hTagEq
      have hMintOfWrite : ∀ (w : Fin ops.length) (v : Val),
          (ops.get w).input = .write v →
          MintsSWMRTag writer r (stepOfIdx r N (ops.get w).invocation) v (opTagFn w) := by
        intro w v hW
        obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
        have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
        obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hW ▸ hValid.1)
        have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
        subst hPiEq
        have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
        have hP := hOpInv.phaseOk pi; rw [hPh] at hP
        cases hOut : (ops.get w).output with
        | ack =>
          obtain ⟨rfl, invK, _, v', hMint, hSeqM⟩ := hP.2.1 hOut
          obtain ⟨cfgM, hEvM, hStopM, hPhM, hTagM⟩ := hMint
          have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
          subst hEqK
          rw [hEvM] at hEvI
          have hEqV : v' = v := by
            have hA := congrArg Prod.fst (Option.some.inj hEvI)
            have hI : Input.write v' = Input.write v := by injection hA
            injection hI
          subst hEqV; exact ⟨cfgM, hEvM, hStopM, hPhM, hTagM⟩
        | value val =>
          obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
          have hQ1Ne : Q1.Nonempty := by
            by_contra hEmpty
            rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
            rw [hEmpty] at hMaj1; simp at hMaj1
          obtain ⟨j, hj⟩ := hQ1Ne
          obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
          have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
          subst hEqK; rw [hEvRead] at hEvI; cases hEvI
      have hM1 := hMintOfWrite w1 v1 hW1
      have hM2 := hMintOfWrite w2 v2 hW2
      have hEqStep := (mintsSWMRTag_unique hExec hM1 (hTagEq ▸ hM2)).1
      have hEqInv : (ops.get w1).invocation = (ops.get w2).invocation := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.ne_of_lt (stepOfIdx_strictMono r N hlt) hEqStep
        · exact Nat.ne_of_gt (stepOfIdx_strictMono r N hgt) hEqStep
      have hNodup := List.nodup_iff_injective_get.mp hSelection.2.2.1
      have hGetMap : ∀ i : Fin ops.length,
          (ops.map Chosen.invocation).get (i.cast (by simp)) = (ops.get i).invocation := by
        intro i; simp
      have hCastEq : w1.cast (by simp : ops.length = (ops.map Chosen.invocation).length) =
          w2.cast (by simp) := hNodup (by rw [hGetMap, hGetMap]; exact hEqInv)
      exact Fin.ext (congrArg (fun x : Fin (ops.map Chosen.invocation).length => x.val) hCastEq)
    readMatchesTag := by
      intro rd hRInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec rd
      have hValid := hSelection.2.1 (ops.get rd) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get rd).invocation).1 _ _ (hRInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      have hGMap := abd_swmr_global_tagMap hExec (stepOfIdx r N rIdx)
      have hPMap := hGMap.phaseOk pi; rw [hPh] at hPMap
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hPOp := hOpInv.phaseOk pi; rw [hPh] at hPOp
      cases hOut : (ops.get rd).output with
      | ack =>
        obtain ⟨rfl, invK, _, v', hMint, hSeqM⟩ := hPOp.2.1 hOut
        obtain ⟨cfgM, hEvM, _, _, _⟩ := hMint
        have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvM] at hEvI; cases hEvI
      | value val =>
        have hValEq : val = execValOfTag v0 writer r (opTagFn rd) := hPMap.2.2 val hOut
        by_cases hZero : opTagFn rd = 0
        · left
          refine ⟨hZero, ?_⟩
          rw [hValEq, hZero, execValOfTag_zero]
        · right
          have hPos : 0 < opTagFn rd := Nat.pos_of_ne_zero hZero
          obtain ⟨kW, hkWlt, vW, hMint⟩ := mintsSWMRTag_of_pos_le hExec (stepOfIdx r N rIdx) hPos hPMap.1
          have hkWN : kW < N := lt_trans hkWlt (stepOfIdx_lt r N rIdx)
          obtain ⟨cfgW, hEvW, hStopW, hPhW0, hT1⟩ := hMint
          have hMint' : MintsSWMRTag writer r kW vW (opTagFn rd) := ⟨cfgW, hEvW, hStopW, hPhW0, hT1⟩
          obtain ⟨invIdxW, hStepW, hGetW⟩ := exists_idx_of_invoke r hkWN hEvW
          obtain ⟨rIdxW, hObsW⟩ := hComp invIdxW (by rw [hGetW]; rfl)
          have hInOps := hSelection.2.2.2 rIdxW hObsW.2
          obtain ⟨aW, haWmem, haWresp⟩ := List.mem_map.mp hInOps
          obtain ⟨wIdx, rfl⟩ := List.mem_iff_get.mp haWmem
          have hValidW := hSelection.2.1 (ops.get wIdx) (List.get_mem _ _)
          have hKeyW : (ops.get wIdx).key = ⟨writer.val, (node (r.stateAt kW) writer).opSeq⟩ := by
            have hRW := hValidW.2; rw [haWresp] at hRW
            have hEqR : (prefixHistory r N).get rIdxW = .respond (ops.get wIdx).key (ops.get wIdx).output := hRW.2
            have hKeyObs := hObsW.1
            rw [hGetW, hEqR] at hKeyObs
            exact hKeyObs
          have hInvEqW : (ops.get wIdx).invocation = invIdxW := by
            apply hSelection.1.1 (ops.get wIdx).invocation invIdxW
            · rw [hValidW.1, hGetW]; exact hKeyW
            · rw [hValidW.1, hGetW]; rfl
          have hInpW : (ops.get wIdx).input = .write vW := by
            have h1 := hValidW.1
            rw [hInvEqW, hGetW] at h1
            injection h1 with _ hInpEq
            exact hInpEq.symm
          -- Show `opTagFn wIdx = opTagFn rd` via `mintsSWMRTag_unique`
          obtain ⟨rIdxW', piW, cfgRW, hRespW', hPiW, hSeqRW, hEvRW, hPhW⟩ := hOpTagSpec wIdx
          have hPiWEq : piW = writer := Fin.ext (by rw [hPiW, hKeyW])
          subst piW
          have hOpInvW := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxW')
          have hPW := hOpInvW.phaseOk writer; rw [hPhW] at hPW
          cases hOutW : (ops.get wIdx).output with
          | ack =>
            obtain ⟨_, invKW, _, vW', hMintW, hSeqMW⟩ := hPW.2.1 hOutW
            obtain ⟨cfgMW, hEvMW, _, _, hT2⟩ := hMintW
            have hSeqEqW : (node (r.stateAt invKW) writer).opSeq = (node (r.stateAt kW) writer).opSeq := by
              rw [hSeqMW, hSeqRW, hKeyW]
            have hEqKW := invoke_opSeq_unique hExec hWF hEvMW hEvW hSeqEqW
            subst hEqKW
            have hTagMatch : opTagFn wIdx = opTagFn rd := hT2.symm.trans hT1
            have hValMatch : val = vW := by
              rw [hValEq, execValOfTag_of_mints hExec hMint']
            exact ⟨wIdx, vW, hInpW, hTagMatch, hValMatch ▸ rfl⟩
          | value valW =>
            obtain ⟨Q1, hMaj1, hQ1⟩ := hPW.2.2 valW hOutW
            have hQ1Ne : Q1.Nonempty := by
              by_contra hEmpty
              rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
              rw [hEmpty] at hMaj1; simp at hMaj1
            obtain ⟨j, hj⟩ := hQ1Ne
            obtain ⟨invKR, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
            have hSeqEqW : (node (r.stateAt invKR) writer).opSeq = (node (r.stateAt kW) writer).opSeq := by
              rw [hSeqRead, hSeqRW, hKeyW]
            have hEqKR := invoke_opSeq_unique hExec hWF hEvRead hEvW hSeqEqW
            subst hEqKR; rw [hEvRead] at hEvW; cases hEvW
    realTimeMonotone := by
      intro a b hRT
      obtain ⟨rIdxB, hObsB, hLtBA⟩ := hRT
      obtain ⟨rIdxB', piB, cfgRB, hRespB, hPiB, hSeqRB, hEvRB, hPhB⟩ := hOpTagSpec b
      have hValidB := hSelection.2.1 (ops.get b) (List.get_mem _ _)
      have hRB_eq : rIdxB' = rIdxB := by
        have hV := hValidB.2; rw [hRespB] at hV
        apply hSelection.1.1 rIdxB' rIdxB
        · rw [hV.2]; exact hObsB.1.symm
        · rw [hV.2, hObsB.2]; rfl
      subst hRB_eq
      have hStepLt : stepOfIdx r N rIdxB' < stepOfIdx r N (ops.get a).invocation :=
        stepOfIdx_strictMono r N hLtBA
      obtain ⟨rIdxA, piA, cfgRA, hRespA, hPiA, hSeqRA, hEvRA, hPhA⟩ := hOpTagSpec a
      have hValidA := hSelection.2.1 (ops.get a) (List.get_mem _ _)
      have hOpInvB := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxB')
      have hPB := hOpInvB.phaseOk piB; rw [hPhB] at hPB
      have hOpInvA := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxA)
      have hPA := hOpInvA.phaseOk piA; rw [hPhA] at hPA
      cases hInpA : (ops.get a).input with
      | write vA =>
        -- `a` is a write at `writer`: `opTag b ≤ writer.tag at b.resp ≤ writer.tag at a.inv < a.opTag`!
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm)
        subst hPiAEq
        have hGMapB := abd_swmr_global_tagMap hExec (stepOfIdx r N rIdxB')
        have hPMB := hGMapB.phaseOk piB; rw [hPhB] at hPMB
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨rfl, invKA, _, vA', hMintA, hSeqMA⟩ := hPA.2.1 hOutA
          obtain ⟨cfgMA, hEvMA, _, _, hTagA⟩ := hMintA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvMA hEvAI (hSeqMA.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoW := abd_swmr_tag_monotone hExec (Nat.le_of_lt hStepLt) piA
          have hLtTag : opTagFn b < opTagFn a := by omega
          exact ⟨Nat.le_of_lt hLtTag, fun _ _ => hLtTag⟩
        | value valA =>
          obtain ⟨Q1, hMaj1, hQ1⟩ := hPA.2.2 valA hOutA
          have hQ1Ne : Q1.Nonempty := by
            by_contra hEmpty
            rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
            rw [hEmpty] at hMaj1; simp at hMaj1
          obtain ⟨j, hj⟩ := hQ1Ne
          obtain ⟨invKR, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
          have hEqKR := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKR; rw [hEvRead] at hEvAI; cases hEvAI
      | read =>
        -- `a` is a read: intersect `Q_b` from `b.ready` with `Q_a` from `a.ready`!
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm)
        subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨rfl, invKA, _, vA', hMintA, hSeqMA⟩ := hPA.2.1 hOutA
          obtain ⟨cfgMA, hEvMA, _, _, _⟩ := hMintA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvMA hEvAI (hSeqMA.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA; rw [hEvMA] at hEvAI; cases hEvAI
        | value valA =>
          obtain ⟨Qb, hMajB, hQb⟩ := hPB.1
          obtain ⟨Qa, hMajA, hQa⟩ := hPA.2.2 valA hOutA
          obtain ⟨j, hjB, hjA⟩ := majority_inter_nonempty hMajB hMajA
          obtain ⟨invKA, sA, hInvLeS, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, hTagLeA⟩ := hQa j hjA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hBLeS : stepOfIdx r N rIdxB' ≤ sA := le_trans (Nat.le_of_lt hStepLt) hInvLeS
          have hMonoJ := abd_swmr_tag_monotone hExec hBLeS j
          have hLeTag : opTagFn b ≤ opTagFn a := le_trans (le_trans (hQb j hjB) hMonoJ) hTagLeA
          exact ⟨hLeTag, fun _ hW => by cases hW⟩
  }
  obtain ⟨linearized, _, hLin⟩ := abd_tagCertificate_linearizable hCert
  exact ⟨linearized, hLin⟩


/-! ## §5. Wait-Free Fault-Tolerant Liveness (`f < n / 2`) & Parallel `O(ℓ + d)` Time Bounds -/

/-- A subset `Alive : Finset (Fin n)` of processes that never experience a `.stop` failure. -/
def AliveSet {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (Alive : Finset (Fin n)) : Prop :=
  ∀ j ∈ Alive, ∀ k : Nat, (node (r.stateAt k) j).stopped = false

/-- Every message stored in any node's `outbox` is a replica reply (`.queryResp` or `.writeAck`). -/
def OutboxRepliesOnly {n : Nat} {Val : Type} (cfg : ABDConfig n Val) : Prop :=
  ∀ j dst : Fin n, ∀ m ∈ (node cfg j).outbox dst,
    (∃ opId v t, m = .queryResp opId v t) ∨ (∃ opId, m = .writeAck opId)

lemma abd_swmr_outbox_replies_only {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) :
    OutboxRepliesOnly (r.stateAt k) := by
  induction k with
  | zero =>
    intro j dst m hm
    have h0 : node (r.stateAt 0) j = initState v0 := hExec.1 (.inl j)
    rw [h0] at hm; simp [initState] at hm
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      intro j dst m hm
      have hm' : m ∈ (node cfg' j).outbox dst := by simpa [Path.stateAt, hEv] using hm
      rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
      · rw [hEq] at hm'; exact ih j dst m hm'
      · cases a with
        | invoke u inp =>
          obtain ⟨rfl, hU⟩ := hSt
          cases hStop : (node (r.stateAt k) u).stopped <;>
            cases hPh : (node (r.stateAt k) u).phase <;>
            cases inp <;> simp only [hStop, hPh] at hU
          · rw [hU] at hm'; exact ih u dst m hm'
          · by_cases hw : u = writer
            · subst hw; simp only [↓reduceIte] at hU; rw [hU] at hm'; exact ih u dst m hm'
            · simp only [hw, ↓reduceIte] at hU; rw [hU] at hm'; exact ih u dst m hm'
          all_goals (rw [hU] at hm'; exact ih u dst m hm')
        | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU] at hm'; exact ih j dst m hm'
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm'; exact ih j dst m hm'
        | internal _ e => exact Empty.elim e
        | send e ms =>
          obtain ⟨_, _, hM⟩ := hSt
          cases ms with
          | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU] at hm'; exact ih j dst m hm'
          | writeMsg _ _ _ =>
            rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact ih j dst m hm')
          | queryResp _ _ _ =>
            obtain ⟨rest, hOB, hU⟩ := hM
            rw [hU] at hm'; dsimp only at hm'
            by_cases hd : dst = e.2
            · rw [hd, Function.update_self] at hm'
              exact ih j dst m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
            · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
          | writeAck _ =>
            obtain ⟨rest, hOB, hU⟩ := hM
            rw [hU] at hm'; dsimp only at hm'
            by_cases hd : dst = e.2
            · rw [hd, Function.update_self] at hm'
              exact ih j dst m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
            · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
        | receive e mr =>
          obtain ⟨_, hU⟩ := hSt
          cases hStop : (node (r.stateAt k) j).stopped
          · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
            cases mr with
            | query opId =>
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.1
              · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                rcases hm' with hmOld | rfl
                · exact ih j dst m (by rw [hd]; exact hmOld)
                · left; exact ⟨opId, _, _, rfl⟩
              · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
            | writeMsg opId _ _ =>
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.1
              · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                rcases hm' with hmOld | rfl
                · exact ih j dst m (by rw [hd]; exact hmOld)
                · right; exact ⟨opId, rfl⟩
              · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
            | queryResp _ _ _ | writeAck _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first
                | (rw [hU] at hm'; exact ih j dst m hm')
                | (split_ifs at hU <;> (rw [hU] at hm'; exact ih j dst m hm'))
          · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm'; exact ih j dst m hm'

/-- 5-stage per-pair `(i, j)` pipeline invariant for SWMR ABD: for every pair of surviving nodes
`i, j ∈ Alive`, every active client phase at `i` has `j`'s request/reply in one of the 5 stages:
(1) `j ∈ toSend`, (2) request on `wire (i, j)`, (3) reply in `j.outbox i`, (4) reply on `wire (j, i)`,
or (5) `j ∈ acked`/`replied`. -/
def SWMRPairStage {n : Nat} {Val : Type} (cfg : ABDConfig n Val) (i j : Fin n) : Prop :=
  let opId := (node cfg i).opSeq
  match (node cfg i).phase with
  | .writing v t toSend acked =>
    j ∈ toSend ∨
    SWMRMsg.writeMsg opId v t ∈ wire cfg (i, j) ∨
    SWMRMsg.writeAck opId ∈ (node cfg j).outbox i ∨
    SWMRMsg.writeAck opId ∈ wire cfg (j, i) ∨
    j ∈ acked
  | .readQuery toSend replied _ _ =>
    j ∈ toSend ∨
    SWMRMsg.query opId ∈ wire cfg (i, j) ∨
    (∃ v t, SWMRMsg.queryResp opId v t ∈ (node cfg j).outbox i) ∨
    (∃ v t, SWMRMsg.queryResp opId v t ∈ wire cfg (j, i)) ∨
    j ∈ replied
  | .readWriteBack v t toSend acked =>
    j ∈ toSend ∨
    SWMRMsg.writeMsg opId v t ∈ wire cfg (i, j) ∨
    SWMRMsg.writeAck opId ∈ (node cfg j).outbox i ∨
    SWMRMsg.writeAck opId ∈ wire cfg (j, i) ∨
    j ∈ acked
  | _ => True

set_option maxHeartbeats 400000 in
/-- **5-Stage Pipeline Invariant**: holds at every step `k` for all surviving pairs `i, j ∈ Alive`. -/
theorem abd_swmr_pipeline_invariant {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    (k : Nat) :
    ∀ i ∈ Alive, ∀ j ∈ Alive, SWMRPairStage (r.stateAt k) i j := by
  induction k with
  | zero =>
    intro i _ j _
    have h0 : node (r.stateAt 0) i = initState v0 := hExec.1 (.inl i)
    simp [SWMRPairStage, h0, initState]
  | succ k ih =>
    intro i hi j hj
    have hOld := ih i hi j hj
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using hOld
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      have hStopI : (node (r.stateAt k) i).stopped = false := hAlive i hi k
      have hStopJ : (node (r.stateAt k) j).stopped = false := hAlive j hj k
      -- Helper when `i`'s `phase`, `opSeq` and `j`'s `outbox i` and both wires `(i, j), (j, i)` are preserved
      have hSameAll :
          (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq →
          (node cfg' i).phase = (node (r.stateAt k) i).phase →
          (∀ m, m ∈ wire (r.stateAt k) (i, j) → m ∈ wire cfg' (i, j)) →
          (∀ m, m ∈ (node (r.stateAt k) j).outbox i → m ∈ (node cfg' j).outbox i) →
          (∀ m, m ∈ wire (r.stateAt k) (j, i) → m ∈ wire cfg' (j, i)) →
          SWMRPairStage cfg' i j := by
        intro hS hP hW1 hOB hW2
        simp only [SWMRPairStage, hS, hP]
        simp only [SWMRPairStage] at hOld
        cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
        · trivial
        · rcases hOld with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl (hW1 _ h2))
          · exact Or.inr (Or.inr (Or.inl (hOB _ h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2 _ h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl (hW1 _ h2))
          · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOB _ h3⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW2 _ h4⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        · rcases hOld with h1 | h2 | h3 | h4 | h5
          · exact Or.inl h1
          · exact Or.inr (Or.inl (hW1 _ h2))
          · exact Or.inr (Or.inr (Or.inl (hOB _ h3)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2 _ h4))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
        · trivial
      -- Analyze by action `a`
      cases a with
      | invoke u inp =>
        have hW1 := wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hW2 := wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hOB : (node cfg' j).outbox i = (node (r.stateAt k) j).outbox i := by
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]
          · obtain ⟨_, hU⟩ := hSt
            cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;> simp only [hStopJ, hPh] at hU
            · rw [hU]
            · by_cases hw : j = writer
              · rw [hw] at hU ⊢; simp only [↓reduceIte] at hU; rw [hU]
              · simp only [hw, ↓reduceIte] at hU; rw [hU]
            all_goals rw [hU]
        by_cases hu : u = i
        · subst u
          rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;> simp only [hStopI, hPh] at hU
            · simp [SWMRPairStage, hU]
            · by_cases hw : i = writer
              · subst hw; simp only [↓reduceIte] at hU; simp [SWMRPairStage, hU]
              · simp only [hw, ↓reduceIte] at hU
                exact hSameAll (by rw [hU]) (by rw [hU]) (by rw [hW1]; exact fun _ h => h)
                  (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
            all_goals
              exact hSameAll (by rw [hU]) (by rw [hU]) (by rw [hW1]; exact fun _ h => h)
                (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
        · rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · exact hSameAll (by rw [hEq]) (by rw [hEq]) (by rw [hW1]; exact fun _ h => h)
              (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
          · obtain ⟨hEq, _⟩ := hSt; exact absurd hEq hu
      | respond u out =>
        have hW1 := wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hW2 := wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hOB : (node cfg' j).outbox i = (node (r.stateAt k) j).outbox i := by
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]
          · obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]
        by_cases hu : u = i
        · subst u
          rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control] at hAbs
          · obtain ⟨_, _, _, _, hU⟩ := hSt; simp [SWMRPairStage, hU]
        · rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · exact hSameAll (by rw [hEq]) (by rw [hEq]) (by rw [hW1]; exact fun _ h => h)
              (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
          · obtain ⟨hEq, _⟩ := hSt; exact absurd hEq hu
      | stop u =>
        have hW1 := wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hW2 := wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hOB : (node cfg' j).outbox i = (node (r.stateAt k) j).outbox i := by
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]
          · obtain ⟨_, hU⟩ := hSt; rw [hU]
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · exact hSameAll (by rw [hEq]) (by rw [hEq]) (by rw [hW1]; exact fun _ h => h)
            (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
        · obtain ⟨_, hU⟩ := hSt
          exact hSameAll (by rw [hU]) (by rw [hU]) (by rw [hW1]; exact fun _ h => h)
            (by rw [hOB]; exact fun _ h => h) (by rw [hW2]; exact fun _ h => h)
      | internal _ e => exact Empty.elim e
      | send e ms =>
        have hW1Grow : ∀ m, m ∈ wire (r.stateAt k) (i, j) → m ∈ wire cfg' (i, j) := by
          intro m hm
          by_cases he : e = (i, j)
          · subst he; rw [wire_send_of_exec hExec hEv]; exact List.mem_append_left _ hm
          · rw [wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => he (by injection h)) (fun _ h => by cases h)]
            exact hm
        have hW2Grow : ∀ m, m ∈ wire (r.stateAt k) (j, i) → m ∈ wire cfg' (j, i) := by
          intro m hm
          by_cases he : e = (j, i)
          · subst he; rw [wire_send_of_exec hExec hEv]; exact List.mem_append_left _ hm
          · rw [wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => he (by injection h)) (fun _ h => by cases h)]
            exact hm
        -- Only `send (i, j)` (Stage 1→2) or `send (j, i)` (Stage 3→4) can remove from `toSend` or `j.outbox i`!
        have hSeqI : (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := by
          rcases opSeq_step hExec k i with hEq | ⟨_, _, _, hEvR, _, _, _⟩
          · simpa [Path.stateAt, hEv] using hEq
          · rw [hEv] at hEvR; cases hEvR
        -- Check whether `j.outbox i` lost its head (only when `e = (j, i)` and `ms` is `queryResp` or `writeAck`)
        have hOBStep : ∀ m, m ∈ (node (r.stateAt k) j).outbox i →
            m ∈ (node cfg' j).outbox i ∨ (e = (j, i) ∧ m = ms ∧ ms ∈ wire cfg' (j, i)) := by
          intro m hm
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · left; rw [hEq]; exact hm
          · obtain ⟨hSrc, _, hM⟩ := hSt
            cases ms with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; left; rw [hU]; exact hm
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (left; rw [hU]; exact hm)
            | queryResp opId v t =>
              obtain ⟨rest, hOB, hU⟩ := hM
              by_cases hd : e.2 = i
              · have he : e = (j, i) := Prod.ext hSrc hd
                rw [← hd, hOB] at hm
                rcases List.mem_cons.mp hm with rfl | htl
                · right; refine ⟨he, rfl, ?_⟩
                  rw [← he, wire_send_of_exec hExec hEv]; exact List.mem_append_right _ List.mem_cons_self
                · left; rw [hU]; dsimp only; rw [← hd, Function.update_self]; exact htl
              · left; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hd)]; exact hm
            | writeAck opId =>
              obtain ⟨rest, hOB, hU⟩ := hM
              by_cases hd : e.2 = i
              · have he : e = (j, i) := Prod.ext hSrc hd
                rw [← hd, hOB] at hm
                rcases List.mem_cons.mp hm with rfl | htl
                · right; refine ⟨he, rfl, ?_⟩
                  rw [← he, wire_send_of_exec hExec hEv]; exact List.mem_append_right _ List.mem_cons_self
                · left; rw [hU]; dsimp only; rw [← hd, Function.update_self]; exact htl
              · left; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hd)]; exact hm
        -- Now handle `i`'s phase transition
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · simp only [SWMRPairStage, hEq]
          simp only [SWMRPairStage] at hOld
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
          · trivial
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inl (hW1Grow _ h2))
            · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
              · exact Or.inr (Or.inr (Or.inl hOB'))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inl (hW1Grow _ h2))
            · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
              · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOB'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hEqM ▸ hW⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW2Grow _ h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · exact Or.inr (Or.inl (hW1Grow _ h2))
            · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
              · exact Or.inr (Or.inr (Or.inl hOB'))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
            · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · trivial
        · obtain ⟨hSrc, _, hM⟩ := hSt
          cases ms with
          | query opId =>
            obtain ⟨toSend, replied, bv, bt, hPh, hOpId, _, hU⟩ := hM
            simp only [SWMRPairStage, hSeqI]
            rw [hU]; dsimp only
            simp only [SWMRPairStage, hPh] at hOld
            rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
            · by_cases hje : j = e.2
              · right; left
                have he : e = (i, j) := Prod.ext hSrc hje.symm
                rw [← he, wire_send_of_exec hExec hEv, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
              · left; exact Finset.mem_erase.mpr ⟨hje, h1⟩
            · exact Or.inr (Or.inl (hW1Grow _ h2))
            · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
              · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOB'⟩))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hEqM ▸ hW⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW2Grow _ h4⟩)))
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          | writeMsg opId v t =>
            rcases hM with ⟨toSend, acked, hPh, hOpId, _, hU⟩ | ⟨toSend, acked, hPh, hOpId, _, hU⟩
            · simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
              simp only [SWMRPairStage, hPh] at hOld
              rcases hOld with h1 | h2 | h3 | h4 | h5
              · by_cases hje : j = e.2
                · right; left
                  have he : e = (i, j) := Prod.ext hSrc hje.symm
                  rw [← he, wire_send_of_exec hExec hEv, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
                · left; exact Finset.mem_erase.mpr ⟨hje, h1⟩
              · exact Or.inr (Or.inl (hW1Grow _ h2))
              · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                · exact Or.inr (Or.inr (Or.inl hOB'))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
              simp only [SWMRPairStage, hPh] at hOld
              rcases hOld with h1 | h2 | h3 | h4 | h5
              · by_cases hje : j = e.2
                · right; left
                  have he : e = (i, j) := Prod.ext hSrc hje.symm
                  rw [← he, wire_send_of_exec hExec hEv, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
                · left; exact Finset.mem_erase.mpr ⟨hje, h1⟩
              · exact Or.inr (Or.inl (hW1Grow _ h2))
              · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                · exact Or.inr (Or.inr (Or.inl hOB'))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          | queryResp _ _ _ | writeAck _ =>
            obtain ⟨_, _, hU⟩ := hM
            simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
            simp only [SWMRPairStage] at hOld
            cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
            · trivial
            · rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · exact Or.inr (Or.inl (hW1Grow _ h2))
              · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                · exact Or.inr (Or.inr (Or.inl hOB'))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
              · exact Or.inl h1
              · exact Or.inr (Or.inl (hW1Grow _ h2))
              · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOB'⟩))
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hEqM ▸ hW⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW2Grow _ h4⟩)))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · exact Or.inr (Or.inl (hW1Grow _ h2))
              · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                · exact Or.inr (Or.inr (Or.inl hOB'))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
              · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · trivial
      | receive e mr =>
        have hSeqI : (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := by
          rcases opSeq_step hExec k i with hEq | ⟨_, _, _, hEvR, _, _, _⟩
          · simpa [Path.stateAt, hEv] using hEq
          · rw [hEv] at hEvR; cases hEvR
        have hOBGrow : ∀ m, m ∈ (node (r.stateAt k) j).outbox i → m ∈ (node cfg' j).outbox i := by
          intro m hm
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]; exact hm
          · obtain ⟨_, hU⟩ := hSt
            simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
            cases mr with
            | query _ | writeMsg _ _ _ =>
              rw [hU]; dsimp only
              by_cases hd : i = e.1
              · subst hd; simp only [Function.update_self]; exact List.mem_append_left _ hm
              · simp only [Function.update_of_ne hd]; exact hm
            | queryResp _ _ _ | writeAck _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first | (rw [hU]; exact hm) | (split_ifs at hU <;> (rw [hU]; exact hm))
        -- Helper for wire `(i, j)` losing head on `receive (i, j)`: `j` (not stopped!) puts reply in `j.outbox i`!
        have hW1Step : ∀ m, m ∈ wire (r.stateAt k) (i, j) →
            m ∈ wire cfg' (i, j) ∨
            (e = (i, j) ∧ m = mr ∧
              (∀ opId, mr = .query opId → ∃ v t, SWMRMsg.queryResp opId v t ∈ (node cfg' j).outbox i) ∧
              (∀ opId v t, mr = .writeMsg opId v t → SWMRMsg.writeAck opId ∈ (node cfg' j).outbox i)) := by
          intro m hm
          by_cases he : e = (i, j)
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            rw [hW] at hm
            rcases List.mem_cons.mp hm with rfl | htl
            · right; refine ⟨rfl, rfl, ?_, ?_⟩
              · intro opId hEqM; subst hEqM
                rcases node_step_of_exec hExec hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
                  rw [hU]; dsimp only; simp only [Function.update_self]
                  exact ⟨_, _, List.mem_append_right _ List.mem_cons_self⟩
              · intro opId v t hEqM; subst hEqM
                rcases node_step_of_exec hExec hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
                  rw [hU]; dsimp only; simp only [Function.update_self]
                  exact List.mem_append_right _ List.mem_cons_self
            · left; exact htl
          · left; rw [wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => he (by injection h))]
            exact hm
        -- Helper for wire `(j, i)` losing head on `receive (j, i)`:
        have hW2Step : ∀ m, m ∈ wire (r.stateAt k) (j, i) →
            m ∈ wire cfg' (j, i) ∨ (e = (j, i) ∧ m = mr) := by
          intro m hm
          by_cases he : e = (j, i)
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            rw [hW] at hm
            rcases List.mem_cons.mp hm with rfl | htl
            · right; exact ⟨rfl, rfl⟩
            · left; exact htl
          · left; rw [wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => he (by injection h))]
            exact hm
        -- Now analyze `i`'s transition on `receive e mr`:
        rcases node_step_of_exec hExec hEv i with ⟨hAbs, hEq⟩ | ⟨_, hSt⟩
        · have heNe : e ≠ (j, i) := by
            intro h; subst h; simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          simp only [SWMRPairStage, hEq]
          simp only [SWMRPairStage] at hOld
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
          · trivial
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
            · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
              · exact absurd hE heNe
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, hQR, _⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hQR _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
            · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
              · exact absurd hE heNe
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
            · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
              · exact absurd hE heNe
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · trivial
        · obtain ⟨hDst, hU⟩ := hSt
          simp only [hStopI, Bool.false_eq_true, ↓reduceIte] at hU
          cases mr with
          | query _ | writeMsg _ _ _ =>
            simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
            simp only [SWMRPairStage] at hOld
            cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
            · trivial
            · rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
                · exact Or.inr (Or.inl hW)
                · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
              · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, hQR, _⟩
                · exact Or.inr (Or.inl hW)
                · exact Or.inr (Or.inr (Or.inl (hQR _ hM.symm)))
              · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
                · exact Or.inr (Or.inl hW)
                · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
              · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · trivial
          | queryResp opId qv qt =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            · simp [SWMRPairStage, hU, hPh]
            · simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
              simp only [SWMRPairStage, hPh] at hOld
              rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                · exact Or.inr (Or.inl hW)
                · cases hM
              · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rename_i toSend replied bv bt
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 replied).card
                · simp only [hMaj, ↓reduceIte] at hU
                  simp [SWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [SWMRPairStage, hPh] at hOld
                  rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
                  · exact Or.inl h1
                  · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                    · exact Or.inr (Or.inl hW)
                    · cases hM
                  · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
                  · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
                    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
                    · have hJeq : j = e.1 := (congrArg Prod.fst hE).symm
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert.mpr (Or.inl hJeq)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem h5))))
              · simp only [hEqId, ↓reduceIte] at hU
                simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
                simp only [SWMRPairStage, hPh] at hOld
                rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
                · exact Or.inl h1
                · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                  · exact Or.inr (Or.inl hW)
                  · cases hM
                · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
                · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
                  · injection hM with hOpEq; exact absurd hOpEq.symm hEqId
                · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
              simp only [SWMRPairStage, hPh] at hOld
              rcases hOld with h1 | h2 | h3 | h4 | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                · exact Or.inr (Or.inl hW)
                · cases hM
              · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · simp [SWMRPairStage, hU, hPh]
          | writeAck opId =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            · simp [SWMRPairStage, hU, hPh]
            · rename_i wv wt toSend acked
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 acked).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [SWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [SWMRPairStage, hPh] at hOld
                  rcases hOld with h1 | h2 | h3 | h4 | h5
                  · exact Or.inl h1
                  · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                    · exact Or.inr (Or.inl hW)
                    · cases hM
                  · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
                  · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                    · have hJeq : j = e.1 := (congrArg Prod.fst hE).symm
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert.mpr (Or.inl hJeq)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem h5))))
              · simp only [hEqId, ↓reduceIte] at hU
                simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
                simp only [SWMRPairStage, hPh] at hOld
                rcases hOld with h1 | h2 | h3 | h4 | h5
                · exact Or.inl h1
                · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                  · exact Or.inr (Or.inl hW)
                  · cases hM
                · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
                · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                  · injection hM with hOpEq; exact absurd hOpEq.symm hEqId
                · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
              simp only [SWMRPairStage, hPh] at hOld
              rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
              · exact Or.inl h1
              · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                · exact Or.inr (Or.inl hW)
                · cases hM
              · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
              · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
                · cases hM
              · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · rename_i bv bt toSend acked
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 acked).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [SWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [SWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [SWMRPairStage, hPh] at hOld
                  rcases hOld with h1 | h2 | h3 | h4 | h5
                  · exact Or.inl h1
                  · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                    · exact Or.inr (Or.inl hW)
                    · cases hM
                  · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
                  · rcases hW2Step _ h4 with hW | ⟨hE, _⟩
                    · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                    · have hJeq : j = e.1 := (congrArg Prod.fst hE).symm
                      exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert.mpr (Or.inl hJeq)))))
                  · exact Or.inr (Or.inr (Or.inr (Or.inr (Finset.mem_insert_of_mem h5))))
              · simp only [hEqId, ↓reduceIte] at hU
                simp only [SWMRPairStage, hSeqI]; rw [hU, hPh]; dsimp only
                simp only [SWMRPairStage, hPh] at hOld
                rcases hOld with h1 | h2 | h3 | h4 | h5
                · exact Or.inl h1
                · rcases hW1Step _ h2 with hW | ⟨_, hM, _, _⟩
                  · exact Or.inr (Or.inl hW)
                  · cases hM
                · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
                · rcases hW2Step _ h4 with hW | ⟨_, hM⟩
                  · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
                  · injection hM with hOpEq; exact absurd hOpEq.symm hEqId
                · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
            · simp [SWMRPairStage, hU, hPh]


/-! ## §5.2 Weak-Fairness Wait-Free Liveness (`f < n / 2`) & Parallel `O(ℓ + d)` Timing -/

/-- Generic weak-fairness stage-advance lemma: if `Pcur` is preserved for `m ≥ k0` unless `Pnext`
is reached, and `Pcur` enables task `c` whose firing transitions `Pcur` to `Pnext`, then `Pnext`
is reached at some `k ≥ k0`. -/
private lemma fair_stage_advance {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    (c : (tasks v0 writer).Task)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks v0 writer).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks v0 writer).member c a → Pnext (m + 1)) :
    ∃ k ≥ k0, Pnext k := by
  by_contra hNone
  push Not at hNone
  have hAlways : ∀ m ≥ k0, Pcur m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m' hm' ih =>
      rcases hStep m' hm' ih with hPc | hPn
      · exact hPc
      · exact absurd hPn (hNone (m' + 1) (Nat.le_succ_of_le hm'))
  rcases fair.2 c with hOcc | hDis
  · obtain ⟨j, hkj, a, cfg', hEv, hMem⟩ := hOcc k0
    exact hNone (j + 1) (Nat.le_succ_of_le hkj) (hFire j hkj a cfg' (hAlways j hkj) hEv hMem)
  · obtain ⟨j, hkj, hNotEn⟩ := hDis k0
    exact hNotEn (hEn j hkj (hAlways j hkj))

/-- Generic timed stage-advance lemma using `Admissible.wait`: if `Pcur k0` holds and `Pcur` enables
task `c` with finite bound `b.val ≤ d`, then `Pnext` is reached at some `k ≥ k0` with `time k ≤ time k0 + d`. -/
private lemma timed_stage_advance {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {d : ℝ≥0}
    (clock : r.Admissible (tasks v0 writer) bound time)
    (c : (tasks v0 writer).Task)
    {b : Duration} (hb : bound c = some b) (hbd : b.val ≤ d)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks v0 writer).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks v0 writer).member c a → Pnext (m + 1)) :
    ∃ k ≥ k0, Pnext k ∧ time k ≤ time k0 + d := by
  by_contra hNone
  push Not at hNone
  obtain ⟨j, hkj, ⟨a, cfg', hEv, hActOrOff⟩, hDue⟩ := clock.wait c k0 b hb (hEn k0 le_rfl h0)
  have hTimeLe : time (j + 1) ≤ time k0 + d := by linarith [hDue, hbd]
  have hAlwaysToJ : ∀ m, k0 ≤ m → m ≤ j → Pcur m := by
    intro m hkm hmj
    induction m, hkm using Nat.le_induction with
    | base => exact h0
    | succ m' hm' ih =>
      rcases hStep m' hm' (ih (Nat.le_of_succ_le hmj)) with hPc | hPn
      · exact hPc
      · have hTm : time (m' + 1) ≤ time (j + 1) := clock.mono (Nat.succ_le_succ (Nat.le_of_succ_le hmj))
        exact absurd (le_trans hTm hTimeLe) (not_le.mpr (hNone (m' + 1) (Nat.le_succ_of_le hm') hPn))
  have hPcurJ : Pcur j := hAlwaysToJ j hkj le_rfl
  rcases hActOrOff with hMem | hOff
  · exact absurd hTimeLe (not_le.mpr (hNone (j + 1) (Nat.le_succ_of_le hkj) (hFire j hkj a cfg' hPcurJ hEv hMem)))
  · rcases hStep j hkj hPcurJ with hPc1 | hPn1
    · have hS1 : r.stateAt (j + 1) = cfg' := by simp [Path.stateAt, hEv]
      exact hOff (hS1 ▸ hEn (j + 1) (Nat.le_succ_of_le hkj) hPc1)
    · exact absurd hTimeLe (not_le.mpr (hNone (j + 1) (Nat.le_succ_of_le hkj) hPn1))

/-- Every `ABDAct` participates in at least one component of `ABDSWMR.network`. -/
private lemma swmr_role_ne_absent {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (a : ABDAct n Val) :
    familyRole (family (endpoints v0 writer)) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family (endpoints v0 writer)) a).mp hAbs
  cases a with
  | invoke i x => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | respond i y => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this
  | stop i => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | internal _ e => exact Empty.elim e
  | send e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | receive e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this

/-- Helper: enabling `send (i, dst) m` in `ABDSWMR.network` from a local node step at `i`. -/
private lemma send_enabled_of_node_step {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (cfg : ABDConfig n Val) (e : Fin n × Fin n) (m : SWMRMsg Val)
    (s' : NodeState n Val)
    (hLocal : (nodeAutomaton v0 writer e.1).step (node cfg e.1) (.send e m) s') :
    ∃ cfg', (network v0 writer).step cfg (.send e m) cfg' := by
  classical
  let cfg' : ABDConfig n Val := fun c =>
    match c with
    | .inl u => if u = e.1 then s' else node cfg u
    | .inr d => if d = e then wire cfg d ++ [m] else wire cfg d
  refine ⟨cfg', swmr_role_ne_absent (.send e m), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = e.1
    · subst hu
      have hPart : (family (endpoints v0 writer) (.inl e.1)).role (.send e m) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact hLocal
    · have hAbs : (family (endpoints v0 writer) (.inl u)).role (.send e m) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    by_cases hd : d = e
    · subst hd
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq, cfg']
      exact ⟨(SerialFIFO.Port.send, m), rfl, rfl⟩
    · have hAbs : (family (endpoints v0 writer) (.inr d)).role (.send e m) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hd]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hd]

/-- Helper: enabling `receive e m` in `ABDSWMR.network` when `wire cfg e = m :: rest`. -/
private lemma recv_enabled_of_wire_head {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (cfg : ABDConfig n Val) (e : Fin n × Fin n) (m : SWMRMsg Val) (rest : List (SWMRMsg Val))
    (hHead : wire cfg e = m :: rest) :
    ∃ cfg', (network v0 writer).step cfg (.receive e m) cfg' := by
  classical
  have hInp : (nodeAutomaton v0 writer e.2).role (.receive e m) = .input := by
    simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo]
  obtain ⟨s', hLocal⟩ := (nodeAutomaton v0 writer e.2).input_enabled (node cfg e.2) (.receive e m) hInp
  let cfg' : ABDConfig n Val := fun c =>
    match c with
    | .inl u => if u = e.2 then s' else node cfg u
    | .inr d => if d = e then rest else wire cfg d
  refine ⟨cfg', swmr_role_ne_absent (.receive e m), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = e.2
    · subst hu
      have hPart : (family (endpoints v0 writer) (.inl e.2)).role (.receive e m) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact hLocal
    · have hAbs : (family (endpoints v0 writer) (.inl u)).role (.receive e m) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    by_cases hd : d = e
    · subst hd
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq, cfg']
      exact ⟨(SerialFIFO.Port.receive, m), rfl, rfl, hHead⟩
    · have hAbs : (family (endpoints v0 writer) (.inr d)).role (.receive e m) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hd]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hd]

/-- Helper: enabling `respond i out` in `ABDSWMR.network` when `i` is `.ready out t` and not stopped. -/
private lemma respond_enabled_of_ready {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (cfg : ABDConfig n Val) (i : Fin n) (out : RegOutput Val) (t : Nat)
    (hStop : (node cfg i).stopped = false) (hPh : (node cfg i).phase = .ready out t) :
    (tasks v0 writer).Enabled ⟨.inl i, .inr (.inr ())⟩ cfg := by
  classical
  let s' : NodeState n Val := { node cfg i with phase := .idle, opSeq := (node cfg i).opSeq + 1 }
  let cfg' : ABDConfig n Val := fun c =>
    match c with
    | .inl u => if u = i then s' else node cfg u
    | .inr d => wire cfg d
  refine ⟨.respond i out, cfg', rfl, swmr_role_ne_absent (.respond i out), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = i
    · subst u
      have hPart : (family (endpoints v0 writer) (.inl i)).role (.respond i out) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact ⟨rfl, hStop, t, hPh, rfl⟩
    · have hAbs : (family (endpoints v0 writer) (.inl u)).role (.respond i out) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    have hAbs : (family (endpoints v0 writer) (.inr d)).role (.respond i out) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simp only [Participates, hAbs, ↓reduceIte, cfg']

/-- Under weak fairness, the head of a nonempty `wire e` is eventually received. -/
private lemma fair_wire_pops_head {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {k0 : Nat} {e : Fin n × Fin n} {hd : SWMRMsg Val} {tl : List (SWMRMsg Val)}
    (hW0 : wire (r.stateAt k0) e = hd :: tl) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive e hd, cfg') ∧
      ∃ suf, wire (r.stateAt (k + 1)) e = tl ++ suf := by
  have hAdv := fair_stage_advance fair ⟨.inr e, ()⟩
    (fun k => ∃ suf, wire (r.stateAt k) e = hd :: (tl ++ suf))
    (fun k => ∃ k' < k, k0 ≤ k' ∧ ∃ cfg', r.events.get? k' = some (.receive e hd, cfg') ∧
      ∃ suf, wire (r.stateAt (k' + 1)) e = tl ++ suf)
    ⟨[], by simpa using hW0⟩
    (by
      intro k hk0 ⟨suf, hW⟩
      cases hEv : r.events.get? k with
      | none => left; exact ⟨suf, by simpa [Path.stateAt, hEv] using hW⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he; left; refine ⟨suf ++ [ms], ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_send_of_exec fair.1 hEv, hW]; simp [List.append_assoc]
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => he (by injection h)) (fun _ h => by cases h)]
            exact hW
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hWr := wire_recv_of_exec fair.1 hEv
            rw [hW] at hWr
            injection hWr with hMeq hTlEq
            subst hMeq
            right
            refine ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, ?_⟩
            simp only [Path.stateAt, hEv]; exact hTlEq.symm
          · left; refine ⟨suf, ?_⟩
            simp only [Path.stateAt, hEv]
            rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => he (by injection h))]
            exact hW
        | _ =>
          left; refine ⟨suf, ?_⟩
          simp only [Path.stateAt, hEv]
          rw [wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)]
          exact hW)
    (by
      intro k _ ⟨suf, hW⟩
      obtain ⟨cfg', hStep⟩ := recv_enabled_of_wire_head (r.stateAt k) e hd (tl ++ suf) hW
      refine ⟨.receive e hd, cfg', ?_, hStep⟩
      simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port])
    (by
      intro k hk0 a cfg' ⟨suf, hW⟩ hEv hMem
      simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask, port] at hMem
      obtain ⟨mr, hA⟩ := hMem
      cases a with
      | receive e' mr' =>
        simp only at hA
        split_ifs at hA with he
        subst he
        injection hA with hP
        have hMrEq : mr' = mr := congrArg Prod.snd hP
        subst hMrEq
        have hWr := wire_recv_of_exec fair.1 hEv
        rw [hW] at hWr; injection hWr with hMeq hTlEq; subst hMeq
        exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf, by simp only [Path.stateAt, hEv]; exact hTlEq.symm⟩
      | send _ _ => simp only at hA; split_ifs at hA; simp at hA
      | invoke _ _ | respond _ _ | stop _ => simp at hA
      | internal _ e => exact Empty.elim e)
  obtain ⟨_, _, k', _, hk0, cfg', hEv, suf, hW1⟩ := hAdv
  exact ⟨k', hk0, cfg', hEv, suf, hW1⟩

/-- Under weak fairness, any message currently on `wire (r.stateAt k0) e` is eventually received. -/
lemma fair_wire_delivers {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {k0 : Nat} {e : Fin n × Fin n} {m : SWMRMsg Val}
    (hm : m ∈ wire (r.stateAt k0) e) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.receive e m, cfg') := by
  obtain ⟨pos, hposLt, hposEq⟩ := List.mem_iff_getElem.mp hm
  clear hm
  induction pos generalizing k0 with
  | zero =>
    cases hW : wire (r.stateAt k0) e with
    | nil => rw [hW] at hposLt; cases hposLt
    | cons hd tl =>
      simp only [hW, List.getElem_cons_zero] at hposEq; subst hposEq
      obtain ⟨k, hge, cfg', hEv, _⟩ := fair_wire_pops_head fair hW
      exact ⟨k, hge, cfg', hEv⟩
  | succ p ih =>
    cases hW : wire (r.stateAt k0) e with
    | nil => rw [hW] at hposLt; cases hposLt
    | cons hd tl =>
      have hpLt : p < tl.length := by rw [hW] at hposLt; simpa using hposLt
      have hpEq : tl[p] = m := by simp only [hW, List.getElem_cons_succ] at hposEq; exact hposEq
      obtain ⟨k1, hge1, _, _, suf, hW1⟩ := fair_wire_pops_head fair hW
      have hpLt1 : p < (wire (r.stateAt (k1 + 1)) e).length := by rw [hW1, List.length_append]; omega
      have hpEq1 : (wire (r.stateAt (k1 + 1)) e)[p]'hpLt1 = m := by
        simp only [hW1, List.getElem_append_left hpLt]; exact hpEq
      obtain ⟨k2, hge2, cfg', hEv⟩ := ih hpLt1 hpEq1
      exact ⟨k2, le_trans hge1 (Nat.le_of_succ_le hge2), cfg', hEv⟩

/-- Under weak fairness, the head of a nonempty `outbox` of a surviving node `j ∈ Alive` is eventually sent. -/
private lemma fair_outbox_pops_head {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {j dst : Fin n} (hj : j ∈ Alive)
    {hd : SWMRMsg Val} {tl : List (SWMRMsg Val)}
    (hOB0 : (node (r.stateAt k0) j).outbox dst = hd :: tl) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.send (j, dst) hd, cfg') ∧
      ∃ suf, (node (r.stateAt (k + 1)) j).outbox dst = tl ++ suf := by
  have hAdv := fair_stage_advance fair ⟨.inl j, .inr (.inl dst)⟩
    (fun k => ∃ suf, (node (r.stateAt k) j).outbox dst = hd :: (tl ++ suf))
    (fun k => ∃ k' < k, k0 ≤ k' ∧ ∃ cfg', r.events.get? k' = some (.send (j, dst) hd, cfg') ∧
      ∃ suf, (node (r.stateAt (k' + 1)) j).outbox dst = tl ++ suf)
    ⟨[], by simpa using hOB0⟩
    (by
      intro k hk0 ⟨suf, hOB⟩
      cases hEv : r.events.get? k with
      | none => left; exact ⟨suf, by simpa [Path.stateAt, hEv] using hOB⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        rcases node_step_of_exec fair.1 hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hEq]; exact hOB⟩
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            have hStopJ := hAlive u hj k
            cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hStopJ, hPh] at hU
            · left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
            · by_cases hw : u = writer
              · subst hw; simp only [↓reduceIte] at hU; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
              · simp only [hw, ↓reduceIte] at hU; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
            all_goals (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
          | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨hSrc, _, hM⟩ := hSt
            cases ms with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;>
                (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
            | queryResp opId v t =>
              obtain ⟨rest, hOB', hU⟩ := hM
              by_cases hdEq : e.2 = dst
              · have he : e = (j, dst) := Prod.ext hSrc hdEq
                rw [hdEq, hOB] at hOB'
                injection hOB' with hMeq hTlEq
                right; refine ⟨k, Nat.lt_succ_self k, hk0, cfg', ?_, suf, ?_⟩
                · rw [← he, hMeq]; exact hEv
                · simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [← hdEq, Function.update_self]; exact hTlEq.symm
              · left; refine ⟨suf, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
            | writeAck opId =>
              obtain ⟨rest, hOB', hU⟩ := hM
              by_cases hdEq : e.2 = dst
              · have he : e = (j, dst) := Prod.ext hSrc hdEq
                rw [hdEq, hOB] at hOB'
                injection hOB' with hMeq hTlEq
                right; refine ⟨k, Nat.lt_succ_self k, hk0, cfg', ?_, suf, ?_⟩
                · rw [← he, hMeq]; exact hEv
                · simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [← hdEq, Function.update_self]; exact hTlEq.symm
              · left; refine ⟨suf, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
          | receive e mr =>
            obtain ⟨_, hU⟩ := hSt
            have hStopJ := hAlive j hj k
            simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
            cases mr with
            | query opId =>
              by_cases hdEq : e.1 = dst
              · left; refine ⟨suf ++ [.queryResp opId (node (r.stateAt k) j).val (node (r.stateAt k) j).tag], ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [← hdEq, Function.update_self, hdEq, hOB]; simp [List.append_assoc]
              · left; refine ⟨suf, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
            | writeMsg opId _ _ =>
              by_cases hdEq : e.1 = dst
              · left; refine ⟨suf ++ [.writeAck opId], ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [← hdEq, Function.update_self, hdEq, hOB]; simp [List.append_assoc]
              · left; refine ⟨suf, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
            | queryResp _ _ _ | writeAck _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first
                | (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
                | (split_ifs at hU <;> (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)) )
    (by
      intro k _ ⟨suf, hOB⟩
      have hRep := abd_swmr_outbox_replies_only fair.1 k j dst hd (by rw [hOB]; exact List.mem_cons_self)
      have hStopJ := hAlive j hj k
      let s' : NodeState n Val := { node (r.stateAt k) j with outbox := Function.update (node (r.stateAt k) j).outbox dst (tl ++ suf) }
      rcases hRep with ⟨opId, v, t, rfl⟩ | ⟨opId, rfl⟩
      · obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step (r.stateAt k) (j, dst) (.queryResp opId v t) s'
          ⟨rfl, hStopJ, tl ++ suf, hOB, rfl⟩
        exact ⟨.send (j, dst) (.queryResp opId v t), cfg', ⟨rfl, rfl⟩, hStep⟩
      · obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step (r.stateAt k) (j, dst) (.writeAck opId) s'
          ⟨rfl, hStopJ, tl ++ suf, hOB, rfl⟩
        exact ⟨.send (j, dst) (.writeAck opId), cfg', ⟨rfl, rfl⟩, hStep⟩)
    (by
      intro k hk0 a cfg' ⟨suf, hOB⟩ hEv hMem
      cases a with
      | send e ms =>
        cases ms with
        | queryResp opId v t =>
          have hE : e = (j, dst) := Prod.ext hMem.1 hMem.2
          subst hE
          rcases node_step_of_exec fair.1 hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
          · obtain ⟨_, _, rest, hOB', hU⟩ := hSt
            rw [hOB] at hOB'; injection hOB' with hMeq hTlEq; subst hMeq
            exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf,
              by simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_self]; exact hTlEq.symm⟩
        | writeAck opId =>
          have hE : e = (j, dst) := Prod.ext hMem.1 hMem.2
          subst hE
          rcases node_step_of_exec fair.1 hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
          · obtain ⟨_, _, rest, hOB', hU⟩ := hSt
            rw [hOB] at hOB'; injection hOB' with hMeq hTlEq; subst hMeq
            exact ⟨k, Nat.lt_succ_self k, hk0, cfg', hEv, suf,
              by simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_self]; exact hTlEq.symm⟩
        | _ => cases hMem
      | _ => cases hMem)
  obtain ⟨_, _, k', _, hk0, cfg', hEv, suf, hOB1⟩ := hAdv
  exact ⟨k', hk0, cfg', hEv, suf, hOB1⟩

/-- Under weak fairness, any message in `(node (r.stateAt k0) j).outbox dst` for `j ∈ Alive` is eventually sent. -/
lemma fair_outbox_sends {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {j dst : Fin n} (hj : j ∈ Alive) {m : SWMRMsg Val}
    (hm : m ∈ (node (r.stateAt k0) j).outbox dst) :
    ∃ k ≥ k0, ∃ cfg', r.events.get? k = some (.send (j, dst) m, cfg') := by
  obtain ⟨pos, hposLt, hposEq⟩ := List.mem_iff_getElem.mp hm
  clear hm
  induction pos generalizing k0 with
  | zero =>
    cases hOB : (node (r.stateAt k0) j).outbox dst with
    | nil => rw [hOB] at hposLt; cases hposLt
    | cons hd tl =>
      simp only [hOB, List.getElem_cons_zero] at hposEq; subst hposEq
      obtain ⟨k, hge, cfg', hEv, _⟩ := fair_outbox_pops_head fair hAlive hj hOB
      exact ⟨k, hge, cfg', hEv⟩
  | succ p ih =>
    cases hOB : (node (r.stateAt k0) j).outbox dst with
    | nil => rw [hOB] at hposLt; cases hposLt
    | cons hd tl =>
      have hpLt : p < tl.length := by rw [hOB] at hposLt; simpa using hposLt
      have hpEq : tl[p] = m := by simp only [hOB, List.getElem_cons_succ] at hposEq; exact hposEq
      obtain ⟨k1, hge1, _, _, suf, hOB1⟩ := fair_outbox_pops_head fair hAlive hj hOB
      have hpLt1 : p < ((node (r.stateAt (k1 + 1)) j).outbox dst).length := by rw [hOB1, List.length_append]; omega
      have hpEq1 : ((node (r.stateAt (k1 + 1)) j).outbox dst)[p]'hpLt1 = m := by
        simp only [hOB1, List.getElem_append_left hpLt]; exact hpEq
      obtain ⟨k2, hge2, cfg', hEv⟩ := ih hpLt1 hpEq1
      exact ⟨k2, le_trans hge1 (Nat.le_of_succ_le hge2), cfg', hEv⟩

/-- Sub-majority invariant: while in `.writing`, `.readQuery`, or `.readWriteBack`, the collected
quorum size is at most `n / 2` (i.e. `2 * card ≤ n`). -/
lemma abd_swmr_submajority_invariant {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) (i : Fin n) :
    match (node (r.stateAt k) i).phase with
    | .writing _ _ _ acked => 2 * acked.card ≤ n
    | .readQuery _ replied _ _ => 2 * replied.card ≤ n
    | .readWriteBack _ _ _ acked => 2 * acked.card ≤ n
    | _ => True := by
  induction k with
  | zero =>
    have h0 : node (r.stateAt 0) i = initState v0 := hExec.1 (.inl i)
    simp [h0, initState]
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
      · rw [hEq]; exact ih
      · cases a with
        | invoke u inp =>
          obtain ⟨rfl, hU⟩ := hSt
          cases hStop : (node (r.stateAt k) u).stopped <;>
            cases hPh : (node (r.stateAt k) u).phase <;>
            cases inp <;> simp only [hStop, hPh] at hU
          · rw [hU]; simp
          · by_cases hw : u = writer
            · subst hw; simp only [↓reduceIte] at hU; rw [hU]; simp
            · simp only [hw, ↓reduceIte] at hU; rw [hU]; exact ih
          all_goals (rw [hU]; exact ih)
        | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]; trivial
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
        | internal _ e => exact Empty.elim e
        | send _ m =>
          obtain ⟨_, _, hM⟩ := hSt
          cases m with
          | query _ =>
            obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
            rw [hPh] at ih; rw [hU]; exact ih
          | writeMsg _ _ _ =>
            rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
              (rw [hPh] at ih; rw [hU]; exact ih)
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ih
          | writeAck _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ih
        | receive e m =>
          obtain ⟨_, hU⟩ := hSt
          cases hStop : (node (r.stateAt k) i).stopped
          · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ => rw [hU]; exact ih
            | queryResp opId _ _ =>
              cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
              all_goals try (rw [hU]; exact ih)
              · rename_i toS rep bv bt
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                · simp only [hEqId, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 rep).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; simp
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
            | writeAck opId =>
              cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
              all_goals try (rw [hU]; exact ih)
              · rename_i wv wt toS ack
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                · simp only [hEqId, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 ack).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
              · rename_i bv bt toS ack
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                · simp only [hEqId, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 ack).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
          · simp only [hStop, ↓reduceIte] at hU; rw [hU]; exact ih

/-- Phase kind tag for uniform phase-exit reasoning in liveness & timing. -/
private inductive PhaseKind where
  | idle | writing | readQuery | readWriteBack | ready
  deriving DecidableEq

private def phaseKind {n : Nat} {Val : Type} : SWMRPhase n Val → PhaseKind
  | .idle => .idle
  | .writing _ _ _ _ => .writing
  | .readQuery _ _ _ _ => .readQuery
  | .readWriteBack _ _ _ _ => .readWriteBack
  | .ready _ _ => .ready

private def phaseQuorum {n : Nat} {Val : Type} : SWMRPhase n Val → Finset (Fin n)
  | .writing _ _ _ acked => acked
  | .readQuery _ replied _ _ => replied
  | .readWriteBack _ _ _ acked => acked
  | _ => ∅

private def phaseToSend {n : Nat} {Val : Type} : SWMRPhase n Val → Finset (Fin n)
  | .writing _ _ toSend _ => toSend
  | .readQuery toSend _ _ _ => toSend
  | .readWriteBack _ _ toSend _ => toSend
  | _ => ∅

/-- One step of `ABDSWMR.network` while `i` is in a communication phase (`writing` / `readQuery` /
`readWriteBack`) with `opSeq = q` either stays in the same `(phaseKind, opSeq)` with `phaseQuorum`
monotonically growing (and `toSend` shrinking only on `.send (i, dst)`), OR advances to the next
phase (`writing → ready`, `readQuery → readWriteBack`, `readWriteBack → ready`)! -/
private lemma comm_phase_step {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k : Nat} {i : Fin n} {pk : PhaseKind}
    (hComm : pk = .writing ∨ pk = .readQuery ∨ pk = .readWriteBack)
    (hPk : phaseKind (node (r.stateAt k) i).phase = pk) :
    (phaseKind (node (r.stateAt (k + 1)) i).phase = pk ∧
      (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq ∧
      phaseQuorum (node (r.stateAt k) i).phase ⊆ phaseQuorum (node (r.stateAt (k + 1)) i).phase) ∨
    ((pk = .writing ∧ ∃ t, (node (r.stateAt (k + 1)) i).phase = .ready .ack t) ∨
     (pk = .readQuery ∧ ∃ bv bt toS ack, (node (r.stateAt (k + 1)) i).phase = .readWriteBack bv bt toS ack) ∨
     (pk = .readWriteBack ∧ ∃ bv bt, (node (r.stateAt (k + 1)) i).phase = .ready (.value bv) bt)) := by
  cases hEv : r.events.get? k with
  | none => left; simp [Path.stateAt, hEv, hPk]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · left; rw [hEq]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩
    · cases a with
      | invoke u inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) u).stopped <;>
          cases hPh : (node (r.stateAt k) u).phase <;>
          cases inp <;> simp only [hStop, hPh] at hU
        · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
        · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
        all_goals (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩)
      | respond _ _ =>
        obtain ⟨_, _, _, hPh, _⟩ := hSt
        rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
      | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ =>
          obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
          rw [hPh] at hPk; rw [hU]; left; exact ⟨hPk, rfl, by rw [hPh]; exact Finset.Subset.refl _⟩
        | writeMsg _ _ _ =>
          rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
            (rw [hPh] at hPk; rw [hU]; left; exact ⟨hPk, rfl, by rw [hPh]; exact Finset.Subset.refl _⟩)
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩
        | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩
      | receive e m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => left; rw [hU]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩
          | queryResp opId _ _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩)
            · rename_i toS rep bv bt
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 rep).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; right; left; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩
          | writeAck opId =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩)
            · rename_i wv wt toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; left; rw [hPh] at hPk; exact ⟨hPk.symm, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩
            · rename_i bv bt toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; right; right; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh]⟩
        · simp only [hStop, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, Finset.Subset.refl _⟩

/-- Helper: while `i ∈ Alive` is in a communication phase `pk` with `j ∈ phaseToSend`, client send
task `⟨.inl i, .inl j⟩` is enabled! -/
private lemma client_send_enabled {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    (cfg : ABDConfig n Val) (i j : Fin n)
    (hStop : (node cfg i).stopped = false)
    (hMem : j ∈ phaseToSend (node cfg i).phase) :
    (tasks v0 writer).Enabled ⟨.inl i, .inl j⟩ cfg := by
  cases hPh : (node cfg i).phase with
  | idle => rw [hPh] at hMem; cases hMem
  | ready _ _ => rw [hPh] at hMem; cases hMem
  | writing v t toSend acked =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .writing v t (toSend.erase j) acked }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.writeMsg (node cfg i).opSeq v t) s'
      ⟨rfl, hStop, Or.inl ⟨toSend, acked, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.writeMsg (node cfg i).opSeq v t), cfg', ⟨rfl, rfl⟩, hStep⟩
  | readQuery toSend replied bv bt =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .readQuery (toSend.erase j) replied bv bt }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.query (node cfg i).opSeq) s'
      ⟨rfl, hStop, toSend, replied, bv, bt, hPh, rfl, hMem, rfl⟩
    exact ⟨.send (i, j) (.query (node cfg i).opSeq), cfg', ⟨rfl, rfl⟩, hStep⟩
  | readWriteBack bv bt toSend acked =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .readWriteBack bv bt (toSend.erase j) acked }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.writeMsg (node cfg i).opSeq bv bt) s'
      ⟨rfl, hStop, Or.inr ⟨toSend, acked, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.writeMsg (node cfg i).opSeq bv bt), cfg', ⟨rfl, rfl⟩, hStep⟩

/-- Helper: if `i` stays in communication phase `pk` across every step in `[k1, k2]`, then `opSeq`
stays constant and `phaseQuorum` grows monotonically. -/
private lemma stay_in_phase_preserves {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {i : Fin n} {pk : PhaseKind}
    (hComm : pk = .writing ∨ pk = .readQuery ∨ pk = .readWriteBack)
    {k1 k2 : Nat} (hle : k1 ≤ k2)
    (hStay : ∀ m, k1 ≤ m → m ≤ k2 → phaseKind (node (r.stateAt m) i).phase = pk) :
    (node (r.stateAt k2) i).opSeq = (node (r.stateAt k1) i).opSeq ∧
    phaseQuorum (node (r.stateAt k1) i).phase ⊆ phaseQuorum (node (r.stateAt k2) i).phase := by
  induction k2, hle using Nat.le_induction with
  | base => exact ⟨rfl, Finset.Subset.refl _⟩
  | succ m hm ih =>
    have hPkm := hStay m hm (Nat.le_succ m)
    obtain ⟨hSeqM, hSubM⟩ := ih (fun u h1 h2 => hStay u h1 (Nat.le_succ_of_le h2))
    rcases comm_phase_step hExec hComm hPkm with ⟨_, hEqS, hSub⟩ | hEx
    · exact ⟨hEqS.trans hSeqM, Finset.Subset.trans hSubM hSub⟩
    · exfalso
      have hPkm1 := hStay (m + 1) (Nat.le_succ_of_le hm) le_rfl
      rcases hEx with ⟨rfl, t, hR⟩ | ⟨rfl, bv, bt, toS, ack, hR⟩ | ⟨rfl, bv, bt, hR⟩ <;>
        (rw [hR] at hPkm1; cases hPkm1)

/-- Under weak fairness, while `i ∈ Alive` is in communication phase `pk` at `k0`, for any `j ∈ Alive`,
either `i` exits phase `pk` at some `k ≥ k0`, OR `j` enters `phaseQuorum` at some `k ≥ k0`! -/
private lemma fair_pair_reaches_quorum {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {i j : Fin n} (hi : i ∈ Alive) (hj : j ∈ Alive)
    {pk : PhaseKind} (hComm : pk = .writing ∨ pk = .readQuery ∨ pk = .readWriteBack)
    (hPk0 : phaseKind (node (r.stateAt k0) i).phase = pk) :
    ∃ k ≥ k0, phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
      (phaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ phaseQuorum (node (r.stateAt k) i).phase) := by
  let q0 := (node (r.stateAt k0) i).opSeq
  -- Helper: from wire `(j, i)` containing the matching reply at `k4 ≥ k0`
  have hFromWire2 : ∀ k4, k0 ≤ k4 →
      phaseKind (node (r.stateAt k4) i).phase = pk →
      (node (r.stateAt k4) i).opSeq = q0 →
      (match (node (r.stateAt k4) i).phase with
       | .writing _ _ _ _ => SWMRMsg.writeAck q0 ∈ wire (r.stateAt k4) (j, i)
       | .readQuery _ _ _ _ => ∃ v t, SWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
       | .readWriteBack _ _ _ _ => SWMRMsg.writeAck q0 ∈ wire (r.stateAt k4) (j, i)
       | _ => False) →
      ∃ k ≥ k0, phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (phaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ phaseQuorum (node (r.stateAt k) i).phase) := by
    intro k4 hk4 hPk4 hSeq4 hW4
    -- Extract the reply message `rep` on `wire (j, i)` at `k4`
    have hDeliv : ∃ k5 ≥ k4, ∃ cfg',
        (pk = .readQuery ∧ ∃ v t, r.events.get? k5 = some (.receive (j, i) (.queryResp q0 v t), cfg')) ∨
        ((pk = .writing ∨ pk = .readWriteBack) ∧ r.events.get? k5 = some (.receive (j, i) (.writeAck q0), cfg')) := by
      cases hPh4 : (node (r.stateAt k4) i).phase <;> rw [hPh4] at hPk4 hW4
      · cases hW4
      · obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hW4
        exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inl hPk4.symm, hEv5⟩⟩
      · obtain ⟨v, t, hm⟩ := hW4
        obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hm
        exact ⟨k5, hge5, cfg', Or.inl ⟨hPk4.symm, v, t, hEv5⟩⟩
      · obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hW4
        exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inr hPk4.symm, hEv5⟩⟩
      · cases hW4
    obtain ⟨k5, hge5, cfg', hEvCase⟩ := hDeliv
    -- Check if `i` stayed in `(pk, q0)` up to `k5`
    by_cases hLeft : ∃ k, k4 ≤ k ∧ k ≤ k5 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk4 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk5 : phaseKind (node (r.stateAt k5) i).phase = pk := hLeft k5 hge5 le_rfl
      have hSeq5 : (node (r.stateAt k5) i).opSeq = q0 :=
        (stay_in_phase_preserves fair.1 hComm hge5 hLeft).1.trans hSeq4
      -- At step `k5`, `i` receives the matching reply for `q0 = opSeq`, so at `k5 + 1` either `i` exited `pk` or `j ∈ phaseQuorum`!
      refine ⟨k5 + 1, le_trans hk4 (Nat.le_succ_of_le hge5), ?_⟩
      rcases hEvCase with ⟨rfl, v, t, hEv5⟩ | ⟨hWrOrWB, hEv5⟩
      · rcases node_step_of_exec fair.1 hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
          cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5
          all_goals try cases hPk5
          rename_i toS5 rep5 bv5 bt5
          simp only [hPh5, hSeq5, ↓reduceIte] at hU
          by_cases hMaj : n < 2 * (insert j rep5).card
          · simp only [hMaj, ↓reduceIte] at hU
            left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
          · simp only [hMaj, ↓reduceIte] at hU
            right; simp only [Path.stateAt, hEv5]; rw [hU]
            exact ⟨rfl, Finset.mem_insert_self j _⟩
      · rcases node_step_of_exec fair.1 hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
          rcases hWrOrWB with rfl | rfl <;>
            (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5; all_goals try cases hPk5)
          · rename_i wv5 wt5 toS5 ack5
            simp only [hPh5, hSeq5, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j ack5).card
            · simp only [hMaj, ↓reduceIte] at hU
              left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU
              right; simp only [Path.stateAt, hEv5]; rw [hU]
              exact ⟨rfl, Finset.mem_insert_self j _⟩
          · rename_i bv5 bt5 toS5 ack5
            simp only [hPh5, hSeq5, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j ack5).card
            · simp only [hMaj, ↓reduceIte] at hU
              left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU
              right; simp only [Path.stateAt, hEv5]; rw [hU]
              exact ⟨rfl, Finset.mem_insert_self j _⟩
  -- Helper: from `j.outbox i` containing the reply at `k3 ≥ k0` → `wire (j, i)` → `hFromWire2`
  have hFromOutbox : ∀ k3, k0 ≤ k3 →
      phaseKind (node (r.stateAt k3) i).phase = pk →
      (node (r.stateAt k3) i).opSeq = q0 →
      (match (node (r.stateAt k3) i).phase with
       | .writing _ _ _ _ => SWMRMsg.writeAck q0 ∈ (node (r.stateAt k3) j).outbox i
       | .readQuery _ _ _ _ => ∃ v t, SWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
       | .readWriteBack _ _ _ _ => SWMRMsg.writeAck q0 ∈ (node (r.stateAt k3) j).outbox i
       | _ => False) →
      ∃ k ≥ k0, phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (phaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ phaseQuorum (node (r.stateAt k) i).phase) := by
    intro k3 hk3 hPk3 hSeq3 hOB3
    have hSent : ∃ k4 ≥ k3, ∃ cfg',
        (pk = .readQuery ∧ ∃ v t, r.events.get? k4 = some (.send (j, i) (.queryResp q0 v t), cfg')) ∨
        ((pk = .writing ∨ pk = .readWriteBack) ∧ r.events.get? k4 = some (.send (j, i) (.writeAck q0), cfg')) := by
      cases hPh3 : (node (r.stateAt k3) i).phase <;> rw [hPh3] at hPk3 hOB3
      · cases hOB3
      · obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hOB3
        exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inl hPk3.symm, hEv4⟩⟩
      · obtain ⟨v, t, hm⟩ := hOB3
        obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hm
        exact ⟨k4, hge4, cfg', Or.inl ⟨hPk3.symm, v, t, hEv4⟩⟩
      · obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hOB3
        exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inr hPk3.symm, hEv4⟩⟩
      · cases hOB3
    obtain ⟨k4, hge4, cfg', hEvCase⟩ := hSent
    by_cases hLeft : ∃ k, k3 ≤ k ∧ k ≤ k4 + 1 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk3 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk4 : phaseKind (node (r.stateAt (k4 + 1)) i).phase = pk := hLeft (k4 + 1) (Nat.le_succ_of_le hge4) le_rfl
      have hSeq4 : (node (r.stateAt (k4 + 1)) i).opSeq = q0 :=
        (stay_in_phase_preserves fair.1 hComm (Nat.le_succ_of_le hge4) hLeft).1.trans hSeq3
      apply hFromWire2 (k4 + 1) (le_trans hk3 (Nat.le_succ_of_le hge4)) hPk4 hSeq4
      rcases hEvCase with ⟨rfl, v, t, hEv4⟩ | ⟨hWrOrWB, hEv4⟩
      · have hW := wire_send_of_exec fair.1 hEv4
        cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4
        all_goals try cases hPk4
        exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
      · have hW := wire_send_of_exec fair.1 hEv4
        cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4
        all_goals try (rcases hWrOrWB with rfl | rfl <;> cases hPk4)
        · simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
        · simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
  -- Helper: from `wire (i, j)` containing the request at `k2 ≥ k0` → `j.outbox i` → `hFromOutbox`
  have hFromWire1 : ∀ k2, k0 ≤ k2 →
      phaseKind (node (r.stateAt k2) i).phase = pk →
      (node (r.stateAt k2) i).opSeq = q0 →
      (match (node (r.stateAt k2) i).phase with
       | .writing v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k2) (i, j)
       | .readQuery _ _ _ _ => SWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
       | .readWriteBack v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k2) (i, j)
       | _ => False) →
      ∃ k ≥ k0, phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (phaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ phaseQuorum (node (r.stateAt k) i).phase) := by
    intro k2 hk2 hPk2 hSeq2 hW2
    have hDeliv : ∃ k3 ≥ k2, ∃ cfg',
        (pk = .readQuery ∧ r.events.get? k3 = some (.receive (i, j) (.query q0), cfg')) ∨
        ((pk = .writing ∨ pk = .readWriteBack) ∧ ∃ v t, r.events.get? k3 = some (.receive (i, j) (.writeMsg q0 v t), cfg')) := by
      cases hPh2 : (node (r.stateAt k2) i).phase <;> rw [hPh2] at hPk2 hW2
      · cases hW2
      · obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inl hPk2.symm, _, _, hEv3⟩⟩
      · obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inl ⟨hPk2.symm, hEv3⟩⟩
      · obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inr hPk2.symm, _, _, hEv3⟩⟩
      · cases hW2
    obtain ⟨k3, hge3, cfg', hEvCase⟩ := hDeliv
    by_cases hLeft : ∃ k, k2 ≤ k ∧ k ≤ k3 + 1 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk2 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk3 : phaseKind (node (r.stateAt (k3 + 1)) i).phase = pk := hLeft (k3 + 1) (Nat.le_succ_of_le hge3) le_rfl
      have hSeq3 : (node (r.stateAt (k3 + 1)) i).opSeq = q0 :=
        (stay_in_phase_preserves fair.1 hComm (Nat.le_succ_of_le hge3) hLeft).1.trans hSeq2
      apply hFromOutbox (k3 + 1) (le_trans hk2 (Nat.le_succ_of_le hge3)) hPk3 hSeq3
      rcases hEvCase with ⟨rfl, hEv3⟩ | ⟨hWrOrWB, v, t, hEv3⟩
      · rcases node_step_of_exec fair.1 hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
          cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3
          all_goals try cases hPk3
          exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
      · rcases node_step_of_exec fair.1 hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
          cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3
          all_goals try (rcases hWrOrWB with rfl | rfl <;> cases hPk3)
          · simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
          · simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
  -- Now inspect the 5-stage pipeline invariant at `k0`!
  have hStage := abd_swmr_pipeline_invariant fair.1 hAlive k0 i hi j hj
  simp only [SWMRPairStage] at hStage
  -- Helper for Stage 1 (`j ∈ phaseToSend`): fair client send task `⟨.inl i, .inl j⟩` fires or exits `pk`!
  have hFromToSend : j ∈ phaseToSend (node (r.stateAt k0) i).phase →
      ∃ k ≥ k0, phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (phaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ phaseQuorum (node (r.stateAt k) i).phase) := by
    intro hToS0
    have hAdv := fair_stage_advance fair ⟨.inl i, .inl j⟩
      (fun k => phaseKind (node (r.stateAt k) i).phase = pk ∧
        (node (r.stateAt k) i).opSeq = q0 ∧ j ∈ phaseToSend (node (r.stateAt k) i).phase)
      (fun k => phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (phaseKind (node (r.stateAt k) i).phase = pk ∧ (node (r.stateAt k) i).opSeq = q0 ∧
          (match (node (r.stateAt k) i).phase with
           | .writing v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k) (i, j)
           | .readQuery _ _ _ _ => SWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
           | .readWriteBack v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k) (i, j)
           | _ => False)))
      ⟨hPk0, rfl, hToS0⟩
      (by
        intro k _ ⟨hPk, hSeq, hToS⟩
        rcases comm_phase_step fair.1 hComm hPk with ⟨hPk1, hSeq1, _⟩ | hEx
        · by_cases hStill : j ∈ phaseToSend (node (r.stateAt (k + 1)) i).phase
          · left; exact ⟨hPk1, hSeq1.trans hSeq, hStill⟩
          · -- Only `.send (i, j)` can remove `j` from `toSend` while staying in `pk`!
            right; right
            refine ⟨hPk1, hSeq1.trans hSeq, ?_⟩
            cases hEv : r.events.get? k with
            | none => exfalso; exact hStill (by simpa [Path.stateAt, hEv] using hToS)
            | some pair =>
              rcases pair with ⟨a, cfg'⟩
              rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
              · exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hEq]; exact hToS)
              · cases a with
                | send e ms =>
                  obtain ⟨hSrc, _, hM⟩ := hSt
                  cases ms with
                  | query opId =>
                    obtain ⟨toS, rep, bv, bt, hPh, hOpId, _, hU⟩ := hM
                    have hJe : e.2 = j := by
                      by_contra hne
                      exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                    have hE : e = (i, j) := Prod.ext hSrc hJe
                    have hW := wire_send_of_exec fair.1 hEv
                    simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                    rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                  | writeMsg opId v t =>
                    rcases hM with ⟨toS, ack, hPh, hOpId, _, hU⟩ | ⟨toS, ack, hPh, hOpId, _, hU⟩
                    · have hJe : e.2 = j := by
                        by_contra hne
                        exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                      have hE : e = (i, j) := Prod.ext hSrc hJe
                      have hW := wire_send_of_exec fair.1 hEv
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                    · have hJe : e.2 = j := by
                        by_contra hne
                        exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                      have hE : e = (i, j) := Prod.ext hSrc hJe
                      have hW := wire_send_of_exec fair.1 hEv
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                  | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | writeAck _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | receive _ m =>
                  obtain ⟨_, hU⟩ := hSt
                  simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
                  exfalso
                  cases m with
                  | query _ | writeMsg _ _ _ => exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | queryResp _ _ _ | writeAck _ =>
                    cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                    all_goals try exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    all_goals (split_ifs at hU <;> first
                      | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                      | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hToS; exact hToS)
                      | (simp only [Path.stateAt, hEv] at hPk1; rw [hU] at hPk1; rw [← hPk, hPh] at hPk1; simp [phaseKind] at hPk1))
                | invoke u inp =>
                  obtain ⟨rfl, hU⟩ := hSt
                  exfalso
                  cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hAlive u hi k, hPh] at hU
                  · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                  · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                  all_goals exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | respond _ _ => obtain ⟨_, _, _, hPh, _⟩ := hSt; rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                | stop _ => obtain ⟨_, hU⟩ := hSt; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | internal _ e => exact Empty.elim e
        · right; left
          rcases hEx with ⟨rfl, t, hR⟩ | ⟨rfl, bv, bt, toS, ack, hR⟩ | ⟨rfl, bv, bt, hR⟩ <;>
            (rw [hR]; intro h; cases h))
      (by intro k _ ⟨_, _, hToS⟩; exact client_send_enabled (r.stateAt k) i j (hAlive i hi k) hToS)
      (by
        intro k _ a cfg' ⟨hPk, hSeq, _⟩ hEv hMem
        cases a with
        | send e ms =>
          cases ms with
          | query opId =>
            have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
            subst hE
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
            · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
            · obtain ⟨_, _, _, _, _, _, hPh, hOpId, _, hU⟩ := hSt
              right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
              rw [wire_send_of_exec fair.1 hEv, ← hSeq, ← hOpId]
              exact List.mem_append_right _ List.mem_cons_self
          | writeMsg opId v t =>
            have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
            subst hE
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
            · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
            · obtain ⟨_, _, hM⟩ := hSt
              rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩
              · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                  by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [wire_send_of_exec fair.1 hEv, ← hSeq, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
              · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                  by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [wire_send_of_exec fair.1 hEv, ← hSeq, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
          | _ => cases hMem
        | _ => cases hMem)
    obtain ⟨k1, hge1, hRes⟩ := hAdv
    rcases hRes with hNe | ⟨hPk1, hSeq1, hW1⟩
    · exact ⟨k1, hge1, Or.inl hNe⟩
    · exact hFromWire1 k1 hge1 hPk1 hSeq1 hW1
  cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hStage
  · rcases hComm with rfl | rfl | rfl <;> cases hPk0
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hComm with rfl | rfl | rfl <;> cases hPk0

/-- Under weak fairness and `n < 2 * Alive.card`, every communication phase (`writing` / `readQuery`
/ `readWriteBack`) at `i ∈ Alive` exits to the next phase in finitely many steps! -/
private lemma fair_comm_phase_exits {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)} (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {i : Fin n} (hi : i ∈ Alive) {pk : PhaseKind}
    (hComm : pk = .writing ∨ pk = .readQuery ∨ pk = .readWriteBack) :
    ∀ d k0, (Alive \ phaseQuorum (node (r.stateAt k0) i).phase).card ≤ d →
      phaseKind (node (r.stateAt k0) i).phase = pk →
      ∃ k ≥ k0,
        (pk = .writing ∧ ∃ t, (node (r.stateAt k) i).phase = .ready .ack t) ∨
        (pk = .readQuery ∧ ∃ bv bt toS ack, (node (r.stateAt k) i).phase = .readWriteBack bv bt toS ack) ∨
        (pk = .readWriteBack ∧ ∃ bv bt, (node (r.stateAt k) i).phase = .ready (.value bv) bt) := by
  intro d
  induction d with
  | zero =>
    intro k0 hCard hPk0
    exfalso
    have hEmpty : Alive \ phaseQuorum (node (r.stateAt k0) i).phase = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard)
    have hSub : Alive ⊆ phaseQuorum (node (r.stateAt k0) i).phase := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    have hCardLe : Alive.card ≤ (phaseQuorum (node (r.stateAt k0) i).phase).card := Finset.card_le_card hSub
    have hSubMaj := abd_swmr_submajority_invariant fair.1 k0 i
    cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hCardLe hSubMaj
    · rcases hComm with rfl | rfl | rfl <;> cases hPk0
    · simp only [phaseQuorum] at hCardLe; omega
    · simp only [phaseQuorum] at hCardLe; omega
    · simp only [phaseQuorum] at hCardLe; omega
    · rcases hComm with rfl | rfl | rfl <;> cases hPk0
  | succ d ih =>
    intro k0 hCard hPk0
    have hSubMaj := abd_swmr_submajority_invariant fair.1 k0 i
    have hNotSub : ¬ (Alive ⊆ phaseQuorum (node (r.stateAt k0) i).phase) := by
      intro hSub
      have hCardLe := Finset.card_le_card hSub
      cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hCardLe hSubMaj
      · rcases hComm with rfl | rfl | rfl <;> cases hPk0
      · simp only [phaseQuorum] at hCardLe; omega
      · simp only [phaseQuorum] at hCardLe; omega
      · simp only [phaseQuorum] at hCardLe; omega
      · rcases hComm with rfl | rfl | rfl <;> cases hPk0
    obtain ⟨j, hjAlive, hjNotQ⟩ := Finset.not_subset.mp hNotSub
    obtain ⟨k1, hge1, hRes⟩ := fair_pair_reaches_quorum fair hAlive hi hjAlive hComm hPk0
    -- Helper: if `phaseKind ≠ pk` at `k1 ≥ k0`, find the first exit step between `k0` and `k1`!
    have hFirstExit : ∀ m, k0 ≤ m → phaseKind (node (r.stateAt m) i).phase ≠ pk →
        ∃ k ≥ k0,
          (pk = .writing ∧ ∃ t, (node (r.stateAt k) i).phase = .ready .ack t) ∨
          (pk = .readQuery ∧ ∃ bv bt toS ack, (node (r.stateAt k) i).phase = .readWriteBack bv bt toS ack) ∨
          (pk = .readWriteBack ∧ ∃ bv bt, (node (r.stateAt k) i).phase = .ready (.value bv) bt) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro hNe; exact absurd hPk0 hNe
      | succ t ht ihE =>
        intro hNe
        by_cases hT : phaseKind (node (r.stateAt t) i).phase = pk
        · rcases comm_phase_step fair.1 hComm hT with ⟨hStill, _, _⟩ | hEx
          · exact absurd hStill hNe
          · exact ⟨t + 1, Nat.le_succ_of_le ht, hEx⟩
        · exact ihE hT
    rcases hRes with hNe | ⟨hPk1, hjInQ1⟩
    · exact hFirstExit k1 hge1 hNe
    · -- Either `i` already exited `pk` between `k0` and `k1`, or `phaseQuorum` grew monotonically to include `j`!
      by_cases hExited : ∃ m, k0 ≤ m ∧ m ≤ k1 ∧ phaseKind (node (r.stateAt m) i).phase ≠ pk
      · obtain ⟨m, hm0, _, hNe⟩ := hExited
        exact hFirstExit m hm0 hNe
      · push Not at hExited
        have hGrow : phaseQuorum (node (r.stateAt k0) i).phase ⊆ phaseQuorum (node (r.stateAt k1) i).phase :=
          (stay_in_phase_preserves fair.1 hComm hge1 hExited).2
        have hSSub : Alive \ phaseQuorum (node (r.stateAt k1) i).phase ⊂
            Alive \ phaseQuorum (node (r.stateAt k0) i).phase := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hGrow, ?_⟩
          intro hEq
          have hj0 : j ∈ Alive \ phaseQuorum (node (r.stateAt k0) i).phase := Finset.mem_sdiff.mpr ⟨hjAlive, hjNotQ⟩
          rw [← hEq] at hj0
          exact (Finset.mem_sdiff.mp hj0).2 hjInQ1
        have hLtCard := Finset.card_lt_card hSSub
        obtain ⟨k2, hge2, hEx2⟩ := ih k1 (by omega) hPk1
        exact ⟨k2, le_trans hge1 hge2, hEx2⟩

/-- **SWMR ABD Wait-Free Fault-Tolerant Liveness (`f < n / 2` crash-stop failures)**:
Under weak fairness (`IsFairExecution (tasks v0 writer)`) and any surviving strict majority
`Alive` (`n < 2 * Alive.card`), every active (non-idle) operation at any surviving process
`i ∈ Alive` eventually responds! -/
theorem abd_swmr_eventually_responds {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)}
    (hMaj : n < 2 * Alive.card)
    (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n}
    (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, ∃ out cfg', r.events.get? k = some (.respond i out, cfg') := by
  have hFromReady : ∀ k1 out t, k0 ≤ k1 → (node (r.stateAt k1) i).phase = .ready out t →
      ∃ k ≥ k1, ∃ out' cfg', r.events.get? k = some (.respond i out', cfg') := by
    intro k1 out t _ hPh1
    have hAdv := fair_stage_advance fair ⟨.inl i, .inr (.inr ())⟩
      (fun k => (node (r.stateAt k) i).phase = .ready out t)
      (fun k => ∃ k' < k, k1 ≤ k' ∧ ∃ out' cfg', r.events.get? k' = some (.respond i out', cfg'))
      hPh1
      (by
        intro k hk1 hPh
        cases hEv : r.events.get? k with
        | none => left; simpa [Path.stateAt, hEv] using hPh
        | some pair =>
          rcases pair with ⟨a, cfg'⟩
          rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · left; simp only [Path.stateAt, hEv]; rw [hEq]; exact hPh
          · cases a with
            | invoke u inp =>
              obtain ⟨rfl, hU⟩ := hSt
              simp only [hAlive u hi k, hPh] at hU
              left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | respond u out' =>
              obtain ⟨rfl, _, _, _, _⟩ := hSt
              right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
            | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | internal _ e => exact Empty.elim e
            | send _ m =>
              obtain ⟨_, _, hM⟩ := hSt
              cases m with
              | query _ => obtain ⟨_, _, _, _, hPh', _, _, _⟩ := hM; rw [hPh] at hPh'; cases hPh'
              | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | receive _ m =>
              obtain ⟨_, hU⟩ := hSt
              simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | queryResp _ _ _ | writeAck _ =>
                simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
      (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t (hAlive i hi k) hPh)
      (by
        intro k hk1 a cfg' _ hEv hMem
        cases a with
        | respond u out' =>
          have hu : u = i := hMem; subst hu
          exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
        | _ => cases hMem)
    obtain ⟨_, _, k', _, hk1, out', cfg', hEv⟩ := hAdv
    exact ⟨k', hk1, out', cfg', hEv⟩
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t => exact hFromReady k0 out t le_rfl hPh0
  | writing v t toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inl rfl)
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, t', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 .ack t' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr rfl))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', hR1⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 (.value bv') bt' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr rfl))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, hR2⟩
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 (.value bv2) bt2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
    · cases hC


/-! ## §5.3 Parallel `O(ℓ + d)` Elapsed Time Bounds (`2ℓ + 2d_wire + d_outbox` Write / `3ℓ + 4d_wire + 2d_outbox` Read) -/

/-- Per-message wire delivery latency cap `d_wire`: any message on `wire e` at step `k` is received
by some step `k' ≥ k` with `time (k' + 1) ≤ time k + d_wire`. -/
def WireDeliveryCap {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (time : Nat → ℝ≥0) (d_wire : ℝ≥0) : Prop :=
  ∀ k e m, m ∈ wire (r.stateAt k) e →
    ∃ k' ≥ k, (∃ cfg', r.events.get? k' = some (.receive e m, cfg')) ∧
      time (k' + 1) ≤ time k + d_wire

/-- Per-message outbox drain latency cap `d_outbox` for surviving replicas `j ∈ Alive`: any reply in
`(node (r.stateAt k) j).outbox dst` is sent onto `wire (j, dst)` by some `k' ≥ k` with
`time (k' + 1) ≤ time k + d_outbox`. -/
def OutboxDrainCap {n : Nat} {Val : Type}
    (r : Path (ABDConfig n Val) (ABDAct n Val)) (Alive : Finset (Fin n))
    (time : Nat → ℝ≥0) (d_outbox : ℝ≥0) : Prop :=
  ∀ k j dst m, j ∈ Alive → m ∈ (node (r.stateAt k) j).outbox dst →
    ∃ k' ≥ k, (∃ cfg', r.events.get? k' = some (.send (j, dst) m, cfg')) ∧
      time (k' + 1) ≤ time k + d_outbox

/-- Parallel single-phase timing bound: every communication phase (`writing` / `readQuery` /
`readWriteBack`) at `i ∈ Alive` exits within `ell + 2 * d_wire + d_outbox` elapsed time
(independent of `n`!), because all `j ∈ Alive` advance in parallel! -/
private lemma timed_comm_phase_exits {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {pk : PhaseKind}
    (hComm : pk = .writing ∨ pk = .readQuery ∨ pk = .readWriteBack)
    (hPk0 : phaseKind (node (r.stateAt k0) i).phase = pk) :
    ∃ k ≥ k0,
      ((pk = .writing ∧ ∃ t, (node (r.stateAt k) i).phase = .ready .ack t) ∨
       (pk = .readQuery ∧ ∃ bv bt toS ack, (node (r.stateAt k) i).phase = .readWriteBack bv bt toS ack) ∨
       (pk = .readWriteBack ∧ ∃ bv bt, (node (r.stateAt k) i).phase = .ready (.value bv) bt)) ∧
      time k ≤ time k0 + (ell + 2 * d_wire + d_outbox) := by
  classical
  let q0 := (node (r.stateAt k0) i).opSeq
  let Δ : ℝ≥0 := ell + 2 * d_wire + d_outbox
  -- Step 1: for EVERY `j ∈ Alive`, there is `k_j ≥ k0` with `time k_j ≤ time k0 + Δ` where either
  -- `i` already left `pk` or `j ∈ phaseQuorum`!
  have hEachJ : ∀ j ∈ Alive, ∃ k ≥ k0,
      (phaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ phaseQuorum (node (r.stateAt k) i).phase) ∧
      time k ≤ time k0 + Δ := by
    intro j hj
    have hFromWire2 : ∀ k4, k0 ≤ k4 → time k4 ≤ time k0 + (ell + d_wire + d_outbox) →
        phaseKind (node (r.stateAt k4) i).phase = pk →
        (node (r.stateAt k4) i).opSeq = q0 →
        (match (node (r.stateAt k4) i).phase with
         | .writing _ _ _ _ => SWMRMsg.writeAck q0 ∈ wire (r.stateAt k4) (j, i)
         | .readQuery _ _ _ _ => ∃ v t, SWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
         | .readWriteBack _ _ _ _ => SWMRMsg.writeAck q0 ∈ wire (r.stateAt k4) (j, i)
         | _ => False) →
        ∃ k ≥ k0, (phaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ phaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k4 hk4 hT4 hPk4 hSeq4 hW4
      have hDeliv : ∃ k5 ≥ k4, ∃ cfg',
          ((pk = .readQuery ∧ ∃ v t, r.events.get? k5 = some (.receive (j, i) (.queryResp q0 v t), cfg')) ∨
           ((pk = .writing ∨ pk = .readWriteBack) ∧ r.events.get? k5 = some (.receive (j, i) (.writeAck q0), cfg'))) ∧
          time (k5 + 1) ≤ time k4 + d_wire := by
        cases hPh4 : (node (r.stateAt k4) i).phase <;> rw [hPh4] at hPk4 hW4
        · cases hW4
        · obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hW4
          exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inl hPk4.symm, hEv5⟩, hT5⟩
        · obtain ⟨v, t, hm⟩ := hW4
          obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hm
          exact ⟨k5, hge5, cfg', Or.inl ⟨hPk4.symm, v, t, hEv5⟩, hT5⟩
        · obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hW4
          exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inr hPk4.symm, hEv5⟩, hT5⟩
        · cases hW4
      obtain ⟨k5, hge5, cfg', hEvCase, hT5⟩ := hDeliv
      have hT5B : time (k5 + 1) ≤ time k0 + Δ := by simp only [Δ]; linarith [hT5, hT4]
      by_cases hLeft : ∃ k, k4 ≤ k ∧ k ≤ k5 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        exact ⟨k, le_trans hk4 hge, Or.inl hNe, le_trans (clock.mono (Nat.le_succ_of_le hle)) hT5B⟩
      · push Not at hLeft
        have hPk5 : phaseKind (node (r.stateAt k5) i).phase = pk := hLeft k5 hge5 le_rfl
        have hSeq5 : (node (r.stateAt k5) i).opSeq = q0 :=
          (stay_in_phase_preserves hExec hComm hge5 hLeft).1.trans hSeq4
        refine ⟨k5 + 1, le_trans hk4 (Nat.le_succ_of_le hge5), ?_, hT5B⟩
        rcases hEvCase with ⟨rfl, v, t, hEv5⟩ | ⟨hWrOrWB, hEv5⟩
        · rcases node_step_of_exec hExec hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
            cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5
            all_goals try cases hPk5
            rename_i toS5 rep5 bv5 bt5
            simp only [hPh5, hSeq5, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j rep5).card
            · simp only [hMaj, ↓reduceIte] at hU
              left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU
              right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
        · rcases node_step_of_exec hExec hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
            rcases hWrOrWB with rfl | rfl <;>
              (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5; all_goals try cases hPk5)
            · rename_i wv5 wt5 toS5 ack5
              simp only [hPh5, hSeq5, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j ack5).card
              · simp only [hMaj, ↓reduceIte] at hU
                left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU
                right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
            · rename_i bv5 bt5 toS5 ack5
              simp only [hPh5, hSeq5, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j ack5).card
              · simp only [hMaj, ↓reduceIte] at hU
                left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU
                right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
    have hFromOutbox : ∀ k3, k0 ≤ k3 → time k3 ≤ time k0 + (ell + d_wire) →
        phaseKind (node (r.stateAt k3) i).phase = pk →
        (node (r.stateAt k3) i).opSeq = q0 →
        (match (node (r.stateAt k3) i).phase with
         | .writing _ _ _ _ => SWMRMsg.writeAck q0 ∈ (node (r.stateAt k3) j).outbox i
         | .readQuery _ _ _ _ => ∃ v t, SWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
         | .readWriteBack _ _ _ _ => SWMRMsg.writeAck q0 ∈ (node (r.stateAt k3) j).outbox i
         | _ => False) →
        ∃ k ≥ k0, (phaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ phaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k3 hk3 hT3 hPk3 hSeq3 hOB3
      have hSent : ∃ k4 ≥ k3, ∃ cfg',
          ((pk = .readQuery ∧ ∃ v t, r.events.get? k4 = some (.send (j, i) (.queryResp q0 v t), cfg')) ∨
           ((pk = .writing ∨ pk = .readWriteBack) ∧ r.events.get? k4 = some (.send (j, i) (.writeAck q0), cfg'))) ∧
          time (k4 + 1) ≤ time k3 + d_outbox := by
        cases hPh3 : (node (r.stateAt k3) i).phase <;> rw [hPh3] at hPk3 hOB3
        · cases hOB3
        · obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hOB3
          exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inl hPk3.symm, hEv4⟩, hT4⟩
        · obtain ⟨v, t, hm⟩ := hOB3
          obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hm
          exact ⟨k4, hge4, cfg', Or.inl ⟨hPk3.symm, v, t, hEv4⟩, hT4⟩
        · obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hOB3
          exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inr hPk3.symm, hEv4⟩, hT4⟩
        · cases hOB3
      obtain ⟨k4, hge4, cfg', hEvCase, hT4⟩ := hSent
      have hT4B : time (k4 + 1) ≤ time k0 + (ell + d_wire + d_outbox) := by linarith [hT4, hT3]
      by_cases hLeft : ∃ k, k3 ≤ k ∧ k ≤ k4 + 1 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        have hTk : time k ≤ time k0 + Δ := by
          calc time k ≤ time (k4 + 1) := clock.mono hle
            _ ≤ time k0 + (ell + d_wire + d_outbox) := hT4B
            _ ≤ time k0 + Δ := by simp only [Δ]; linarith
        exact ⟨k, le_trans hk3 hge, Or.inl hNe, hTk⟩
      · push Not at hLeft
        have hPk4 : phaseKind (node (r.stateAt (k4 + 1)) i).phase = pk := hLeft (k4 + 1) (Nat.le_succ_of_le hge4) le_rfl
        have hSeq4 : (node (r.stateAt (k4 + 1)) i).opSeq = q0 :=
          (stay_in_phase_preserves hExec hComm (Nat.le_succ_of_le hge4) hLeft).1.trans hSeq3
        apply hFromWire2 (k4 + 1) (le_trans hk3 (Nat.le_succ_of_le hge4)) hT4B hPk4 hSeq4
        rcases hEvCase with ⟨rfl, v, t, hEv4⟩ | ⟨hWrOrWB, hEv4⟩
        · have hW := wire_send_of_exec hExec hEv4
          cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4
          all_goals try cases hPk4
          exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
        · have hW := wire_send_of_exec hExec hEv4
          cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4
          all_goals try (rcases hWrOrWB with rfl | rfl <;> cases hPk4)
          · simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
          · simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
    have hFromWire1 : ∀ k2, k0 ≤ k2 → time k2 ≤ time k0 + ell →
        phaseKind (node (r.stateAt k2) i).phase = pk →
        (node (r.stateAt k2) i).opSeq = q0 →
        (match (node (r.stateAt k2) i).phase with
         | .writing v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k2) (i, j)
         | .readQuery _ _ _ _ => SWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
         | .readWriteBack v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k2) (i, j)
         | _ => False) →
        ∃ k ≥ k0, (phaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ phaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k2 hk2 hT2 hPk2 hSeq2 hW2
      have hDeliv : ∃ k3 ≥ k2, ∃ cfg',
          ((pk = .readQuery ∧ r.events.get? k3 = some (.receive (i, j) (.query q0), cfg')) ∨
           ((pk = .writing ∨ pk = .readWriteBack) ∧ ∃ v t, r.events.get? k3 = some (.receive (i, j) (.writeMsg q0 v t), cfg'))) ∧
          time (k3 + 1) ≤ time k2 + d_wire := by
        cases hPh2 : (node (r.stateAt k2) i).phase <;> rw [hPh2] at hPk2 hW2
        · cases hW2
        · obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inl hPk2.symm, _, _, hEv3⟩, hT3⟩
        · obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inl ⟨hPk2.symm, hEv3⟩, hT3⟩
        · obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inr hPk2.symm, _, _, hEv3⟩, hT3⟩
        · cases hW2
      obtain ⟨k3, hge3, cfg', hEvCase, hT3⟩ := hDeliv
      have hT3B : time (k3 + 1) ≤ time k0 + (ell + d_wire) := by linarith [hT3, hT2]
      by_cases hLeft : ∃ k, k2 ≤ k ∧ k ≤ k3 + 1 ∧ phaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        have hTk : time k ≤ time k0 + Δ := by
          calc time k ≤ time (k3 + 1) := clock.mono hle
            _ ≤ time k0 + (ell + d_wire) := hT3B
            _ ≤ time k0 + Δ := by simp only [Δ]; linarith
        exact ⟨k, le_trans hk2 hge, Or.inl hNe, hTk⟩
      · push Not at hLeft
        have hPk3 : phaseKind (node (r.stateAt (k3 + 1)) i).phase = pk := hLeft (k3 + 1) (Nat.le_succ_of_le hge3) le_rfl
        have hSeq3 : (node (r.stateAt (k3 + 1)) i).opSeq = q0 :=
          (stay_in_phase_preserves hExec hComm (Nat.le_succ_of_le hge3) hLeft).1.trans hSeq2
        apply hFromOutbox (k3 + 1) (le_trans hk2 (Nat.le_succ_of_le hge3)) hT3B hPk3 hSeq3
        rcases hEvCase with ⟨rfl, hEv3⟩ | ⟨hWrOrWB, v, t, hEv3⟩
        · rcases node_step_of_exec hExec hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
            cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3
            all_goals try cases hPk3
            exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
        · rcases node_step_of_exec hExec hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
            cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3
            all_goals try (rcases hWrOrWB with rfl | rfl <;> cases hPk3)
            · simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
            · simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
    have hStage := abd_swmr_pipeline_invariant hExec hAlive k0 i hi j hj
    simp only [SWMRPairStage] at hStage
    have hFromToSend : j ∈ phaseToSend (node (r.stateAt k0) i).phase →
        ∃ k ≥ k0, (phaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ phaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro hToS0
      obtain ⟨b, hb, hbell⟩ := sendCap i j
      have hAdv := timed_stage_advance clock ⟨.inl i, .inl j⟩ hb hbell
        (fun k => phaseKind (node (r.stateAt k) i).phase = pk ∧
          (node (r.stateAt k) i).opSeq = q0 ∧ j ∈ phaseToSend (node (r.stateAt k) i).phase)
        (fun k => phaseKind (node (r.stateAt k) i).phase ≠ pk ∨
          (phaseKind (node (r.stateAt k) i).phase = pk ∧ (node (r.stateAt k) i).opSeq = q0 ∧
            (match (node (r.stateAt k) i).phase with
             | .writing v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k) (i, j)
             | .readQuery _ _ _ _ => SWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
             | .readWriteBack v t _ _ => SWMRMsg.writeMsg q0 v t ∈ wire (r.stateAt k) (i, j)
             | _ => False)))
        ⟨hPk0, rfl, hToS0⟩
        (by
          intro k _ ⟨hPk, hSeq, hToS⟩
          rcases comm_phase_step hExec hComm hPk with ⟨hPk1, hSeq1, _⟩ | hEx
          · by_cases hStill : j ∈ phaseToSend (node (r.stateAt (k + 1)) i).phase
            · left; exact ⟨hPk1, hSeq1.trans hSeq, hStill⟩
            · right; right; refine ⟨hPk1, hSeq1.trans hSeq, ?_⟩
              cases hEv : r.events.get? k with
              | none => exfalso; exact hStill (by simpa [Path.stateAt, hEv] using hToS)
              | some pair =>
                rcases pair with ⟨a, cfg'⟩
                rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
                · exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hEq]; exact hToS)
                · cases a with
                  | send e ms =>
                    obtain ⟨hSrc, _, hM⟩ := hSt
                    cases ms with
                    | query opId =>
                      obtain ⟨toS, rep, bv, bt, hPh, hOpId, _, hU⟩ := hM
                      have hJe : e.2 = j := by
                        by_contra hne
                        exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                      have hE : e = (i, j) := Prod.ext hSrc hJe
                      have hW := wire_send_of_exec hExec hEv
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                    | writeMsg opId v t =>
                      rcases hM with ⟨toS, ack, hPh, hOpId, _, hU⟩ | ⟨toS, ack, hPh, hOpId, _, hU⟩
                      · have hJe : e.2 = j := by
                          by_contra hne
                          exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                        have hE : e = (i, j) := Prod.ext hSrc hJe
                        have hW := wire_send_of_exec hExec hEv
                        simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                        rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                      · have hJe : e.2 = j := by
                          by_contra hne
                          exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                        have hE : e = (i, j) := Prod.ext hSrc hJe
                        have hW := wire_send_of_exec hExec hEv
                        simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                        rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                    | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    | writeAck _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | receive _ m =>
                    obtain ⟨_, hU⟩ := hSt
                    simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
                    exfalso
                    cases m with
                    | query _ | writeMsg _ _ _ => exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    | queryResp _ _ _ | writeAck _ =>
                      cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                      all_goals try exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                      all_goals (split_ifs at hU <;> first
                        | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                        | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hToS; exact hToS)
                        | (simp only [Path.stateAt, hEv] at hPk1; rw [hU] at hPk1; rw [← hPk, hPh] at hPk1; simp [phaseKind] at hPk1))
                  | invoke u inp =>
                    obtain ⟨rfl, hU⟩ := hSt
                    exfalso
                    cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hAlive u hi k, hPh] at hU
                    · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                    · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                    all_goals exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | respond _ _ => obtain ⟨_, _, _, hPh, _⟩ := hSt; rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl <;> cases hPk
                  | stop _ => obtain ⟨_, hU⟩ := hSt; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | internal _ e => exact Empty.elim e
          · right; left
            rcases hEx with ⟨rfl, t, hR⟩ | ⟨rfl, bv, bt, toS, ack, hR⟩ | ⟨rfl, bv, bt, hR⟩ <;>
              (rw [hR]; intro h; cases h))
        (by intro k _ ⟨_, _, hToS⟩; exact client_send_enabled (r.stateAt k) i j (hAlive i hi k) hToS)
        (by
          intro k _ a cfg' ⟨hPk, hSeq, _⟩ hEv hMem
          cases a with
          | send e ms =>
            cases ms with
            | query opId =>
              have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
              subst hE
              rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, _, _, _, _, hPh, hOpId, _, hU⟩ := hSt
                right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                  by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [wire_send_of_exec hExec hEv, ← hSeq, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
            | writeMsg opId v t =>
              have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
              subst hE
              rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩
                · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                    by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
                  simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                  rw [wire_send_of_exec hExec hEv, ← hSeq, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
                · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                    by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq, ?_⟩
                  simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                  rw [wire_send_of_exec hExec hEv, ← hSeq, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
            | _ => cases hMem
          | _ => cases hMem)
      obtain ⟨k1, hge1, hRes, hT1⟩ := hAdv
      rcases hRes with hNe | ⟨hPk1, hSeq1, hW1⟩
      · exact ⟨k1, hge1, Or.inl hNe, le_trans hT1 (by simp only [Δ]; linarith)⟩
      · exact hFromWire1 k1 hge1 hT1 hPk1 hSeq1 hW1
    have hT0_ell : time k0 ≤ time k0 + ell := le_self_add
    have hT0_ew : time k0 ≤ time k0 + (ell + d_wire) := le_self_add
    have hT0_ewo : time k0 ≤ time k0 + (ell + d_wire + d_outbox) := le_self_add
    have hT0_Δ : time k0 ≤ time k0 + Δ := le_self_add
    cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hStage
    · rcases hComm with rfl | rfl | rfl <;> cases hPk0
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hComm with rfl | rfl | rfl <;> cases hPk0
  -- Step 2: take `kMax := sup' Alive k_j` — since `time kMax ≤ time k0 + Δ`, `i` MUST have exited `pk` by `kMax`!
  let kOf : Fin n → Nat := fun j => if hj : j ∈ Alive then Classical.choose (hEachJ j hj) else k0
  have hAliveNe : Alive.Nonempty := ⟨i, hi⟩
  let kMax := Alive.sup' hAliveNe kOf
  have hkMaxGe : k0 ≤ kMax := by
    have hle : kOf i ≤ kMax := Finset.le_sup' kOf hi
    have hiSpec := Classical.choose_spec (hEachJ i hi)
    simp only [kOf, hi, ↓reduceDIte] at hle
    exact le_trans hiSpec.1 hle
  have hkMaxTime : time kMax ≤ time k0 + Δ := by
    obtain ⟨jMax, hjMax, hEqMax⟩ := Finset.exists_mem_eq_sup' hAliveNe kOf
    change time (Alive.sup' hAliveNe kOf) ≤ time k0 + Δ
    rw [hEqMax]
    simp only [kOf, hjMax, ↓reduceDIte]
    exact (Classical.choose_spec (hEachJ jMax hjMax)).2.2
  -- Show there exists `m ∈ [k0, kMax]` with `phaseKind ≠ pk`
  have hExited : ∃ m, k0 ≤ m ∧ m ≤ kMax ∧ phaseKind (node (r.stateAt m) i).phase ≠ pk := by
    by_contra hNo
    push Not at hNo
    have hAllIn : Alive ⊆ phaseQuorum (node (r.stateAt kMax) i).phase := by
      intro j hj
      have hSpec := Classical.choose_spec (hEachJ j hj)
      have hkjLe : Classical.choose (hEachJ j hj) ≤ kMax := by
        have hle := Finset.le_sup' kOf hj
        simpa only [kOf, hj, ↓reduceDIte] using hle
      have hNotNe : ¬ (phaseKind (node (r.stateAt (Classical.choose (hEachJ j hj))) i).phase ≠ pk) :=
        not_not.mpr (hNo _ hSpec.1 hkjLe)
      have hjInKj : j ∈ phaseQuorum (node (r.stateAt (Classical.choose (hEachJ j hj))) i).phase :=
        hSpec.2.1.resolve_left hNotNe
      have hGrow : phaseQuorum (node (r.stateAt (Classical.choose (hEachJ j hj))) i).phase ⊆
          phaseQuorum (node (r.stateAt kMax) i).phase :=
        (stay_in_phase_preserves hExec hComm hkjLe (fun u h1 h2 => hNo u (le_trans hSpec.1 h1) h2)).2
      exact hGrow hjInKj
    have hCardLe := Finset.card_le_card hAllIn
    have hSubMaj := abd_swmr_submajority_invariant hExec kMax i
    have hPkMax := hNo kMax hkMaxGe le_rfl
    cases hPhM : (node (r.stateAt kMax) i).phase <;> rw [hPhM] at hPkMax hCardLe hSubMaj
    · rcases hComm with rfl | rfl | rfl <;> cases hPkMax
    · simp only [phaseQuorum] at hCardLe; omega
    · simp only [phaseQuorum] at hCardLe; omega
    · simp only [phaseQuorum] at hCardLe; omega
    · rcases hComm with rfl | rfl | rfl <;> cases hPkMax
  obtain ⟨m, hm0, hmMax, hNeM⟩ := hExited
  -- Extract first exit step `k ≤ m ≤ kMax`
  have hFirstExit : ∀ t, k0 ≤ t → t ≤ kMax → phaseKind (node (r.stateAt t) i).phase ≠ pk →
      ∃ k ≥ k0,
        ((pk = .writing ∧ ∃ t', (node (r.stateAt k) i).phase = .ready .ack t') ∨
         (pk = .readQuery ∧ ∃ bv bt toS ack, (node (r.stateAt k) i).phase = .readWriteBack bv bt toS ack) ∨
         (pk = .readWriteBack ∧ ∃ bv bt, (node (r.stateAt k) i).phase = .ready (.value bv) bt)) ∧
        time k ≤ time k0 + Δ := by
    intro t ht0 htMax
    induction t, ht0 using Nat.le_induction with
    | base => intro hNe; exact absurd hPk0 hNe
    | succ s hs ihE =>
      intro hNe
      by_cases hS : phaseKind (node (r.stateAt s) i).phase = pk
      · rcases comm_phase_step hExec hComm hS with ⟨hStill, _, _⟩ | hEx
        · exact absurd hStill hNe
        · exact ⟨s + 1, Nat.le_succ_of_le hs, hEx, le_trans (clock.mono htMax) hkMaxTime⟩
      · exact ihE (Nat.le_of_succ_le htMax) hS
  exact hFirstExit m hm0 hmMax hNeM

/-- Helper: timed `.ready out t → .respond i out` within `ell`. -/
private lemma timed_ready_responds {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell : ℝ≥0}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k1 : Nat} {i : Fin n} (hi : i ∈ Alive) {out : RegOutput Val} {t : Nat}
    (hPh1 : (node (r.stateAt k1) i).phase = .ready out t) :
    ∃ k ≥ k1, (∃ out' cfg', r.events.get? k = some (.respond i out', cfg')) ∧
      time (k + 1) ≤ time k1 + ell := by
  obtain ⟨b, hb, hbell⟩ := respCap i
  have hAdv := timed_stage_advance clock ⟨.inl i, .inr (.inr ())⟩ hb hbell
    (fun k => (node (r.stateAt k) i).phase = .ready out t)
    (fun k => ∃ k' < k, k1 ≤ k' ∧ ∃ out' cfg', r.events.get? k' = some (.respond i out', cfg'))
    hPh1
    (by
      intro k hk1 hPh
      cases hEv : r.events.get? k with
      | none => left; simpa [Path.stateAt, hEv] using hPh
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · left; simp only [Path.stateAt, hEv]; rw [hEq]; exact hPh
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt; simp only [hAlive u hi k, hPh] at hU
            left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
          | respond u out' => obtain ⟨rfl, _, _, _, _⟩ := hSt; right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ => obtain ⟨_, _, _, _, hPh', _, _, _⟩ := hM; rw [hPh] at hPh'; cases hPh'
            | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
          | receive _ m =>
            obtain ⟨_, hU⟩ := hSt; simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | queryResp _ _ _ | writeAck _ => simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
    (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t (hAlive i hi k) hPh)
    (by
      intro k hk1 a cfg' _ hEv hMem
      cases a with
      | respond u out' => have hu : u = i := hMem; subst hu; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
      | _ => cases hMem)
  obtain ⟨k, _, ⟨k', hlt, hk1, out', cfg', hEv⟩, hTk⟩ := hAdv
  exact ⟨k', hk1, ⟨out', cfg', hEv⟩, le_trans (clock.mono (Nat.succ_le_of_lt hlt)) hTk⟩

/-- **SWMR ABD Write Elapsed Time Bound (`2ℓ + 2d_wire + d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every SWMR write at `writer ∈ Alive`
completes within `2 * ell + 2 * d_wire + d_outbox` elapsed time. -/
theorem abd_swmr_write_time_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {v : Val} {t : Nat} {toS ack : Finset (Fin n)}
    (hWr : (node (r.stateAt k0) i).phase = .writing v t toS ack) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (2 * ell + 2 * d_wire + d_outbox) := by
  obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
    (Or.inl rfl) (by rw [hWr]; rfl)
  rcases hEx1 with ⟨_, t', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
  · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
    refine ⟨k2, le_trans hge1 hge2, hResp, ?_⟩
    linarith [hT1, hT2]
  · cases hC
  · cases hC

/-- **SWMR ABD Read Elapsed Time Bound (`3ℓ + 4d_wire + 2d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every SWMR read at any `i ∈ Alive`
completes within `3 * ell + 4 * d_wire + 2 * d_outbox` elapsed time. -/
theorem abd_swmr_read_time_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {toS rep : Finset (Fin n)} {bv : Val} {bt : Nat}
    (hRd : (node (r.stateAt k0) i).phase = .readQuery toS rep bv bt) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (3 * ell + 4 * d_wire + 2 * d_outbox) := by
  obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
    (Or.inr (Or.inl rfl)) (by rw [hRd]; rfl)
  rcases hEx1 with ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
  · cases hC
  · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr rfl)) (by rw [hWB1]; rfl)
    rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, hR2⟩
    · cases hC
    · cases hC
    · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
      refine ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, ?_⟩
      linarith [hT1, hT2, hT3]
  · cases hC


end DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
