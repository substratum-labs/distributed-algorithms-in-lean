import Mathlib.Data.Finset.Card
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence
import DistributedAlgorithms.IOA.AsyncABDMWMR

/-!
# Chapter 17 — §17.3.3 End-to-End MWMR ABD Atomicity, Fault-Tolerant Liveness & Timing

This module closes all remaining end-to-end operational obligations for the Attiya–Bar-Noy–Dolev
(1995) MWMR atomic register (`ABDMWMR.network hn v0` in `AsyncABDMWMR.lean`):

1. **Task Partition (`ABDMWMR.tasks`)**:
   Full `PointToPoint.tasks` partition with per-destination client send, replica reply, and respond tasks.
2. **Global Tag-to-Value Map & Value-Uniqueness Export (`abd_mwmr_global_valMap`, `abd_mwmr_ready_value_unique_and_propagates`)**:
   Proves that every MWMR write mints a globally unique lexicographic tag `(maxSeq + 1, i)`
   (`mintsMWMRTag_unique`), constructs a single execution-wide `execMWValOfTag : Tag n → Val`,
   proves every replica, client phase, outbox, and wire entry carries `val = execMWValOfTag tag`,
   and exports the explicit value-uniqueness + quorum-witness theorem tying `.ready (.value v) opTag Q1`
   to any later majority `Q2`.
3. **End-to-End Unconditional Atomicity (`abd_mwmr_linearizable`)**:
   Extracts an `MWMRTagCertificate` directly from any completed well-formed execution prefix `N`
   of `ABDMWMR.network hn v0` and applies `abd_mwmr_tagCertificate_linearizable` to obtain an
   unconditional `AtomicHistory.Linearization registerStep v0 (prefixHistory r N) ops`.
4. **Wait-Free Fault-Tolerant Liveness (`abd_mwmr_eventually_responds`)**:
   Under weak fairness (`IsFairExecution (tasks hn v0)`) and any surviving strict majority `Alive`
   (`n < 2 * Alive.card`, i.e., `f < n / 2` crash-stop failures), every active operation at any
   `i ∈ Alive` eventually responds.
5. **Parallel `O(ℓ + d)` Elapsed Time Bound (`abd_mwmr_op_time_bound`)**:
   Under `Admissible (tasks hn v0) bound time`, per-task deadline `ell`, `WireDeliveryCap d_wire`,
   and `OutboxDrainCap d_outbox`, every MWMR read or write completes within
   `3 * ell + 4 * d_wire + 2 * d_outbox` elapsed time (independent of `n`).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.ABDMWMR

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence
open scoped NNReal

abbrev HistEvent (Val : Type) :=
  DistributedAlgorithms.SharedMemory.AtomicHistory.Event (RegInput Val) (RegOutput Val)

/-! ## §1. Task Partition, Prefix History & Step Helpers -/

abbrev LocalTask (n : Nat) := Fin n ⊕ Fin n ⊕ Unit

def nodeTaskPartition {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) (i : Fin n) :
    TaskPartition (nodeAutomaton hn v0 i) where
  Task := LocalTask n
  member t a :=
    match t, a with
    | .inl dst, .send e (.query _) => e.1 = i ∧ e.2 = dst
    | .inl dst, .send e (.writeMsg _ _ _) => e.1 = i ∧ e.2 = dst
    | .inr (.inl dst), .send e (.queryResp _ _ _) => e.1 = i ∧ e.2 = dst
    | .inr (.inl dst), .send e (.writeAck _ _) => e.1 = i ∧ e.2 = dst
    | .inr (.inr ()), .respond j _ => j = i
    | _, _ => False
  nonempty t := by
    cases t with
    | inl dst => exact ⟨.send (i, dst) (.query 0), rfl, rfl⟩
    | inr r =>
      cases r with
      | inl dst => exact ⟨.send (i, dst) (.writeAck 0 (initTag hn)), rfl, rfl⟩
      | inr u => cases u; exact ⟨.respond i .ack, rfl⟩
  covers a := by
    constructor
    · intro hLoc
      cases a with
      | send e m =>
        have hSrc : e.1 = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo] at h
          · exact h
          · split_ifs at h
        cases m with
        | query _ | writeMsg _ _ _ => exact ⟨.inl e.2, hSrc, rfl⟩
        | queryResp _ _ _ | writeAck _ _ => exact ⟨.inr (.inl e.2), hSrc, rfl⟩
      | respond j _ =>
        have hj : j = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at h
          · exact h
          · split_ifs at h
        exact ⟨.inr (.inr ()), hj⟩
      | invoke _ _ | stop _ | receive _ _ =>
        rcases hLoc with h | h <;> (simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo] at h; split_ifs at h)
      | internal _ e => exact Empty.elim e
    · rintro ⟨t, ht⟩
      cases t with
      | inl dst =>
        cases a with
        | send e m =>
          cases m with
          | query _ | writeMsg _ _ _ =>
            simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ht.1]
          | queryResp _ _ _ | writeAck _ _ => cases ht
        | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases ht
        | internal _ e => exact Empty.elim e
      | inr r =>
        cases r with
        | inl dst =>
          cases a with
          | send e m =>
            cases m with
            | queryResp _ _ _ | writeAck _ _ =>
              simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ht.1]
            | query _ | writeMsg _ _ _ => cases ht
          | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases ht
          | internal _ e => exact Empty.elim e
        | inr u =>
          cases u
          cases a with
          | respond j _ =>
            simp [LocallyControlled, nodeAutomaton, PointToPoint.role, PointToPoint.control, ht]
          | invoke _ _ | send _ _ | stop _ | receive _ _ => cases ht
          | internal _ e => exact Empty.elim e
  disjoint := by
    intro t1 t2 a h1 h2
    cases t1 with
    | inl d1 =>
      cases a with
      | send e m =>
        cases m with
        | query _ | writeMsg _ _ _ =>
          cases t2 with
          | inl d2 => exact congrArg Sum.inl (h1.2.symm.trans h2.2)
          | inr r2 => cases r2 <;> cases h2
        | queryResp _ _ _ | writeAck _ _ => cases h1
      | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases h1
      | internal _ e => exact Empty.elim e
    | inr r1 =>
      cases r1 with
      | inl d1 =>
        cases a with
        | send e m =>
          cases m with
          | queryResp _ _ _ | writeAck _ _ =>
            cases t2 with
            | inl _ => cases h2
            | inr r2 =>
              cases r2 with
              | inl d2 => exact congrArg (fun x => Sum.inr (Sum.inl x)) (h1.2.symm.trans h2.2)
              | inr u2 => cases u2; cases h2
          | query _ | writeMsg _ _ _ => cases h1
        | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases h1
        | internal _ e => exact Empty.elim e
      | inr u1 =>
        cases u1
        cases a with
        | respond j _ =>
          cases t2 with
          | inl _ => cases h2
          | inr r2 =>
            cases r2 with
            | inl _ => cases h2
            | inr u2 => cases u2; rfl
        | invoke _ _ | send _ _ | stop _ | receive _ _ => cases h1
        | internal _ e => exact Empty.elim e

/-- Full `TaskPartition` of `ABDMWMR.network hn v0`. -/
noncomputable def tasks {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) :=
  PointToPoint.tasks (endpoints hn v0) (fun i => nodeTaskPartition hn v0 i)

/-- External register event emitted at step `k`. -/
def historyAt {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (k : Nat) : List (HistEvent Val) :=
  match r.events.get? k with
  | some (.invoke i inp, _) => [.invoke ⟨i.val, (node (r.stateAt k) i).opSeq⟩ inp]
  | some (.respond i out, _) => [.respond ⟨i.val, (node (r.stateAt k) i).opSeq⟩ out]
  | _ => []

/-- External register history over the first `N` steps. -/
def prefixHistory {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) : Nat → History (RegInput Val) (RegOutput Val)
  | 0 => []
  | k + 1 => prefixHistory r k ++ historyAt r k

/-- Well-formed MWMR client discipline: a node only invokes when `.idle` and not stopped. -/
def MWMRWellFormedClient {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) : Prop :=
  ∀ k i inp cfg',
    r.events.get? k = some (.invoke i inp, cfg') →
    (node (r.stateAt k) i).phase = .idle ∧
    (node (r.stateAt k) i).stopped = false

lemma node_step_of_exec {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {a : MWAct n Val} {cfg' : MWConfig n Val}
    (hEv : r.events.get? k = some (a, cfg')) (i : Fin n) :
    (PointToPoint.role (completeTopo n) (.inl i) a = .absent ∧
      node cfg' i = node (r.stateAt k) i) ∨
    (PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent ∧
      (nodeAutomaton hn v0 i).step (node (r.stateAt k) i) a (node cfg' i)) := by
  have hStep := hExec.2 k a cfg' hEv
  have hI := hStep.2 (.inl i)
  by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
  · left; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hI
    exact hI
  · right; refine ⟨hAbs, ?_⟩
    simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hI
    exact hI

lemma wire_send_of_exec {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {e : Fin n × Fin n} {m : MWMRMsg n Val} {cfg' : MWConfig n Val}
    (hEv : r.events.get? k = some (.send e m, cfg')) :
    wire cfg' e = wire (r.stateAt k) e ++ [m] := by
  have hStep := hExec.2 k (.send e m) cfg' hEv
  have hE := hStep.2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
    ↓reduceIte, reduceCtorEq] at hE
  obtain ⟨p, hp, hW⟩ := hE; cases hp; simpa using hW

lemma wire_recv_of_exec {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {e : Fin n × Fin n} {m : MWMRMsg n Val} {cfg' : MWConfig n Val}
    (hEv : r.events.get? k = some (.receive e m, cfg')) :
    wire (r.stateAt k) e = m :: wire cfg' e := by
  have hStep := hExec.2 k (.receive e m) cfg' hEv
  have hE := hStep.2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
    ↓reduceIte, reduceCtorEq] at hE
  obtain ⟨p, hp, hW⟩ := hE; cases hp; exact hW.2

lemma wire_unchanged_of_exec {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {a : MWAct n Val} {cfg' : MWConfig n Val}
    (hEv : r.events.get? k = some (a, cfg')) {e : Fin n × Fin n}
    (hNoSend : ∀ m, a ≠ .send e m) (hNoRecv : ∀ m, a ≠ .receive e m) :
    wire cfg' e = wire (r.stateAt k) e := by
  have hStep := hExec.2 k a cfg' hEv
  have hE := hStep.2 (.inr e)
  have hAbs : (family (endpoints hn v0) (.inr e)).role a = .absent := by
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

/-! ## §2. Operational Query-Origin Invariant, Write-Tag Uniqueness & Global Value Map -/

lemma opSeq_step {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) (i : Fin n) :
    ((node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq) ∨
    (∃ out cfg' opTag Q,
      r.events.get? k = some (.respond i out, cfg') ∧
      (node (r.stateAt k) i).phase = .ready out opTag Q ∧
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
          cases inp <;> (simp only [hStop, hPh] at hU; left; rw [hU])
      | respond j out =>
        obtain ⟨rfl, _, opTag, Q, hPh, hU⟩ := hSt
        right; exact ⟨out, cfg', opTag, Q, rfl, hPh, by rw [hU], by rw [hU]⟩
      | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (left; rw [hU])
        | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (left; rw [hU])
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
        | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => left; rw [hU]
          | queryResp _ _ _ | writeAck _ _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals first | (left; rw [hU]) | (split_ifs at hU <;> (left; rw [hU]))
        · simp only [hStop, ↓reduceIte] at hU; left; rw [hU]

lemma opSeq_mono {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (i : Fin n) :
    (node (r.stateAt k1) i).opSeq ≤ (node (r.stateAt k2) i).opSeq := by
  induction k2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    rcases opSeq_step hExec k i with hEq | ⟨_, _, _, _, _, _, _, hInc⟩
    · exact hEq ▸ ih
    · omega

lemma phase_ne_idle_of_opSeq_eq {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) (i : Fin n)
    (hSeq : (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq)
    (hNe : (node (r.stateAt k) i).phase ≠ .idle) :
    (node (r.stateAt (k + 1)) i).phase ≠ .idle := by
  cases hEv : r.events.get? k with
  | none => simpa [Path.stateAt, hEv] using hNe
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv] at hSeq ⊢
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · rw [hEq]; exact hNe
    · cases a with
      | invoke j inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) j).stopped <;>
          cases hPh : (node (r.stateAt k) j).phase <;>
          cases inp <;> simp only [hStop, hPh] at hU
        · exact absurd hPh hNe
        · exact absurd hPh hNe
        all_goals (rw [hU]; exact hNe)
      | respond j out => obtain ⟨rfl, _, _, _, _, hU⟩ := hSt; rw [hU] at hSeq; simp at hSeq
      | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hNe
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU]; intro h; cases h)
        | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU]; intro h; cases h)
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hNe
        | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hNe
      | receive _ m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => rw [hU]; exact hNe
          | queryResp _ _ _ | writeAck _ _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (rw [hU]; exact hNe)
            all_goals (split_ifs at hU <;> first | (rw [hU]; exact hNe) | (rw [hU]; intro h; cases h))
        · simp only [hStop, ↓reduceIte] at hU; rw [hU]; exact hNe

/-- Predicate: `i` invoked `inp` at step `invK` with `opSeq = q`. -/
def InvAt {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (i : Fin n) (q : Nat) (inp : RegInput Val) (invK : Nat) : Prop :=
  (∃ cfg0, r.events.get? invK = some (.invoke i inp, cfg0)) ∧
  (node (r.stateAt invK) i).opSeq = q

/-- Predicate: step `k` mints MWMR write tag `t = (maxSeq' + 1, i)` with value `v` at process `i`
when `i` finishes its `writeQuery` phase on receiving `queryResp`. -/
def MintsMWMRTag {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (k : Nat) (i : Fin n) (v : Val) (t : Tag n) : Prop :=
  ∃ e opId qv qt cfg' toS rep maxSeq,
    r.events.get? k = some (.receive e (.queryResp opId qv qt), cfg') ∧
    e.2 = i ∧
    (node (r.stateAt k) i).stopped = false ∧
    (node (r.stateAt k) i).phase = .writeQuery v toS rep maxSeq ∧
    opId = (node (r.stateAt k) i).opSeq ∧
    n < 2 * (insert e.1 rep).card ∧
    t = (max maxSeq qt.1 + 1, i)

/-- Combined operational query-origin invariant for MWMR ABD at step `k`:
tracks `opSeq` bounds on `query`/`queryResp` and proves that every `writeBroadcast` / `readWriteBack` /
`ready` phase carries a fresh strict majority of query responses generated AFTER the operation's `invoke`! -/
structure MWMROpInv {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (k : Nat) : Prop where
  wireQueryOk : ∀ e : Fin n × Fin n, ∀ m ∈ wire (r.stateAt k) e,
    match m with
    | .query opId =>
      opId ≤ (node (r.stateAt k) e.1).opSeq ∧
      (opId = (node (r.stateAt k) e.1).opSeq →
        (node (r.stateAt k) e.1).phase ≠ .idle ∧
        ∃ invK < k, ∃ inp, InvAt r e.1 opId inp invK)
    | .queryResp opId _ t =>
      opId ≤ (node (r.stateAt k) e.2).opSeq ∧
      (opId = (node (r.stateAt k) e.2).opSeq →
        (node (r.stateAt k) e.2).phase ≠ .idle ∧
        ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r e.2 opId inp invK) ∧ (node (r.stateAt s) e.1).tag = t)
    | _ => True
  outboxQueryOk : ∀ j dst : Fin n, ∀ m ∈ (node (r.stateAt k) j).outbox dst,
    match m with
    | .queryResp opId _ t =>
      opId ≤ (node (r.stateAt k) dst).opSeq ∧
      (opId = (node (r.stateAt k) dst).opSeq →
        (node (r.stateAt k) dst).phase ≠ .idle ∧
        ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r dst opId inp invK) ∧ (node (r.stateAt s) j).tag = t)
    | _ => True
  phaseOk : ∀ i : Fin n,
    match (node (r.stateAt k) i).phase with
    | .idle => True
    | .writeQuery wv _ rep maxSeq =>
      (∃ invK < k, InvAt r i (node (r.stateAt k) i).opSeq (.write wv) invK) ∧
      (∀ j ∈ rep, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
        (node (r.stateAt s) j).tag.1 ≤ maxSeq)
    | .writeBroadcast wv wt _ _ =>
      wt.2 = i ∧ 0 < wt.1 ∧
      (∃ invK < k, InvAt r i (node (r.stateAt k) i).opSeq (.write wv) invK) ∧
      (∃ kM < k, MintsMWMRTag r kM i wv wt ∧ (node (r.stateAt kM) i).opSeq = (node (r.stateAt k) i).opSeq) ∧
      (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
        ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
          (node (r.stateAt s) j).tag.1 < wt.1)
    | .readQuery _ rep _ bt =>
      (∃ invK < k, InvAt r i (node (r.stateAt k) i).opSeq .read invK) ∧
      (∀ j ∈ rep, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
        TagLe (node (r.stateAt s) j).tag bt)
    | .readWriteBack _ bt _ _ =>
      (∃ invK < k, InvAt r i (node (r.stateAt k) i).opSeq .read invK) ∧
      (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
        ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
          TagLe (node (r.stateAt s) j).tag bt)
    | .ready out opTag _ =>
      (out = .ack → opTag.2 = i ∧ 0 < opTag.1 ∧
        (∃ wv invK, invK < k ∧ InvAt r i (node (r.stateAt k) i).opSeq (.write wv) invK ∧
          ∃ kM < k, MintsMWMRTag r kM i wv opTag ∧ (node (r.stateAt kM) i).opSeq = (node (r.stateAt k) i).opSeq) ∧
        (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
          ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
            (node (r.stateAt s) j).tag.1 < opTag.1)) ∧
      (∀ v, out = .value v →
        (∃ invK < k, InvAt r i (node (r.stateAt k) i).opSeq .read invK) ∧
        (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
          ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
            TagLe (node (r.stateAt s) j).tag opTag))

set_option maxHeartbeats 400000 in
/-- **Operational MWMR Query-Origin & Minting Invariant**: holds at every step `k` of `ABDMWMR.network`. -/
theorem abd_mwmr_op_invariant {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) :
    MWMROpInv r k := by
  induction k with
  | zero =>
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState hn v0 := fun i => hExec.1 (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    refine ⟨?_, ?_, ?_⟩
    · intro e m hm; rw [hWire0 e] at hm; cases hm
    · intro j dst m hm; rw [hNode0 j] at hm; simp [initState] at hm
    · intro i; rw [hNode0 i]; simp [initState]
  | succ k ih =>
    have hSeqStep : ∀ i, (node (r.stateAt k) i).opSeq ≤ (node (r.stateAt (k + 1)) i).opSeq :=
      fun i => opSeq_mono hExec (Nat.le_succ k) i
    have hLift : ∀ (e : Fin n × Fin n) (m : MWMRMsg n Val),
        (match m with
        | .query opId =>
          opId ≤ (node (r.stateAt k) e.1).opSeq ∧
          (opId = (node (r.stateAt k) e.1).opSeq →
            (node (r.stateAt k) e.1).phase ≠ .idle ∧ ∃ invK < k, ∃ inp, InvAt r e.1 opId inp invK)
        | .queryResp opId _ t =>
          opId ≤ (node (r.stateAt k) e.2).opSeq ∧
          (opId = (node (r.stateAt k) e.2).opSeq →
            (node (r.stateAt k) e.2).phase ≠ .idle ∧
            ∃ invK s, invK ≤ s ∧ s ≤ k ∧ (∃ inp, InvAt r e.2 opId inp invK) ∧ (node (r.stateAt s) e.1).tag = t)
        | _ => True) →
        (match m with
        | .query opId =>
          opId ≤ (node (r.stateAt (k + 1)) e.1).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.1).opSeq →
            (node (r.stateAt (k + 1)) e.1).phase ≠ .idle ∧ ∃ invK < k + 1, ∃ inp, InvAt r e.1 opId inp invK)
        | .queryResp opId _ t =>
          opId ≤ (node (r.stateAt (k + 1)) e.2).opSeq ∧
          (opId = (node (r.stateAt (k + 1)) e.2).opSeq →
            (node (r.stateAt (k + 1)) e.2).phase ≠ .idle ∧
            ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r e.2 opId inp invK) ∧ (node (r.stateAt s) e.1).tag = t)
        | _ => True) := by
      intro e m hm
      cases m with
      | query opId =>
        refine ⟨le_trans hm.1 (hSeqStep e.1), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
          have := hm.1; have := hSeqStep e.1; omega
        obtain ⟨hNe, invK, hlt, inp, hI⟩ := hm.2 (hEq.trans hSeqEq)
        exact ⟨phase_ne_idle_of_opSeq_eq hExec k e.1 hSeqEq hNe, invK, Nat.lt_succ_of_lt hlt, inp, hI⟩
      | queryResp opId v t =>
        refine ⟨le_trans hm.1 (hSeqStep e.2), fun hEq => ?_⟩
        have hSeqEq : (node (r.stateAt (k + 1)) e.2).opSeq = (node (r.stateAt k) e.2).opSeq := by
          have := hm.1; have := hSeqStep e.2; omega
        obtain ⟨hNe, invK, s, h1, h2, hI, hT⟩ := hm.2 (hEq.trans hSeqEq)
        exact ⟨phase_ne_idle_of_opSeq_eq hExec k e.2 hSeqEq hNe, invK, s, h1, Nat.le_succ_of_le h2, hI, hT⟩
      | _ => trivial
    have hKeepPhase : ∀ i,
        (node (r.stateAt (k + 1)) i).phase = (node (r.stateAt k) i).phase →
        (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq →
        match (node (r.stateAt (k + 1)) i).phase with
        | .idle => True
        | .writeQuery wv _ rep maxSeq =>
          (∃ invK < k + 1, InvAt r i (node (r.stateAt (k + 1)) i).opSeq (.write wv) invK) ∧
          (∀ j ∈ rep, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
            (node (r.stateAt s) j).tag.1 ≤ maxSeq)
        | .writeBroadcast wv wt _ _ =>
          wt.2 = i ∧ 0 < wt.1 ∧
          (∃ invK < k + 1, InvAt r i (node (r.stateAt (k + 1)) i).opSeq (.write wv) invK) ∧
          (∃ kM < k + 1, MintsMWMRTag r kM i wv wt ∧ (node (r.stateAt kM) i).opSeq = (node (r.stateAt (k + 1)) i).opSeq) ∧
          (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
            ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
              (node (r.stateAt s) j).tag.1 < wt.1)
        | .readQuery _ rep _ bt =>
          (∃ invK < k + 1, InvAt r i (node (r.stateAt (k + 1)) i).opSeq .read invK) ∧
          (∀ j ∈ rep, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
            TagLe (node (r.stateAt s) j).tag bt)
        | .readWriteBack _ bt _ _ =>
          (∃ invK < k + 1, InvAt r i (node (r.stateAt (k + 1)) i).opSeq .read invK) ∧
          (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
            ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
              TagLe (node (r.stateAt s) j).tag bt)
        | .ready out opTag _ =>
          (out = .ack → opTag.2 = i ∧ 0 < opTag.1 ∧
            (∃ wv invK, invK < k + 1 ∧ InvAt r i (node (r.stateAt (k + 1)) i).opSeq (.write wv) invK ∧
              ∃ kM < k + 1, MintsMWMRTag r kM i wv opTag ∧ (node (r.stateAt kM) i).opSeq = (node (r.stateAt (k + 1)) i).opSeq) ∧
            (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
              ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
                (node (r.stateAt s) j).tag.1 < opTag.1)) ∧
          (∀ v, out = .value v →
            (∃ invK < k + 1, InvAt r i (node (r.stateAt (k + 1)) i).opSeq .read invK) ∧
            (∃ Q1 : Finset (Fin n), n < 2 * Q1.card ∧
              ∀ j ∈ Q1, ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt (k + 1)) i).opSeq inp invK) ∧
                TagLe (node (r.stateAt s) j).tag opTag)) := by
      intro i hPhEq hSeqEq
      have hP := ih.phaseOk i
      rw [hPhEq, hSeqEq]
      cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
      · trivial
      · obtain ⟨⟨invK, hlt, hI⟩, hRep⟩ := hP
        exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, fun j hj => by
          obtain ⟨iK, s, h1, h2, hI', hT⟩ := hRep j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩
      · obtain ⟨hPid, hPos, ⟨invK, hlt, hI⟩, ⟨kM, hkM, hM, hSM⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hP
        exact ⟨hPid, hPos, ⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, ⟨kM, Nat.lt_succ_of_lt hkM, hM, hSM⟩,
          ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
      · obtain ⟨⟨invK, hlt, hI⟩, hRep⟩ := hP
        exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, fun j hj => by
          obtain ⟨iK, s, h1, h2, hI', hT⟩ := hRep j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩
      · obtain ⟨⟨invK, hlt, hI⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hP
        exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
          ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
      · obtain ⟨hAck, hVal⟩ := hP
        refine ⟨fun hA => ?_, fun v hv => ?_⟩
        · obtain ⟨hPid, hPos, ⟨wv, invK, hlt, hI, kM, hkM, hM, hSM⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hAck hA
          exact ⟨hPid, hPos, ⟨wv, invK, Nat.lt_succ_of_lt hlt, hI, kM, Nat.lt_succ_of_lt hkM, hM, hSM⟩,
            ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
        · obtain ⟨⟨invK, hlt, hI⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hVal v hv
          exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
            ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
    cases hEv : r.events.get? k with
    | none =>
      refine ⟨?_, ?_, ?_⟩
      · intro e m hm; exact hLift e m (ih.wireQueryOk e m (by simpa [Path.stateAt, hEv] using hm))
      · intro j dst m hm
        have hO := ih.outboxQueryOk j dst m (by simpa [Path.stateAt, hEv] using hm)
        cases m with | queryResp opId v t => exact hLift (j, dst) (.queryResp opId v t) hO | _ => trivial
      · intro i; exact hKeepPhase i (by simp [Path.stateAt, hEv]) (by simp [Path.stateAt, hEv])
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      refine ⟨?_, ?_, ?_⟩
      · -- wireQueryOk
        intro e m hm
        have hm' : m ∈ wire cfg' e := by simpa [Path.stateAt, hEv] using hm
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he
            have hW := wire_send_of_exec hExec hEv
            rw [hW, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with hmOld | rfl
            · exact hLift e' m (ih.wireQueryOk e' m hmOld)
            · rcases node_step_of_exec hExec hEv e'.1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                cases m with
                | query opId =>
                  rcases hM with ⟨wv, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    obtain ⟨invK, hlt, hI⟩ := hP.1
                    have hS1 : (node (r.stateAt (k + 1)) e'.1).opSeq = (node (r.stateAt k) e'.1).opSeq := by
                      simp only [Path.stateAt, hEv]; rw [hU]
                    have hPh1 : (node (r.stateAt (k + 1)) e'.1).phase ≠ .idle := by
                      simp only [Path.stateAt, hEv]; rw [hU]; intro h; cases h
                    exact ⟨by rw [hS1, hOpId], fun _ => ⟨hPh1, invK, Nat.lt_succ_of_lt hlt, .write wv, hOpId ▸ hI⟩⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    obtain ⟨invK, hlt, hI⟩ := hP.1
                    have hS1 : (node (r.stateAt (k + 1)) e'.1).opSeq = (node (r.stateAt k) e'.1).opSeq := by
                      simp only [Path.stateAt, hEv]; rw [hU]
                    have hPh1 : (node (r.stateAt (k + 1)) e'.1).phase ≠ .idle := by
                      simp only [Path.stateAt, hEv]; rw [hU]; intro h; cases h
                    exact ⟨by rw [hS1, hOpId], fun _ => ⟨hPh1, invK, Nat.lt_succ_of_lt hlt, .read, hOpId ▸ hI⟩⟩
                | queryResp opId v t =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  exact hLift e' (.queryResp opId v t)
                    (ih.outboxQueryOk e'.1 e'.2 _ (by rw [hOB]; exact List.mem_cons_self))
                | _ => trivial
          · have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => he (by injection h)) (fun _ h => by cases h)
            rw [hW] at hm'; exact hLift e m (ih.wireQueryOk e m hm')
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            exact hLift e' m (ih.wireQueryOk e' m (by rw [hW]; exact List.mem_cons_of_mem _ hm'))
          · have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => he (by injection h))
            rw [hW] at hm'; exact hLift e m (ih.wireQueryOk e m hm')
        | _ =>
          have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [hW] at hm'; exact hLift e m (ih.wireQueryOk e m hm')
      · -- outboxQueryOk
        intro j dst m hm
        have hm' : m ∈ (node cfg' j).outbox dst := by simpa [Path.stateAt, hEv] using hm
        have hOld : ∀ m ∈ (node (r.stateAt k) j).outbox dst,
            match m with
            | .queryResp opId _ t =>
              opId ≤ (node (r.stateAt (k + 1)) dst).opSeq ∧
              (opId = (node (r.stateAt (k + 1)) dst).opSeq →
                (node (r.stateAt (k + 1)) dst).phase ≠ .idle ∧
                ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r dst opId inp invK) ∧ (node (r.stateAt s) j).tag = t)
            | _ => True := by
          intro m' hmOld
          have hO := ih.outboxQueryOk j dst m' hmOld
          cases m' with | queryResp opId v t => exact hLift (j, dst) (.queryResp opId v t) hO | _ => trivial
        rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq] at hm'; exact hOld m hm'
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> (simp only [hStop, hPh] at hU; rw [hU] at hm'; exact hOld m hm')
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact hOld m hm')
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact hOld m hm')
            | queryResp _ _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · rw [hd, Function.update_self] at hm'
                exact hOld m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
            | writeAck _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · rw [hd, Function.update_self] at hm'
                exact hOld m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
          | receive e mr =>
            obtain ⟨hDst, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query opId =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m (by rw [hd]; exact hmOld)
                  · have hWire := wire_recv_of_exec hExec hEv
                    have hWQ := ih.wireQueryOk e (.query opId) (by rw [hWire]; exact List.mem_cons_self)
                    have hSeqDst : (node (r.stateAt (k + 1)) e.1).opSeq = (node (r.stateAt k) e.1).opSeq := by
                      rcases opSeq_step hExec k e.1 with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
                      · exact hEq
                      · rw [hEv] at hEvR; cases hEvR
                    rw [hd]
                    refine ⟨hSeqDst ▸ hWQ.1, fun hEq => ?_⟩
                    obtain ⟨hNe, invK, hlt, inp, hI⟩ := hWQ.2 (hEq.trans hSeqDst)
                    exact ⟨phase_ne_idle_of_opSeq_eq hExec k e.1 hSeqDst hNe,
                      invK, k, Nat.le_of_lt hlt, Nat.le_succ k, ⟨inp, hI⟩, rfl⟩
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | writeMsg _ _ _ =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m (by rw [hd]; exact hmOld)
                  · trivial
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | queryResp _ _ _ | writeAck _ _ =>
                cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU] at hm'; exact hOld m hm') | (split_ifs at hU <;> (rw [hU] at hm'; exact hOld m hm'))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm'; exact hOld m hm'
      · -- phaseOk
        intro i
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hEq]) (by simp only [Path.stateAt, hEv]; rw [hEq])
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · -- read from idle
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
              exact ⟨⟨k, Nat.lt_succ_self k, ⟨cfg', hEv⟩, rfl⟩, fun _ hj => by cases hj⟩
            · -- write from idle
              simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
              exact ⟨⟨k, Nat.lt_succ_self k, ⟨cfg', hEv⟩, rfl⟩, fun _ hj => by cases hj⟩
            all_goals exact hKeepPhase u (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; simp only [Path.stateAt, hEv]; rw [hU]; trivial
          | stop _ => obtain ⟨_, hU⟩ := hSt; exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ =>
              rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨⟨invK, hlt, hI⟩, hRep⟩ := hP
                exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, fun j hj => by
                  obtain ⟨iK, s, h1, h2, hI', hT⟩ := hRep j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨⟨invK, hlt, hI⟩, hRep⟩ := hP
                exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, fun j hj => by
                  obtain ⟨iK, s, h1, h2, hI', hT⟩ := hRep j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨hPid, hPos, ⟨invK, hlt, hI⟩, ⟨kM, hkM, hMint, hSM⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hP
                exact ⟨hPid, hPos, ⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, ⟨kM, Nat.lt_succ_of_lt hkM, hMint, hSM⟩,
                  ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                obtain ⟨⟨invK, hlt, hI⟩, ⟨Q1, hMaj, hQ1⟩⟩ := hP
                exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
                  ⟨Q1, hMaj, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
            | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
          | receive e m =>
            obtain ⟨hDst, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
              | queryResp opId qv qt =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · -- writeQuery
                  rename_i wv toS rep maxSeq
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    have hWire := wire_recv_of_exec hExec hEv
                    have hWQR := ih.wireQueryOk e (.queryResp opId qv qt) (by rw [hWire]; exact List.mem_cons_self)
                    obtain ⟨_, invK0, s0, h10, h20, hI0, hT0⟩ := hWQR.2 (by rw [hDst]; exact hEqId)
                    have hAllRep : ∀ j ∈ insert e.1 rep,
                        ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
                          (node (r.stateAt s) j).tag.1 ≤ max maxSeq qt.1 := by
                      intro j hj
                      rcases Finset.mem_insert.mp hj with rfl | hjOld
                      · refine ⟨invK0, s0, h10, Nat.le_succ_of_le h20, ?_, ?_⟩
                        · rw [hDst, hEqId] at hI0; exact hI0
                        · rw [hT0]; exact le_max_right _ _
                      · obtain ⟨iK, s, h1, h2, hI', hT⟩ := hP.2 j hjOld
                        exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', le_trans hT (le_max_left _ _)⟩
                    by_cases hMaj : n < 2 * (insert e.1 rep).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨invK, hlt, hI⟩ := hP.1
                      have hMint : MintsMWMRTag r k i wv (max maxSeq qt.1 + 1, i) :=
                        ⟨e, opId, qv, qt, cfg', toS, rep, maxSeq, hEv, hDst, hStop, hPh, hEqId, hMaj, rfl⟩
                      exact ⟨rfl, Nat.succ_pos _, ⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
                        ⟨k, Nat.lt_succ_self k, hMint, rfl⟩,
                        ⟨insert e.1 rep, hMaj, fun j hj => by
                          obtain ⟨iK, s, h1, h2, hI', hT⟩ := hAllRep j hj
                          exact ⟨iK, s, h1, h2, hI', Nat.lt_succ_of_le hT⟩⟩⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨invK, hlt, hI⟩ := hP.1
                      exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, hAllRep⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · -- readQuery
                  rename_i toS rep bv bt
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    have hWire := wire_recv_of_exec hExec hEv
                    have hWQR := ih.wireQueryOk e (.queryResp opId qv qt) (by rw [hWire]; exact List.mem_cons_self)
                    obtain ⟨_, invK0, s0, h10, h20, hI0, hT0⟩ := hWQR.2 (by rw [hDst]; exact hEqId)
                    let newBt := if tagLtBool bt qt = true then qt else bt
                    have hAllRep : ∀ j ∈ insert e.1 rep,
                        ∃ invK s, invK ≤ s ∧ s ≤ k + 1 ∧ (∃ inp, InvAt r i (node (r.stateAt k) i).opSeq inp invK) ∧
                          TagLe (node (r.stateAt s) j).tag newBt := by
                      intro j hj
                      rcases Finset.mem_insert.mp hj with rfl | hjOld
                      · refine ⟨invK0, s0, h10, Nat.le_succ_of_le h20, ?_, ?_⟩
                        · rw [hDst, hEqId] at hI0; exact hI0
                        · rw [hT0]; dsimp only [newBt]
                          by_cases hlt : tagLtBool bt qt = true
                          · simp only [hlt, ↓reduceIte]; exact tagLe_refl _
                          · simp only [hlt, Bool.false_eq_true, ↓reduceIte]
                            exact tagLe_of_not_tagLt (fun h => hlt ((tagLtBool_eq_true_iff _ _).mpr h))
                      · obtain ⟨iK, s, h1, h2, hI', hT⟩ := hP.2 j hjOld
                        refine ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', ?_⟩
                        dsimp only [newBt]
                        by_cases hlt : tagLtBool bt qt = true
                        · simp only [hlt, ↓reduceIte]
                          exact tagLe_trans hT (Or.inl ((tagLtBool_eq_true_iff _ _).mp hlt))
                        · simp only [hlt, Bool.false_eq_true, ↓reduceIte]; exact hT
                    by_cases hMaj : n < 2 * (insert e.1 rep).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨invK, hlt, hI⟩ := hP.1
                      exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, ⟨insert e.1 rep, hMaj, hAllRep⟩⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨invK, hlt, hI⟩ := hP.1
                      exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, hAllRep⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
              | writeAck opId wt =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · -- writeBroadcast
                  rename_i wv t toS ack
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = t
                  · simp only [hEqId] at hU
                    by_cases hMaj : n < 2 * (insert e.1 ack).card
                    · simp only [hMaj] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨hPid, hPos, ⟨invK, hlt, hI⟩, ⟨kM, hkM, hMint, hSM⟩, ⟨Q1, hMaj1, hQ1⟩⟩ := hP
                      refine ⟨fun _ => ⟨hPid, hPos, ⟨wv, invK, Nat.lt_succ_of_lt hlt, hI, kM, Nat.lt_succ_of_lt hkM, hMint, hSM⟩,
                        ⟨Q1, hMaj1, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩,
                        fun _ hv => by cases hv⟩
                    · simp only [hMaj] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨hPid, hPos, ⟨invK, hlt, hI⟩, ⟨kM, hkM, hMint, hSM⟩, ⟨Q1, hMaj1, hQ1⟩⟩ := hP
                      exact ⟨hPid, hPos, ⟨invK, Nat.lt_succ_of_lt hlt, hI⟩, ⟨kM, Nat.lt_succ_of_lt hkM, hMint, hSM⟩,
                        ⟨Q1, hMaj1, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
                  · simp only [hEqId] at hU
                    exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
                · -- readWriteBack
                  rename_i bv bt toS ack
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = bt
                  · simp only [hEqId] at hU
                    by_cases hMaj : n < 2 * (insert e.1 ack).card
                    · simp only [hMaj] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨⟨invK, hlt, hI⟩, ⟨Q1, hMaj1, hQ1⟩⟩ := hP
                      refine ⟨(fun hA => by cases hA), fun _ _ =>
                        ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
                         ⟨Q1, hMaj1, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩⟩
                    · simp only [hMaj] at hU
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      obtain ⟨⟨invK, hlt, hI⟩, ⟨Q1, hMaj1, hQ1⟩⟩ := hP
                      exact ⟨⟨invK, Nat.lt_succ_of_lt hlt, hI⟩,
                        ⟨Q1, hMaj1, fun j hj => by obtain ⟨iK, s, h1, h2, hI', hT⟩ := hQ1 j hj; exact ⟨iK, s, h1, Nat.le_succ_of_le h2, hI', hT⟩⟩⟩
                  · simp only [hEqId] at hU
                    exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])
            · simp only [hStop, ↓reduceIte] at hU
              exact hKeepPhase i (by simp only [Path.stateAt, hEv]; rw [hU]) (by simp only [Path.stateAt, hEv]; rw [hU])


/-! ## §3. Global Write-Tag Uniqueness & Whole-Path Tag-to-Value Map -/

/-- Helper: once `i` enters `.writeBroadcast v t` at step `k1`, at every step `m ≥ k1` either
`i` is still in the same operation (`opSeq` unchanged, phase `.writeBroadcast v t` or `.ready .ack t`)
OR `i` already completed `.ready .ack t Q1` and incremented `opSeq` at some `kR < m`! -/
private lemma wb_until_ready_respond {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k1 : Nat} {i : Fin n} {v : Val} {t : Tag n} {toS ack : Finset (Fin n)}
    (hWB1 : (node (r.stateAt k1) i).phase = .writeBroadcast v t toS ack) :
    ∀ m ≥ k1,
      ((node (r.stateAt m) i).opSeq = (node (r.stateAt k1) i).opSeq ∧
        ((∃ toS' ack', (node (r.stateAt m) i).phase = .writeBroadcast v t toS' ack') ∨
         (∃ Q1, (node (r.stateAt m) i).phase = .ready .ack t Q1))) ∨
      (∃ kR < m, k1 ≤ kR ∧ ∃ Q1, (node (r.stateAt kR) i).phase = .ready .ack t Q1 ∧
        (node (r.stateAt (kR + 1)) i).opSeq = (node (r.stateAt kR) i).opSeq + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, Or.inl ⟨toS, ack, hWB1⟩⟩
  | succ m hm ih =>
    rcases ih with ⟨hSeqM, hPhM⟩ | ⟨kR, hlt, hge, Q1, hR, hInc⟩
    · cases hEv : r.events.get? m with
      | none => left; simpa [Path.stateAt, hEv] using ⟨hSeqM, hPhM⟩
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · left; simp only [Path.stateAt, hEv]; rw [hEq]; exact ⟨hSeqM, hPhM⟩
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt m) u).stopped <;>
              cases inp
            all_goals
              rcases hPhM with ⟨toS', ack', hPh⟩ | ⟨Q1, hPh⟩
              · simp only [hStop, hPh] at hU
                left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inl ⟨toS', ack', hPh⟩⟩
              · simp only [hStop, hPh] at hU
                left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inr ⟨Q1, hPh⟩⟩
          | respond u out =>
            obtain ⟨rfl, _, t', Q1, hPh, hU⟩ := hSt
            rcases hPhM with ⟨_, _, hW⟩ | ⟨Q1', hR⟩
            · rw [hW] at hPh; cases hPh
            · rw [hR] at hPh; injection hPh with hO hT hQ; subst hO hT; subst Q1'
              right; exact ⟨m, Nat.lt_succ_self m, hm, Q1, hR, by simp only [Path.stateAt, hEv]; rw [hU]⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, hPhM⟩
          | internal _ e => exact Empty.elim e
          | send _ ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ =>
              rcases hM with ⟨_, _, _, _, hPh, _, _, _⟩ | ⟨_, _, _, _, hPh, _, _, _⟩ <;>
                (rcases hPhM with ⟨_, _, hW⟩ | ⟨_, hR⟩ <;> ((first | rw [hW] at hPh | rw [hR] at hPh); cases hPh))
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
              · rcases hPhM with ⟨_, _, hW⟩ | ⟨_, hR⟩
                · rw [hW] at hPh; injection hPh with hv ht _ _; subst hv ht
                  left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inl ⟨_, _, rfl⟩⟩
                · rw [hR] at hPh; cases hPh
              · rcases hPhM with ⟨_, _, hW⟩ | ⟨_, hR⟩ <;> ((first | rw [hW] at hPh | rw [hR] at hPh); cases hPh)
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, hPhM⟩
            | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, hPhM⟩
          | receive e mr =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt m) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, hPhM⟩
              | queryResp _ _ _ =>
                rcases hPhM with ⟨toS', ack', hW⟩ | ⟨Q1, hR⟩
                · simp only [hW] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inl ⟨toS', ack', hW⟩⟩
                · simp only [hR] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inr ⟨Q1, hR⟩⟩
              | writeAck opId wt =>
                rcases hPhM with ⟨toS', ack', hW⟩ | ⟨Q1, hR⟩
                · simp only [hW] at hU
                  split_ifs at hU
                  · left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inr ⟨_, rfl⟩⟩
                  · left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inl ⟨_, _, rfl⟩⟩
                  · left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inl ⟨toS', ack', hW⟩⟩
                · simp only [hR] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, Or.inr ⟨Q1, hR⟩⟩
            · simp only [hStop, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact ⟨hSeqM, hPhM⟩
    · right; exact ⟨kR, Nat.lt_succ_of_lt hlt, hge, Q1, hR, hInc⟩

/-- **Global MWMR Write-Tag Uniqueness**: every lexicographic tag `t : Tag n` is minted by at most
one step in an execution of `ABDMWMR.network hn v0` (distinct writers have distinct `pid = t.2`;
two writes by the same writer `i` are separated by `.ready .ack t Q1`, so `abd_mwmr_quorum_propagation`
forces the later write's sequence number to be strictly greater than `t.1`). -/
theorem mintsMWMRTag_unique {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k1 k2 : Nat} {i1 i2 : Fin n} {v1 v2 : Val} {t : Tag n}
    (h1 : MintsMWMRTag r k1 i1 v1 t) (h2 : MintsMWMRTag r k2 i2 v2 t) :
    k1 = k2 ∧ i1 = i2 ∧ v1 = v2 := by
  have hPid1 : t.2 = i1 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := h1; rw [hT]
  have hPid2 : t.2 = i2 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := h2; rw [hT]
  have hiEq : i1 = i2 := hPid1.symm.trans hPid2
  subst hiEq
  have hNoLt : ∀ {a b : Nat} {va vb : Val},
      MintsMWMRTag r a i1 va t → MintsMWMRTag r b i1 vb t → a < b → False := by
    intro a b va vb hA hB hlt
    obtain ⟨eA, opIdA, qvA, qtA, cfgA, toSA, repA, msA, hEvA, hDstA, hStopA, hPhA, hEqIdA, hMajA, hTA⟩ := hA
    obtain ⟨eB, opIdB, qvB, qtB, cfgB, toSB, repB, msB, hEvB, hDstB, hStopB, hPhB, hEqIdB, hMajB, hTB⟩ := hB
    -- At `a + 1`, `i1` is in `.writeBroadcast va t Finset.univ ∅`
    have hWB : (node (r.stateAt (a + 1)) i1).phase = .writeBroadcast va t Finset.univ ∅ := by
      simp only [Path.stateAt, hEvA]
      rcases node_step_of_exec hExec hEvA i1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstA] at hAbs
      · obtain ⟨_, hU⟩ := hSt
        simp only [hStopA, Bool.false_eq_true, ↓reduceIte, hPhA, hEqIdA, hMajA] at hU
        rw [hU, hTA]
    have hBetween := wb_until_ready_respond hExec hWB b (Nat.succ_le_of_lt hlt)
    rcases hBetween with ⟨_, ⟨_, _, hW⟩ | ⟨_, hR⟩⟩ | ⟨kR, hkRlt, hkRge, Q1, hReady, hInc⟩
    · rw [hPhB] at hW; cases hW
    · rw [hPhB] at hR; cases hR
    · -- At `b + 1`, `i1` is in `.writeBroadcast vb t`, so `abd_mwmr_op_invariant` gives fresh majority `Q2` with `tag.1 < t.1`
      have hWBB : (node (r.stateAt (b + 1)) i1).phase = .writeBroadcast vb t Finset.univ ∅ := by
        simp only [Path.stateAt, hEvB]
        rcases node_step_of_exec hExec hEvB i1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstB] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hStopB, Bool.false_eq_true, ↓reduceIte, hPhB, hEqIdB, hMajB] at hU
          rw [hU, hTB]
      have hSeqB1 : (node (r.stateAt (b + 1)) i1).opSeq = (node (r.stateAt b) i1).opSeq := by
        rcases opSeq_step hExec b i1 with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
        · exact hEq
        · rw [hEvB] at hEvR; cases hEvR
      have hOpB := (abd_mwmr_op_invariant hExec (b + 1)).phaseOk i1
      rw [hWBB] at hOpB
      obtain ⟨_, _, _, _, Q2, hMaj2, hQ2⟩ := hOpB
      -- Every `j ∈ Q2` was sampled at some `s ≥ invK`, where `opSeq invK = opSeq b ≥ opSeq (kR + 1) > opSeq kR`, so `kR < invK ≤ s`!
      have hSeqGt : (node (r.stateAt kR) i1).opSeq < (node (r.stateAt b) i1).opSeq := by
        have hM := opSeq_mono hExec (Nat.succ_le_of_lt hkRlt) i1
        rw [Nat.succ_eq_add_one] at hM; omega
      -- Use `abd_mwmr_quorum_propagation` at `kR` for `Q2`? Wait: each `j ∈ Q2` has its own `s_j > kR`!
      -- Even better: `abd_mwmr_quorum_invariant` at `kR` gives `n < 2 * Q1.card ∧ ∀ j ∈ Q1, TagLe t (node (r.stateAt kR) j).tag`,
      -- so intersect `Q1` and `Q2` via `majority_inter_nonempty`!
      have hQI := (abd_mwmr_quorum_invariant hExec kR).phaseAck i1
      rw [hReady] at hQI
      have hInter : ∃ j : Fin n, j ∈ Q1 ∧ j ∈ Q2 := by
        by_contra hDisj
        push Not at hDisj
        have hDisj' : Disjoint Q1 Q2 := Finset.disjoint_left.mpr hDisj
        have hCard := Finset.card_union_of_disjoint hDisj'
        have hLe : (Q1 ∪ Q2).card ≤ n := by
          have := Finset.card_le_univ (Q1 ∪ Q2); simpa using this
        omega
      obtain ⟨j, hj1, hj2⟩ := hInter
      obtain ⟨invK, s, hInvLeS, _, ⟨inp, _, hSeqInv⟩, hTagLt⟩ := hQ2 j hj2
      have hkRLtInv : kR < invK := by
        by_contra hGe
        have hM := opSeq_mono hExec (Nat.le_of_not_lt hGe) i1
        omega
      have hMonoJ := abd_mwmr_tag_monotone hExec (Nat.le_of_lt (lt_of_lt_of_le hkRLtInv hInvLeS)) j
      have hLeT : TagLe t (node (r.stateAt s) j).tag := tagLe_trans (hQI.2 j hj1) hMonoJ
      have hSeqLe : t.1 ≤ (node (r.stateAt s) j).tag.1 := by
        rcases hLeT with (hlt' | ⟨heq', _⟩) | rfl <;> omega
      omega
  have hkEq : k1 = k2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hNoLt h1 h2 hlt
    · exact hNoLt h2 h1 hgt
  subst hkEq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPh1, _, _, _⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPh2, _, _, _⟩ := h2
  rw [hPh1] at hPh2
  injection hPh2 with hv _ _ _
  exact ⟨rfl, rfl, hv⟩

/-- Execution-wide canonical MWMR tag-to-value map: maps `t` to `v` if some step of `r` mints `t`
with value `v`, and to `v0` otherwise. -/
noncomputable def execMWValOfTag {n : Nat} {Val : Type} (v0 : Val)
    (r : Path (MWConfig n Val) (MWAct n Val)) (t : Tag n) : Val :=
  open Classical in
  if h : ∃ k i v, MintsMWMRTag r k i v t then
    Classical.choose (Classical.choose_spec (Classical.choose_spec h))
  else
    v0

lemma execMWValOfTag_zero {n : Nat} {Val : Type} (v0 : Val)
    (r : Path (MWConfig n Val) (MWAct n Val)) {t : Tag n} (h0 : t.1 = 0) :
    execMWValOfTag v0 r t = v0 := by
  classical
  unfold execMWValOfTag
  split_ifs with h
  · obtain ⟨k, i, v, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := h
    rw [hT] at h0; simp at h0
  · rfl

lemma execMWValOfTag_of_mints {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {i : Fin n} {v : Val} {t : Tag n}
    (hM : MintsMWMRTag r k i v t) :
    execMWValOfTag v0 r t = v := by
  classical
  have hEx : ∃ k' i' v', MintsMWMRTag r k' i' v' t := ⟨k, i, v, hM⟩
  unfold execMWValOfTag
  simp only [hEx, ↓reduceDIte]
  have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hEx))
  exact (mintsMWMRTag_unique hExec hSpec hM).2.2

/-- A tag-value pair `(v, t)` at step `k` is valid w.r.t. execution `r` iff `v = execMWValOfTag v0 r t`
and whenever `0 < t.1`, `t` was already minted at some earlier step `kM < k`. -/
def ValidMWTagVal {n : Nat} {Val : Type} (v0 : Val)
    (r : Path (MWConfig n Val) (MWAct n Val)) (k : Nat) (v : Val) (t : Tag n) : Prop :=
  v = execMWValOfTag v0 r t ∧ (0 < t.1 → ∃ kM < k, ∃ i, MintsMWMRTag r kM i v t)

private lemma validMWTagVal_mono {n : Nat} {Val : Type} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)} {k k' : Nat} (hle : k ≤ k') {v : Val} {t : Tag n}
    (h : ValidMWTagVal v0 r k v t) : ValidMWTagVal v0 r k' v t :=
  ⟨h.1, fun hPos => by obtain ⟨kM, hlt, i, hM⟩ := h.2 hPos; exact ⟨kM, lt_of_lt_of_le hlt hle, i, hM⟩⟩

/-- Whole-path MWMR tag-value map invariant at step `k`. -/
structure MWValMapInv {n : Nat} {Val : Type} (v0 : Val)
    (r : Path (MWConfig n Val) (MWAct n Val)) (k : Nat) : Prop where
  replicaOk : ∀ j : Fin n, ValidMWTagVal v0 r k (node (r.stateAt k) j).val (node (r.stateAt k) j).tag
  phaseOk : ∀ i : Fin n,
    match (node (r.stateAt k) i).phase with
    | .writeBroadcast wv wt _ _ => ValidMWTagVal v0 r k wv wt
    | .readQuery _ _ bv bt => ValidMWTagVal v0 r k bv bt
    | .readWriteBack bv bt _ _ => ValidMWTagVal v0 r k bv bt
    | .ready out opTag _ => ∀ v, out = .value v → ValidMWTagVal v0 r k v opTag
    | _ => True
  outboxOk : ∀ j dst : Fin n, ∀ m ∈ (node (r.stateAt k) j).outbox dst,
    match m with
    | .queryResp _ v t => ValidMWTagVal v0 r k v t
    | .writeMsg _ v t => ValidMWTagVal v0 r k v t
    | _ => True
  wireOk : ∀ e : Fin n × Fin n, ∀ m ∈ wire (r.stateAt k) e,
    match m with
    | .queryResp _ v t => ValidMWTagVal v0 r k v t
    | .writeMsg _ v t => ValidMWTagVal v0 r k v t
    | _ => True

set_option maxHeartbeats 400000 in
/-- **Whole-Path MWMR Tag-Value Map Theorem**:
A SINGLE execution-wide function `execMWValOfTag v0 r : Tag n → Val` satisfies `MWValMapInv v0 r k`
at EVERY step `k` of `ABDMWMR.network hn v0` (including all replicas, phases, outboxes, and wires). -/
theorem abd_mwmr_global_valMap {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) :
    ∀ k : Nat, MWValMapInv v0 r k := by
  intro k
  induction k with
  | zero =>
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState hn v0 := fun i => hExec.1 (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j; rw [hNode0 j]; exact ⟨(execMWValOfTag_zero v0 r rfl).symm, fun h => by simp [initState, initTag] at h⟩
    · intro i; rw [hNode0 i]; simp [initState]
    · intro j dst m hm; rw [hNode0 j] at hm; simp [initState] at hm
    · intro e m hm; rw [hWire0 e] at hm; cases hm
  | succ k ih =>
    have hStepMono : ∀ {v t}, ValidMWTagVal v0 r k v t → ValidMWTagVal v0 r (k + 1) v t :=
      fun h => validMWTagVal_mono (Nat.le_succ k) h
    cases hEv : r.events.get? k with
    | none =>
      refine ⟨fun j => by simpa [Path.stateAt, hEv] using hStepMono (ih.replicaOk j),
        fun i => ?_, fun j dst m hm => ?_, fun e m hm => ?_⟩
      · have hP := ih.phaseOk i; simp only [Path.stateAt, hEv]
        cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
        · trivial
        · trivial
        · exact hStepMono hP
        · exact hStepMono hP
        · exact hStepMono hP
        · exact fun v hv => hStepMono (hP v hv)
      · have hO := ih.outboxOk j dst m (by simpa [Path.stateAt, hEv] using hm)
        cases m with | queryResp _ _ _ => exact hStepMono hO | writeMsg _ _ _ => exact hStepMono hO | _ => trivial
      · have hW := ih.wireOk e m (by simpa [Path.stateAt, hEv] using hm)
        cases m with | queryResp _ _ _ => exact hStepMono hW | writeMsg _ _ _ => exact hStepMono hW | _ => trivial
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · -- replicaOk
        intro j
        simp only [Path.stateAt, hEv]
        rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq]; exact hStepMono (ih.replicaOk j)
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> (simp only [hStop, hPh] at hU; rw [hU]; exact hStepMono (ih.replicaOk u))
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; exact hStepMono (ih.replicaOk j)
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hStepMono (ih.replicaOk j)
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU]; exact hStepMono (ih.replicaOk j))
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU]; exact hStepMono (ih.replicaOk j))
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hStepMono (ih.replicaOk j)
            | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hStepMono (ih.replicaOk j)
          | receive e m =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ => rw [hU]; exact hStepMono (ih.replicaOk j)
              | writeMsg opId v t =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMsg := ih.wireOk e (.writeMsg opId v t) (by rw [hWire]; exact List.mem_cons_self)
                rw [hU]; dsimp only
                split_ifs
                · exact hStepMono hMsg
                · exact hStepMono (ih.replicaOk j)
              | queryResp _ _ _ | writeAck _ _ =>
                cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU]; exact hStepMono (ih.replicaOk j)) | (split_ifs at hU <;> (rw [hU]; exact hStepMono (ih.replicaOk j)))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU]; exact hStepMono (ih.replicaOk j)
      · -- phaseOk
        intro i
        have hKeep : (node cfg' i).phase = (node (r.stateAt k) i).phase →
            match (node cfg' i).phase with
            | .writeBroadcast wv wt _ _ => ValidMWTagVal v0 r (k + 1) wv wt
            | .readQuery _ _ bv bt => ValidMWTagVal v0 r (k + 1) bv bt
            | .readWriteBack bv bt _ _ => ValidMWTagVal v0 r (k + 1) bv bt
            | .ready out opTag _ => ∀ v, out = .value v → ValidMWTagVal v0 r (k + 1) v opTag
            | _ => True := by
          intro hEq
          have hP := ih.phaseOk i; rw [hEq]
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
          · trivial
          · trivial
          · exact hStepMono hP
          · exact hStepMono hP
          · exact hStepMono hP
          · exact fun v hv => hStepMono (hP v hv)
        simp only [Path.stateAt, hEv]
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · exact hKeep (by rw [hEq])
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · rw [hU]; exact ⟨(execMWValOfTag_zero v0 r rfl).symm, fun h => by simp [initTag] at h⟩
            · rw [hU]; trivial
            all_goals exact hKeep (by rw [hU])
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; trivial
          | stop _ => obtain ⟨_, hU⟩ := hSt; exact hKeep (by rw [hU])
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ =>
              rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩
              · rw [hU]; trivial
              · have hP := ih.phaseOk i; rw [hPh] at hP; rw [hU]; exact hStepMono hP
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
                (have hP := ih.phaseOk i; rw [hPh] at hP; rw [hU]; exact hStepMono hP)
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeep (by rw [hU])
            | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeep (by rw [hU])
          | receive e m =>
            obtain ⟨hDst, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => exact hKeep (by rw [hU])
              | queryResp opId qv qt =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMsg := ih.wireOk e (.queryResp opId qv qt) (by rw [hWire]; exact List.mem_cons_self)
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeep (by rw [hU])
                · rename_i wv toS rep maxSeq
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 rep).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      have hMint : MintsMWMRTag r k i wv (max maxSeq qt.1 + 1, i) :=
                        ⟨e, opId, qv, qt, cfg', toS, rep, maxSeq, hEv, hDst, hStop, hPh, hEqId, hMaj, rfl⟩
                      exact ⟨(execMWValOfTag_of_mints hExec hMint).symm, fun _ => ⟨k, Nat.lt_succ_self k, i, hMint⟩⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hEqId, ↓reduceIte] at hU; exact hKeep (by rw [hU])
                · rename_i toS rep bv bt
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    split_ifs at hU <;>
                      (rw [hU]; dsimp only; first | exact hStepMono hMsg | exact hStepMono hP)
                  · simp only [hEqId, ↓reduceIte] at hU; exact hKeep (by rw [hU])
              | writeAck opId wt =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try exact hKeep (by rw [hU])
                · rename_i wv t toS ack
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  split_ifs at hU
                  · rw [hU]; intro _ hv; cases hv
                  · rw [hU]; exact hStepMono hP
                  · exact hKeep (by rw [hU])
                · rename_i bv bt toS ack
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  split_ifs at hU
                  · rw [hU]; intro v hv; cases hv; exact hStepMono hP
                  · rw [hU]; exact hStepMono hP
                  · exact hKeep (by rw [hU])
            · simp only [hStop, ↓reduceIte] at hU; exact hKeep (by rw [hU])
      · -- outboxOk
        intro j dst m hm
        have hm' : m ∈ (node cfg' j).outbox dst := by simpa [Path.stateAt, hEv] using hm
        have hOld : ∀ m ∈ (node (r.stateAt k) j).outbox dst,
            match m with
            | .queryResp _ v t => ValidMWTagVal v0 r (k + 1) v t
            | .writeMsg _ v t => ValidMWTagVal v0 r (k + 1) v t
            | _ => True := by
          intro m' hmOld
          have hO := ih.outboxOk j dst m' hmOld
          cases m' with | queryResp _ _ _ => exact hStepMono hO | writeMsg _ _ _ => exact hStepMono hO | _ => trivial
        rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq] at hm'; exact hOld m hm'
        · cases a with
          | invoke u inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) u).stopped <;>
              cases hPh : (node (r.stateAt k) u).phase <;>
              cases inp <;> (simp only [hStop, hPh] at hU; rw [hU] at hm'; exact hOld m hm')
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm'; exact hOld m hm'
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact hOld m hm')
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact hOld m hm')
            | queryResp _ _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM; rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · rw [hd, Function.update_self] at hm'; exact hOld m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
            | writeAck _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM; rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.2
              · rw [hd, Function.update_self] at hm'; exact hOld m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
              · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
          | receive e mr =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query _ =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m (by rw [hd]; exact hmOld)
                  · exact hStepMono (ih.replicaOk j)
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | writeMsg _ _ _ =>
                rw [hU] at hm'; dsimp only at hm'
                by_cases hd : dst = e.1
                · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                  rcases hm' with hmOld | rfl
                  · exact hOld m (by rw [hd]; exact hmOld)
                  · trivial
                · simp only [Function.update_of_ne hd] at hm'; exact hOld m hm'
              | queryResp _ _ _ | writeAck _ _ =>
                cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU] at hm'; exact hOld m hm') | (split_ifs at hU <;> (rw [hU] at hm'; exact hOld m hm'))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm'; exact hOld m hm'
      · -- wireOk
        intro e m hm
        have hm' : m ∈ wire cfg' e := by simpa [Path.stateAt, hEv] using hm
        have hOld : ∀ m ∈ wire (r.stateAt k) e,
            match m with
            | .queryResp _ v t => ValidMWTagVal v0 r (k + 1) v t
            | .writeMsg _ v t => ValidMWTagVal v0 r (k + 1) v t
            | _ => True := by
          intro m' hmOld
          have hW := ih.wireOk e m' hmOld
          cases m' with | queryResp _ _ _ => exact hStepMono hW | writeMsg _ _ _ => exact hStepMono hW | _ => trivial
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he
            have hW := wire_send_of_exec hExec hEv
            rw [hW, List.mem_append, List.mem_singleton] at hm'
            rcases hm' with hmOld | rfl
            · exact hOld m hmOld
            · rcases node_step_of_exec hExec hEv e'.1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                cases m with
                | query _ => trivial
                | writeAck _ _ => trivial
                | writeMsg _ v t =>
                  rcases hM with ⟨_, _, hPh, _, _, _⟩ | ⟨_, _, hPh, _, _, _⟩ <;>
                    (have hP := ih.phaseOk e'.1; rw [hPh] at hP; exact hStepMono hP)
                | queryResp opId v t =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  exact hStepMono (ih.outboxOk e'.1 e'.2 _ (by rw [hOB]; exact List.mem_cons_self))
          · have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => he (by injection h)) (fun _ h => by cases h)
            rw [hW] at hm'; exact hOld m hm'
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            exact hOld m (by rw [hW]; exact List.mem_cons_of_mem _ hm')
          · have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => he (by injection h))
            rw [hW] at hm'; exact hOld m hm'
        | _ =>
          have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [hW] at hm'; exact hOld m hm'

/-- **MWMR Value-Uniqueness & Quorum-Witness Export**:
Whenever a read reaches `.ready (.value v) opTag Q1` at step `k`:
1. `v` equals the unique canonical value `execMWValOfTag v0 r opTag` of `opTag`;
2. At every later step `k' ≥ k` and for every strict majority `Q2`, there exists a witnessing
   replica `j ∈ Q2` with `TagLe opTag (node (r.stateAt k') j).tag` AND whenever
   `(node (r.stateAt k') j).tag = opTag`, `(node (r.stateAt k') j).val = v`! -/
theorem abd_mwmr_ready_value_unique_and_propagates {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k k' : Nat} (hle : k ≤ k') {i : Fin n} {v : Val} {opTag : Tag n} {Q1 Q2 : Finset (Fin n)}
    (hReady : (node (r.stateAt k) i).phase = .ready (.value v) opTag Q1)
    (hMaj2 : n < 2 * Q2.card) :
    v = execMWValOfTag v0 r opTag ∧
    ∃ j ∈ Q2, TagLe opTag (node (r.stateAt k') j).tag ∧
      ((node (r.stateAt k') j).tag = opTag → (node (r.stateAt k') j).val = v) := by
  have hMapK := (abd_mwmr_global_valMap hExec k).phaseOk i
  rw [hReady] at hMapK
  have hvEq : v = execMWValOfTag v0 r opTag := (hMapK v rfl).1
  obtain ⟨j, hjQ2, hLeTag⟩ := abd_mwmr_quorum_propagation hExec hle hReady hMaj2
  have hMapK' := (abd_mwmr_global_valMap hExec k').replicaOk j
  refine ⟨hvEq, j, hjQ2, hLeTag, fun hTagEq => ?_⟩
  rw [hMapK'.1, hTagEq, ← hvEq]


/-! ## §4. End-to-End Unconditional MWMR Atomicity (`abd_mwmr_linearizable`) -/

def histSteps {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) : Nat → List Nat
  | 0 => []
  | k + 1 =>
    histSteps r k ++
      match r.events.get? k with
      | some (.invoke _ _, _) => [k]
      | some (.respond _ _, _) => [k]
      | _ => []

lemma histSteps_length {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat) :
    (histSteps r N).length = (prefixHistory r N).length := by
  induction N with
  | zero => rfl
  | succ k ih =>
    simp only [histSteps, prefixHistory, historyAt, List.length_append, ih]
    cases r.events.get? k with
    | none => rfl
    | some pair => rcases pair with ⟨a, _⟩; cases a <;> rfl

lemma histSteps_lt {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat) :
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
        rcases pair with ⟨a, _⟩; rw [hEv] at hNew
        cases a <;> simp at hNew
        · subst s; exact Nat.lt_succ_self k
        · subst s; exact Nat.lt_succ_self k

lemma histSteps_strictMono {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat) :
    (histSteps r N).Pairwise (· < ·) := by
  induction N with
  | zero => exact .nil
  | succ k ih =>
    simp only [histSteps]
    apply List.pairwise_append.mpr
    refine ⟨ih, ?_, ?_⟩
    · cases r.events.get? k with
      | none => exact .nil
      | some pair => rcases pair with ⟨a, _⟩; cases a <;> simp
    · intro a ha b hb
      have haLt := histSteps_lt r k a ha
      cases hEv : r.events.get? k with
      | none => rw [hEv] at hb; cases hb
      | some pair =>
        rcases pair with ⟨act, _⟩; rw [hEv] at hb
        cases act <;> simp at hb
        · subst hb; exact haLt
        · subst hb; exact haLt

def stepOfIdx {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat)
    (idx : Fin (prefixHistory r N).length) : Nat :=
  (histSteps r N).get (idx.cast (histSteps_length r N).symm)

lemma stepOfIdx_lt {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat)
    (idx : Fin (prefixHistory r N).length) :
    stepOfIdx r N idx < N :=
  histSteps_lt r N _ (List.get_mem _ _)

lemma stepOfIdx_strictMono {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat)
    {i j : Fin (prefixHistory r N).length} (hlt : i < j) :
    stepOfIdx r N i < stepOfIdx r N j := by
  have hPw := List.pairwise_iff_get.mp (histSteps_strictMono r N)
  exact hPw (i.cast (histSteps_length r N).symm) (j.cast (histSteps_length r N).symm) hlt

lemma histEvent_at_stepOfIdx {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (N : Nat) :
    ∀ idx : Fin (prefixHistory r N).length,
      (∀ i inp, (prefixHistory r N).get idx = .invoke i inp →
        ∃ (pi : Fin n) (cfg' : MWConfig n Val),
          pi.val = i.process ∧ (node (r.stateAt (stepOfIdx r N idx)) pi).opSeq = i.id ∧
          r.events.get? (stepOfIdx r N idx) = some (.invoke pi inp, cfg')) ∧
      (∀ i out, (prefixHistory r N).get idx = .respond i out →
        ∃ (pi : Fin n) (cfg' : MWConfig n Val),
          pi.val = i.process ∧ (node (r.stateAt (stepOfIdx r N idx)) pi).opSeq = i.id ∧
          r.events.get? (stepOfIdx r N idx) = some (.respond pi out, cfg')) := by
  induction N with
  | zero => intro idx; exact Fin.elim0 idx
  | succ k ih =>
    intro idx
    by_cases hlt : idx.val < (prefixHistory r k).length
    · have hGet : (prefixHistory r (k + 1)).get idx = (prefixHistory r k).get ⟨idx.val, hlt⟩ := by
        simp only [prefixHistory, List.get_eq_getElem]; exact List.getElem_append_left hlt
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
            rw [List.get_eq_getElem]; simp only [prefixHistory, historyAt]
            rw [List.getElem_append_right hGe]; simp [hEv, hIdxEq]
          have hStep : stepOfIdx r (k + 1) idx = k := by
            simp only [stepOfIdx, histSteps, List.get_eq_getElem]
            rw [List.getElem_append_right (by rw [histSteps_length]; exact hGe)]
            simp [hEv, histSteps_length]
          rw [hGet, hStep]
          exact ⟨(fun _ _ hEq => by cases hEq; exact ⟨pi, cfg', rfl, rfl, hEv⟩), (fun _ _ hEq => by cases hEq)⟩
        | respond pi out =>
          have hIdxEq : idx.val = (prefixHistory r k).length := by
            have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
              simp [prefixHistory, historyAt, hEv]
            omega
          have hGet : (prefixHistory r (k + 1)).get idx =
              .respond ⟨pi.val, (node (r.stateAt k) pi).opSeq⟩ out := by
            rw [List.get_eq_getElem]; simp only [prefixHistory, historyAt]
            rw [List.getElem_append_right hGe]; simp [hEv, hIdxEq]
          have hStep : stepOfIdx r (k + 1) idx = k := by
            simp only [stepOfIdx, histSteps, List.get_eq_getElem]
            rw [List.getElem_append_right (by rw [histSteps_length]; exact hGe)]
            simp [hEv, histSteps_length]
          rw [hGet, hStep]
          exact ⟨(fun _ _ hEq => by cases hEq), (fun _ _ hEq => by cases hEq; exact ⟨pi, cfg', rfl, rfl, hEv⟩)⟩
        | _ =>
          have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length := by
            simp [prefixHistory, historyAt, hEv]
          omega

lemma exists_idx_of_invoke {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) {N k : Nat} (hlt : k < N)
    {pi : Fin n} {inp : RegInput Val} {cfg' : MWConfig n Val}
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
        rw [List.getElem_append_left idx.isLt]; exact hG
    · have hkEq : k = m := by omega
      subst hkEq
      have hLen : (prefixHistory r (k + 1)).length = (prefixHistory r k).length + 1 := by
        simp [prefixHistory, historyAt, hEv]
      let idx : Fin (prefixHistory r (k + 1)).length := ⟨(prefixHistory r k).length, by omega⟩
      refine ⟨idx, ?_, ?_⟩
      · simp only [stepOfIdx, histSteps, idx, List.get_eq_getElem]
        rw [List.getElem_append_right (by rw [histSteps_length]; exact le_refl _)]
        simp [hEv, histSteps_length]
      · rw [List.get_eq_getElem]; simp only [prefixHistory, historyAt, idx]
        rw [List.getElem_append_right (le_refl _)]; simp [hEv]

lemma invoke_opSeq_unique {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    (hWF : MWMRWellFormedClient r)
    {k1 k2 : Nat} {pi : Fin n} {inp1 inp2 : RegInput Val} {cfg1 cfg2 : MWConfig n Val}
    (h1 : r.events.get? k1 = some (.invoke pi inp1, cfg1))
    (h2 : r.events.get? k2 = some (.invoke pi inp2, cfg2))
    (hSeq : (node (r.stateAt k1) pi).opSeq = (node (r.stateAt k2) pi).opSeq) :
    k1 = k2 := by
  have hNonIdle : ∀ k inp cfg',
      r.events.get? k = some (.invoke pi inp, cfg') →
      (node (r.stateAt (k + 1)) pi).phase ≠ .idle ∧
      (node (r.stateAt (k + 1)) pi).opSeq = (node (r.stateAt k) pi).opSeq := by
    intro k inp cfg' hEv
    obtain ⟨hPh, hStop⟩ := hWF k pi inp cfg' hEv
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
    · simp [PointToPoint.role, PointToPoint.control, listener] at hAbs
    · obtain ⟨_, hU⟩ := hSt
      cases inp <;> (simp only [hStop, hPh] at hU; rw [hU]; exact ⟨(by intro h; cases h), rfl⟩)
  have hStayNonIdle : ∀ a b, a + 1 ≤ b →
      (node (r.stateAt (a + 1)) pi).phase ≠ .idle →
      (node (r.stateAt b) pi).opSeq = (node (r.stateAt (a + 1)) pi).opSeq →
      (node (r.stateAt b) pi).phase ≠ .idle := by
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
      exact phase_ne_idle_of_opSeq_eq hExec m pi hSeqStep (ih hSeqM)
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨hNe1, hS1⟩ := hNonIdle k1 inp1 cfg1 h1
    exact hStayNonIdle k1 k2 (Nat.succ_le_of_lt hlt) hNe1 (by omega) (hWF k2 pi inp2 cfg2 h2).1
  · obtain ⟨hNe2, hS2⟩ := hNonIdle k2 inp2 cfg2 h2
    exact hStayNonIdle k2 k1 (Nat.succ_le_of_lt hgt) hNe2 (by omega) (hWF k1 pi inp1 cfg1 h1).1

/-- **End-to-End Unconditional MWMR ABD Atomicity / Linearizability**:
Every completed well-formed execution prefix `prefixHistory r N` of `ABDMWMR.network hn v0`
extracts an `MWMRTagCertificate` directly from `abd_mwmr_quorum_invariant`, `abd_mwmr_op_invariant`,
`mintsMWMRTag_unique`, and `abd_mwmr_global_valMap`, yielding an unconditional
`AtomicHistory.Linearization registerStep v0 (prefixHistory r N) ops`! -/
theorem abd_mwmr_linearizable {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    (hWF : MWMRWellFormedClient r)
    (N : Nat)
    (hSel : ∃ ops : List (Chosen (prefixHistory r N)),
      Selection (prefixHistory r N) ops ∧ AllCompleted (prefixHistory r N)) :
    ∃ ops : List (Chosen (prefixHistory r N)),
      Linearization registerStep v0 (prefixHistory r N) ops := by
  classical
  obtain ⟨ops, hSelection, hComp⟩ := hSel
  have hRespStep : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (opTag : Tag n) (Q : Finset (Fin n)) (cfgR : MWConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output opTag Q := by
    intro idx
    have hValid := hSelection.2.1 (ops.get idx) (List.get_mem _ _)
    have hInvEv := hValid.1
    obtain ⟨rIdx, hObs⟩ := hComp (ops.get idx).invocation (by rw [hInvEv]; rfl)
    cases hResp : (ops.get idx).response with
    | none =>
      have hNone := hValid.2; rw [hResp] at hNone; rw [hInvEv] at hObs
      exact absurd hObs (hNone rIdx)
    | some rIdx' =>
      have hValidR := hValid.2; rw [hResp] at hValidR
      obtain ⟨pi, cfgR, hPi, hSeqR, hEvR⟩ := (histEvent_at_stepOfIdx r N rIdx').2 _ _ hValidR.2
      rcases node_step_of_exec hExec hEvR pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control] at hAbs
      · obtain ⟨_, _, opTag, Q, hPh, _⟩ := hSt
        exact ⟨rIdx', pi, opTag, Q, cfgR, rfl, hPi, hSeqR, hEvR, hPh⟩
  let opTagFn : Fin ops.length → Tag n := fun idx =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
  have hOpTagSpec : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (Q : Finset (Fin n)) (cfgR : MWConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output (opTagFn idx) Q := by
    intro idx
    let rIdx := Classical.choose (hRespStep idx)
    let pi := Classical.choose (Classical.choose_spec (hRespStep idx))
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
    obtain ⟨Q, cfgR, h1, h2, h3, h4, h5⟩ := hSpec
    exact ⟨rIdx, pi, Q, cfgR, h1, h2, h3, h4, h5⟩
  -- Helper: any write op `w` returns `.ack` and has a minting step `kM < respK` for `opTagFn w` with its input value `v`!
  have hWriteInfo : ∀ (w : Fin ops.length) (v : Val), (ops.get w).input = .write v →
      (ops.get w).output = .ack ∧ 0 < (opTagFn w).1 ∧
      ∃ (pi : Fin n) (kM : Nat), MintsMWMRTag r kM pi v (opTagFn w) ∧
        (node (r.stateAt kM) pi).opSeq = (ops.get w).key.id ∧ pi.val = (ops.get w).key.process := by
    intro w v hW
    obtain ⟨rIdx, pi, Q, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
    have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
    obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hW ▸ hValid.1)
    have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm); subst hPiEq
    have hOp := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hOp
    cases hOut : (ops.get w).output with
    | ack =>
      obtain ⟨_, hPos, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, kM, _, hMint, hSeqKM⟩, _⟩ := hOp.1 hOut
      have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
      subst hEqK; rw [hEvM] at hEvI
      have hEqV : wv = v := by
        have hA := congrArg Prod.fst (Option.some.inj hEvI)
        have hI : Input.write wv = Input.write v := by injection hA
        injection hI
      subst hEqV
      exact ⟨rfl, hPos, pi, kM, hMint, hSeqKM.trans hSeqR, hPi⟩
    | value val =>
      obtain ⟨⟨invKR, _, ⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hOp.2 val hOut
      have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
      subst hEqK; rw [hEvRead] at hEvI; cases hEvI
  have hCert : MWMRTagCertificate (n := n) v0 (prefixHistory r N) ops := {
    selection := hSelection
    allCompleted := hComp
    opTag := opTagFn
    writePos := fun w v hW => (hWriteInfo w v hW).2.1
    writeAck := fun w v hW => (hWriteInfo w v hW).1
    writeDistinct := by
      intro w1 w2 v1 v2 hW1 hW2 hTagEq
      obtain ⟨_, _, pi1, kM1, hM1, hSeq1, hPi1⟩ := hWriteInfo w1 v1 hW1
      obtain ⟨_, _, pi2, kM2, hM2, hSeq2, hPi2⟩ := hWriteInfo w2 v2 hW2
      obtain ⟨rfl, rfl, _⟩ := mintsMWMRTag_unique hExec hM1 (hTagEq ▸ hM2)
      have hKeyEq : (ops.get w1).key = (ops.get w2).key := by
        cases hK1 : (ops.get w1).key; cases hK2 : (ops.get w2).key
        simp only [hK1, hK2] at hPi1 hPi2 hSeq1 hSeq2
        congr 1
        · exact hPi1.symm.trans hPi2
        · exact hSeq1.symm.trans hSeq2
      have hV1 := hSelection.2.1 (ops.get w1) (List.get_mem _ _)
      have hV2 := hSelection.2.1 (ops.get w2) (List.get_mem _ _)
      have hInvEq : (ops.get w1).invocation = (ops.get w2).invocation := by
        apply hSelection.1.1 (ops.get w1).invocation (ops.get w2).invocation
        · rw [hV1.1, hV2.1]; exact hKeyEq
        · rw [hV1.1, hV2.1]; rfl
      have hNodup := List.nodup_iff_injective_get.mp hSelection.2.2.1
      have hGetMap : ∀ i : Fin ops.length,
          (ops.map Chosen.invocation).get (i.cast (by simp)) = (ops.get i).invocation := fun i => by simp
      have hCastEq : w1.cast (by simp : ops.length = (ops.map Chosen.invocation).length) =
          w2.cast (by simp) := hNodup (by rw [hGetMap, hGetMap]; exact hInvEq)
      exact Fin.ext (congrArg (fun x : Fin (ops.map Chosen.invocation).length => x.val) hCastEq)
    readMatchesTag := by
      intro rd hRInp
      obtain ⟨rIdx, pi, Q, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec rd
      have hValid := hSelection.2.1 (ops.get rd) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get rd).invocation).1 _ _ (hRInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm); subst hPiEq
      have hOp := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hOp
      have hValMap := (abd_mwmr_global_valMap hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hValMap
      cases hOut : (ops.get rd).output with
      | ack =>
        obtain ⟨_, _, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, _⟩, _⟩ := hOp.1 hOut
        have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvM] at hEvI; cases hEvI
      | value val =>
        obtain ⟨hValEq, hMintOfPos⟩ := hValMap val hOut
        by_cases hZero : (opTagFn rd).1 = 0
        · left; refine ⟨hZero, ?_⟩
          rw [hValEq, execMWValOfTag_zero v0 r hZero]
        · right
          have hPos : 0 < (opTagFn rd).1 := Nat.pos_of_ne_zero hZero
          obtain ⟨kM, hkMlt, piW, hMint⟩ := hMintOfPos hPos
          have hMint0 := hMint
          -- From `hMint`, `piW` is in `.writeQuery val ...` at `kM < stepOfIdx r N rIdx < N`, so `abd_mwmr_op_invariant` gives `invKW < kM < N`!
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPhM, _, _, _⟩ := hMint
          have hOpKM := (abd_mwmr_op_invariant hExec kM).phaseOk piW
          rw [hPhM] at hOpKM
          obtain ⟨invKW, hInvKlt, ⟨cfgW, hEvW⟩, hSeqInvW⟩ := hOpKM.1
          have hInvKN : invKW < N := lt_trans (lt_trans hInvKlt hkMlt) (stepOfIdx_lt r N rIdx)
          obtain ⟨invIdxW, _, hGetW⟩ := exists_idx_of_invoke r hInvKN hEvW
          obtain ⟨rIdxW, hObsW⟩ := hComp invIdxW (by rw [hGetW]; rfl)
          have hInOps := hSelection.2.2.2 rIdxW hObsW.2
          obtain ⟨aW, haWmem, haWresp⟩ := List.mem_map.mp hInOps
          obtain ⟨wIdx, rfl⟩ := List.mem_iff_get.mp haWmem
          have hValidW := hSelection.2.1 (ops.get wIdx) (List.get_mem _ _)
          have hKeyW : (ops.get wIdx).key = ⟨piW.val, (node (r.stateAt invKW) piW).opSeq⟩ := by
            have hRW := hValidW.2; rw [haWresp] at hRW
            have hEqR : (prefixHistory r N).get rIdxW = .respond (ops.get wIdx).key (ops.get wIdx).output := hRW.2
            have hKeyObs := hObsW.1
            rw [hGetW, hEqR] at hKeyObs
            exact hKeyObs
          have hInvEqW : (ops.get wIdx).invocation = invIdxW := by
            apply hSelection.1.1 (ops.get wIdx).invocation invIdxW
            · rw [hValidW.1, hGetW]; exact hKeyW
            · rw [hValidW.1, hGetW]; rfl
          have hInpW : (ops.get wIdx).input = .write val := by
            have h1 := hValidW.1; rw [hInvEqW, hGetW] at h1
            injection h1 with _ hIEq; exact hIEq.symm
          obtain ⟨_, _, piW', kM', hMint', hSeqKM', hPiW'⟩ := hWriteInfo wIdx val hInpW
          have hPiWEq : piW' = piW := Fin.ext (by rw [hPiW', hKeyW])
          subst piW'
          -- Show `kM' = kM` because both mint in the same operation (`opSeq = (node (r.stateAt kM) piW).opSeq`)!
          have hSameOp : (node (r.stateAt kM') piW).opSeq = (node (r.stateAt kM) piW).opSeq := by
            rw [hSeqKM', hKeyW]; exact hSeqInvW
          have hkMEq : kM' = kM := by
            by_contra hne
            have hNoOrder : ∀ {a b : Nat} {ta tb : Tag n},
                MintsMWMRTag r a piW val ta → MintsMWMRTag r b piW val tb →
                (node (r.stateAt a) piW).opSeq = (node (r.stateAt b) piW).opSeq → a < b → False := by
              intro a b ta tb hMA hMB hSeqAB hlt
              obtain ⟨eA, opIdA, qvA, qtA, cfgA, toSA, repA, msA, hEvA, hDstA, hStopA, hPhA, hEqIdA, hMajA, hTA⟩ := hMA
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPhB, _, _, _⟩ := hMB
              have hWB : (node (r.stateAt (a + 1)) piW).phase = .writeBroadcast val ta Finset.univ ∅ := by
                simp only [Path.stateAt, hEvA]
                rcases node_step_of_exec hExec hEvA piW with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstA] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopA, Bool.false_eq_true, ↓reduceIte, hPhA, hEqIdA, hMajA] at hU
                  rw [hU, hTA]
              rcases wb_until_ready_respond hExec hWB b (Nat.succ_le_of_lt hlt) with
                ⟨_, ⟨_, _, hW⟩ | ⟨_, hR⟩⟩ | ⟨kR, hkRlt, hkRge, Q1, _, hInc⟩
              · rw [hPhB] at hW; cases hW
              · rw [hPhB] at hR; cases hR
              · have hM1 := opSeq_mono hExec (Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self a)) hkRge) piW
                have hM2 := opSeq_mono hExec (Nat.succ_le_of_lt hkRlt) piW
                rw [Nat.succ_eq_add_one] at hM2
                have hSeqA1 : (node (r.stateAt (a + 1)) piW).opSeq = (node (r.stateAt a) piW).opSeq := by
                  rcases opSeq_step hExec a piW with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
                  · exact hEq
                  · rw [hEvA] at hEvR; cases hEvR
                omega
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact hNoOrder hMint' hMint0 hSameOp hlt
            · exact hNoOrder hMint0 hMint' hSameOp.symm hgt
          subst hkMEq
          obtain ⟨e1, op1, qv1, qt1, c1, tS1, rp1, ms1, hEv1, _, _, hPh1, _, _, hTag1⟩ := hMint'
          obtain ⟨e2, op2, qv2, qt2, c2, tS2, rp2, ms2, hEv2, _, _, hPh2, _, _, hTag2⟩ := hMint0
          rw [hEv1] at hEv2; injection hEv2 with hP2
          have hAct := congrArg Prod.fst hP2
          have hMsg : MWMRMsg.queryResp op1 qv1 qt1 = MWMRMsg.queryResp op2 qv2 qt2 := by injection hAct
          have hQt : qt1 = qt2 := by injection hMsg
          rw [hPh1] at hPh2; injection hPh2 with _ _ _ hMs
          have hTagEq : opTagFn wIdx = opTagFn rd := by rw [hTag1, hTag2, hMs, hQt]
          exact ⟨wIdx, val, hInpW, hTagEq, rfl⟩
    realTimeMonotone := by
      intro a b hRT
      obtain ⟨rIdxB, hObsB, hLtBA⟩ := hRT
      obtain ⟨rIdxB', piB, Qb, cfgRB, hRespB, hPiB, hSeqRB, hEvRB, hPhB⟩ := hOpTagSpec b
      have hValidB := hSelection.2.1 (ops.get b) (List.get_mem _ _)
      have hRB_eq : rIdxB' = rIdxB := by
        have hV := hValidB.2; rw [hRespB] at hV
        apply hSelection.1.1 rIdxB' rIdxB
        · rw [hV.2]; exact hObsB.1.symm
        · rw [hV.2, hObsB.2]; rfl
      subst hRB_eq
      have hStepLt : stepOfIdx r N rIdxB' < stepOfIdx r N (ops.get a).invocation :=
        stepOfIdx_strictMono r N hLtBA
      obtain ⟨rIdxA, piA, Qa, cfgRA, hRespA, hPiA, hSeqRA, hEvRA, hPhA⟩ := hOpTagSpec a
      have hValidA := hSelection.2.1 (ops.get a) (List.get_mem _ _)
      have hQIB := (abd_mwmr_quorum_invariant hExec (stepOfIdx r N rIdxB')).phaseAck piB
      rw [hPhB] at hQIB
      have hOpA := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdxA)).phaseOk piA
      rw [hPhA] at hOpA
      have hInter : ∀ (Q2 : Finset (Fin n)), n < 2 * Q2.card → ∃ j : Fin n, j ∈ Qb ∧ j ∈ Q2 := by
        intro Q2 hMaj2
        by_contra hDisj; push Not at hDisj
        have hCard := Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hDisj)
        have hLe : (Qb ∪ Q2).card ≤ n := by have := Finset.card_le_univ (Qb ∪ Q2); simpa using this
        have := hQIB.1; omega
      cases hInpA : (ops.get a).input with
      | write vA =>
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm); subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨_, _, _, Q2, hMaj2, hQ2⟩ := hOpA.1 hOutA
          obtain ⟨j, hj1, hj2⟩ := hInter Q2 hMaj2
          obtain ⟨invKA, sA, hInvLeS, _, ⟨inpA, ⟨cfg0, hEv0⟩, hSeq0⟩, hTagLtA⟩ := hQ2 j hj2
          have hEqKA := invoke_opSeq_unique hExec hWF hEv0 hEvAI (hSeq0.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoJ := abd_mwmr_tag_monotone hExec (le_trans (Nat.le_of_lt hStepLt) hInvLeS) j
          have hLeB : TagLe (opTagFn b) (node (r.stateAt sA) j).tag := tagLe_trans (hQIB.2 j hj1) hMonoJ
          have hSeqLe : (opTagFn b).1 ≤ (node (r.stateAt sA) j).tag.1 := by
            rcases hLeB with (hlt' | ⟨heq', _⟩) | hEqT
            · omega
            · omega
            · rw [hEqT]
          have hLtAB : TagLt (opTagFn b) (opTagFn a) := tagLt_of_seq_lt (by omega)
          exact ⟨Or.inl hLtAB, fun _ _ => hLtAB⟩
        | value valA =>
          obtain ⟨⟨invKR, _, ⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hOpA.2 valA hOutA
          have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqK; rw [hEvRead] at hEvAI; cases hEvAI
      | read =>
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm); subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨_, _, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, _⟩, _⟩ := hOpA.1 hOutA
          have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvAI (hSeqM.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqK; rw [hEvM] at hEvAI; cases hEvAI
        | value valA =>
          obtain ⟨_, Q2, hMaj2, hQ2⟩ := hOpA.2 valA hOutA
          obtain ⟨j, hj1, hj2⟩ := hInter Q2 hMaj2
          obtain ⟨invKA, sA, hInvLeS, _, ⟨inpA, ⟨cfg0, hEv0⟩, hSeq0⟩, hTagLeA⟩ := hQ2 j hj2
          have hEqKA := invoke_opSeq_unique hExec hWF hEv0 hEvAI (hSeq0.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoJ := abd_mwmr_tag_monotone hExec (le_trans (Nat.le_of_lt hStepLt) hInvLeS) j
          have hLeAB : TagLe (opTagFn b) (opTagFn a) := tagLe_trans (tagLe_trans (hQIB.2 j hj1) hMonoJ) hTagLeA
          exact ⟨hLeAB, fun _ hW => by cases hW⟩
  }
  obtain ⟨linearized, _, hLin⟩ := abd_mwmr_tagCertificate_linearizable hCert
  exact ⟨linearized, hLin⟩


/-! ## §5. Wait-Free Fault-Tolerant Liveness (`f < n / 2`) & Parallel `O(ℓ + d)` Time Bound -/

/-- A subset `Alive : Finset (Fin n)` of processes that never experience a `.stop` failure. -/
def AliveSet {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (Alive : Finset (Fin n)) : Prop :=
  ∀ j ∈ Alive, ∀ k : Nat, (node (r.stateAt k) j).stopped = false

/-- Every message stored in any node's `outbox` is a replica reply (`.queryResp` or `.writeAck`). -/
def OutboxRepliesOnly {n : Nat} {Val : Type} (cfg : MWConfig n Val) : Prop :=
  ∀ j dst : Fin n, ∀ m ∈ (node cfg j).outbox dst,
    (∃ opId v t, m = .queryResp opId v t) ∨ (∃ opId t, m = .writeAck opId t)

lemma abd_mwmr_outbox_replies_only {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) :
    OutboxRepliesOnly (r.stateAt k) := by
  induction k with
  | zero =>
    intro j dst m hm
    have h0 : node (r.stateAt 0) j = initState hn v0 := hExec.1 (.inl j)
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
            cases inp <;> (simp only [hStop, hPh] at hU; rw [hU] at hm'; exact ih u dst m hm')
        | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU] at hm'; exact ih j dst m hm'
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm'; exact ih j dst m hm'
        | internal _ e => exact Empty.elim e
        | send e ms =>
          obtain ⟨_, _, hM⟩ := hSt
          cases ms with
          | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact ih j dst m hm')
          | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm'; exact ih j dst m hm')
          | queryResp _ _ _ =>
            obtain ⟨rest, hOB, hU⟩ := hM; rw [hU] at hm'; dsimp only at hm'
            by_cases hd : dst = e.2
            · rw [hd, Function.update_self] at hm'; exact ih j dst m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
            · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
          | writeAck _ _ =>
            obtain ⟨rest, hOB, hU⟩ := hM; rw [hU] at hm'; dsimp only at hm'
            by_cases hd : dst = e.2
            · rw [hd, Function.update_self] at hm'; exact ih j dst m (by rw [hd, hOB]; exact List.mem_cons_of_mem _ hm')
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
            | writeMsg opId _ t =>
              rw [hU] at hm'; dsimp only at hm'
              by_cases hd : dst = e.1
              · rw [hd, Function.update_self, List.mem_append, List.mem_singleton] at hm'
                rcases hm' with hmOld | rfl
                · exact ih j dst m (by rw [hd]; exact hmOld)
                · right; exact ⟨opId, t, rfl⟩
              · simp only [Function.update_of_ne hd] at hm'; exact ih j dst m hm'
            | queryResp _ _ _ | writeAck _ _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first | (rw [hU] at hm'; exact ih j dst m hm') | (split_ifs at hU <;> (rw [hU] at hm'; exact ih j dst m hm'))
          · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm'; exact ih j dst m hm'

/-- 5-stage per-pair `(i, j)` pipeline invariant for MWMR ABD across all 4 communication phases. -/
def MWMRPairStage {n : Nat} {Val : Type} (cfg : MWConfig n Val) (i j : Fin n) : Prop :=
  let opId := (node cfg i).opSeq
  match (node cfg i).phase with
  | .writeQuery _ toSend replied _ =>
    j ∈ toSend ∨
    MWMRMsg.query opId ∈ wire cfg (i, j) ∨
    (∃ v t, MWMRMsg.queryResp opId v t ∈ (node cfg j).outbox i) ∨
    (∃ v t, MWMRMsg.queryResp opId v t ∈ wire cfg (j, i)) ∨
    j ∈ replied
  | .writeBroadcast v t toSend acked =>
    j ∈ toSend ∨
    MWMRMsg.writeMsg opId v t ∈ wire cfg (i, j) ∨
    MWMRMsg.writeAck opId t ∈ (node cfg j).outbox i ∨
    MWMRMsg.writeAck opId t ∈ wire cfg (j, i) ∨
    j ∈ acked
  | .readQuery toSend replied _ _ =>
    j ∈ toSend ∨
    MWMRMsg.query opId ∈ wire cfg (i, j) ∨
    (∃ v t, MWMRMsg.queryResp opId v t ∈ (node cfg j).outbox i) ∨
    (∃ v t, MWMRMsg.queryResp opId v t ∈ wire cfg (j, i)) ∨
    j ∈ replied
  | .readWriteBack v t toSend acked =>
    j ∈ toSend ∨
    MWMRMsg.writeMsg opId v t ∈ wire cfg (i, j) ∨
    MWMRMsg.writeAck opId t ∈ (node cfg j).outbox i ∨
    MWMRMsg.writeAck opId t ∈ wire cfg (j, i) ∨
    j ∈ acked
  | _ => True

set_option maxHeartbeats 400000 in
/-- **5-Stage MWMR Pipeline Invariant**: holds at every step `k` for all surviving pairs `i, j ∈ Alive`. -/
theorem abd_mwmr_pipeline_invariant {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    (k : Nat) :
    ∀ i ∈ Alive, ∀ j ∈ Alive, MWMRPairStage (r.stateAt k) i j := by
  induction k with
  | zero =>
    intro i _ j _
    have h0 : node (r.stateAt 0) i = initState hn v0 := hExec.1 (.inl i)
    simp [MWMRPairStage, h0, initState]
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
      have hSameAll :
          (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq →
          (node cfg' i).phase = (node (r.stateAt k) i).phase →
          (∀ m, m ∈ wire (r.stateAt k) (i, j) → m ∈ wire cfg' (i, j)) →
          (∀ m, m ∈ (node (r.stateAt k) j).outbox i → m ∈ (node cfg' j).outbox i) →
          (∀ m, m ∈ wire (r.stateAt k) (j, i) → m ∈ wire cfg' (j, i)) →
          MWMRPairStage cfg' i j := by
        intro hS hP hW1 hOB hW2
        simp only [MWMRPairStage, hS, hP]
        simp only [MWMRPairStage] at hOld
        cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
        · trivial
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
      cases a with
      | invoke u inp =>
        have hW1 := wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hW2 := wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => by cases h)
        have hOB : (node cfg' j).outbox i = (node (r.stateAt k) j).outbox i := by
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · rw [hEq]
          · obtain ⟨_, hU⟩ := hSt
            cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;> (simp only [hStopJ, hPh] at hU; rw [hU])
        by_cases hu : u = i
        · subst u
          rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;> simp only [hStopI, hPh] at hU
            · simp [MWMRPairStage, hU]
            · simp [MWMRPairStage, hU]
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
          · obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]
        by_cases hu : u = i
        · subst u
          rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control] at hAbs
          · obtain ⟨_, _, _, _, _, hU⟩ := hSt; simp [MWMRPairStage, hU]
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
          · rw [wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => he (by injection h)) (fun _ h => by cases h)]; exact hm
        have hW2Grow : ∀ m, m ∈ wire (r.stateAt k) (j, i) → m ∈ wire cfg' (j, i) := by
          intro m hm
          by_cases he : e = (j, i)
          · subst he; rw [wire_send_of_exec hExec hEv]; exact List.mem_append_left _ hm
          · rw [wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => he (by injection h)) (fun _ h => by cases h)]; exact hm
        have hSeqI : (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := by
          rcases opSeq_step hExec k i with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
          · simpa [Path.stateAt, hEv] using hEq
          · rw [hEv] at hEvR; cases hEvR
        have hOBStep : ∀ m, m ∈ (node (r.stateAt k) j).outbox i →
            m ∈ (node cfg' j).outbox i ∨ (e = (j, i) ∧ m = ms ∧ ms ∈ wire cfg' (j, i)) := by
          intro m hm
          rcases node_step_of_exec hExec hEv j with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · left; rw [hEq]; exact hm
          · obtain ⟨hSrc, _, hM⟩ := hSt
            cases ms with
            | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (left; rw [hU]; exact hm)
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (left; rw [hU]; exact hm)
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
            | writeAck opId t =>
              obtain ⟨rest, hOB, hU⟩ := hM
              by_cases hd : e.2 = i
              · have he : e = (j, i) := Prod.ext hSrc hd
                rw [← hd, hOB] at hm
                rcases List.mem_cons.mp hm with rfl | htl
                · right; refine ⟨he, rfl, ?_⟩
                  rw [← he, wire_send_of_exec hExec hEv]; exact List.mem_append_right _ List.mem_cons_self
                · left; rw [hU]; dsimp only; rw [← hd, Function.update_self]; exact htl
              · left; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hd)]; exact hm
        have hKeepSend : (node cfg' i).phase = (node (r.stateAt k) i).phase → MWMRPairStage cfg' i j := by
          intro hPhEq
          simp only [MWMRPairStage, hSeqI, hPhEq]
          simp only [MWMRPairStage] at hOld
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
          · trivial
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
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · exact hKeepSend (by rw [hEq])
        · obtain ⟨hSrc, _, hM⟩ := hSt
          cases ms with
          | query opId =>
            rcases hM with ⟨_, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩ <;>
              (simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only; simp only [MWMRPairStage, hPh] at hOld;
               rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5;
               · by_cases hje : j = e.2
                 · right; left; have he : e = (i, j) := Prod.ext hSrc hje.symm
                   rw [← he, wire_send_of_exec hExec hEv, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                 · left; exact Finset.mem_erase.mpr ⟨hje, h1⟩
               · exact Or.inr (Or.inl (hW1Grow _ h2))
               · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                 · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOB'⟩))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hEqM ▸ hW⟩)))
               · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW2Grow _ h4⟩)))
               · exact Or.inr (Or.inr (Or.inr (Or.inr h5))))
          | writeMsg opId v t =>
            rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
              (simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only; simp only [MWMRPairStage, hPh] at hOld;
               rcases hOld with h1 | h2 | h3 | h4 | h5;
               · by_cases hje : j = e.2
                 · right; left; have he : e = (i, j) := Prod.ext hSrc hje.symm
                   rw [← he, wire_send_of_exec hExec hEv, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                 · left; exact Finset.mem_erase.mpr ⟨hje, h1⟩
               · exact Or.inr (Or.inl (hW1Grow _ h2))
               · rcases hOBStep _ h3 with hOB' | ⟨_, hEqM, hW⟩
                 · exact Or.inr (Or.inr (Or.inl hOB'))
                 · exact Or.inr (Or.inr (Or.inr (Or.inl (hEqM ▸ hW))))
               · exact Or.inr (Or.inr (Or.inr (Or.inl (hW2Grow _ h4))))
               · exact Or.inr (Or.inr (Or.inr (Or.inr h5))))
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeepSend (by rw [hU])
          | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; exact hKeepSend (by rw [hU])
      | receive e mr =>
        have hSeqI : (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := by
          rcases opSeq_step hExec k i with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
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
              · rw [hd, Function.update_self]; exact List.mem_append_left _ (by rw [← hd]; exact hm)
              · simp only [Function.update_of_ne hd]; exact hm
            | queryResp _ _ _ | writeAck _ _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first | (rw [hU]; exact hm) | (split_ifs at hU <;> (rw [hU]; exact hm))
        have hW1Step : ∀ m, m ∈ wire (r.stateAt k) (i, j) →
            m ∈ wire cfg' (i, j) ∨
            (e = (i, j) ∧ m = mr ∧
              (∀ opId, mr = .query opId → ∃ v t, MWMRMsg.queryResp opId v t ∈ (node cfg' j).outbox i) ∧
              (∀ opId v t, mr = .writeMsg opId v t → MWMRMsg.writeAck opId t ∈ (node cfg' j).outbox i)) := by
          intro m hm
          by_cases he : e = (i, j)
          · subst he
            have hW := wire_recv_of_exec hExec hEv; rw [hW] at hm
            rcases List.mem_cons.mp hm with rfl | htl
            · right; refine ⟨rfl, rfl, ?_, ?_⟩
              · intro opId hEqM; subst hEqM
                rcases node_step_of_exec hExec hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
                  rw [hU]; dsimp only; rw [Function.update_self]
                  exact ⟨_, _, List.mem_append_right _ List.mem_cons_self⟩
              · intro opId v t hEqM; subst hEqM
                rcases node_step_of_exec hExec hEv j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopJ, Bool.false_eq_true, ↓reduceIte] at hU
                  rw [hU]; dsimp only; rw [Function.update_self]
                  exact List.mem_append_right _ List.mem_cons_self
            · left; exact htl
          · left; rw [wire_unchanged_of_exec hExec hEv (e := (i, j)) (fun _ h => by cases h) (fun _ h => he (by injection h))]; exact hm
        have hW2Step : ∀ m, m ∈ wire (r.stateAt k) (j, i) →
            m ∈ wire cfg' (j, i) ∨ (e = (j, i) ∧ m = mr) := by
          intro m hm
          by_cases he : e = (j, i)
          · subst he
            have hW := wire_recv_of_exec hExec hEv; rw [hW] at hm
            rcases List.mem_cons.mp hm with rfl | htl
            · right; exact ⟨rfl, rfl⟩
            · left; exact htl
          · left; rw [wire_unchanged_of_exec hExec hEv (e := (j, i)) (fun _ h => by cases h) (fun _ h => he (by injection h))]; exact hm
        have hKeepRecv : (node cfg' i).phase = (node (r.stateAt k) i).phase →
            (∀ opId v t, e = (j, i) → mr = .queryResp opId v t → opId = (node (r.stateAt k) i).opSeq →
              (∀ wv toS rep ms, (node (r.stateAt k) i).phase ≠ .writeQuery wv toS rep ms) ∧
              (∀ toS rep bv bt, (node (r.stateAt k) i).phase ≠ .readQuery toS rep bv bt)) →
            (∀ opId wt, e = (j, i) → mr = .writeAck opId wt → opId = (node (r.stateAt k) i).opSeq →
              (∀ wv toS ack, (node (r.stateAt k) i).phase ≠ .writeBroadcast wv wt toS ack) ∧
              (∀ bv toS ack, (node (r.stateAt k) i).phase ≠ .readWriteBack bv wt toS ack)) →
            MWMRPairStage cfg' i j := by
          intro hPhEq hNoQR hNoWA
          simp only [MWMRPairStage, hSeqI, hPhEq]
          simp only [MWMRPairStage] at hOld
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hOld
          · trivial
          · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, hQR, _⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hQR _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
            · rcases hW2Step _ h4 with hW | ⟨hE, hM⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
              · exact absurd hPh ((hNoQR _ v t hE hM.symm rfl).1 _ _ _ _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
            · rcases hW2Step _ h4 with hW | ⟨hE, hM⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
              · exact absurd hPh ((hNoWA _ _ hE hM.symm rfl).1 _ _ _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | ⟨v, t, h3⟩ | ⟨v, t, h4⟩ | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, hQR, _⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hQR _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl ⟨v, t, hOBGrow _ h3⟩))
            · rcases hW2Step _ h4 with hW | ⟨hE, hM⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v, t, hW⟩)))
              · exact absurd hPh ((hNoQR _ v t hE hM.symm rfl).2 _ _ _ _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · rcases hOld with h1 | h2 | h3 | h4 | h5
            · exact Or.inl h1
            · rcases hW1Step _ h2 with hW | ⟨_, hM, _, hWA⟩
              · exact Or.inr (Or.inl hW)
              · exact Or.inr (Or.inr (Or.inl (hWA _ _ _ hM.symm)))
            · exact Or.inr (Or.inr (Or.inl (hOBGrow _ h3)))
            · rcases hW2Step _ h4 with hW | ⟨hE, hM⟩
              · exact Or.inr (Or.inr (Or.inr (Or.inl hW)))
              · exact absurd hPh ((hNoWA _ _ hE hM.symm rfl).2 _ _ _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr h5)))
          · trivial
        rcases node_step_of_exec hExec hEv i with ⟨hAbs, hEq⟩ | ⟨_, hSt⟩
        · have heNe : e ≠ (j, i) := by intro h; subst h; simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          exact hKeepRecv (by rw [hEq]) (fun _ _ _ hE _ _ => absurd hE heNe) (fun _ _ hE _ _ => absurd hE heNe)
        · obtain ⟨hDst, hU⟩ := hSt
          simp only [hStopI, Bool.false_eq_true, ↓reduceIte] at hU
          cases mr with
          | query _ | writeMsg _ _ _ =>
            exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM _ => by cases hM) (fun _ _ _ hM _ => by cases hM)
          | queryResp opId qv qt =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            · simp [MWMRPairStage, hU, hPh]
            · rename_i wv toS rep ms
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 rep).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [MWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [MWMRPairStage, hPh] at hOld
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
                exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM hEq => by injection hM with hO; exact absurd (hO ▸ hEq) hEqId) (fun _ _ _ hM _ => by cases hM)
            · exact hKeepRecv (by rw [hU]) (fun _ _ _ _ _ _ => ⟨(fun _ _ _ _ h => by rw [hPh] at h; cases h), (fun _ _ _ _ h => by rw [hPh] at h; cases h)⟩) (fun _ _ _ hM _ => by cases hM)
            · rename_i toS rep bv bt
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 rep).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [MWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [MWMRPairStage, hPh] at hOld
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
                exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM hEq => by injection hM with hO; exact absurd (hO ▸ hEq) hEqId) (fun _ _ _ hM _ => by cases hM)
            · exact hKeepRecv (by rw [hU]) (fun _ _ _ _ _ _ => ⟨(fun _ _ _ _ h => by rw [hPh] at h; cases h), (fun _ _ _ _ h => by rw [hPh] at h; cases h)⟩) (fun _ _ _ hM _ => by cases hM)
            · simp [MWMRPairStage, hU, hPh]
          | writeAck opId wt =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            · simp [MWMRPairStage, hU, hPh]
            · exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM _ => by cases hM) (fun _ _ _ _ _ => ⟨(fun _ _ _ h => by rw [hPh] at h; cases h), (fun _ _ _ h => by rw [hPh] at h; cases h)⟩)
            · rename_i wv t toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = t
              · simp only [hEqId, and_self, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [MWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [MWMRPairStage, hPh] at hOld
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
                exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM _ => by cases hM)
                  (fun op' wt' _ hM hEq => ⟨(fun _ _ _ h => by
                    rw [hPh] at h; injection h with _ hT _ _; injection hM with hO hW
                    exact absurd ⟨hO ▸ hEq, hW ▸ hT.symm⟩ hEqId),
                    (fun _ _ _ h => by rw [hPh] at h; cases h)⟩)
            · exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM _ => by cases hM) (fun _ _ _ _ _ => ⟨(fun _ _ _ h => by rw [hPh] at h; cases h), (fun _ _ _ h => by rw [hPh] at h; cases h)⟩)
            · rename_i bv bt toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = bt
              · simp only [hEqId, and_self, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU; simp [MWMRPairStage, hU]
                · simp only [hMaj, ↓reduceIte] at hU
                  simp only [MWMRPairStage, hSeqI]; rw [hU]; dsimp only
                  simp only [MWMRPairStage, hPh] at hOld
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
                exact hKeepRecv (by rw [hU]) (fun _ _ _ _ hM _ => by cases hM)
                  (fun op' wt' _ hM hEq => ⟨(fun _ _ _ h => by rw [hPh] at h; cases h),
                    (fun _ _ _ h => by
                      rw [hPh] at h; injection h with _ hT _ _; injection hM with hO hW
                      exact absurd ⟨hO ▸ hEq, hW ▸ hT.symm⟩ hEqId)⟩)
            · simp [MWMRPairStage, hU, hPh]


/-! ## §5.2 Weak-Fairness Wait-Free Liveness (`f < n / 2`) -/

/-- Generic weak-fairness stage-advance lemma. -/
private lemma fair_stage_advance {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    (c : (tasks hn v0).Task)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks hn v0).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks hn v0).member c a → Pnext (m + 1)) :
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

/-- Generic timed stage-advance lemma using `Admissible.wait`. -/
private lemma timed_stage_advance {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    {bound : (tasks hn v0).Task → Option Duration}
    {time : Nat → ℝ≥0} {d : ℝ≥0}
    (clock : r.Admissible (tasks hn v0) bound time)
    (c : (tasks hn v0).Task)
    {b : Duration} (hb : bound c = some b) (hbd : b.val ≤ d)
    (Pcur Pnext : Nat → Prop) {k0 : Nat}
    (h0 : Pcur k0)
    (hStep : ∀ m ≥ k0, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hEn : ∀ m ≥ k0, Pcur m → (tasks hn v0).Enabled c (r.stateAt m))
    (hFire : ∀ m ≥ k0, ∀ a cfg', Pcur m → r.events.get? m = some (a, cfg') →
      (tasks hn v0).member c a → Pnext (m + 1)) :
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

private lemma mwmr_role_ne_absent {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    (a : MWAct n Val) :
    familyRole (family (endpoints hn v0)) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family (endpoints hn v0)) a).mp hAbs
  cases a with
  | invoke i x => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | respond i y => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this
  | stop i => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | internal _ e => exact Empty.elim e
  | send e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | receive e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this

private lemma send_enabled_of_node_step {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    (cfg : MWConfig n Val) (e : Fin n × Fin n) (m : MWMRMsg n Val)
    (s' : NodeState n Val)
    (hLocal : (nodeAutomaton hn v0 e.1).step (node cfg e.1) (.send e m) s') :
    ∃ cfg', (network hn v0).step cfg (.send e m) cfg' := by
  classical
  let cfg' : MWConfig n Val := fun c =>
    match c with
    | .inl u => if u = e.1 then s' else node cfg u
    | .inr d => if d = e then wire cfg d ++ [m] else wire cfg d
  refine ⟨cfg', mwmr_role_ne_absent (.send e m), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = e.1
    · subst hu
      have hPart : (family (endpoints hn v0) (.inl e.1)).role (.send e m) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact hLocal
    · have hAbs : (family (endpoints hn v0) (.inl u)).role (.send e m) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    by_cases hd : d = e
    · subst hd
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq, cfg']
      exact ⟨(SerialFIFO.Port.send, m), rfl, rfl⟩
    · have hAbs : (family (endpoints hn v0) (.inr d)).role (.send e m) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hd]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hd]

private lemma recv_enabled_of_wire_head {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    (cfg : MWConfig n Val) (e : Fin n × Fin n) (m : MWMRMsg n Val) (rest : List (MWMRMsg n Val))
    (hHead : wire cfg e = m :: rest) :
    ∃ cfg', (network hn v0).step cfg (.receive e m) cfg' := by
  classical
  have hInp : (nodeAutomaton hn v0 e.2).role (.receive e m) = .input := by
    simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo]
  obtain ⟨s', hLocal⟩ := (nodeAutomaton hn v0 e.2).input_enabled (node cfg e.2) (.receive e m) hInp
  let cfg' : MWConfig n Val := fun c =>
    match c with
    | .inl u => if u = e.2 then s' else node cfg u
    | .inr d => if d = e then rest else wire cfg d
  refine ⟨cfg', mwmr_role_ne_absent (.receive e m), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = e.2
    · subst hu
      have hPart : (family (endpoints hn v0) (.inl e.2)).role (.receive e m) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact hLocal
    · have hAbs : (family (endpoints hn v0) (.inl u)).role (.receive e m) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    by_cases hd : d = e
    · subst hd
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq, cfg']
      exact ⟨(SerialFIFO.Port.receive, m), rfl, rfl, hHead⟩
    · have hAbs : (family (endpoints hn v0) (.inr d)).role (.receive e m) = .absent := by
        simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hd]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hd]

private lemma respond_enabled_of_ready {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    (cfg : MWConfig n Val) (i : Fin n) (out : RegOutput Val) (t : Tag n) (Q : Finset (Fin n))
    (hStop : (node cfg i).stopped = false) (hPh : (node cfg i).phase = .ready out t Q) :
    (tasks hn v0).Enabled ⟨.inl i, .inr (.inr ())⟩ cfg := by
  classical
  let s' : NodeState n Val := { node cfg i with phase := .idle, opSeq := (node cfg i).opSeq + 1 }
  let cfg' : MWConfig n Val := fun c =>
    match c with
    | .inl u => if u = i then s' else node cfg u
    | .inr d => wire cfg d
  refine ⟨.respond i out, cfg', rfl, mwmr_role_ne_absent (.respond i out), ?_⟩
  intro c
  cases c with
  | inl u =>
    by_cases hu : u = i
    · subst u
      have hPart : (family (endpoints hn v0) (.inl i)).role (.respond i out) ≠ .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control]
      simp only [Participates, hPart, ↓reduceIte, cfg']
      exact ⟨rfl, hStop, t, Q, hPh, rfl⟩
    · have hAbs : (family (endpoints hn v0) (.inl u)).role (.respond i out) = .absent := by
        simp [family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, Ne.symm hu]
      simp only [Participates, hAbs, ↓reduceIte, cfg', hu]
  | inr d =>
    have hAbs : (family (endpoints hn v0) (.inr d)).role (.respond i out) = .absent := by
      simp [family, fifo, LabeledFIFO.channel, port]
    simp only [Participates, hAbs, ↓reduceIte, cfg']

private lemma fair_wire_pops_head {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {k0 : Nat} {e : Fin n × Fin n} {hd : MWMRMsg n Val} {tl : List (MWMRMsg n Val)}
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

lemma fair_wire_delivers {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {k0 : Nat} {e : Fin n × Fin n} {m : MWMRMsg n Val}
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

private lemma fair_outbox_pops_head {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {j dst : Fin n} (hj : j ∈ Alive)
    {hd : MWMRMsg n Val} {tl : List (MWMRMsg n Val)}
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
            cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hStopJ, hPh] at hU <;>
              (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
          | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨hSrc, _, hM⟩ := hSt
            cases ms with
            | query _ =>
              rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩ <;>
                (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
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
            | writeAck opId wt =>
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
            | writeMsg opId _ wt =>
              by_cases hdEq : e.1 = dst
              · left; refine ⟨suf ++ [.writeAck opId wt], ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [← hdEq, Function.update_self, hdEq, hOB]; simp [List.append_assoc]
              · left; refine ⟨suf, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only; rw [Function.update_of_ne (Ne.symm hdEq)]; exact hOB
            | queryResp _ _ _ | writeAck _ _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first
                | (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)
                | (split_ifs at hU <;> (left; exact ⟨suf, by simp only [Path.stateAt, hEv]; rw [hU]; exact hOB⟩)) )
    (by
      intro k _ ⟨suf, hOB⟩
      have hRep := abd_mwmr_outbox_replies_only fair.1 k j dst hd (by rw [hOB]; exact List.mem_cons_self)
      have hStopJ := hAlive j hj k
      let s' : NodeState n Val := { node (r.stateAt k) j with outbox := Function.update (node (r.stateAt k) j).outbox dst (tl ++ suf) }
      rcases hRep with ⟨opId, v, t, rfl⟩ | ⟨opId, wt, rfl⟩
      · obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step (r.stateAt k) (j, dst) (.queryResp opId v t) s'
          ⟨rfl, hStopJ, tl ++ suf, hOB, rfl⟩
        exact ⟨.send (j, dst) (.queryResp opId v t), cfg', ⟨rfl, rfl⟩, hStep⟩
      · obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step (r.stateAt k) (j, dst) (.writeAck opId wt) s'
          ⟨rfl, hStopJ, tl ++ suf, hOB, rfl⟩
        exact ⟨.send (j, dst) (.writeAck opId wt), cfg', ⟨rfl, rfl⟩, hStep⟩)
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
        | writeAck opId wt =>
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

lemma fair_outbox_sends {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {j dst : Fin n} (hj : j ∈ Alive) {m : MWMRMsg n Val}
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

/-- Sub-majority invariant: while in any of the 4 MWMR communication phases, the collected quorum
size is at most `n / 2` (i.e. `2 * card ≤ n`). -/
lemma abd_mwmr_submajority_invariant {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) (i : Fin n) :
    match (node (r.stateAt k) i).phase with
    | .writeQuery _ _ rep _ => 2 * rep.card ≤ n
    | .writeBroadcast _ _ _ ack => 2 * ack.card ≤ n
    | .readQuery _ rep _ _ => 2 * rep.card ≤ n
    | .readWriteBack _ _ _ ack => 2 * ack.card ≤ n
    | _ => True := by
  induction k with
  | zero =>
    have h0 : node (r.stateAt 0) i = initState hn v0 := hExec.1 (.inl i)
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
          · rw [hU]; simp
          all_goals (rw [hU]; exact ih)
        | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; trivial
        | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ih
        | internal _ e => exact Empty.elim e
        | send _ m =>
          obtain ⟨_, _, hM⟩ := hSt
          cases m with
          | query _ =>
            rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩ <;>
              (rw [hPh] at ih; rw [hU]; exact ih)
          | writeMsg _ _ _ =>
            rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
              (rw [hPh] at ih; rw [hU]; exact ih)
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ih
          | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact ih
        | receive e m =>
          obtain ⟨_, hU⟩ := hSt
          cases hStop : (node (r.stateAt k) i).stopped
          · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ => rw [hU]; exact ih
            | queryResp opId _ _ =>
              cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
              all_goals try (rw [hU]; exact ih)
              · rename_i wv toS rep ms
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                · simp only [hEqId, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 rep).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; simp
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
              · rename_i toS rep bv bt
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                · simp only [hEqId, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 rep).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; simp
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
            | writeAck opId wt =>
              cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
              all_goals try (rw [hU]; exact ih)
              · rename_i wv t toS ack
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = t
                · simp only [hEqId, and_self, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 ack).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
              · rename_i bv bt toS ack
                by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = bt
                · simp only [hEqId, and_self, ↓reduceIte] at hU
                  by_cases hMaj : n < 2 * (insert e.1 ack).card
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact Nat.le_of_not_lt hMaj
                · simp only [hEqId, ↓reduceIte] at hU; rw [hU]; exact ih
          · simp only [hStop, ↓reduceIte] at hU; rw [hU]; exact ih

private inductive MWPhaseKind where
  | idle | writeQuery | writeBroadcast | readQuery | readWriteBack | ready
  deriving DecidableEq

private def mwPhaseKind {n : Nat} {Val : Type} : MWMRPhase n Val → MWPhaseKind
  | .idle => .idle
  | .writeQuery _ _ _ _ => .writeQuery
  | .writeBroadcast _ _ _ _ => .writeBroadcast
  | .readQuery _ _ _ _ => .readQuery
  | .readWriteBack _ _ _ _ => .readWriteBack
  | .ready _ _ _ => .ready

private def mwPhaseQuorum {n : Nat} {Val : Type} : MWMRPhase n Val → Finset (Fin n)
  | .writeQuery _ _ rep _ => rep
  | .writeBroadcast _ _ _ ack => ack
  | .readQuery _ rep _ _ => rep
  | .readWriteBack _ _ _ ack => ack
  | _ => ∅

private def mwPhaseToSend {n : Nat} {Val : Type} : MWMRPhase n Val → Finset (Fin n)
  | .writeQuery _ toS _ _ => toS
  | .writeBroadcast _ _ toS _ => toS
  | .readQuery toS _ _ _ => toS
  | .readWriteBack _ _ toS _ => toS
  | _ => ∅

private def mwPhaseTag {n : Nat} {Val : Type} : MWMRPhase n Val → Option (Tag n)
  | .writeBroadcast _ t _ _ => some t
  | .readWriteBack _ bt _ _ => some bt
  | _ => none

private def IsCommPhase (pk : MWPhaseKind) : Prop :=
  pk = .writeQuery ∨ pk = .writeBroadcast ∨ pk = .readQuery ∨ pk = .readWriteBack

private def NextPhaseOf {n : Nat} {Val : Type} (pk : MWPhaseKind) (ph : MWMRPhase n Val) : Prop :=
  (pk = .writeQuery ∧ ∃ wv t toS ack, ph = .writeBroadcast wv t toS ack) ∨
  (pk = .writeBroadcast ∧ ∃ t Q, ph = .ready .ack t Q) ∨
  (pk = .readQuery ∧ ∃ bv bt toS ack, ph = .readWriteBack bv bt toS ack) ∨
  (pk = .readWriteBack ∧ ∃ bv bt Q, ph = .ready (.value bv) bt Q)

private lemma comm_phase_step {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k : Nat} {i : Fin n} {pk : MWPhaseKind}
    (hComm : IsCommPhase pk)
    (hPk : mwPhaseKind (node (r.stateAt k) i).phase = pk) :
    (mwPhaseKind (node (r.stateAt (k + 1)) i).phase = pk ∧
      (node (r.stateAt (k + 1)) i).opSeq = (node (r.stateAt k) i).opSeq ∧
      mwPhaseTag (node (r.stateAt (k + 1)) i).phase = mwPhaseTag (node (r.stateAt k) i).phase ∧
      mwPhaseQuorum (node (r.stateAt k) i).phase ⊆ mwPhaseQuorum (node (r.stateAt (k + 1)) i).phase) ∨
    NextPhaseOf pk (node (r.stateAt (k + 1)) i).phase := by
  cases hEv : r.events.get? k with
  | none => left; simp [Path.stateAt, hEv, hPk]
  | some pair =>
    rcases pair with ⟨a, cfg'⟩
    simp only [Path.stateAt, hEv]
    rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
    · left; rw [hEq]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩
    · cases a with
      | invoke u inp =>
        obtain ⟨rfl, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) u).stopped <;>
          cases hPh : (node (r.stateAt k) u).phase <;>
          cases inp <;> simp only [hStop, hPh] at hU
        · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
        · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
        all_goals (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩)
      | respond _ _ =>
        obtain ⟨_, _, _, _, hPh, _⟩ := hSt
        rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
      | stop _ => obtain ⟨_, hU⟩ := hSt; left; rw [hU]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩
      | internal _ e => exact Empty.elim e
      | send _ m =>
        obtain ⟨_, _, hM⟩ := hSt
        cases m with
        | query _ =>
          rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩ <;>
            (rw [hPh] at hPk; rw [hU]; left; exact ⟨hPk, rfl, by rw [hPh]; rfl, by rw [hPh]; exact Finset.Subset.refl _⟩)
        | writeMsg _ _ _ =>
          rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
            (rw [hPh] at hPk; rw [hU]; left; exact ⟨hPk, rfl, by rw [hPh]; rfl, by rw [hPh]; exact Finset.Subset.refl _⟩)
        | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩
        | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; rw [hU]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩
      | receive e m =>
        obtain ⟨_, hU⟩ := hSt
        cases hStop : (node (r.stateAt k) i).stopped
        · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
          cases m with
          | query _ | writeMsg _ _ _ => left; rw [hU]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩
          | queryResp opId _ _ =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩)
            · rename_i wv toS rep ms
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 rep).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; left; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩
            · rename_i toS rep bv bt
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
              · simp only [hEqId, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 rep).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; right; right; left; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩
          | writeAck opId wt =>
            cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
            all_goals try (left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩)
            · rename_i wv t toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = t
              · simp only [hEqId, and_self, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; right; left; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩
            · rename_i bv bt toS ack
              by_cases hEqId : opId = (node (r.stateAt k) i).opSeq ∧ wt = bt
              · simp only [hEqId, and_self, ↓reduceIte] at hU
                by_cases hMaj : n < 2 * (insert e.1 ack).card
                · simp only [hMaj, ↓reduceIte] at hU
                  right; right; right; right; rw [hPh] at hPk; exact ⟨hPk.symm, _, _, _, by rw [hU]⟩
                · simp only [hMaj, ↓reduceIte] at hU
                  left; rw [hPh] at hPk; rw [hU]
                  exact ⟨hPk, rfl, rfl, Finset.subset_insert _ _⟩
              · simp only [hEqId, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, by rw [hPh], by rw [hPh]⟩
        · simp only [hStop, ↓reduceIte] at hU; left; rw [hU]; exact ⟨hPk, rfl, rfl, Finset.Subset.refl _⟩

private lemma client_send_enabled {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    (cfg : MWConfig n Val) (i j : Fin n)
    (hStop : (node cfg i).stopped = false)
    (hMem : j ∈ mwPhaseToSend (node cfg i).phase) :
    (tasks hn v0).Enabled ⟨.inl i, .inl j⟩ cfg := by
  cases hPh : (node cfg i).phase with
  | idle => rw [hPh] at hMem; cases hMem
  | ready _ _ _ => rw [hPh] at hMem; cases hMem
  | writeQuery wv toS rep ms =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .writeQuery wv (toS.erase j) rep ms }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.query (node cfg i).opSeq) s'
      ⟨rfl, hStop, Or.inl ⟨wv, toS, rep, ms, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.query (node cfg i).opSeq), cfg', ⟨rfl, rfl⟩, hStep⟩
  | writeBroadcast wv t toS ack =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .writeBroadcast wv t (toS.erase j) ack }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.writeMsg (node cfg i).opSeq wv t) s'
      ⟨rfl, hStop, Or.inl ⟨toS, ack, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.writeMsg (node cfg i).opSeq wv t), cfg', ⟨rfl, rfl⟩, hStep⟩
  | readQuery toS rep bv bt =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .readQuery (toS.erase j) rep bv bt }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.query (node cfg i).opSeq) s'
      ⟨rfl, hStop, Or.inr ⟨toS, rep, bv, bt, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.query (node cfg i).opSeq), cfg', ⟨rfl, rfl⟩, hStep⟩
  | readWriteBack bv bt toS ack =>
    rw [hPh] at hMem
    let s' : NodeState n Val := { node cfg i with phase := .readWriteBack bv bt (toS.erase j) ack }
    obtain ⟨cfg', hStep⟩ := send_enabled_of_node_step cfg (i, j) (.writeMsg (node cfg i).opSeq bv bt) s'
      ⟨rfl, hStop, Or.inr ⟨toS, ack, hPh, rfl, hMem, rfl⟩⟩
    exact ⟨.send (i, j) (.writeMsg (node cfg i).opSeq bv bt), cfg', ⟨rfl, rfl⟩, hStep⟩

private lemma stay_in_phase_preserves {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {i : Fin n} {pk : MWPhaseKind} (hComm : IsCommPhase pk)
    {k1 k2 : Nat} (hle : k1 ≤ k2)
    (hStay : ∀ m, k1 ≤ m → m ≤ k2 → mwPhaseKind (node (r.stateAt m) i).phase = pk) :
    (node (r.stateAt k2) i).opSeq = (node (r.stateAt k1) i).opSeq ∧
    mwPhaseTag (node (r.stateAt k2) i).phase = mwPhaseTag (node (r.stateAt k1) i).phase ∧
    mwPhaseQuorum (node (r.stateAt k1) i).phase ⊆ mwPhaseQuorum (node (r.stateAt k2) i).phase := by
  induction k2, hle using Nat.le_induction with
  | base => exact ⟨rfl, rfl, Finset.Subset.refl _⟩
  | succ m hm ih =>
    have hPkm := hStay m hm (Nat.le_succ m)
    obtain ⟨hSeqM, hTagM, hSubM⟩ := ih (fun u h1 h2 => hStay u h1 (Nat.le_succ_of_le h2))
    rcases comm_phase_step hExec hComm hPkm with ⟨_, hEqS, hEqT, hSub⟩ | hEx
    · exact ⟨hEqS.trans hSeqM, hEqT.trans hTagM, Finset.Subset.trans hSubM hSub⟩
    · exfalso
      have hPkm1 := hStay (m + 1) (Nat.le_succ_of_le hm) le_rfl
      rcases hEx with ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, hR⟩ | ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, _, hR⟩ <;>
        (rw [hR] at hPkm1; cases hPkm1)

private lemma fair_pair_reaches_quorum {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k0 : Nat} {i j : Fin n} (hi : i ∈ Alive) (hj : j ∈ Alive)
    {pk : MWPhaseKind} (hComm : IsCommPhase pk)
    (hPk0 : mwPhaseKind (node (r.stateAt k0) i).phase = pk) :
    ∃ k ≥ k0, mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
      (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) := by
  let q0 := (node (r.stateAt k0) i).opSeq
  let tg0 := mwPhaseTag (node (r.stateAt k0) i).phase
  have hFromWire2 : ∀ k4, k0 ≤ k4 →
      mwPhaseKind (node (r.stateAt k4) i).phase = pk →
      (node (r.stateAt k4) i).opSeq = q0 →
      mwPhaseTag (node (r.stateAt k4) i).phase = tg0 →
      (match (node (r.stateAt k4) i).phase with
       | .writeQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
       | .writeBroadcast _ t _ _ => MWMRMsg.writeAck q0 t ∈ wire (r.stateAt k4) (j, i)
       | .readQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
       | .readWriteBack _ bt _ _ => MWMRMsg.writeAck q0 bt ∈ wire (r.stateAt k4) (j, i)
       | _ => False) →
      ∃ k ≥ k0, mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) := by
    intro k4 hk4 hPk4 hSeq4 hTg4 hW4
    have hDeliv : ∃ k5 ≥ k4, ∃ cfg',
        ((pk = .writeQuery ∨ pk = .readQuery) ∧ ∃ v t, r.events.get? k5 = some (.receive (j, i) (.queryResp q0 v t), cfg')) ∨
        ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ wt, tg0 = some wt ∧ r.events.get? k5 = some (.receive (j, i) (.writeAck q0 wt), cfg')) := by
      cases hPh4 : (node (r.stateAt k4) i).phase <;> rw [hPh4] at hPk4 hTg4 hW4
      · cases hW4
      · obtain ⟨v, t, hm⟩ := hW4
        obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hm
        exact ⟨k5, hge5, cfg', Or.inl ⟨Or.inl hPk4.symm, v, t, hEv5⟩⟩
      · rename_i wv t toS ack
        obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hW4
        exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inl hPk4.symm, t, hTg4.symm, hEv5⟩⟩
      · obtain ⟨v, t, hm⟩ := hW4
        obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hm
        exact ⟨k5, hge5, cfg', Or.inl ⟨Or.inr hPk4.symm, v, t, hEv5⟩⟩
      · rename_i bv bt toS ack
        obtain ⟨k5, hge5, cfg', hEv5⟩ := fair_wire_delivers fair hW4
        exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inr hPk4.symm, bt, hTg4.symm, hEv5⟩⟩
      · cases hW4
    obtain ⟨k5, hge5, cfg', hEvCase⟩ := hDeliv
    by_cases hLeft : ∃ k, k4 ≤ k ∧ k ≤ k5 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk4 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk5 : mwPhaseKind (node (r.stateAt k5) i).phase = pk := hLeft k5 hge5 le_rfl
      have hPres := stay_in_phase_preserves fair.1 hComm hge5 hLeft
      have hSeq5 : (node (r.stateAt k5) i).opSeq = q0 := hPres.1.trans hSeq4
      have hTg5 : mwPhaseTag (node (r.stateAt k5) i).phase = tg0 := hPres.2.1.trans hTg4
      refine ⟨k5 + 1, le_trans hk4 (Nat.le_succ_of_le hge5), ?_⟩
      rcases hEvCase with ⟨hQCase, v, t, hEv5⟩ | ⟨hBCase, wt, hTgEq, hEv5⟩
      · rcases node_step_of_exec fair.1 hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
          rcases hQCase with rfl | rfl <;>
            (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5; all_goals try cases hPk5)
          · rename_i wv5 toS5 rep5 ms5
            simp only [hPh5, hSeq5, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j rep5).card
            · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact ⟨rfl, Finset.mem_insert_self j _⟩
          · rename_i toS5 rep5 bv5 bt5
            simp only [hPh5, hSeq5, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j rep5).card
            · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact ⟨rfl, Finset.mem_insert_self j _⟩
      · rcases node_step_of_exec fair.1 hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
          rcases hBCase with rfl | rfl <;>
            (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5 hTg5; all_goals try cases hPk5)
          · rename_i wv5 t5 toS5 ack5
            have hWt : wt = t5 := Option.some.inj (hTgEq.symm.trans hTg5.symm)
            simp only [hPh5, hSeq5, hWt, and_self, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j ack5).card
            · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact ⟨rfl, Finset.mem_insert_self j _⟩
          · rename_i bv5 bt5 toS5 ack5
            have hWt : wt = bt5 := Option.some.inj (hTgEq.symm.trans hTg5.symm)
            simp only [hPh5, hSeq5, hWt, and_self, ↓reduceIte] at hU
            by_cases hMaj : n < 2 * (insert j ack5).card
            · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
            · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact ⟨rfl, Finset.mem_insert_self j _⟩
  have hFromOutbox : ∀ k3, k0 ≤ k3 →
      mwPhaseKind (node (r.stateAt k3) i).phase = pk →
      (node (r.stateAt k3) i).opSeq = q0 →
      mwPhaseTag (node (r.stateAt k3) i).phase = tg0 →
      (match (node (r.stateAt k3) i).phase with
       | .writeQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
       | .writeBroadcast _ t _ _ => MWMRMsg.writeAck q0 t ∈ (node (r.stateAt k3) j).outbox i
       | .readQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
       | .readWriteBack _ bt _ _ => MWMRMsg.writeAck q0 bt ∈ (node (r.stateAt k3) j).outbox i
       | _ => False) →
      ∃ k ≥ k0, mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) := by
    intro k3 hk3 hPk3 hSeq3 hTg3 hOB3
    have hSent : ∃ k4 ≥ k3, ∃ cfg',
        ((pk = .writeQuery ∨ pk = .readQuery) ∧ ∃ v t, r.events.get? k4 = some (.send (j, i) (.queryResp q0 v t), cfg')) ∨
        ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ wt, tg0 = some wt ∧ r.events.get? k4 = some (.send (j, i) (.writeAck q0 wt), cfg')) := by
      cases hPh3 : (node (r.stateAt k3) i).phase <;> rw [hPh3] at hPk3 hTg3 hOB3
      · cases hOB3
      · obtain ⟨v, t, hm⟩ := hOB3
        obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hm
        exact ⟨k4, hge4, cfg', Or.inl ⟨Or.inl hPk3.symm, v, t, hEv4⟩⟩
      · rename_i wv t toS ack
        obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hOB3
        exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inl hPk3.symm, t, hTg3.symm, hEv4⟩⟩
      · obtain ⟨v, t, hm⟩ := hOB3
        obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hm
        exact ⟨k4, hge4, cfg', Or.inl ⟨Or.inr hPk3.symm, v, t, hEv4⟩⟩
      · rename_i bv bt toS ack
        obtain ⟨k4, hge4, cfg', hEv4⟩ := fair_outbox_sends fair hAlive hj hOB3
        exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inr hPk3.symm, bt, hTg3.symm, hEv4⟩⟩
      · cases hOB3
    obtain ⟨k4, hge4, cfg', hEvCase⟩ := hSent
    by_cases hLeft : ∃ k, k3 ≤ k ∧ k ≤ k4 + 1 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk3 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk4 : mwPhaseKind (node (r.stateAt (k4 + 1)) i).phase = pk := hLeft (k4 + 1) (Nat.le_succ_of_le hge4) le_rfl
      have hPres := stay_in_phase_preserves fair.1 hComm (Nat.le_succ_of_le hge4) hLeft
      have hSeq4 : (node (r.stateAt (k4 + 1)) i).opSeq = q0 := hPres.1.trans hSeq3
      have hTg4 : mwPhaseTag (node (r.stateAt (k4 + 1)) i).phase = tg0 := hPres.2.1.trans hTg3
      apply hFromWire2 (k4 + 1) (le_trans hk3 (Nat.le_succ_of_le hge4)) hPk4 hSeq4 hTg4
      rcases hEvCase with ⟨hQCase, v, t, hEv4⟩ | ⟨hBCase, wt, hTgEq, hEv4⟩
      · have hW := wire_send_of_exec fair.1 hEv4
        rcases hQCase with rfl | rfl <;>
          (cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4; all_goals try cases hPk4)
        · exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
        · exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
      · have hW := wire_send_of_exec fair.1 hEv4
        rcases hBCase with rfl | rfl <;>
          (cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4 hTg4; all_goals try cases hPk4)
        · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg4.symm)
          subst hWt; simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
        · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg4.symm)
          subst hWt; simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
  have hFromWire1 : ∀ k2, k0 ≤ k2 →
      mwPhaseKind (node (r.stateAt k2) i).phase = pk →
      (node (r.stateAt k2) i).opSeq = q0 →
      mwPhaseTag (node (r.stateAt k2) i).phase = tg0 →
      (match (node (r.stateAt k2) i).phase with
       | .writeQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
       | .writeBroadcast wv t _ _ => MWMRMsg.writeMsg q0 wv t ∈ wire (r.stateAt k2) (i, j)
       | .readQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
       | .readWriteBack bv bt _ _ => MWMRMsg.writeMsg q0 bv bt ∈ wire (r.stateAt k2) (i, j)
       | _ => False) →
      ∃ k ≥ k0, mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) := by
    intro k2 hk2 hPk2 hSeq2 hTg2 hW2
    have hDeliv : ∃ k3 ≥ k2, ∃ cfg',
        ((pk = .writeQuery ∨ pk = .readQuery) ∧ r.events.get? k3 = some (.receive (i, j) (.query q0), cfg')) ∨
        ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ v wt, tg0 = some wt ∧ r.events.get? k3 = some (.receive (i, j) (.writeMsg q0 v wt), cfg')) := by
      cases hPh2 : (node (r.stateAt k2) i).phase <;> rw [hPh2] at hPk2 hTg2 hW2
      · cases hW2
      · obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inl ⟨Or.inl hPk2.symm, hEv3⟩⟩
      · rename_i wv t toS ack
        obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inl hPk2.symm, wv, t, hTg2.symm, hEv3⟩⟩
      · obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inl ⟨Or.inr hPk2.symm, hEv3⟩⟩
      · rename_i bv bt toS ack
        obtain ⟨k3, hge3, cfg', hEv3⟩ := fair_wire_delivers fair hW2
        exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inr hPk2.symm, bv, bt, hTg2.symm, hEv3⟩⟩
      · cases hW2
    obtain ⟨k3, hge3, cfg', hEvCase⟩ := hDeliv
    by_cases hLeft : ∃ k, k2 ≤ k ∧ k ≤ k3 + 1 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
    · obtain ⟨k, hge, _, hNe⟩ := hLeft
      exact ⟨k, le_trans hk2 hge, Or.inl hNe⟩
    · push Not at hLeft
      have hPk3 : mwPhaseKind (node (r.stateAt (k3 + 1)) i).phase = pk := hLeft (k3 + 1) (Nat.le_succ_of_le hge3) le_rfl
      have hPres := stay_in_phase_preserves fair.1 hComm (Nat.le_succ_of_le hge3) hLeft
      have hSeq3 : (node (r.stateAt (k3 + 1)) i).opSeq = q0 := hPres.1.trans hSeq2
      have hTg3 : mwPhaseTag (node (r.stateAt (k3 + 1)) i).phase = tg0 := hPres.2.1.trans hTg2
      apply hFromOutbox (k3 + 1) (le_trans hk2 (Nat.le_succ_of_le hge3)) hPk3 hSeq3 hTg3
      rcases hEvCase with ⟨hQCase, hEv3⟩ | ⟨hBCase, v, wt, hTgEq, hEv3⟩
      · rcases node_step_of_exec fair.1 hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
          rcases hQCase with rfl | rfl <;>
            (cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3; all_goals try cases hPk3)
          · exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
          · exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
      · rcases node_step_of_exec fair.1 hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
          rcases hBCase with rfl | rfl <;>
            (cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3 hTg3; all_goals try cases hPk3)
          · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg3.symm)
            subst hWt; simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
          · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg3.symm)
            subst hWt; simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
  have hStage := abd_mwmr_pipeline_invariant fair.1 hAlive k0 i hi j hj
  simp only [MWMRPairStage] at hStage
  have hFromToSend : j ∈ mwPhaseToSend (node (r.stateAt k0) i).phase →
      ∃ k ≥ k0, mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) := by
    intro hToS0
    have hAdv := fair_stage_advance fair ⟨.inl i, .inl j⟩
      (fun k => mwPhaseKind (node (r.stateAt k) i).phase = pk ∧
        (node (r.stateAt k) i).opSeq = q0 ∧ mwPhaseTag (node (r.stateAt k) i).phase = tg0 ∧
        j ∈ mwPhaseToSend (node (r.stateAt k) i).phase)
      (fun k => mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
        (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ (node (r.stateAt k) i).opSeq = q0 ∧
          mwPhaseTag (node (r.stateAt k) i).phase = tg0 ∧
          (match (node (r.stateAt k) i).phase with
           | .writeQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
           | .writeBroadcast wv t _ _ => MWMRMsg.writeMsg q0 wv t ∈ wire (r.stateAt k) (i, j)
           | .readQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
           | .readWriteBack bv bt _ _ => MWMRMsg.writeMsg q0 bv bt ∈ wire (r.stateAt k) (i, j)
           | _ => False)))
      ⟨hPk0, rfl, rfl, hToS0⟩
      (by
        intro k _ ⟨hPk, hSeq, hTg, hToS⟩
        rcases comm_phase_step fair.1 hComm hPk with ⟨hPk1, hSeq1, hTg1, _⟩ | hEx
        · by_cases hStill : j ∈ mwPhaseToSend (node (r.stateAt (k + 1)) i).phase
          · left; exact ⟨hPk1, hSeq1.trans hSeq, hTg1.trans hTg, hStill⟩
          · right; right; refine ⟨hPk1, hSeq1.trans hSeq, hTg1.trans hTg, ?_⟩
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
                    rcases hM with ⟨_, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩ <;>
                    · have hJe : e.2 = j := by
                        by_contra hne
                        exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                      have hE : e = (i, j) := Prod.ext hSrc hJe
                      have hW := wire_send_of_exec fair.1 hEv
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                  | writeMsg opId v t =>
                    rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
                    · have hJe : e.2 = j := by
                        by_contra hne
                        exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                      have hE : e = (i, j) := Prod.ext hSrc hJe
                      have hW := wire_send_of_exec fair.1 hEv
                      simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                      rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                  | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | receive _ m =>
                  obtain ⟨_, hU⟩ := hSt
                  simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
                  exfalso
                  cases m with
                  | query _ | writeMsg _ _ _ => exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | queryResp _ _ _ | writeAck _ _ =>
                    cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                    all_goals try exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    all_goals (split_ifs at hU <;> first
                      | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                      | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hToS; exact hToS)
                      | (simp only [Path.stateAt, hEv] at hPk1; rw [hU] at hPk1; rw [← hPk, hPh] at hPk1; simp [mwPhaseKind] at hPk1))
                | invoke u inp =>
                  obtain ⟨rfl, hU⟩ := hSt
                  exfalso
                  cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hAlive u hi k, hPh] at hU
                  · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                  · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                  all_goals exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | respond _ _ => obtain ⟨_, _, _, _, hPh, _⟩ := hSt; rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                | stop _ => obtain ⟨_, hU⟩ := hSt; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                | internal _ e => exact Empty.elim e
        · right; left
          rcases hEx with ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, hR⟩ | ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, _, hR⟩ <;>
            (rw [hR]; intro h; cases h))
      (by intro k _ ⟨_, _, _, hToS⟩; exact client_send_enabled (r.stateAt k) i j (hAlive i hi k) hToS)
      (by
        intro k _ a cfg' ⟨hPk, hSeq, hTg, _⟩ hEv hMem
        cases a with
        | send e ms =>
          cases ms with
          | query opId =>
            have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
            subst hE
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
            · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
            · obtain ⟨_, _, hM⟩ := hSt
              rcases hM with ⟨_, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩ <;>
              · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                  by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq,
                  by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hTg; exact hTg, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [wire_send_of_exec fair.1 hEv, ← hSeq, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
          | writeMsg opId v t =>
            have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
            subst hE
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
            · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
            · obtain ⟨_, _, hM⟩ := hSt
              rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
              · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                  by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq,
                  by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hTg; exact hTg, ?_⟩
                simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                rw [wire_send_of_exec fair.1 hEv, ← hSeq, ← hOpId]
                exact List.mem_append_right _ List.mem_cons_self
          | _ => cases hMem
        | _ => cases hMem)
    obtain ⟨k1, hge1, hRes⟩ := hAdv
    rcases hRes with hNe | ⟨hPk1, hSeq1, hTg1, hW1⟩
    · exact ⟨k1, hge1, Or.inl hNe⟩
    · exact hFromWire1 k1 hge1 hPk1 hSeq1 hTg1 hW1
  cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hStage
  · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hStage with h1 | h2 | h3 | h4 | h5
    · exact hFromToSend (by rw [hPh0]; exact h1)
    · exact hFromWire1 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
    · exact hFromOutbox k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
    · exact hFromWire2 k0 le_rfl (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
    · exact ⟨k0, le_rfl, Or.inr ⟨by rw [hPh0]; exact hPk0, by rw [hPh0]; exact h5⟩⟩
  · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0

private lemma fair_comm_phase_exits {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)} (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {i : Fin n} (hi : i ∈ Alive) {pk : MWPhaseKind} (hComm : IsCommPhase pk) :
    ∀ d k0, (Alive \ mwPhaseQuorum (node (r.stateAt k0) i).phase).card ≤ d →
      mwPhaseKind (node (r.stateAt k0) i).phase = pk →
      ∃ k ≥ k0, NextPhaseOf pk (node (r.stateAt k) i).phase := by
  intro d
  induction d with
  | zero =>
    intro k0 hCard hPk0
    exfalso
    have hEmpty : Alive \ mwPhaseQuorum (node (r.stateAt k0) i).phase = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hCard)
    have hSub : Alive ⊆ mwPhaseQuorum (node (r.stateAt k0) i).phase := Finset.sdiff_eq_empty_iff_subset.mp hEmpty
    have hCardLe := Finset.card_le_card hSub
    have hSubMaj := abd_mwmr_submajority_invariant fair.1 k0 i
    cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hCardLe hSubMaj
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
  | succ d ih =>
    intro k0 hCard hPk0
    have hSubMaj := abd_mwmr_submajority_invariant fair.1 k0 i
    have hNotSub : ¬ (Alive ⊆ mwPhaseQuorum (node (r.stateAt k0) i).phase) := by
      intro hSub
      have hCardLe := Finset.card_le_card hSub
      cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hCardLe hSubMaj
      · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
      · simp only [mwPhaseQuorum] at hCardLe; omega
      · simp only [mwPhaseQuorum] at hCardLe; omega
      · simp only [mwPhaseQuorum] at hCardLe; omega
      · simp only [mwPhaseQuorum] at hCardLe; omega
      · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
    obtain ⟨j, hjAlive, hjNotQ⟩ := Finset.not_subset.mp hNotSub
    obtain ⟨k1, hge1, hRes⟩ := fair_pair_reaches_quorum fair hAlive hi hjAlive hComm hPk0
    have hFirstExit : ∀ m, k0 ≤ m → mwPhaseKind (node (r.stateAt m) i).phase ≠ pk →
        ∃ k ≥ k0, NextPhaseOf pk (node (r.stateAt k) i).phase := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => intro hNe; exact absurd hPk0 hNe
      | succ t ht ihE =>
        intro hNe
        by_cases hT : mwPhaseKind (node (r.stateAt t) i).phase = pk
        · rcases comm_phase_step fair.1 hComm hT with ⟨hStill, _, _, _⟩ | hEx
          · exact absurd hStill hNe
          · exact ⟨t + 1, Nat.le_succ_of_le ht, hEx⟩
        · exact ihE hT
    rcases hRes with hNe | ⟨hPk1, hjInQ1⟩
    · exact hFirstExit k1 hge1 hNe
    · by_cases hExited : ∃ m, k0 ≤ m ∧ m ≤ k1 ∧ mwPhaseKind (node (r.stateAt m) i).phase ≠ pk
      · obtain ⟨m, hm0, _, hNe⟩ := hExited
        exact hFirstExit m hm0 hNe
      · push Not at hExited
        have hGrow := (stay_in_phase_preserves fair.1 hComm hge1 hExited).2.2
        have hSSub : Alive \ mwPhaseQuorum (node (r.stateAt k1) i).phase ⊂
            Alive \ mwPhaseQuorum (node (r.stateAt k0) i).phase := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.sdiff_subset_sdiff (Finset.Subset.refl _) hGrow, ?_⟩
          intro hEq
          have hj0 : j ∈ Alive \ mwPhaseQuorum (node (r.stateAt k0) i).phase := Finset.mem_sdiff.mpr ⟨hjAlive, hjNotQ⟩
          rw [← hEq] at hj0
          exact (Finset.mem_sdiff.mp hj0).2 hjInQ1
        have hLtCard := Finset.card_lt_card hSSub
        obtain ⟨k2, hge2, hEx2⟩ := ih k1 (by omega) hPk1
        exact ⟨k2, le_trans hge1 hge2, hEx2⟩

/-- **MWMR ABD Wait-Free Fault-Tolerant Liveness (`f < n / 2` crash-stop failures)**:
Under weak fairness (`IsFairExecution (tasks hn v0)`) and any surviving strict majority
`Alive` (`n < 2 * Alive.card`), every active (non-idle) read or write at any surviving process
`i ∈ Alive` eventually responds! -/
theorem abd_mwmr_eventually_responds {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)}
    (hMaj : n < 2 * Alive.card)
    (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n}
    (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, ∃ out cfg', r.events.get? k = some (.respond i out, cfg') := by
  have hFromReady : ∀ k1 out t Q, k0 ≤ k1 → (node (r.stateAt k1) i).phase = .ready out t Q →
      ∃ k ≥ k1, ∃ out' cfg', r.events.get? k = some (.respond i out', cfg') := by
    intro k1 out t Q _ hPh1
    have hAdv := fair_stage_advance fair ⟨.inl i, .inr (.inr ())⟩
      (fun k => (node (r.stateAt k) i).phase = .ready out t Q)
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
              obtain ⟨rfl, hU⟩ := hSt; simp only [hAlive u hi k, hPh] at hU
              left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | respond u out' =>
              obtain ⟨rfl, _, _, _, _, _⟩ := hSt
              right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
            | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | internal _ e => exact Empty.elim e
            | send _ m =>
              obtain ⟨_, _, hM⟩ := hSt
              cases m with
              | query _ => rcases hM with ⟨_, _, _, _, hPh', _, _, _⟩ | ⟨_, _, _, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | receive _ m =>
              obtain ⟨_, hU⟩ := hSt; simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | queryResp _ _ _ | writeAck _ _ => simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
      (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t Q (hAlive i hi k) hPh)
      (by
        intro k hk1 a cfg' _ hEv hMem
        cases a with
        | respond u out' => have hu : u = i := hMem; subst hu; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
        | _ => cases hMem)
    obtain ⟨_, _, k', _, hk1, out', cfg', hEv⟩ := hAdv
    exact ⟨k', hk1, out', cfg', hEv⟩
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t Q => exact hFromReady k0 out t Q le_rfl hPh0
  | writeBroadcast wv t toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, t', Q', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 .ack t' Q' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inr rfl)))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', Q', hR1⟩
    · cases hC
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 (.value bv') bt' Q' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
  | writeQuery wv toS rep ms =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inl rfl)
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, wv1, t1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨_, t2, Q2, hR2⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 .ack t2 Q2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
      · cases hC
      · cases hC
    · cases hC
    · cases hC
    · cases hC
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inl rfl)))
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inr rfl)))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, Q2, hR2⟩
      · cases hC
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 (.value bv2) bt2 Q2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
    · cases hC


/-! ## §5.3 Parallel `O(ℓ + d)` Elapsed Time Bound (`3ℓ + 4d_wire + 2d_outbox`, independent of `n`) -/

def WireDeliveryCap {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (time : Nat → ℝ≥0) (d_wire : ℝ≥0) : Prop :=
  ∀ k e m, m ∈ wire (r.stateAt k) e →
    ∃ k' ≥ k, (∃ cfg', r.events.get? k' = some (.receive e m, cfg')) ∧
      time (k' + 1) ≤ time k + d_wire

def OutboxDrainCap {n : Nat} {Val : Type}
    (r : Path (MWConfig n Val) (MWAct n Val)) (Alive : Finset (Fin n))
    (time : Nat → ℝ≥0) (d_outbox : ℝ≥0) : Prop :=
  ∀ k j dst m, j ∈ Alive → m ∈ (node (r.stateAt k) j).outbox dst →
    ∃ k' ≥ k, (∃ cfg', r.events.get? k' = some (.send (j, dst) m, cfg')) ∧
      time (k' + 1) ≤ time k + d_outbox

private lemma timed_comm_phase_exits {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    {bound : (tasks hn v0).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network hn v0))
    (clock : r.Admissible (tasks hn v0) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {pk : MWPhaseKind}
    (hComm : IsCommPhase pk)
    (hPk0 : mwPhaseKind (node (r.stateAt k0) i).phase = pk) :
    ∃ k ≥ k0, NextPhaseOf pk (node (r.stateAt k) i).phase ∧
      time k ≤ time k0 + (ell + 2 * d_wire + d_outbox) := by
  classical
  let q0 := (node (r.stateAt k0) i).opSeq
  let tg0 := mwPhaseTag (node (r.stateAt k0) i).phase
  let Δ : ℝ≥0 := ell + 2 * d_wire + d_outbox
  have hEachJ : ∀ j ∈ Alive, ∃ k ≥ k0,
      (mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) ∧
      time k ≤ time k0 + Δ := by
    intro j hj
    have hFromWire2 : ∀ k4, k0 ≤ k4 → time k4 ≤ time k0 + (ell + d_wire + d_outbox) →
        mwPhaseKind (node (r.stateAt k4) i).phase = pk →
        (node (r.stateAt k4) i).opSeq = q0 →
        mwPhaseTag (node (r.stateAt k4) i).phase = tg0 →
        (match (node (r.stateAt k4) i).phase with
         | .writeQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
         | .writeBroadcast _ t _ _ => MWMRMsg.writeAck q0 t ∈ wire (r.stateAt k4) (j, i)
         | .readQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ wire (r.stateAt k4) (j, i)
         | .readWriteBack _ bt _ _ => MWMRMsg.writeAck q0 bt ∈ wire (r.stateAt k4) (j, i)
         | _ => False) →
        ∃ k ≥ k0, (mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k4 hk4 hT4 hPk4 hSeq4 hTg4 hW4
      have hDeliv : ∃ k5 ≥ k4, ∃ cfg',
          (((pk = .writeQuery ∨ pk = .readQuery) ∧ ∃ v t, r.events.get? k5 = some (.receive (j, i) (.queryResp q0 v t), cfg')) ∨
           ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ wt, tg0 = some wt ∧ r.events.get? k5 = some (.receive (j, i) (.writeAck q0 wt), cfg'))) ∧
          time (k5 + 1) ≤ time k4 + d_wire := by
        cases hPh4 : (node (r.stateAt k4) i).phase <;> rw [hPh4] at hPk4 hTg4 hW4
        · cases hW4
        · obtain ⟨v, t, hm⟩ := hW4
          obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hm
          exact ⟨k5, hge5, cfg', Or.inl ⟨Or.inl hPk4.symm, v, t, hEv5⟩, hT5⟩
        · rename_i wv t toS ack
          obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hW4
          exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inl hPk4.symm, t, hTg4.symm, hEv5⟩, hT5⟩
        · obtain ⟨v, t, hm⟩ := hW4
          obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hm
          exact ⟨k5, hge5, cfg', Or.inl ⟨Or.inr hPk4.symm, v, t, hEv5⟩, hT5⟩
        · rename_i bv bt toS ack
          obtain ⟨k5, hge5, ⟨cfg', hEv5⟩, hT5⟩ := wireCap k4 (j, i) _ hW4
          exact ⟨k5, hge5, cfg', Or.inr ⟨Or.inr hPk4.symm, bt, hTg4.symm, hEv5⟩, hT5⟩
        · cases hW4
      obtain ⟨k5, hge5, cfg', hEvCase, hT5⟩ := hDeliv
      have hT5B : time (k5 + 1) ≤ time k0 + Δ := by simp only [Δ]; linarith [hT5, hT4]
      by_cases hLeft : ∃ k, k4 ≤ k ∧ k ≤ k5 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        exact ⟨k, le_trans hk4 hge, Or.inl hNe, le_trans (clock.mono (Nat.le_succ_of_le hle)) hT5B⟩
      · push Not at hLeft
        have hPk5 : mwPhaseKind (node (r.stateAt k5) i).phase = pk := hLeft k5 hge5 le_rfl
        have hPres := stay_in_phase_preserves hExec hComm hge5 hLeft
        have hSeq5 : (node (r.stateAt k5) i).opSeq = q0 := hPres.1.trans hSeq4
        have hTg5 : mwPhaseTag (node (r.stateAt k5) i).phase = tg0 := hPres.2.1.trans hTg4
        refine ⟨k5 + 1, le_trans hk4 (Nat.le_succ_of_le hge5), ?_, hT5B⟩
        rcases hEvCase with ⟨hQCase, v, t, hEv5⟩ | ⟨hBCase, wt, hTgEq, hEv5⟩
        · rcases node_step_of_exec hExec hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
            rcases hQCase with rfl | rfl <;>
              (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5; all_goals try cases hPk5)
            · rename_i wv5 toS5 rep5 ms5
              simp only [hPh5, hSeq5, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j rep5).card
              · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
            · rename_i toS5 rep5 bv5 bt5
              simp only [hPh5, hSeq5, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j rep5).card
              · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
        · rcases node_step_of_exec hExec hEv5 i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive i hi k5, Bool.false_eq_true, ↓reduceIte] at hU
            rcases hBCase with rfl | rfl <;>
              (cases hPh5 : (node (r.stateAt k5) i).phase <;> rw [hPh5] at hPk5 hTg5; all_goals try cases hPk5)
            · rename_i wv5 t5 toS5 ack5
              have hWt : wt = t5 := Option.some.inj (hTgEq.symm.trans hTg5.symm)
              simp only [hPh5, hSeq5, hWt, and_self, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j ack5).card
              · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
            · rename_i bv5 bt5 toS5 ack5
              have hWt : wt = bt5 := Option.some.inj (hTgEq.symm.trans hTg5.symm)
              simp only [hPh5, hSeq5, hWt, and_self, ↓reduceIte] at hU
              by_cases hMaj : n < 2 * (insert j ack5).card
              · simp only [hMaj, ↓reduceIte] at hU; left; simp only [Path.stateAt, hEv5]; rw [hU]; intro h; cases h
              · simp only [hMaj, ↓reduceIte] at hU; right; simp only [Path.stateAt, hEv5]; rw [hU]; exact Finset.mem_insert_self j _
    have hFromOutbox : ∀ k3, k0 ≤ k3 → time k3 ≤ time k0 + (ell + d_wire) →
        mwPhaseKind (node (r.stateAt k3) i).phase = pk →
        (node (r.stateAt k3) i).opSeq = q0 →
        mwPhaseTag (node (r.stateAt k3) i).phase = tg0 →
        (match (node (r.stateAt k3) i).phase with
         | .writeQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
         | .writeBroadcast _ t _ _ => MWMRMsg.writeAck q0 t ∈ (node (r.stateAt k3) j).outbox i
         | .readQuery _ _ _ _ => ∃ v t, MWMRMsg.queryResp q0 v t ∈ (node (r.stateAt k3) j).outbox i
         | .readWriteBack _ bt _ _ => MWMRMsg.writeAck q0 bt ∈ (node (r.stateAt k3) j).outbox i
         | _ => False) →
        ∃ k ≥ k0, (mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k3 hk3 hT3 hPk3 hSeq3 hTg3 hOB3
      have hSent : ∃ k4 ≥ k3, ∃ cfg',
          (((pk = .writeQuery ∨ pk = .readQuery) ∧ ∃ v t, r.events.get? k4 = some (.send (j, i) (.queryResp q0 v t), cfg')) ∨
           ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ wt, tg0 = some wt ∧ r.events.get? k4 = some (.send (j, i) (.writeAck q0 wt), cfg'))) ∧
          time (k4 + 1) ≤ time k3 + d_outbox := by
        cases hPh3 : (node (r.stateAt k3) i).phase <;> rw [hPh3] at hPk3 hTg3 hOB3
        · cases hOB3
        · obtain ⟨v, t, hm⟩ := hOB3
          obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hm
          exact ⟨k4, hge4, cfg', Or.inl ⟨Or.inl hPk3.symm, v, t, hEv4⟩, hT4⟩
        · rename_i wv t toS ack
          obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hOB3
          exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inl hPk3.symm, t, hTg3.symm, hEv4⟩, hT4⟩
        · obtain ⟨v, t, hm⟩ := hOB3
          obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hm
          exact ⟨k4, hge4, cfg', Or.inl ⟨Or.inr hPk3.symm, v, t, hEv4⟩, hT4⟩
        · rename_i bv bt toS ack
          obtain ⟨k4, hge4, ⟨cfg', hEv4⟩, hT4⟩ := outboxCap k3 j i _ hj hOB3
          exact ⟨k4, hge4, cfg', Or.inr ⟨Or.inr hPk3.symm, bt, hTg3.symm, hEv4⟩, hT4⟩
        · cases hOB3
      obtain ⟨k4, hge4, cfg', hEvCase, hT4⟩ := hSent
      have hT4B : time (k4 + 1) ≤ time k0 + (ell + d_wire + d_outbox) := by linarith [hT4, hT3]
      by_cases hLeft : ∃ k, k3 ≤ k ∧ k ≤ k4 + 1 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        have hTk : time k ≤ time k0 + Δ := by
          calc time k ≤ time (k4 + 1) := clock.mono hle
            _ ≤ time k0 + (ell + d_wire + d_outbox) := hT4B
            _ ≤ time k0 + Δ := by simp only [Δ]; linarith
        exact ⟨k, le_trans hk3 hge, Or.inl hNe, hTk⟩
      · push Not at hLeft
        have hPk4 : mwPhaseKind (node (r.stateAt (k4 + 1)) i).phase = pk := hLeft (k4 + 1) (Nat.le_succ_of_le hge4) le_rfl
        have hPres := stay_in_phase_preserves hExec hComm (Nat.le_succ_of_le hge4) hLeft
        have hSeq4 : (node (r.stateAt (k4 + 1)) i).opSeq = q0 := hPres.1.trans hSeq3
        have hTg4 : mwPhaseTag (node (r.stateAt (k4 + 1)) i).phase = tg0 := hPres.2.1.trans hTg3
        apply hFromWire2 (k4 + 1) (le_trans hk3 (Nat.le_succ_of_le hge4)) hT4B hPk4 hSeq4 hTg4
        rcases hEvCase with ⟨hQCase, v, t, hEv4⟩ | ⟨hBCase, wt, hTgEq, hEv4⟩
        · have hW := wire_send_of_exec hExec hEv4
          rcases hQCase with rfl | rfl <;>
            (cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4; all_goals try cases hPk4)
          · exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
          · exact ⟨v, t, by simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self⟩
        · have hW := wire_send_of_exec hExec hEv4
          rcases hBCase with rfl | rfl <;>
            (cases hPh4 : (node (r.stateAt (k4 + 1)) i).phase <;> rw [hPh4] at hPk4 hTg4; all_goals try cases hPk4)
          · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg4.symm)
            subst hWt; simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
          · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg4.symm)
            subst hWt; simp only [Path.stateAt, hEv4]; rw [hW]; exact List.mem_append_right _ List.mem_cons_self
    have hFromWire1 : ∀ k2, k0 ≤ k2 → time k2 ≤ time k0 + ell →
        mwPhaseKind (node (r.stateAt k2) i).phase = pk →
        (node (r.stateAt k2) i).opSeq = q0 →
        mwPhaseTag (node (r.stateAt k2) i).phase = tg0 →
        (match (node (r.stateAt k2) i).phase with
         | .writeQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
         | .writeBroadcast wv t _ _ => MWMRMsg.writeMsg q0 wv t ∈ wire (r.stateAt k2) (i, j)
         | .readQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k2) (i, j)
         | .readWriteBack bv bt _ _ => MWMRMsg.writeMsg q0 bv bt ∈ wire (r.stateAt k2) (i, j)
         | _ => False) →
        ∃ k ≥ k0, (mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro k2 hk2 hT2 hPk2 hSeq2 hTg2 hW2
      have hDeliv : ∃ k3 ≥ k2, ∃ cfg',
          (((pk = .writeQuery ∨ pk = .readQuery) ∧ r.events.get? k3 = some (.receive (i, j) (.query q0), cfg')) ∨
           ((pk = .writeBroadcast ∨ pk = .readWriteBack) ∧ ∃ v wt, tg0 = some wt ∧ r.events.get? k3 = some (.receive (i, j) (.writeMsg q0 v wt), cfg'))) ∧
          time (k3 + 1) ≤ time k2 + d_wire := by
        cases hPh2 : (node (r.stateAt k2) i).phase <;> rw [hPh2] at hPk2 hTg2 hW2
        · cases hW2
        · obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inl ⟨Or.inl hPk2.symm, hEv3⟩, hT3⟩
        · rename_i wv t toS ack
          obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inl hPk2.symm, wv, t, hTg2.symm, hEv3⟩, hT3⟩
        · obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inl ⟨Or.inr hPk2.symm, hEv3⟩, hT3⟩
        · rename_i bv bt toS ack
          obtain ⟨k3, hge3, ⟨cfg', hEv3⟩, hT3⟩ := wireCap k2 (i, j) _ hW2
          exact ⟨k3, hge3, cfg', Or.inr ⟨Or.inr hPk2.symm, bv, bt, hTg2.symm, hEv3⟩, hT3⟩
        · cases hW2
      obtain ⟨k3, hge3, cfg', hEvCase, hT3⟩ := hDeliv
      have hT3B : time (k3 + 1) ≤ time k0 + (ell + d_wire) := by linarith [hT3, hT2]
      by_cases hLeft : ∃ k, k2 ≤ k ∧ k ≤ k3 + 1 ∧ mwPhaseKind (node (r.stateAt k) i).phase ≠ pk
      · obtain ⟨k, hge, hle, hNe⟩ := hLeft
        have hTk : time k ≤ time k0 + Δ := by
          calc time k ≤ time (k3 + 1) := clock.mono hle
            _ ≤ time k0 + (ell + d_wire) := hT3B
            _ ≤ time k0 + Δ := by simp only [Δ]; linarith
        exact ⟨k, le_trans hk2 hge, Or.inl hNe, hTk⟩
      · push Not at hLeft
        have hPk3 : mwPhaseKind (node (r.stateAt (k3 + 1)) i).phase = pk := hLeft (k3 + 1) (Nat.le_succ_of_le hge3) le_rfl
        have hPres := stay_in_phase_preserves hExec hComm (Nat.le_succ_of_le hge3) hLeft
        have hSeq3 : (node (r.stateAt (k3 + 1)) i).opSeq = q0 := hPres.1.trans hSeq2
        have hTg3 : mwPhaseTag (node (r.stateAt (k3 + 1)) i).phase = tg0 := hPres.2.1.trans hTg2
        apply hFromOutbox (k3 + 1) (le_trans hk2 (Nat.le_succ_of_le hge3)) hT3B hPk3 hSeq3 hTg3
        rcases hEvCase with ⟨hQCase, hEv3⟩ | ⟨hBCase, v, wt, hTgEq, hEv3⟩
        · rcases node_step_of_exec hExec hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
            rcases hQCase with rfl | rfl <;>
              (cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3; all_goals try cases hPk3)
            · exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
            · exact ⟨_, _, by simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self⟩
        · rcases node_step_of_exec hExec hEv3 j with ⟨hAbs, _⟩ | ⟨_, hSt⟩
          · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hAbs
          · obtain ⟨_, hU⟩ := hSt
            simp only [hAlive j hj k3, Bool.false_eq_true, ↓reduceIte] at hU
            rcases hBCase with rfl | rfl <;>
              (cases hPh3 : (node (r.stateAt (k3 + 1)) i).phase <;> rw [hPh3] at hPk3 hTg3; all_goals try cases hPk3)
            · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg3.symm)
              subst hWt; simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
            · have hWt : wt = _ := Option.some.inj (hTgEq.symm.trans hTg3.symm)
              subst hWt; simp only [Path.stateAt, hEv3]; rw [hU]; dsimp only; rw [Function.update_self]; exact List.mem_append_right _ List.mem_cons_self
    have hStage := abd_mwmr_pipeline_invariant hExec hAlive k0 i hi j hj
    simp only [MWMRPairStage] at hStage
    have hFromToSend : j ∈ mwPhaseToSend (node (r.stateAt k0) i).phase →
        ∃ k ≥ k0, (mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨ j ∈ mwPhaseQuorum (node (r.stateAt k) i).phase) ∧
          time k ≤ time k0 + Δ := by
      intro hToS0
      obtain ⟨b, hb, hbell⟩ := sendCap i j
      have hAdv := timed_stage_advance clock ⟨.inl i, .inl j⟩ hb hbell
        (fun k => mwPhaseKind (node (r.stateAt k) i).phase = pk ∧
          (node (r.stateAt k) i).opSeq = q0 ∧ mwPhaseTag (node (r.stateAt k) i).phase = tg0 ∧
          j ∈ mwPhaseToSend (node (r.stateAt k) i).phase)
        (fun k => mwPhaseKind (node (r.stateAt k) i).phase ≠ pk ∨
          (mwPhaseKind (node (r.stateAt k) i).phase = pk ∧ (node (r.stateAt k) i).opSeq = q0 ∧
            mwPhaseTag (node (r.stateAt k) i).phase = tg0 ∧
            (match (node (r.stateAt k) i).phase with
             | .writeQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
             | .writeBroadcast wv t _ _ => MWMRMsg.writeMsg q0 wv t ∈ wire (r.stateAt k) (i, j)
             | .readQuery _ _ _ _ => MWMRMsg.query q0 ∈ wire (r.stateAt k) (i, j)
             | .readWriteBack bv bt _ _ => MWMRMsg.writeMsg q0 bv bt ∈ wire (r.stateAt k) (i, j)
             | _ => False)))
        ⟨hPk0, rfl, rfl, hToS0⟩
        (by
          intro k _ ⟨hPk, hSeq, hTg, hToS⟩
          rcases comm_phase_step hExec hComm hPk with ⟨hPk1, hSeq1, hTg1, _⟩ | hEx
          · by_cases hStill : j ∈ mwPhaseToSend (node (r.stateAt (k + 1)) i).phase
            · left; exact ⟨hPk1, hSeq1.trans hSeq, hTg1.trans hTg, hStill⟩
            · right; right; refine ⟨hPk1, hSeq1.trans hSeq, hTg1.trans hTg, ?_⟩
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
                      rcases hM with ⟨_, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩ <;>
                      · have hJe : e.2 = j := by
                          by_contra hne
                          exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                        have hE : e = (i, j) := Prod.ext hSrc hJe
                        have hW := wire_send_of_exec hExec hEv
                        simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                        rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                    | writeMsg opId v t =>
                      rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
                      · have hJe : e.2 = j := by
                          by_contra hne
                          exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact Finset.mem_erase.mpr ⟨Ne.symm hne, by rwa [hPh] at hToS⟩)
                        have hE : e = (i, j) := Prod.ext hSrc hJe
                        have hW := wire_send_of_exec hExec hEv
                        simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                        rw [← hE, hW, ← hSeq, ← hOpId]; exact List.mem_append_right _ List.mem_cons_self
                    | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | receive _ m =>
                    obtain ⟨_, hU⟩ := hSt
                    simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
                    exfalso
                    cases m with
                    | query _ | writeMsg _ _ _ => exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                    | queryResp _ _ _ | writeAck _ _ =>
                      cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                      all_goals try exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                      all_goals (split_ifs at hU <;> first
                        | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                        | exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hToS; exact hToS)
                        | (simp only [Path.stateAt, hEv] at hPk1; rw [hU] at hPk1; rw [← hPk, hPh] at hPk1; simp [mwPhaseKind] at hPk1))
                  | invoke u inp =>
                    obtain ⟨rfl, hU⟩ := hSt
                    exfalso
                    cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;> simp only [hAlive u hi k, hPh] at hU
                    · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                    · rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                    all_goals exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | respond _ _ => obtain ⟨_, _, _, _, hPh, _⟩ := hSt; rw [hPh] at hPk; rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk
                  | stop _ => obtain ⟨_, hU⟩ := hSt; exfalso; exact hStill (by simp only [Path.stateAt, hEv]; rw [hU]; exact hToS)
                  | internal _ e => exact Empty.elim e
          · right; left
            rcases hEx with ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, hR⟩ | ⟨rfl, _, _, _, _, hR⟩ | ⟨rfl, _, _, _, hR⟩ <;>
              (rw [hR]; intro h; cases h))
        (by intro k _ ⟨_, _, _, hToS⟩; exact client_send_enabled (r.stateAt k) i j (hAlive i hi k) hToS)
        (by
          intro k _ a cfg' ⟨hPk, hSeq, hTg, _⟩ hEv hMem
          cases a with
          | send e ms =>
            cases ms with
            | query opId =>
              have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
              subst hE
              rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                rcases hM with ⟨_, _, _, _, hPh, hOpId, _, hU⟩ | ⟨_, _, _, _, hPh, hOpId, _, hU⟩ <;>
                · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                    by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq,
                    by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hTg; exact hTg, ?_⟩
                  simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                  rw [wire_send_of_exec hExec hEv, ← hSeq, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
            | writeMsg opId v t =>
              have hE : e = (i, j) := Prod.ext hMem.1 hMem.2
              subst hE
              rcases node_step_of_exec hExec hEv i with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                rcases hM with ⟨_, _, hPh, hOpId, _, hU⟩ | ⟨_, _, hPh, hOpId, _, hU⟩ <;>
                · right; refine ⟨by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hPk; exact hPk,
                    by simp only [Path.stateAt, hEv]; rw [hU]; exact hSeq,
                    by simp only [Path.stateAt, hEv]; rw [hU]; rw [hPh] at hTg; exact hTg, ?_⟩
                  simp only [Path.stateAt, hEv]; rw [hU]; dsimp only
                  rw [wire_send_of_exec hExec hEv, ← hSeq, ← hOpId]
                  exact List.mem_append_right _ List.mem_cons_self
            | _ => cases hMem
          | _ => cases hMem)
      obtain ⟨k1, hge1, hRes, hT1⟩ := hAdv
      rcases hRes with hNe | ⟨hPk1, hSeq1, hTg1, hW1⟩
      · exact ⟨k1, hge1, Or.inl hNe, le_trans hT1 (by simp only [Δ]; linarith)⟩
      · exact hFromWire1 k1 hge1 hT1 hPk1 hSeq1 hTg1 hW1
    have hT0_ell : time k0 ≤ time k0 + ell := le_self_add
    have hT0_ew : time k0 ≤ time k0 + (ell + d_wire) := le_self_add
    have hT0_ewo : time k0 ≤ time k0 + (ell + d_wire + d_outbox) := le_self_add
    have hT0_Δ : time k0 ≤ time k0 + Δ := le_self_add
    cases hPh0 : (node (r.stateAt k0) i).phase <;> rw [hPh0] at hPk0 hStage
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hStage with h1 | h2 | h3 | h4 | h5
      · exact hFromToSend (by rw [hPh0]; exact h1)
      · exact hFromWire1 k0 le_rfl hT0_ell (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h2)
      · exact hFromOutbox k0 le_rfl hT0_ew (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h3)
      · exact hFromWire2 k0 le_rfl hT0_ewo (by rw [hPh0]; exact hPk0) rfl rfl (by rw [hPh0]; exact h4)
      · exact ⟨k0, le_rfl, Or.inr (by rw [hPh0]; exact h5), hT0_Δ⟩
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPk0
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
  have hExited : ∃ m, k0 ≤ m ∧ m ≤ kMax ∧ mwPhaseKind (node (r.stateAt m) i).phase ≠ pk := by
    by_contra hNo
    push Not at hNo
    have hAllIn : Alive ⊆ mwPhaseQuorum (node (r.stateAt kMax) i).phase := by
      intro j hj
      have hSpec := Classical.choose_spec (hEachJ j hj)
      have hkjLe : Classical.choose (hEachJ j hj) ≤ kMax := by
        have hle := Finset.le_sup' kOf hj
        simpa only [kOf, hj, ↓reduceDIte] using hle
      have hNotNe : ¬ (mwPhaseKind (node (r.stateAt (Classical.choose (hEachJ j hj))) i).phase ≠ pk) :=
        not_not.mpr (hNo _ hSpec.1 hkjLe)
      have hjInKj : j ∈ mwPhaseQuorum (node (r.stateAt (Classical.choose (hEachJ j hj))) i).phase :=
        hSpec.2.1.resolve_left hNotNe
      have hGrow := (stay_in_phase_preserves hExec hComm hkjLe (fun u h1 h2 => hNo u (le_trans hSpec.1 h1) h2)).2.2
      exact hGrow hjInKj
    have hCardLe := Finset.card_le_card hAllIn
    have hSubMaj := abd_mwmr_submajority_invariant hExec kMax i
    have hPkMax := hNo kMax hkMaxGe le_rfl
    cases hPhM : (node (r.stateAt kMax) i).phase <;> rw [hPhM] at hPkMax hCardLe hSubMaj
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPkMax
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · simp only [mwPhaseQuorum] at hCardLe; omega
    · rcases hComm with rfl | rfl | rfl | rfl <;> cases hPkMax
  obtain ⟨m, hm0, hmMax, hNeM⟩ := hExited
  have hFirstExit : ∀ t, k0 ≤ t → t ≤ kMax → mwPhaseKind (node (r.stateAt t) i).phase ≠ pk →
      ∃ k ≥ k0, NextPhaseOf pk (node (r.stateAt k) i).phase ∧ time k ≤ time k0 + Δ := by
    intro t ht0 htMax
    induction t, ht0 using Nat.le_induction with
    | base => intro hNe; exact absurd hPk0 hNe
    | succ s hs ihE =>
      intro hNe
      by_cases hS : mwPhaseKind (node (r.stateAt s) i).phase = pk
      · rcases comm_phase_step hExec hComm hS with ⟨hStill, _, _, _⟩ | hEx
        · exact absurd hStill hNe
        · exact ⟨s + 1, Nat.le_succ_of_le hs, hEx, le_trans (clock.mono htMax) hkMaxTime⟩
      · exact ihE (Nat.le_of_succ_le htMax) hS
  exact hFirstExit m hm0 hmMax hNeM

private lemma timed_ready_responds {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    {bound : (tasks hn v0).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell : ℝ≥0}
    (hExec : r.IsExecution (network hn v0))
    (clock : r.Admissible (tasks hn v0) bound time)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    {Alive : Finset (Fin n)} (hAlive : AliveSet r Alive)
    {k1 : Nat} {i : Fin n} (hi : i ∈ Alive) {out : RegOutput Val} {t : Tag n} {Q : Finset (Fin n)}
    (hPh1 : (node (r.stateAt k1) i).phase = .ready out t Q) :
    ∃ k ≥ k1, (∃ out' cfg', r.events.get? k = some (.respond i out', cfg')) ∧
      time (k + 1) ≤ time k1 + ell := by
  obtain ⟨b, hb, hbell⟩ := respCap i
  have hAdv := timed_stage_advance clock ⟨.inl i, .inr (.inr ())⟩ hb hbell
    (fun k => (node (r.stateAt k) i).phase = .ready out t Q)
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
          | respond u out' => obtain ⟨rfl, _, _, _, _, _⟩ := hSt; right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
          | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ => rcases hM with ⟨_, _, _, _, hPh', _, _, _⟩ | ⟨_, _, _, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
            | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
          | receive _ m =>
            obtain ⟨_, hU⟩ := hSt; simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | queryResp _ _ _ | writeAck _ _ => simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
    (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t Q (hAlive i hi k) hPh)
    (by
      intro k hk1 a cfg' _ hEv hMem
      cases a with
      | respond u out' => have hu : u = i := hMem; subst hu; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
      | _ => cases hMem)
  obtain ⟨k, _, ⟨k', hlt, hk1, out', cfg', hEv⟩, hTk⟩ := hAdv
  exact ⟨k', hk1, ⟨out', cfg', hEv⟩, le_trans (clock.mono (Nat.succ_le_of_lt hlt)) hTk⟩

/-- **MWMR ABD Elapsed Time Bound (`3ℓ + 4d_wire + 2d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every active MWMR read or write
operation at any surviving process `i ∈ Alive` completes within `3 * ell + 4 * d_wire + 2 * d_outbox`
elapsed time. -/
theorem abd_mwmr_op_time_bound {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    {bound : (tasks hn v0).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network hn v0))
    (clock : r.Admissible (tasks hn v0) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (3 * ell + 4 * d_wire + 2 * d_outbox) := by
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t Q =>
    obtain ⟨k1, hge1, hResp, hT1⟩ := timed_ready_responds hExec clock respCap hAlive hi hPh0
    exact ⟨k1, hge1, hResp, by linarith [hT1]⟩
  | writeBroadcast wv t toS ack =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inl rfl)) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, t', Q', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
      exact ⟨k2, le_trans hge1 hge2, hResp, by linarith [hT1, hT2]⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr (Or.inr rfl))) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', Q', hR1⟩
    · cases hC
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
      exact ⟨k2, le_trans hge1 hge2, hResp, by linarith [hT1, hT2]⟩
  | writeQuery wv toS rep ms =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inl rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, wv1, t1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
        (Or.inr (Or.inl rfl)) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨_, t2, Q2, hR2⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
      · cases hC
      · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, by linarith [hT1, hT2, hT3]⟩
      · cases hC
      · cases hC
    · cases hC
    · cases hC
    · cases hC
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr (Or.inl rfl))) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
        (Or.inr (Or.inr (Or.inr rfl))) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, Q2, hR2⟩
      · cases hC
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, by linarith [hT1, hT2, hT3]⟩
    · cases hC


end DistributedAlgorithms.SharedMemoryVsNetworks.ABDMWMR
