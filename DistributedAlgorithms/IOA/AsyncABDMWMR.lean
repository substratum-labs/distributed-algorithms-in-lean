import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence

/-!
# Chapter 17 — §17.3.3 Attiya–Bar-Noy–Dolev (1995) MWMR Atomic Register (`n > 2f`)

Executable `PointToPoint.network` I/O automaton implementing the fault-tolerant multi-writer
multi-reader (MWMR) atomic register of Attiya, Bar-Noy, and Dolev (J. ACM 1995) / Lynch §17.3.3
on a complete asynchronous network of `n` processes tolerating `f < n / 2` stopping failures.

## Protocol (2 Communication Phases per Read and per Write, `≤ 4n` Messages/Op)
- **Lexicographic Tags (`Tag n := Nat × Fin n`)**:
  - Initial tag `initTag : Tag n` has `seq = 0` (every write uses `seq ≥ 1`, breaking ties by
    writer process ID `pid : Fin n`, guaranteeing all writes have globally unique, totally
    ordered tags).
- **Write(`v`) at any process `i`**:
  1. **Query phase (`writeQuery`)**: broadcast `query opSeq` to all `j : Fin n`, collect
     `queryResp opSeq _ t` from a strict majority (`2 * replied.card > n`), tracking `maxSeq`.
  2. **Write phase (`writeBroadcast`)**: mint `newTag := (maxSeq + 1, i)`, broadcast
     `writeMsg opSeq v newTag` to all `j : Fin n`, collect `writeAck opSeq newTag` from a strict
     majority (`2 * acked.card > n`), then respond `.ack`.
- **Read() at any process `i`**:
  1. **Query phase (`readQuery`)**: broadcast `query opSeq` to all `j : Fin n`, collect
     `queryResp opSeq v t` from a strict majority (`2 * replied.card > n`), keeping `(bestVal, bestTag)`
     maximizing `t` in the lexicographic order `TagLt`.
  2. **Write-back phase (`readWriteBack`)**: broadcast `writeMsg opSeq bestVal bestTag` to all
     `j : Fin n`, collect `writeAck opSeq bestTag` from a strict majority (`2 * acked.card > n`),
     then respond `.value bestVal`.

## Verified Theorems
1. `tagLt_trans`, `tagLt_irrefl`, `tagLt_trichotomy`: strict total order on lexicographic tags.
2. `abd_mwmr_tag_monotone`: every replica's local `Tag n` is monotonically non-decreasing in `TagLe`.
3. `abd_mwmr_quorum_invariant`: operational proof on `ABDMWMR.network v0` that every acknowledged
   replica `j ∈ acked` (and every in-flight `writeAck _ t` from `j`) ALREADY satisfies
   `TagLe t (node cfg j).tag`, and every `.ready out opTag` state carries a strict majority
   quorum `Q` (`n < 2 * Q.card`) of replicas with `TagLe opTag (node cfg j).tag`!
4. `abd_mwmr_quorum_propagation`: whenever an operation reaches `.ready out opTag` at step `k`,
   at every later step `k' ≥ k` and for every strict majority `Q2`, some `j ∈ Q2` has
   `TagLe opTag (node (r.stateAt k') j).tag`.
5. `abd_mwmr_tagCertificate_linearizable`: `MWMRTagCertificate` → `RegisterCriterion` →
   `AtomicHistory.Linearization registerStep v0` via `RegisterPrecedence.atomic_register_criterion_sufficient`.
6. `abd_mwmr_sends_bound`: `sendCount r N ≤ 4 * n * invokeCount r N` (`≤ 4n` messages/op).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.ABDMWMR

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

abbrev RegInput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Input Val
abbrev RegOutput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Output Val

/-- Complete directed graph on `Fin n`. -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source := Prod.fst
  target := Prod.snd

/-! ## §17.3.3.1 Lexicographic Tags `(seq, pid)` -/

/-- Lexicographic tag: `seq = 0` represents the initial value `v0`; writes use `seq ≥ 1`. -/
abbrev Tag (n : Nat) := Nat × Fin n

/-- Strict lexicographic order on `Tag n`. -/
def TagLt {n : Nat} (t1 t2 : Tag n) : Prop :=
  t1.1 < t2.1 ∨ (t1.1 = t2.1 ∧ t1.2.val < t2.2.val)

/-- Non-strict lexicographic order on `Tag n`. -/
def TagLe {n : Nat} (t1 t2 : Tag n) : Prop :=
  TagLt t1 t2 ∨ t1 = t2

/-- Decidable strict lexicographic comparison for executable protocol transitions. -/
def tagLtBool {n : Nat} (t1 t2 : Tag n) : Bool :=
  decide (t1.1 < t2.1) || (decide (t1.1 = t2.1) && decide (t1.2.val < t2.2.val))

lemma tagLtBool_eq_true_iff {n : Nat} (t1 t2 : Tag n) :
    tagLtBool t1 t2 = true ↔ TagLt t1 t2 := by
  simp [tagLtBool, TagLt]

lemma tagLt_trans {n : Nat} {a b c : Tag n} (h1 : TagLt a b) (h2 : TagLt b c) : TagLt a c := by
  rcases h1 with h1 | ⟨e1, l1⟩ <;> rcases h2 with h2 | ⟨e2, l2⟩
  · exact Or.inl (Nat.lt_trans h1 h2)
  · exact Or.inl (e2 ▸ h1)
  · exact Or.inl (e1.symm ▸ h2)
  · exact Or.inr ⟨e1.trans e2, Nat.lt_trans l1 l2⟩

lemma tagLt_irrefl {n : Nat} (a : Tag n) : ¬ TagLt a a := by
  rintro (h | ⟨_, h⟩) <;> exact Nat.lt_irrefl _ h

lemma tagLt_trichotomy {n : Nat} (a b : Tag n) : TagLt a b ∨ a = b ∨ TagLt b a := by
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_trichotomy a.2.val b.2.val with hlt2 | heq2 | hgt2
    · exact Or.inl (Or.inr ⟨heq, hlt2⟩)
    · exact Or.inr (Or.inl (Prod.ext heq (Fin.ext heq2)))
    · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hgt2⟩))
  · exact Or.inr (Or.inr (Or.inl hgt))

lemma tagLe_refl {n : Nat} (a : Tag n) : TagLe a a := Or.inr rfl

lemma tagLe_trans {n : Nat} {a b c : Tag n} (h1 : TagLe a b) (h2 : TagLe b c) : TagLe a c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (tagLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

lemma tagLe_of_not_tagLt {n : Nat} {a b : Tag n} (h : ¬ TagLt b a) : TagLe a b := by
  rcases tagLt_trichotomy a b with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact absurd h3 h

lemma tagLt_of_seq_lt {n : Nat} {a b : Tag n} (h : a.1 < b.1) : TagLt a b :=
  Or.inl h

/-! ## §17.3.3.2 Executable MWMR ABD `PointToPoint.network` IOA -/

/-- Messages of the MWMR ABD protocol. `writeAck` carries the acknowledged tag `t` so the
quorum-tag invariant is directly checkable on wires and outboxes. -/
inductive MWMRMsg (n : Nat) (Val : Type) where
  | query (opId : Nat)
  | queryResp (opId : Nat) (val : Val) (tag : Tag n)
  | writeMsg (opId : Nat) (val : Val) (tag : Tag n)
  | writeAck (opId : Nat) (tag : Tag n)

instance {n : Nat} {Val : Type} : Nonempty (MWMRMsg n Val) := ⟨.query 0⟩

/-- Client phase of node `i` in MWMR ABD. -/
inductive MWMRPhase (n : Nat) (Val : Type) where
  | idle
  | writeQuery (v : Val) (toSend : Finset (Fin n)) (replied : Finset (Fin n)) (maxSeq : Nat)
  | writeBroadcast (v : Val) (t : Tag n) (toSend : Finset (Fin n)) (acked : Finset (Fin n))
  | readQuery (toSend : Finset (Fin n)) (replied : Finset (Fin n)) (bestVal : Val) (bestTag : Tag n)
  | readWriteBack (bestVal : Val) (bestTag : Tag n) (toSend : Finset (Fin n)) (acked : Finset (Fin n))
  | ready (out : RegOutput Val) (opTag : Tag n) (quorum : Finset (Fin n))

/-- Local state of process `i` in MWMR ABD. -/
structure NodeState (n : Nat) (Val : Type) where
  stopped : Bool
  val : Val
  tag : Tag n
  opSeq : Nat
  phase : MWMRPhase n Val
  outbox : Fin n → List (MWMRMsg n Val)

def initTag {n : Nat} (hn : 0 < n) : Tag n := (0, ⟨0, hn⟩)

def initState {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) : NodeState n Val where
  stopped := false
  val := v0
  tag := initTag hn
  opSeq := 0
  phase := .idle
  outbox := fun _ => []

abbrev MWAct (n : Nat) (Val : Type) :=
  PointToPoint.Action (Fin n) (Fin n × Fin n) (MWMRMsg n Val) (RegInput Val) (RegOutput Val) Empty

abbrev MWConfig (n : Nat) (Val : Type) :=
  (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ : Fin n => NodeState n Val) (MWMRMsg n Val) c

abbrev node {n : Nat} {Val : Type} (cfg : MWConfig n Val) (i : Fin n) : NodeState n Val :=
  cfg (.inl i)

abbrev wire {n : Nat} {Val : Type} (cfg : MWConfig n Val) (e : Fin n × Fin n) : List (MWMRMsg n Val) :=
  cfg (.inr e)

/-- Process I/O automaton for node `i` in MWMR ABD. -/
def nodeAutomaton {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) (i : Fin n) :
    Automaton (NodeState n Val) (MWAct n Val) where
  role a := PointToPoint.role (completeTopo n) (.inl i) a
  initial s := s = initState hn v0
  initialized := ⟨initState hn v0, rfl⟩
  step s a s' :=
    match a with
    | .invoke j inp =>
      j = i ∧
      match s.stopped, s.phase, inp with
      | false, .idle, .write v =>
        s' = { s with phase := .writeQuery v Finset.univ ∅ 0 }
      | false, .idle, .read =>
        s' = { s with phase := .readQuery Finset.univ ∅ v0 (initTag hn) }
      | _, _, _ => s' = s
    | .respond j out =>
      j = i ∧ s.stopped = false ∧ ∃ t q, s.phase = .ready out t q ∧
      s' = { s with phase := .idle, opSeq := s.opSeq + 1 }
    | .stop j =>
      j = i ∧ s' = { s with stopped := true }
    | .internal _ e => Empty.elim e
    | .send e m =>
      e.1 = i ∧ s.stopped = false ∧
      match m with
      | .query opId =>
        (∃ v toSend replied maxSeq,
          s.phase = .writeQuery v toSend replied maxSeq ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .writeQuery v (toSend.erase e.2) replied maxSeq }) ∨
        (∃ toSend replied bestVal bestTag,
          s.phase = .readQuery toSend replied bestVal bestTag ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .readQuery (toSend.erase e.2) replied bestVal bestTag })
      | .writeMsg opId v t =>
        (∃ toSend acked,
          s.phase = .writeBroadcast v t toSend acked ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .writeBroadcast v t (toSend.erase e.2) acked }) ∨
        (∃ toSend acked,
          s.phase = .readWriteBack v t toSend acked ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .readWriteBack v t (toSend.erase e.2) acked })
      | .queryResp opId v t =>
        ∃ rest, s.outbox e.2 = .queryResp opId v t :: rest ∧
          s' = { s with outbox := Function.update s.outbox e.2 rest }
      | .writeAck opId t =>
        ∃ rest, s.outbox e.2 = .writeAck opId t :: rest ∧
          s' = { s with outbox := Function.update s.outbox e.2 rest }
    | .receive e m =>
      e.2 = i ∧
      if s.stopped = true then s' = s
      else
        match m with
        | .query opId =>
          s' = { s with outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [.queryResp opId s.val s.tag]) }
        | .writeMsg opId v t =>
          let upd := tagLtBool s.tag t
          let newVal := if upd = true then v else s.val
          let newTag := if upd = true then t else s.tag
          s' = { s with
            val := newVal
            tag := newTag
            outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [.writeAck opId t]) }
        | .queryResp opId v t =>
          match s.phase with
          | .writeQuery wv toSend replied maxSeq =>
            if opId = s.opSeq then
              let replied' := insert e.1 replied
              let maxSeq' := max maxSeq t.1
              if n < 2 * replied'.card then
                s' = { s with phase := .writeBroadcast wv (maxSeq' + 1, i) Finset.univ ∅ }
              else
                s' = { s with phase := .writeQuery wv toSend replied' maxSeq' }
            else s' = s
          | .readQuery toSend replied bestVal bestTag =>
            if opId = s.opSeq then
              let replied' := insert e.1 replied
              let upd := tagLtBool bestTag t
              let bestVal' := if upd = true then v else bestVal
              let bestTag' := if upd = true then t else bestTag
              if n < 2 * replied'.card then
                s' = { s with phase := .readWriteBack bestVal' bestTag' Finset.univ ∅ }
              else
                s' = { s with phase := .readQuery toSend replied' bestVal' bestTag' }
            else s' = s
          | _ => s' = s
        | .writeAck opId t =>
          match s.phase with
          | .writeBroadcast wv wt toSend acked =>
            if opId = s.opSeq ∧ t = wt then
              let acked' := insert e.1 acked
              if n < 2 * acked'.card then
                s' = { s with phase := .ready .ack wt acked' }
              else
                s' = { s with phase := .writeBroadcast wv wt toSend acked' }
            else s' = s
          | .readWriteBack bestVal bestTag toSend acked =>
            if opId = s.opSeq ∧ t = bestTag then
              let acked' := insert e.1 acked
              if n < 2 * acked'.card then
                s' = { s with phase := .ready (.value bestVal) bestTag acked' }
              else
                s' = { s with phase := .readWriteBack bestVal bestTag toSend acked' }
            else s' = s
          | _ => s' = s
  step_labeled := by
    intro s a s' h
    cases a with
    | invoke j _ => obtain ⟨rfl, _⟩ := h; simp [PointToPoint.role, PointToPoint.control, listener]
    | respond j _ => obtain ⟨rfl, _⟩ := h; simp [PointToPoint.role, PointToPoint.control]
    | stop j => obtain ⟨rfl, _⟩ := h; simp [PointToPoint.role, PointToPoint.control, listener]
    | internal _ e => exact Empty.elim e
    | send e _ => obtain ⟨hSrc, _⟩ := h; simp [PointToPoint.role, PointToPoint.control, completeTopo, hSrc]
    | receive e _ => obtain ⟨hDst, _⟩ := h; simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDst]
  input_enabled := by
    intro s a ha
    cases a with
    | invoke j inp =>
      have hj : j = i := by simp [PointToPoint.role, PointToPoint.control, listener] at ha; exact ha
      subst hj
      cases hs : s.stopped <;> cases hp : s.phase <;> cases inp <;> exact ⟨_, rfl, rfl⟩
    | stop j =>
      have hj : j = i := by simp [PointToPoint.role, PointToPoint.control, listener] at ha; exact ha
      exact ⟨_, hj, rfl⟩
    | receive e m =>
      have he : e.2 = i := by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha; exact ha
      cases hs : s.stopped
      · cases m with
        | query _ | writeMsg _ _ _ =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
        | queryResp opId v t =>
          cases hp : s.phase
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i wv toSend replied maxSeq
            by_cases hEq : opId = s.opSeq
            · by_cases hMaj : n < 2 * (insert e.1 replied).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i toSend replied bestVal bestTag
            by_cases hEq : opId = s.opSeq
            · by_cases hMaj : n < 2 * (insert e.1 replied).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
        | writeAck opId t =>
          cases hp : s.phase
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i wv wt toSend acked
            by_cases hEq : opId = s.opSeq ∧ t = wt
            · by_cases hMaj : n < 2 * (insert e.1 acked).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i bv bt toSend acked
            by_cases hEq : opId = s.opSeq ∧ t = bt
            · by_cases hMaj : n < 2 * (insert e.1 acked).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
      · simp only [↓reduceIte]; exact ⟨_, he, rfl⟩
    | respond _ _ => simp [PointToPoint.role, PointToPoint.control, listener] at ha; split_ifs at ha
    | send _ _ => simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha; split_ifs at ha
    | internal _ e => exact Empty.elim e

def endpoints {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) :
    Endpoints (completeTopo n) (fun _ : Fin n => NodeState n Val) (MWMRMsg n Val) (RegInput Val) (RegOutput Val) Empty where
  process i := nodeAutomaton hn v0 i
  interface _ _ := rfl

/-- Full `PointToPoint.network` IOA for the MWMR ABD atomic register. -/
noncomputable def network {n : Nat} {Val : Type} (hn : 0 < n) (v0 : Val) :=
  PointToPoint.network (endpoints hn v0)

/-! ## §17.3.3.3 Replica Tag Monotonicity & Operational Quorum-Tag Invariant -/

/-- **Replica Tag Monotonicity**: every replica's lexicographic `tag` is monotonically
non-decreasing in `TagLe` across all steps of `ABDMWMR.network hn v0`. -/
theorem abd_mwmr_tag_monotone {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (j : Fin n) :
    TagLe (node (r.stateAt k1) j).tag (node (r.stateAt k2) j).tag := by
  induction k2, hle using Nat.le_induction with
  | base => exact tagLe_refl _
  | succ k hk ih =>
    apply tagLe_trans ih
    cases hEv : r.events.get? k with
    | none => simp only [Path.stateAt, hEv]; exact tagLe_refl _
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      have hJ := hStep.2 (.inl j)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl j) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' j = node (r.stateAt k) j at hJ
        rw [hJ]; exact tagLe_refl _
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) a (node cfg' j) at hJ
        cases a with
        | invoke _ inp =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
            (simp only [hSt, hPh] at hU; rw [hU]; exact tagLe_refl _)
        | respond _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hJ; rw [hU]; exact tagLe_refl _
        | stop _ => obtain ⟨_, hU⟩ := hJ; rw [hU]; exact tagLe_refl _
        | internal _ e => exact Empty.elim e
        | send _ m =>
          obtain ⟨_, _, hM⟩ := hJ
          cases m with
          | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU]; exact tagLe_refl _)
          | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU]; exact tagLe_refl _)
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact tagLe_refl _
          | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact tagLe_refl _
        | receive _ m =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ => rw [hU]; exact tagLe_refl _
            | writeMsg _ v t =>
              rw [hU]; dsimp only
              by_cases hlt : tagLtBool (node (r.stateAt k) j).tag t = true
              · simp only [hlt, ↓reduceIte]
                exact Or.inl ((tagLtBool_eq_true_iff _ _).mp hlt)
              · simp only [hlt]; exact tagLe_refl _
            | queryResp _ _ _ | writeAck _ _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp only [hPh] at hU
              all_goals first | (rw [hU]; exact tagLe_refl _) | (split_ifs at hU <;> (rw [hU]; exact tagLe_refl _))
          · simp only [hSt, ↓reduceIte] at hU; rw [hU]; exact tagLe_refl _

/-- **Operational Quorum-Tag Invariant (`QuorumInv`)**:
1. Every `writeAck _ t` in node `j`'s outbox implies `TagLe t (node cfg j).tag`.
2. Every `writeAck _ t` on wire `(j, dst)` implies `TagLe t (node cfg j).tag`.
3. Every node `j ∈ acked` during `writeBroadcast _ t _ acked` or `readWriteBack _ t _ acked`
   implies `TagLe t (node cfg j).tag`.
4. Every `.ready out opTag quorum` phase satisfies `n < 2 * quorum.card` AND
   `∀ j ∈ quorum, TagLe opTag (node cfg j).tag`! -/
structure QuorumInv {n : Nat} {Val : Type} (cfg : MWConfig n Val) : Prop where
  outboxAck : ∀ j dst : Fin n, ∀ opId t,
    MWMRMsg.writeAck opId t ∈ (node cfg j).outbox dst → TagLe t (node cfg j).tag
  wireAck : ∀ e : Fin n × Fin n, ∀ opId t,
    MWMRMsg.writeAck opId t ∈ wire cfg e → TagLe t (node cfg e.1).tag
  phaseAck : ∀ i : Fin n,
    match (node cfg i).phase with
    | .writeBroadcast _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg j).tag
    | .readWriteBack _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg j).tag
    | .ready _ t quorum => n < 2 * quorum.card ∧ ∀ j ∈ quorum, TagLe t (node cfg j).tag
    | _ => True

private lemma quorumInv_phase_mono {n : Nat} {Val : Type} {cfg cfg' : MWConfig n Val} {i : Fin n}
    (hTagMono : ∀ j, TagLe (node cfg j).tag (node cfg' j).tag)
    (hPhEq : (node cfg' i).phase = (node cfg i).phase)
    (hP : match (node cfg i).phase with
      | .writeBroadcast _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg j).tag
      | .readWriteBack _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg j).tag
      | .ready _ t quorum => n < 2 * quorum.card ∧ ∀ j ∈ quorum, TagLe t (node cfg j).tag
      | _ => True) :
    match (node cfg' i).phase with
    | .writeBroadcast _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg' j).tag
    | .readWriteBack _ t _ acked => ∀ j ∈ acked, TagLe t (node cfg' j).tag
    | .ready _ t quorum => n < 2 * quorum.card ∧ ∀ j ∈ quorum, TagLe t (node cfg' j).tag
    | _ => True := by
  rw [hPhEq]
  cases hPh : (node cfg i).phase <;> rw [hPh] at hP
  · trivial
  · trivial
  · intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
  · trivial
  · intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
  · exact ⟨hP.1, fun u hu => tagLe_trans (hP.2 u hu) (hTagMono u)⟩

set_option maxHeartbeats 400000 in
/-- **Operational Proof of `QuorumInv`**: holds at EVERY step `k` of EVERY execution of
`ABDMWMR.network hn v0` (unconditionally, with arbitrary crashes and no fairness). -/
theorem abd_mwmr_quorum_invariant {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (k : Nat) :
    QuorumInv (r.stateAt k) := by
  induction k with
  | zero =>
    have hInit := hExec.1
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState hn v0 := fun i => hInit (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
    refine ⟨?_, ?_, ?_⟩
    · intro j dst opId t hm; simp [hNode0, initState] at hm
    · intro e opId t hm; rw [hWire0] at hm; cases hm
    · intro i; simp [hNode0, initState]
  | succ k ih =>
    have hTagMono : ∀ j, TagLe (node (r.stateAt k) j).tag (node (r.stateAt (k + 1)) j).tag :=
      fun j => abd_mwmr_tag_monotone hExec (Nat.le_succ k) j
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv] at hTagMono ⊢
      have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
          node cfg' j = node (r.stateAt k) j := fun j hAbs => by
        have hJ := hStep.2 (.inl j)
        simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        exact hJ
      have hWireSame : ∀ e, (family (endpoints hn v0) (.inr e)).role a = .absent →
          wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
        have hE := hStep.2 (.inr e)
        simp only [Participates, hAbs, ↓reduceIte] at hE
        exact hE
      cases a with
      | invoke j inp =>
        have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : MWAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        refine ⟨?_, ?_, ?_⟩
        · intro u dst opId t hm
          apply tagLe_trans _ (hTagMono u)
          apply ih.outboxAck u dst opId t
          by_cases hu : u = j
          · subst hu
            cases hSt : (node (r.stateAt k) u).stopped <;> cases hPh : (node (r.stateAt k) u).phase <;> cases inp <;>
              (simp only [hSt, hPh] at hU; rw [hU] at hm; exact hm)
          · rw [hNodeSame u (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hu])] at hm; exact hm
        · intro e opId t hm
          rw [hWAll] at hm
          exact tagLe_trans (ih.wireAck e opId t hm) (hTagMono e.1)
        · intro i
          by_cases hi : i = j
          · subst hi
            cases hSt : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;>
              (simp only [hSt, hPh] at hU; rw [hU])
            · trivial
            · trivial
            all_goals
              rw [hPh]
              have hP := ih.phaseAck i; rw [hPh] at hP
              first
              | trivial
              | (intro u hu; exact tagLe_trans (hP u hu) (hTagMono u))
              | exact ⟨hP.1, fun u hu => tagLe_trans (hP.2 u hu) (hTagMono u)⟩
          · exact quorumInv_phase_mono hTagMono
              (by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hi])])
              (ih.phaseAck i)
      | respond j out =>
        have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : MWAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, _, _, _, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        refine ⟨?_, ?_, ?_⟩
        · intro u dst opId t hm
          apply tagLe_trans _ (hTagMono u); apply ih.outboxAck u dst opId t
          by_cases hu : u = j
          · subst hu; rw [hU] at hm; exact hm
          · rw [hNodeSame u (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hu])] at hm; exact hm
        · intro e opId t hm; rw [hWAll] at hm; exact tagLe_trans (ih.wireAck e opId t hm) (hTagMono e.1)
        · intro i
          by_cases hi : i = j
          · subst hi; rw [hU]; trivial
          · exact quorumInv_phase_mono hTagMono
              (by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hi])])
              (ih.phaseAck i)
      | stop j =>
        have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : MWAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        refine ⟨?_, ?_, ?_⟩
        · intro u dst opId t hm
          apply tagLe_trans _ (hTagMono u); apply ih.outboxAck u dst opId t
          by_cases hu : u = j
          · subst hu; rw [hU] at hm; exact hm
          · rw [hNodeSame u (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hu])] at hm; exact hm
        · intro e opId t hm; rw [hWAll] at hm; exact tagLe_trans (ih.wireAck e opId t hm) (hTagMono e.1)
        · intro i
          have hPhEq : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
            by_cases hi : i = j
            · subst hi; rw [hU]
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hi])]
          exact quorumInv_phase_mono hTagMono hPhEq (ih.phaseAck i)
      | internal _ e => exact Empty.elim e
      | send e m =>
        have hSrcStep : (nodeAutomaton hn v0 e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
          have hJ := hStep.2 (.inl e.1)
          have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : MWAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, hM⟩ := hSrcStep
        have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        refine ⟨?_, ?_, ?_⟩
        · intro u dst opId t hm
          apply tagLe_trans _ (hTagMono u); apply ih.outboxAck u dst opId t
          by_cases hu : u = e.1
          · cases hu
            cases m with
            | query _ => rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> (rw [hU] at hm; exact hm)
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm; exact hm)
            | queryResp _ _ _ =>
              obtain ⟨rest, hOut, hU⟩ := hM; rw [hU] at hm
              by_cases hd : dst = e.2
              · subst hd; simp [Function.update_self] at hm; rw [hOut]; exact List.mem_cons_of_mem _ hm
              · simp [Function.update_of_ne hd] at hm; exact hm
            | writeAck _ _ =>
              obtain ⟨rest, hOut, hU⟩ := hM; rw [hU] at hm
              by_cases hd : dst = e.2
              · subst hd; simp [Function.update_self] at hm; rw [hOut]; exact List.mem_cons_of_mem _ hm
              · simp [Function.update_of_ne hd] at hm; exact hm
          · rw [hNodeSame u (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu])] at hm; exact hm
        · intro d opId t hm
          apply tagLe_trans _ (hTagMono d.1)
          by_cases hd : d = e
          · subst hd; rw [hWireE] at hm
            rcases List.mem_append.mp hm with hOld | hNew
            · exact ih.wireAck d opId t hOld
            · have hEqM := List.mem_singleton.mp hNew
              subst hEqM
              obtain ⟨rest, hOut, _⟩ := hM
              exact ih.outboxAck d.1 d.2 opId t (by rw [hOut]; exact List.mem_cons_self)
          · rw [hWireNe d hd] at hm; exact ih.wireAck d opId t hm
        · intro i
          by_cases hi : i = e.1
          · cases hi
            have hP := ih.phaseAck e.1
            cases m with
            | query _ =>
              rcases hM with ⟨_, _, _, _, hPh, _, _, hU⟩ | ⟨_, _, _, _, hPh, _, _, hU⟩ <;> (rw [hU]; trivial)
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;>
                (rw [hU]; rw [hPh] at hP; intro u hu; exact tagLe_trans (hP u hu) (hTagMono u))
            | queryResp _ _ _ | writeAck _ _ =>
              obtain ⟨_, _, hU⟩ := hM; rw [hU]
              cases hPh : (node (r.stateAt k) e.1).phase <;> rw [hPh] at hP
              · trivial
              · trivial
              · intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
              · trivial
              · intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
              · exact ⟨hP.1, fun u hu => tagLe_trans (hP.2 u hu) (hTagMono u)⟩
          · exact quorumInv_phase_mono hTagMono
              (by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])])
              (ih.phaseAck i)
      | receive e m =>
        have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hDstStep : (nodeAutomaton hn v0 e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
          have hJ := hStep.2 (.inl e.2)
          have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : MWAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hDstStep
        refine ⟨?_, ?_, ?_⟩
        · intro u dst opId t hm
          by_cases hu : u = e.2
          · cases hu
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ =>
                rw [hU] at hm
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hOld | hEqM
                  · exact tagLe_trans (ih.outboxAck e.2 e.1 opId t hOld) (hTagMono e.2)
                  · cases hEqM
                · simp only [Function.update_of_ne hd] at hm
                  exact tagLe_trans (ih.outboxAck e.2 dst opId t hm) (hTagMono e.2)
              | writeMsg wOp wv wt =>
                rw [hU] at hm ⊢
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hOld | hEqM
                  · exact tagLe_trans (ih.outboxAck e.2 e.1 opId t hOld) (by rw [← hU]; exact hTagMono e.2)
                  · cases hEqM
                    dsimp only
                    by_cases hlt : tagLtBool (node (r.stateAt k) e.2).tag t = true
                    · simp only [hlt, ↓reduceIte]; exact tagLe_refl _
                    · simp only [hlt]
                      exact tagLe_of_not_tagLt (fun h => hlt ((tagLtBool_eq_true_iff _ _).mpr h))
                · simp only [Function.update_of_ne hd] at hm
                  exact tagLe_trans (ih.outboxAck e.2 dst opId t hm) (by rw [← hU]; exact hTagMono e.2)
              | queryResp _ _ _ | writeAck _ _ =>
                apply tagLe_trans _ (hTagMono e.2); apply ih.outboxAck e.2 dst opId t
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU] at hm; exact hm) | (split_ifs at hU <;> (rw [hU] at hm; exact hm))
            · simp only [hSt, ↓reduceIte] at hU; rw [hU] at hm
              exact tagLe_trans (ih.outboxAck e.2 dst opId t hm) (hTagMono e.2)
          · rw [hNodeSame u (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hu])] at hm
            exact tagLe_trans (ih.outboxAck u dst opId t hm) (hTagMono u)
        · intro d opId t hm
          apply tagLe_trans _ (hTagMono d.1)
          by_cases hd : d = e
          · subst hd; exact ih.wireAck d opId t (by rw [hWireE]; exact List.mem_cons_of_mem _ hm)
          · rw [hWireNe d hd] at hm; exact ih.wireAck d opId t hm
        · intro i
          by_cases hi : i = e.2
          · cases hi
            have hP := ih.phaseAck e.2
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ =>
              exact quorumInv_phase_mono hTagMono (by rw [hU]) (ih.phaseAck e.2)
              | queryResp opId _ _ =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU hP
                · rw [hU, hPh]; trivial
                · rename_i wv toSend replied maxSeq
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; intro u hu; cases hu
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hEq, ↓reduceIte] at hU; rw [hU, hPh]; trivial
                · rw [hU, hPh]; intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
                · rename_i toSend replied bestVal bestTag
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; intro u hu; cases hu
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; trivial
                  · simp only [hEq, ↓reduceIte] at hU; rw [hU, hPh]; trivial
                · rw [hU, hPh]; intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
                · rw [hU, hPh]; exact ⟨hP.1, fun u hu => tagLe_trans (hP.2 u hu) (hTagMono u)⟩
              | writeAck opId wt =>
                have hAckTag : TagLe wt (node (r.stateAt k) e.1).tag :=
                  ih.wireAck e opId wt (by rw [hWireE]; exact List.mem_cons_self)
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU hP
                · rw [hU, hPh]; trivial
                · rw [hU, hPh]; trivial
                · rename_i wv wt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = wt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]
                      refine ⟨hMaj, fun u hu => ?_⟩
                      rcases Finset.mem_insert.mp hu with rfl | huOld
                      · exact hEq.2 ▸ tagLe_trans hAckTag (hTagMono e.1)
                      · exact tagLe_trans (hP u huOld) (hTagMono u)
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]
                      intro u hu
                      rcases Finset.mem_insert.mp hu with rfl | huOld
                      · exact hEq.2 ▸ tagLe_trans hAckTag (hTagMono e.1)
                      · exact tagLe_trans (hP u huOld) (hTagMono u)
                  · simp only [hEq] at hU
                    rw [hU, hPh]; intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
                · rw [hU, hPh]; trivial
                · rename_i bv bt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = bt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]
                      refine ⟨hMaj, fun u hu => ?_⟩
                      rcases Finset.mem_insert.mp hu with rfl | huOld
                      · exact hEq.2 ▸ tagLe_trans hAckTag (hTagMono e.1)
                      · exact tagLe_trans (hP u huOld) (hTagMono u)
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]
                      intro u hu
                      rcases Finset.mem_insert.mp hu with rfl | huOld
                      · exact hEq.2 ▸ tagLe_trans hAckTag (hTagMono e.1)
                      · exact tagLe_trans (hP u huOld) (hTagMono u)
                  · simp only [hEq] at hU
                    rw [hU, hPh]; intro u hu; exact tagLe_trans (hP u hu) (hTagMono u)
                · rw [hU, hPh]; exact ⟨hP.1, fun u hu => tagLe_trans (hP.2 u hu) (hTagMono u)⟩
            · simp only [hSt, ↓reduceIte] at hU
              exact quorumInv_phase_mono hTagMono (by rw [hU]) (ih.phaseAck e.2)
          · exact quorumInv_phase_mono hTagMono
              (by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])])
              (ih.phaseAck i)

/-- **§17.3.3 Quorum Tag Propagation Theorem**:
Whenever ANY operation (read or write) at node `i` reaches `.ready out opTag quorum` at step `k`,
for EVERY later step `k' ≥ k` and EVERY strict majority `Q2` (`n < 2 * Q2.card`), there exists
a replica `j ∈ Q2` whose tag at step `k'` is at least `opTag` (`TagLe opTag (node (r.stateAt k') j).tag`)! -/
theorem abd_mwmr_quorum_propagation {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k k' : Nat} (hle : k ≤ k') {i : Fin n} {out : RegOutput Val} {opTag : Tag n} {Q1 Q2 : Finset (Fin n)}
    (hReady : (node (r.stateAt k) i).phase = .ready out opTag Q1)
    (hMaj2 : n < 2 * Q2.card) :
    ∃ j ∈ Q2, TagLe opTag (node (r.stateAt k') j).tag := by
  have hQ := (abd_mwmr_quorum_invariant hExec k).phaseAck i
  rw [hReady] at hQ
  obtain ⟨hMaj1, hAll1⟩ := hQ
  have hInter : ∃ j : Fin n, j ∈ Q1 ∧ j ∈ Q2 := by
    by_contra hDisj; push Not at hDisj
    have hD : Disjoint Q1 Q2 := Finset.disjoint_left.mpr hDisj
    have hU : (Q1 ∪ Q2).card ≤ n := by
      calc (Q1 ∪ Q2).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
        _ = n := by simp
    rw [Finset.card_union_of_disjoint hD] at hU; omega
  obtain ⟨j, hj1, hj2⟩ := hInter
  exact ⟨j, hj2, tagLe_trans (hAll1 j hj1) (abd_mwmr_tag_monotone hExec hle j)⟩

/-! ## §17.3.3.4 MWMR Lexicographic Tag Certificate → Linearizability -/

/-- MWMR ABD tag certificate using lexicographic `Tag n := Nat × Fin n`:
- Every write has `seq > 0` and pairwise distinct tags (either distinct `seq` or distinct writer `pid`).
- Every read returns `v0` if `(opTag r).1 = 0`, or the value of the unique write with `opTag w = opTag r`.
- Real-time order (`RealTime h b a`) implies `TagLe (opTag b) (opTag a)` (via `abd_mwmr_quorum_propagation`),
  and strictly `TagLt (opTag b) (opTag a)` whenever `a` is a write (since a write sets `seq := maxSeq + 1 > (opTag b).1`). -/
structure MWMRTagCertificate {n : Nat} {Val : Type} (v0 : Val)
    (h : History (RegInput Val) (RegOutput Val)) (ops : List (Chosen h)) where
  selection : Selection h ops
  allCompleted : AllCompleted h
  opTag : Fin ops.length → Tag n
  writePos : ∀ w : Fin ops.length, ∀ v, (ops.get w).input = .write v → 0 < (opTag w).1
  writeAck : ∀ w : Fin ops.length, ∀ v, (ops.get w).input = .write v → (ops.get w).output = .ack
  writeDistinct : ∀ w1 w2 : Fin ops.length, ∀ v1 v2,
    (ops.get w1).input = .write v1 → (ops.get w2).input = .write v2 →
    opTag w1 = opTag w2 → w1 = w2
  readMatchesTag : ∀ r : Fin ops.length, (ops.get r).input = .read →
    ((opTag r).1 = 0 ∧ (ops.get r).output = .value v0) ∨
    (∃ w : Fin ops.length, ∃ v : Val,
      (ops.get w).input = .write v ∧ opTag w = opTag r ∧ (ops.get r).output = .value v)
  realTimeMonotone : ∀ a b : Fin ops.length,
    RealTime h (ops.get b) (ops.get a) →
    TagLe (opTag b) (opTag a) ∧ (∀ v, (ops.get a).input = .write v → TagLt (opTag b) (opTag a))

/-- **§17.3.3 MWMR Linearizability Reduction**:
Any completed history admitting an `MWMRTagCertificate` satisfies Chapter 13's `RegisterCriterion`
and hence admits an `AtomicHistory.Linearization registerStep v0` via
`RegisterPrecedence.atomic_register_criterion_sufficient`! -/
theorem abd_mwmr_tagCertificate_linearizable {n : Nat} {Val : Type} {v0 : Val}
    {h : History (RegInput Val) (RegOutput Val)} {ops : List (Chosen h)}
    (cert : MWMRTagCertificate (n := n) v0 h ops) :
    ∃ linearized : List (Chosen h),
      linearized.Perm ops ∧
      Linearization registerStep v0 h linearized := by
  let before : Fin ops.length → Fin ops.length → Prop := fun a b =>
    TagLt (cert.opTag a) (cert.opTag b) ∨
    (cert.opTag a = cert.opTag b ∧ (∃ v, (ops.get a).input = .write v) ∧ (ops.get b).input = .read)
  have hCrit : RegisterCriterion v0 h ops := {
    selection := cert.selection
    allCompleted := cert.allCompleted
    before := before
    trans := by
      intro a b c hab hbc
      rcases hab with hlt1 | ⟨heq1, hw1, hr1⟩ <;> rcases hbc with hlt2 | ⟨heq2, hw2, hr2⟩
      · exact Or.inl (tagLt_trans hlt1 hlt2)
      · exact Or.inl (heq2 ▸ hlt1)
      · exact Or.inl (heq1.symm ▸ hlt2)
      · obtain ⟨v, hv⟩ := hw2; rw [hr1] at hv; cases hv
    irrefl := by
      intro a ha
      rcases ha with hlt | ⟨_, ⟨v, hv⟩, hr⟩
      · exact tagLt_irrefl _ hlt
      · rw [hr] at hv; cases hv
    writeComparable := by
      intro w a v hW hne
      have hWin : (ops.get w).input = .write v := by
        cases hI : (ops.get w).input with
        | read => rw [hI] at hW; cases hW
        | write v' => rw [hI] at hW; cases hW; rfl
      rcases tagLt_trichotomy (cert.opTag w) (cert.opTag a) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · cases hIa : (ops.get a).input with
        | read => exact Or.inl (Or.inr ⟨heq, ⟨v, hWin⟩, hIa⟩)
        | write va => exact absurd (cert.writeDistinct w a v va hWin hIa heq) hne
      · exact Or.inr (Or.inl hgt)
    realTimeCompatible := by
      intro a b hRT hBef
      have ⟨hLe, hStrict⟩ := cert.realTimeMonotone a b hRT
      rcases hBef with hlt | ⟨heq, ⟨v, hWa⟩, _⟩
      · rcases hLe with hlt' | heq'
        · exact tagLt_irrefl _ (tagLt_trans hlt hlt')
        · rw [heq'] at hlt; exact tagLt_irrefl _ hlt
      · have hS := hStrict v hWa; rw [heq] at hS; exact tagLt_irrefl _ hS
    writeAck := cert.writeAck
    readLatest := by
      intro r hR
      rcases cert.readMatchesTag r hR with ⟨hSeq0, hOut0⟩ | ⟨w, v, hW, hTagEq, hOutV⟩
      · refine ⟨v0, hOut0, Or.inl ⟨rfl, fun w v hW hBef => ?_⟩⟩
        have hWin : (ops.get w).input = .write v := by
          cases hI : (ops.get w).input with
          | read => rw [hI] at hW; cases hW
          | write v' => rw [hI] at hW; cases hW; rfl
        have hPos := cert.writePos w v hWin
        rcases hBef with (hlt | ⟨heq, _⟩) | ⟨heq, _, _⟩
        · omega
        · omega
        · rw [heq] at hPos; omega
      · refine ⟨v, hOutV, Or.inr ⟨w, by rw [hW]; rfl, Or.inr ⟨hTagEq, ⟨v, hW⟩, hR⟩, fun w' v' hW' hBef => ?_⟩⟩
        have hWin' : (ops.get w').input = .write v' := by
          cases hI : (ops.get w').input with
          | read => rw [hI] at hW'; cases hW'
          | write v'' => rw [hI] at hW'; cases hW'; rfl
        by_cases hEqW : w' = w
        · exact Or.inl hEqW
        · right
          have hTagNe : cert.opTag w' ≠ cert.opTag w := fun hEq =>
            hEqW (cert.writeDistinct w' w v' v hWin' hW hEq)
          rcases hBef with hlt | ⟨heq, _, _⟩
          · exact Or.inl (hTagEq ▸ hlt)
          · exact absurd (heq.trans hTagEq.symm) hTagNe
  }
  exact atomic_register_criterion_sufficient hCrit

/-! ## §17.3.3.5 Message Complexity (`≤ 4n` per Read or Write) -/

def sendCount {n : Nat} {Val : Type} (r : Path (MWConfig n Val) (MWAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => sendCount r k + match r.events.get? k with | some (.send _ _, _) => 1 | _ => 0

def invokeCount {n : Nat} {Val : Type} (r : Path (MWConfig n Val) (MWAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => invokeCount r k + match r.events.get? k with | some (.invoke _ _, _) => 1 | _ => 0

def phaseCredit {n : Nat} {Val : Type} : MWMRPhase n Val → Nat
  | .idle => 0
  | .writeQuery _ toSend _ _ => 2 * toSend.card + 2 * n
  | .writeBroadcast _ _ toSend _ => 2 * toSend.card
  | .readQuery toSend _ _ _ => 2 * toSend.card + 2 * n
  | .readWriteBack _ _ toSend _ => 2 * toSend.card
  | .ready _ _ _ => 0

def wireMsgCredit {n : Nat} {Val : Type} : MWMRMsg n Val → Nat
  | .query _ => 1
  | .writeMsg _ _ _ => 1
  | .queryResp _ _ _ => 0
  | .writeAck _ _ => 0

def wireCredit {n : Nat} {Val : Type} (l : List (MWMRMsg n Val)) : Nat :=
  (l.map wireMsgCredit).sum

def totalCredit {n : Nat} {Val : Type} (cfg : MWConfig n Val) : Nat :=
  (∑ i : Fin n, phaseCredit (node cfg i).phase) +
  (∑ i : Fin n, ∑ j : Fin n, ((node cfg i).outbox j).length) +
  (∑ e : Fin n × Fin n, wireCredit (wire cfg e))

private lemma sum_update_single {α : Type} [DecidableEq α] [Fintype α]
    (f g : α → Nat) (a : α) (hRest : ∀ x, x ≠ a → g x = f x) :
    (∑ x : α, g x) + f a = (∑ x : α, f x) + g a := by
  have h1 := Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)
  have h2 := Finset.add_sum_erase Finset.univ f (Finset.mem_univ a)
  have hEq : ∑ x ∈ Finset.univ.erase a, g x = ∑ x ∈ Finset.univ.erase a, f x :=
    Finset.sum_congr rfl (fun x hx => hRest x (Finset.mem_erase.mp hx).1)
  omega

/-- **§17.3.3 MWMR Message Complexity (`≤ 4n` messages per operation)**:
Unconditionally, `sendCount r N ≤ 4 * n * invokeCount r N`. -/
theorem abd_mwmr_sends_bound {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (N : Nat) :
    sendCount r N ≤ 4 * n * invokeCount r N := by
  have hPot : ∀ k, sendCount r k + totalCredit (r.stateAt k) ≤ 4 * n * invokeCount r k := by
    intro k
    induction k with
    | zero =>
      have hInit := hExec.1
      have hNode0 : ∀ i, node (r.stateAt 0) i = initState hn v0 := fun i => hInit (.inl i)
      have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
      simp [sendCount, invokeCount, totalCredit, phaseCredit, wireCredit, hNode0, hWire0, initState]
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none => simpa [sendCount, invokeCount, Path.stateAt, hEv] using ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, invokeCount, Path.stateAt, hEv]
        have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
            node cfg' j = node (r.stateAt k) j := fun j hAbs => by
          have hJ := hStep.2 (.inl j)
          simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
          exact hJ
        have hWireSame : ∀ e, (family (endpoints hn v0) (.inr e)).role a = .absent →
            wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
          have hE := hStep.2 (.inr e)
          simp only [Participates, hAbs, ↓reduceIte] at hE
          exact hE
        cases a with
        | invoke j inp =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hOutAll : ∀ i dst, (node cfg' i).outbox dst = (node (r.stateAt k) i).outbox dst := fun i dst => by
            by_cases hij : i = j
            · subst hij
              cases hSt : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;>
                (simp only [hSt, hPh] at hU; rw [hU])
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) j
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne])])
          have hWireEq : ∑ e : Fin n × Fin n, wireCredit (wire cfg' e) =
              ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
            Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
          have hOutEq : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
              ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun dst _ => by rw [hOutAll i dst]))
          have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 4 * n := by
            cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
              (simp only [hSt, hPh] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit]; try omega)
          simp only [totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
        | respond j out =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, _, _, hPh, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU, hPh]; rfl
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | stop j =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | internal _ e => exact Empty.elim e
        | send e m =>
          have hSrcStep : (nodeAutomaton hn v0 e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, hM⟩ := hSrcStep
          have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire cfg' e) = wireCredit (wire (r.stateAt k) e) + wireMsgCredit m := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases m with
          | query _ =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨_, toSend, _, _, hPh, _, hMem, hU⟩ | ⟨toSend, _, _, _, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeMsg _ _ _ =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨toSend, _, hPh, _, hMem, hU⟩ | ⟨toSend, _, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | queryResp _ _ _ | writeAck _ _ =>
            obtain ⟨rest, hOutE2, hU⟩ := hM
            have hPhD : phaseCredit (node cfg' e.1).phase = phaseCredit (node (r.stateAt k) e.1).phase := by rw [hU]
            have hInner := sum_update_single
              (fun dst => ((node (r.stateAt k) e.1).outbox dst).length)
              (fun dst => ((node cfg' e.1).outbox dst).length) e.2
              (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
            have hE2D : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
              rw [hU]; simp [Function.update_self, hOutE2]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
        | receive e m =>
          have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
            simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hDstStep : (nodeAutomaton hn v0 e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
            have hJ := hStep.2 (.inl e.2)
            have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hDstStep
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire (r.stateAt k) e) = wireMsgCredit m + wireCredit (wire cfg' e) := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases hSt : (node (r.stateAt k) e.2).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ =>
              have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
              have hInner := sum_update_single
                (fun dst => ((node (r.stateAt k) e.2).outbox dst).length)
                (fun dst => ((node cfg' e.2).outbox dst).length) e.1
                (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
              have hE1D : ((node cfg' e.2).outbox e.1).length = ((node (r.stateAt k) e.2).outbox e.1).length + 1 := by
                rw [hU]; simp [Function.update_self]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | queryResp opId _ _ =>
              have hBoth : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase ∧
                  (node cfg' e.2).outbox = (node (r.stateAt k) e.2).outbox := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i wv toSend replied maxSeq
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i toSend replied bestVal bestTag
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
              have hPhD := hBoth.1
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hBoth.2]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | writeAck opId wt =>
              have hBoth : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase ∧
                  (node cfg' e.2).outbox = (node (r.stateAt k) e.2).outbox := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i wv wt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = wt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i bv bt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = bt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
              have hPhD := hBoth.1
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hBoth.2]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          · simp only [hSt, ↓reduceIte] at hU
            have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
            have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hU]
            simp only [totalCredit, Nat.add_zero] at ih ⊢; omega
  exact Nat.le_trans (Nat.le_add_right _ _) (hPot N)


end DistributedAlgorithms.SharedMemoryVsNetworks.ABDMWMR
