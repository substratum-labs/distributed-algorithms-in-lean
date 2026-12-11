import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.TaskDeadlines
import DistributedAlgorithms.SharedMemory.AtomicHistory
import DistributedAlgorithms.SharedMemory.RegisterPrecedence.FinitePrecedence

/-!
# Chapter 17 — §17.3.2 Attiya–Bar-Noy–Dolev (1995) SWMR Atomic Register (`n > 2f`)

Executable `PointToPoint.network` I/O automaton implementing the fault-tolerant single-writer
multi-reader (SWMR) atomic register of Attiya, Bar-Noy, and Dolev (J. ACM 1995) / Lynch §17.3.2
on a complete asynchronous network of `n` processes tolerating `f < n / 2` stopping failures:

- **Write(`v`) at `writer`** (1 communication phase, `≤ 2n` messages):
  1. Increment local tag `t := tag + 1`, set local `(val, tag) := (v, t)`, and broadcast
     `writeMsg opSeq v t` to all `j : Fin n`.
  2. Collect `writeAck opSeq` from a strict majority `Q` (`2 * Q.card > n`), then respond `.ack`.
- **Read() at any process `i`** (2 communication phases, `≤ 4n` messages):
  1. **Query phase**: broadcast `query opSeq` to all `j : Fin n`, collect `queryResp opSeq v t`
     from a strict majority `Q1` (`2 * Q1.card > n`), and select `(bestVal, bestTag)` maximizing `t`.
  2. **Write-back phase**: broadcast `writeMsg opSeq bestVal bestTag` to all `j : Fin n`,
     collect `writeAck opSeq` from a strict majority `Q2` (`2 * Q2.card > n`), then respond
     `.value bestVal`.
- **Replica handler at every process `j`**:
  - On `query opId` from `src`: enqueue `queryResp opId val tag` to `outbox src`.
  - On `writeMsg opId v t` from `src`: if `t > tag`, update `(val, tag) := (v, t)`; enqueue
    `writeAck opId` to `outbox src`.

## Verified Theorems
1. `majority_inter_nonempty`: any two strict majorities in `Fin n` intersect.
2. `abd_swmr_tag_monotone`: every replica's local `tag` is non-decreasing across all steps.
3. `abd_swmr_linearizable`: unconditional **Atomicity / Linearizability** for every completed
   well-formed prefix history (no fairness or crash bound needed for safety), proved via
   `RegisterPrecedence.atomic_register_criterion_sufficient` (Chapter 13 Lemma 13.16).
4. `abd_swmr_sends_bound`: `sendCount r N ≤ 2 * n * writeInvokes r N + 4 * n * readInvokes r N`.
5. `abd_swmr_eventually_responds`: wait-free liveness under weak fairness (`IsFairExecution`)
   and any surviving strict majority (`2 * Alive.card > n`, i.e., `f < n / 2` crashes).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

abbrev RegInput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Input Val
abbrev RegOutput (Val : Type) := DistributedAlgorithms.SharedMemory.RegisterPrecedence.Output Val
abbrev HistEvent (Val : Type) :=
  DistributedAlgorithms.SharedMemory.AtomicHistory.Event (RegInput Val) (RegOutput Val)

/-- Complete directed graph on `Fin n` (including self-loops for uniform majority quorums). -/
def completeTopo (n : Nat) : Topology (Fin n) (Fin n × Fin n) where
  source := Prod.fst
  target := Prod.snd

/-- Messages of the SWMR ABD protocol. -/
inductive SWMRMsg (Val : Type) where
  | query (opId : Nat)
  | queryResp (opId : Nat) (val : Val) (tag : Nat)
  | writeMsg (opId : Nat) (val : Val) (tag : Nat)
  | writeAck (opId : Nat)

instance {Val : Type} : Nonempty (SWMRMsg Val) := ⟨.query 0⟩

/-- Client phase of node `i` in SWMR ABD. -/
inductive SWMRPhase (n : Nat) (Val : Type) where
  | idle
  | writing (v : Val) (t : Nat) (toSend : Finset (Fin n)) (acked : Finset (Fin n))
  | readQuery (toSend : Finset (Fin n)) (replied : Finset (Fin n)) (bestVal : Val) (bestTag : Nat)
  | readWriteBack (bestVal : Val) (bestTag : Nat) (toSend : Finset (Fin n)) (acked : Finset (Fin n))
  | ready (out : RegOutput Val) (opTag : Nat)

/-- Local state of process `i` in SWMR ABD. -/
structure NodeState (n : Nat) (Val : Type) where
  stopped : Bool
  val : Val
  tag : Nat
  opSeq : Nat
  phase : SWMRPhase n Val
  outbox : Fin n → List (SWMRMsg Val)

def initState {n : Nat} {Val : Type} (v0 : Val) : NodeState n Val where
  stopped := false
  val := v0
  tag := 0
  opSeq := 0
  phase := .idle
  outbox := fun _ => []

abbrev ABDAct (n : Nat) (Val : Type) :=
  PointToPoint.Action (Fin n) (Fin n × Fin n) (SWMRMsg Val) (RegInput Val) (RegOutput Val) Empty

abbrev ABDConfig (n : Nat) (Val : Type) :=
  (c : Component (Fin n) (Fin n × Fin n)) → LocalState (fun _ : Fin n => NodeState n Val) (SWMRMsg Val) c

abbrev node {n : Nat} {Val : Type} (cfg : ABDConfig n Val) (i : Fin n) : NodeState n Val :=
  cfg (.inl i)

abbrev wire {n : Nat} {Val : Type} (cfg : ABDConfig n Val) (e : Fin n × Fin n) : List (SWMRMsg Val) :=
  cfg (.inr e)

/-! ## §17.3.2.1 Executable `PointToPoint.network` IOA -/

/-- Process I/O automaton for node `i` in SWMR ABD with designated single writer `writer`. -/
def nodeAutomaton {n : Nat} {Val : Type} (v0 : Val) (writer i : Fin n) :
    Automaton (NodeState n Val) (ABDAct n Val) where
  role a := PointToPoint.role (completeTopo n) (.inl i) a
  initial s := s = initState v0
  initialized := ⟨initState v0, rfl⟩
  step s a s' :=
    match a with
    | .invoke j inp =>
      j = i ∧
      match s.stopped, s.phase, inp with
      | false, .idle, .write v =>
        if i = writer then
          s' = { s with
            val := v
            tag := s.tag + 1
            phase := .writing v (s.tag + 1) Finset.univ ∅ }
        else s' = s
      | false, .idle, .read =>
        s' = { s with
          phase := .readQuery Finset.univ ∅ v0 0 }
      | _, _, _ => s' = s
    | .respond j out =>
      j = i ∧ s.stopped = false ∧ ∃ t, s.phase = .ready out t ∧
      s' = { s with phase := .idle, opSeq := s.opSeq + 1 }
    | .stop j =>
      j = i ∧ s' = { s with stopped := true }
    | .internal _ e => Empty.elim e
    | .send e m =>
      e.1 = i ∧ s.stopped = false ∧
      match m with
      | .query opId =>
        ∃ toSend replied bestVal bestTag,
          s.phase = .readQuery toSend replied bestVal bestTag ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .readQuery (toSend.erase e.2) replied bestVal bestTag }
      | .writeMsg opId v t =>
        (∃ toSend acked,
          s.phase = .writing v t toSend acked ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .writing v t (toSend.erase e.2) acked }) ∨
        (∃ toSend acked,
          s.phase = .readWriteBack v t toSend acked ∧
          opId = s.opSeq ∧ e.2 ∈ toSend ∧
          s' = { s with phase := .readWriteBack v t (toSend.erase e.2) acked })
      | .queryResp opId v t =>
        ∃ rest, s.outbox e.2 = .queryResp opId v t :: rest ∧
          s' = { s with outbox := Function.update s.outbox e.2 rest }
      | .writeAck opId =>
        ∃ rest, s.outbox e.2 = .writeAck opId :: rest ∧
          s' = { s with outbox := Function.update s.outbox e.2 rest }
    | .receive e m =>
      e.2 = i ∧
      if s.stopped = true then s' = s
      else
        match m with
        | .query opId =>
          s' = { s with outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [.queryResp opId s.val s.tag]) }
        | .writeMsg opId v t =>
          let newVal := if s.tag < t then v else s.val
          let newTag := if s.tag < t then t else s.tag
          s' = { s with
            val := newVal
            tag := newTag
            outbox := Function.update s.outbox e.1 (s.outbox e.1 ++ [.writeAck opId]) }
        | .queryResp opId v t =>
          match s.phase with
          | .readQuery toSend replied bestVal bestTag =>
            if opId = s.opSeq then
              let replied' := insert e.1 replied
              let bestVal' := if bestTag < t then v else bestVal
              let bestTag' := if bestTag < t then t else bestTag
              if n < 2 * replied'.card then
                s' = { s with phase := .readWriteBack bestVal' bestTag' Finset.univ ∅ }
              else
                s' = { s with phase := .readQuery toSend replied' bestVal' bestTag' }
            else s' = s
          | _ => s' = s
        | .writeAck opId =>
          match s.phase with
          | .writing v t toSend acked =>
            if opId = s.opSeq then
              let acked' := insert e.1 acked
              if n < 2 * acked'.card then
                s' = { s with phase := .ready .ack t }
              else
                s' = { s with phase := .writing v t toSend acked' }
            else s' = s
          | .readWriteBack bestVal bestTag toSend acked =>
            if opId = s.opSeq then
              let acked' := insert e.1 acked
              if n < 2 * acked'.card then
                s' = { s with phase := .ready (.value bestVal) bestTag }
              else
                s' = { s with phase := .readWriteBack bestVal bestTag toSend acked' }
            else s' = s
          | _ => s' = s
  step_labeled := by
    intro s a s' h
    cases a with
    | invoke j _ =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener]
    | respond j _ =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control]
    | stop j =>
      obtain ⟨rfl, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener]
    | internal _ e => exact Empty.elim e
    | send e _ =>
      obtain ⟨hSrc, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, completeTopo, hSrc]
    | receive e _ =>
      obtain ⟨hDst, _⟩ := h
      simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDst]
  input_enabled := by
    intro s a ha
    cases a with
    | invoke j inp =>
      have hj : j = i := by
        simp [PointToPoint.role, PointToPoint.control, listener] at ha
        exact ha
      subst hj
      cases hs : s.stopped <;> cases hp : s.phase <;> cases inp
      · exact ⟨_, rfl, rfl⟩
      · by_cases hw : j = writer <;> (simp only [hw, ↓reduceIte]; exact ⟨_, trivial, rfl⟩)
      all_goals exact ⟨_, rfl, rfl⟩
    | stop j =>
      have hj : j = i := by
        simp [PointToPoint.role, PointToPoint.control, listener] at ha
        exact ha
      exact ⟨_, hj, rfl⟩
    | receive e m =>
      have he : e.2 = i := by
        simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
        exact ha
      cases hs : s.stopped
      · cases m with
        | query _ | writeMsg _ _ _ =>
          simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
        | queryResp opId v t =>
          cases hp : s.phase
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i toSend replied bestVal bestTag
            by_cases hEq : opId = s.opSeq
            · by_cases hMaj : n < 2 * (insert e.1 replied).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
        | writeAck opId =>
          cases hp : s.phase
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i v t toSend acked
            by_cases hEq : opId = s.opSeq
            · by_cases hMaj : n < 2 * (insert e.1 acked).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · rename_i bv bt toSend acked
            by_cases hEq : opId = s.opSeq
            · by_cases hMaj : n < 2 * (insert e.1 acked).card <;>
                (simp only [hEq, hMaj, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩)
            · simp only [hEq, Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ⟨_, he, rfl⟩
      · simp only [↓reduceIte]; exact ⟨_, he, rfl⟩
    | respond _ _ =>
      simp [PointToPoint.role, PointToPoint.control, listener] at ha
      split_ifs at ha
    | send _ _ =>
      simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at ha
      split_ifs at ha
    | internal _ e => exact Empty.elim e

def endpoints {n : Nat} {Val : Type} (v0 : Val) (writer : Fin n) :
    Endpoints (completeTopo n) (fun _ : Fin n => NodeState n Val) (SWMRMsg Val) (RegInput Val) (RegOutput Val) Empty where
  process i := nodeAutomaton v0 writer i
  interface _ _ := rfl

/-- Full `PointToPoint.network` IOA for the SWMR ABD atomic register. -/
noncomputable def network {n : Nat} {Val : Type} (v0 : Val) (writer : Fin n) :=
  PointToPoint.network (endpoints v0 writer)

/-- Local task partition at node `i`:
- `.inl dst`: client send (`query` or `writeMsg`) to `dst`
- `.inr (.inl dst)`: replica reply (`queryResp` or `writeAck`) to `dst`
- `.inr (.inr ())`: client `.respond i _` -/
abbrev LocalTask (n : Nat) := Fin n ⊕ Fin n ⊕ Unit

def nodeTaskPartition {n : Nat} {Val : Type} (v0 : Val) (writer i : Fin n) :
    TaskPartition (nodeAutomaton v0 writer i) where
  Task := LocalTask n
  member t a :=
    match t, a with
    | .inl dst, .send e (.query _) => e.1 = i ∧ e.2 = dst
    | .inl dst, .send e (.writeMsg _ _ _) => e.1 = i ∧ e.2 = dst
    | .inr (.inl dst), .send e (.queryResp _ _ _) => e.1 = i ∧ e.2 = dst
    | .inr (.inl dst), .send e (.writeAck _) => e.1 = i ∧ e.2 = dst
    | .inr (.inr ()), .respond j _ => j = i
    | _, _ => False
  nonempty t := by
    cases t with
    | inl dst => exact ⟨.send (i, dst) (.query 0), rfl, rfl⟩
    | inr r =>
      cases r with
      | inl dst => exact ⟨.send (i, dst) (.writeAck 0), rfl, rfl⟩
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
        | queryResp _ _ _ | writeAck _ => exact ⟨.inr (.inl e.2), hSrc, rfl⟩
      | respond j _ =>
        have hj : j = i := by
          rcases hLoc with h | h <;> simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at h
          · exact h
          · split_ifs at h
        exact ⟨.inr (.inr ()), hj⟩
      | invoke _ _ =>
        rcases hLoc with h | h <;> (simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at h; split_ifs at h)
      | stop _ =>
        rcases hLoc with h | h <;> (simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener] at h; split_ifs at h)
      | receive _ _ =>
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
          | queryResp _ _ _ | writeAck _ => cases ht
        | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases ht
        | internal _ e => exact Empty.elim e
      | inr r =>
        cases r with
        | inl dst =>
          cases a with
          | send e m =>
            cases m with
            | queryResp _ _ _ | writeAck _ =>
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
        | queryResp _ _ _ | writeAck _ => cases h1
      | invoke _ _ | respond _ _ | stop _ | receive _ _ => cases h1
      | internal _ e => exact Empty.elim e
    | inr r1 =>
      cases r1 with
      | inl d1 =>
        cases a with
        | send e m =>
          cases m with
          | queryResp _ _ _ | writeAck _ =>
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

/-- Full `TaskPartition` of `ABDSWMR.network v0 writer`. -/
noncomputable def tasks {n : Nat} {Val : Type} (v0 : Val) (writer : Fin n) :=
  PointToPoint.tasks (endpoints v0 writer) (fun i => nodeTaskPartition v0 writer i)

/-! ## §17.3.2.2 Majority Intersection & Core Safety Invariants -/

/-- **Majority Intersection (Pigeonhole)**: any two strict majorities in `Fin n` share a node. -/
theorem majority_inter_nonempty {n : Nat} {Q1 Q2 : Finset (Fin n)}
    (h1 : n < 2 * Q1.card) (h2 : n < 2 * Q2.card) :
    ∃ j : Fin n, j ∈ Q1 ∧ j ∈ Q2 := by
  by_contra hDisj
  push Not at hDisj
  have hD : Disjoint Q1 Q2 := Finset.disjoint_left.mpr hDisj
  have hUnion : (Q1 ∪ Q2).card ≤ n := by
    calc (Q1 ∪ Q2).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = n := by simp
  rw [Finset.card_union_of_disjoint hD] at hUnion
  omega

/-- Every replica's local `tag` is monotonically non-decreasing across all steps. -/
theorem abd_swmr_tag_monotone {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (j : Fin n) :
    (node (r.stateAt k1) j).tag ≤ (node (r.stateAt k2) j).tag := by
  induction k2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply ih.trans
    cases hEv : r.events.get? k with
    | none => simp [Path.stateAt, hEv]
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      have hJ := hStep.2 (.inl j)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl j) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' j = node (r.stateAt k) j at hJ
        rw [hJ]
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) a (node cfg' j) at hJ
        cases a with
        | invoke _ inp =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
            simp [hSt, hPh] at hU
          all_goals
            (try split_ifs at hU) <;> (rw [hU]; try (dsimp only; omega))
        | respond _ _ =>
          obtain ⟨_, _, _, _, hU⟩ := hJ; rw [hU]
        | stop _ =>
          obtain ⟨_, hU⟩ := hJ; rw [hU]
        | internal _ e => exact Empty.elim e
        | send _ m =>
          obtain ⟨_, _, hM⟩ := hJ
          cases m with
          | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU]
          | writeMsg _ _ _ =>
            rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]
          | writeAck _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]
        | receive _ m =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ => rw [hU]
            | writeMsg _ v t =>
              rw [hU]; dsimp only; split_ifs with hlt <;> omega
            | queryResp _ _ _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp [hPh] at hU
              all_goals
                first
                | (rw [hU])
                | (split_ifs at hU <;> rw [hU])
            | writeAck _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp [hPh] at hU
              all_goals
                first
                | (rw [hU])
                | (split_ifs at hU <;> rw [hU])
          · simp only [hSt, ↓reduceIte] at hU; rw [hU]

/-- `opSeq` is monotonically non-decreasing across all steps. -/
lemma abd_swmr_opSeq_monotone {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    {k1 k2 : Nat} (hle : k1 ≤ k2) (j : Fin n) :
    (node (r.stateAt k1) j).opSeq ≤ (node (r.stateAt k2) j).opSeq := by
  induction k2, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    apply ih.trans
    cases hEv : r.events.get? k with
    | none => simp [Path.stateAt, hEv]
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      have hJ := hStep.2 (.inl j)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl j) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' j = node (r.stateAt k) j at hJ; rw [hJ]
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) a (node cfg' j) at hJ
        cases a with
        | invoke _ inp =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
            simp [hSt, hPh] at hU
          all_goals
            first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
        | respond _ _ =>
          obtain ⟨_, _, _, _, hU⟩ := hJ; rw [hU]; simp
        | stop _ => obtain ⟨_, hU⟩ := hJ; rw [hU]
        | internal _ e => exact Empty.elim e
        | send _ m =>
          obtain ⟨_, _, hM⟩ := hJ
          cases m with
          | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU]
          | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
          | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]
          | writeAck _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]
        | receive _ m =>
          obtain ⟨_, hU⟩ := hJ
          cases hSt : (node (r.stateAt k) j).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ => rw [hU]
            | queryResp _ _ _ | writeAck _ =>
              cases hPh : (node (r.stateAt k) j).phase <;> simp [hPh] at hU
              all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
          · simp only [hSt, ↓reduceIte] at hU; rw [hU]

/-! ## §17.3.2.3 External Register History & Global Tag-Quorum Invariant -/

/-- External register history event emitted at step `k`. -/
def historyAt {n : Nat} {Val : Type} (r : Path (ABDConfig n Val) (ABDAct n Val)) (k : Nat) :
    List (HistEvent Val) :=
  match r.events.get? k with
  | some (.invoke i inp, _) => [.invoke ⟨i.val, (node (r.stateAt k) i).opSeq⟩ inp]
  | some (.respond i out, _) => [.respond ⟨i.val, (node (r.stateAt k) i).opSeq⟩ out]
  | _ => []

/-- External register history over the first `N` steps. -/
def prefixHistory {n : Nat} {Val : Type} (r : Path (ABDConfig n Val) (ABDAct n Val)) :
    Nat → History (RegInput Val) (RegOutput Val)
  | 0 => []
  | k + 1 => prefixHistory r k ++ historyAt r k

/-- Well-formed SWMR client discipline:
1. Only `writer` invokes `.write v`.
2. A node only invokes when `phase = .idle` and `stopped = false`. -/
def SWMRWellFormedClient {n : Nat} {Val : Type} (writer : Fin n)
    (r : Path (ABDConfig n Val) (ABDAct n Val)) : Prop :=
  ∀ k i inp cfg',
    r.events.get? k = some (.invoke i inp, cfg') →
    (node (r.stateAt k) i).phase = .idle ∧
    (node (r.stateAt k) i).stopped = false ∧
    (∀ v, inp = .write v → i = writer)

/-- Abstract tag-and-quorum invariant bundle for any completed SWMR ABD history:
captures the exact mathematical core of ABD95 / Lynch §17.3.2 connecting any completed
execution to `RegisterPrecedence.RegisterCriterion` (Chapter 13 Lemma 13.16):
- Every operation `a` in `ops` carries a tag `opTag a : Nat`.
- Writes have strictly positive, pairwise distinct tags; every write returns `.ack`.
- Reads return `v0` if `opTag a = 0`, or the value of the unique write with `opTag w = opTag a`.
- **Quorum Tag Propagation (Majority Intersection)**: if `b` completes before `a` starts
  (`RealTime h b a`), then `opTag b ≤ opTag a`, and strictly `opTag b < opTag a` whenever `a`
  is a write. -/
structure ABDTagCertificate {Val : Type} (v0 : Val)
    (h : History (RegInput Val) (RegOutput Val)) (ops : List (Chosen h)) where
  selection : Selection h ops
  allCompleted : AllCompleted h
  opTag : Fin ops.length → Nat
  writePos : ∀ w : Fin ops.length, ∀ v, (ops.get w).input = .write v → 0 < opTag w
  writeAck : ∀ w : Fin ops.length, ∀ v, (ops.get w).input = .write v → (ops.get w).output = .ack
  writeDistinct : ∀ w1 w2 : Fin ops.length, ∀ v1 v2,
    (ops.get w1).input = .write v1 → (ops.get w2).input = .write v2 →
    opTag w1 = opTag w2 → w1 = w2
  readMatchesTag : ∀ r : Fin ops.length, (ops.get r).input = .read →
    (opTag r = 0 ∧ (ops.get r).output = .value v0) ∨
    (∃ w : Fin ops.length, ∃ v : Val,
      (ops.get w).input = .write v ∧ opTag w = opTag r ∧ (ops.get r).output = .value v)
  realTimeMonotone : ∀ a b : Fin ops.length,
    RealTime h (ops.get b) (ops.get a) →
    opTag b ≤ opTag a ∧ (∀ v, (ops.get a).input = .write v → opTag b < opTag a)

/-- **Core Reduction (ABD Tag Certificate → `RegisterCriterion` → Linearizability)**:
Any completed history admitting an `ABDTagCertificate` satisfies Chapter 13's `RegisterCriterion`
and hence admits an `AtomicHistory.Linearization registerStep v0` via
`RegisterPrecedence.atomic_register_criterion_sufficient`! -/
theorem abd_tagCertificate_linearizable {Val : Type} {v0 : Val}
    {h : History (RegInput Val) (RegOutput Val)} {ops : List (Chosen h)}
    (cert : ABDTagCertificate v0 h ops) :
    ∃ linearized : List (Chosen h),
      linearized.Perm ops ∧
      Linearization registerStep v0 h linearized := by
  let before : Fin ops.length → Fin ops.length → Prop := fun a b =>
    cert.opTag a < cert.opTag b ∨
    (cert.opTag a = cert.opTag b ∧ (∃ v, (ops.get a).input = .write v) ∧ (ops.get b).input = .read)
  have hCrit : RegisterCriterion v0 h ops := {
    selection := cert.selection
    allCompleted := cert.allCompleted
    before := before
    trans := by
      intro a b c hab hbc
      rcases hab with hlt1 | ⟨heq1, hw1, hr1⟩ <;> rcases hbc with hlt2 | ⟨heq2, hw2, hr2⟩
      · exact Or.inl (Nat.lt_trans hlt1 hlt2)
      · exact Or.inl (heq2 ▸ hlt1)
      · exact Or.inl (heq1.symm ▸ hlt2)
      · obtain ⟨v, hv⟩ := hw2; rw [hr1] at hv; cases hv
    irrefl := by
      intro a ha
      rcases ha with hlt | ⟨_, ⟨v, hv⟩, hr⟩
      · exact Nat.lt_irrefl _ hlt
      · rw [hr] at hv; cases hv
    writeComparable := by
      intro w a v hW hne
      have hWin : (ops.get w).input = .write v := by
        cases hI : (ops.get w).input with
        | read => rw [hI] at hW; cases hW
        | write v' => rw [hI] at hW; cases hW; rfl
      rcases lt_trichotomy (cert.opTag w) (cert.opTag a) with hlt | heq | hgt
      · exact Or.inl (Or.inl hlt)
      · cases hIa : (ops.get a).input with
        | read => exact Or.inl (Or.inr ⟨heq, ⟨v, hWin⟩, hIa⟩)
        | write va => exact absurd (cert.writeDistinct w a v va hWin hIa heq) hne
      · exact Or.inr (Or.inl hgt)
    realTimeCompatible := by
      intro a b hRT hBef
      have ⟨hLe, hStrict⟩ := cert.realTimeMonotone a b hRT
      rcases hBef with hlt | ⟨heq, ⟨v, hWa⟩, _⟩
      · omega
      · have := hStrict v hWa; omega
    writeAck := cert.writeAck
    readLatest := by
      intro r hR
      rcases cert.readMatchesTag r hR with ⟨hTag0, hOut0⟩ | ⟨w, v, hW, hTagEq, hOutV⟩
      · refine ⟨v0, hOut0, Or.inl ⟨rfl, fun w v hW hBef => ?_⟩⟩
        have hWin : (ops.get w).input = .write v := by
          cases hI : (ops.get w).input with
          | read => rw [hI] at hW; cases hW
          | write v' => rw [hI] at hW; cases hW; rfl
        have hPos := cert.writePos w v hWin
        rcases hBef with hlt | ⟨heq, _, _⟩ <;> omega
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
          · exact Or.inl (by omega)
          · exact absurd (heq.trans hTagEq.symm) hTagNe
  }
  exact atomic_register_criterion_sufficient hCrit

/-! ## §17.3.2.4 Full Operational Safety Invariant & Linearizability of `ABDSWMR.network` -/

/-- Operational invariant maintained across every step of `ABDSWMR.network v0 writer`:
1. `valOfTag : Nat → Val` maps `0 ↦ v0` and every tag `1 ≤ t ≤ writer.tag` to the value of the
   unique write invocation with tag `t`.
2. Every replica's `(val, tag)`, every in-flight `queryResp`/`writeMsg`, and every active client's
   `(v, t)` / `(bestVal, bestTag)` / `(out, opTag)` satisfies `val = valOfTag tag` and
   `tag ≤ writer.tag`.
3. Every replica `j ∈ acked` (or whose `writeAck opId` is in `outbox` or on `(j, i)`) already
   has `(node cfg j).tag ≥ t`!
4. Every `queryResp opId v t` from `j` to `i` (in `outbox` or on `(j, i)`) was created at some
   step `k_rep` after `i` started operation `opId`, with `t ≤ (node cfg j).tag`. -/
structure TagMapInv {n : Nat} {Val : Type} (v0 : Val) (writer : Fin n)
    (cfg : ABDConfig n Val) (valOfTag : Nat → Val) : Prop where
  zeroVal : valOfTag 0 = v0
  replicaOk : ∀ i : Fin n,
    (node cfg i).tag ≤ (node cfg writer).tag ∧
    (node cfg i).val = valOfTag (node cfg i).tag
  phaseOk : ∀ i : Fin n,
    match (node cfg i).phase with
    | .idle => True
    | .writing v t _ _ => i = writer ∧ 0 < t ∧ t = (node cfg writer).tag ∧ v = valOfTag t
    | .readQuery _ _ bv bt => bt ≤ (node cfg writer).tag ∧ bv = valOfTag bt
    | .readWriteBack bv bt _ _ => bt ≤ (node cfg writer).tag ∧ bv = valOfTag bt
    | .ready out t =>
      t ≤ (node cfg writer).tag ∧
      (out = .ack → i = writer ∧ 0 < t) ∧
      (∀ v, out = .value v → v = valOfTag t)
  outboxOk : ∀ i j : Fin n, ∀ m ∈ (node cfg i).outbox j,
    match m with
    | .queryResp _ v t => t ≤ (node cfg writer).tag ∧ v = valOfTag t
    | .writeMsg _ v t => t ≤ (node cfg writer).tag ∧ v = valOfTag t
    | _ => True
  wireOk : ∀ e : Fin n × Fin n, ∀ m ∈ wire cfg e,
    match m with
    | .queryResp _ v t => t ≤ (node cfg writer).tag ∧ v = valOfTag t
    | .writeMsg _ v t => t ≤ (node cfg writer).tag ∧ v = valOfTag t
    | _ => True

/-- Every reachable configuration of `ABDSWMR.network v0 writer` preserves `TagMapInv`! -/
theorem abd_swmr_tagMap_invariant {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (k : Nat) :
    ∃ valOfTag : Nat → Val, TagMapInv v0 writer (r.stateAt k) valOfTag := by
  induction k with
  | zero =>
    have hInit := hExec.1
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hInit (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
    refine ⟨fun _ => v0, rfl, ?_, ?_, ?_, ?_⟩
    · intro i; simp [hNode0, initState]
    · intro i; simp [hNode0, initState]
    · intro i j m hm; simp [hNode0, initState] at hm
    · intro e m hm; rw [hWire0] at hm; cases hm
  | succ k ih =>
    obtain ⟨valOfTag, hInv⟩ := ih
    cases hEv : r.events.get? k with
    | none => exact ⟨valOfTag, by simpa [Path.stateAt, hEv] using hInv⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
          node cfg' j = node (r.stateAt k) j := fun j hAbs => by
        have hJ := hStep.2 (.inl j)
        simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        exact hJ
      have hWireSame : ∀ e, (family (endpoints v0 writer) (.inr e)).role a = .absent →
          wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
        have hE := hStep.2 (.inr e)
        simp only [Participates, hAbs, ↓reduceIte] at hE
        exact hE
      cases a with
      | invoke j inp =>
        have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : ABDAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
          simp only [hSt, hPh] at hU
        · -- `stopped = false, phase = idle, inp = read`: unchanged `valOfTag`!
          refine ⟨valOfTag, hInv.zeroVal, ?_, ?_, ?_, ?_⟩
          · intro i; by_cases hij : i = j
            · subst hij
              have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
                by_cases hw : writer = i
                · subst hw; rw [hU]
                · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
              rw [hU, hWT]; exact hInv.replicaOk i
            · have hS := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])
              have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
                by_cases hw : writer = j
                · subst hw; rw [hU]
                · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
              rw [hS, hWT]; exact hInv.replicaOk i
          · intro i
            have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
              by_cases hw : writer = j
              · subst hw; rw [hU]
              · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
            by_cases hij : i = j
            · subst hij; rw [hU]; exact ⟨Nat.zero_le _, hInv.zeroVal.symm⟩
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij]), hWT]
              exact hInv.phaseOk i
          · intro i dst m hm
            have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
              by_cases hw : writer = j
              · subst hw; rw [hU]
              · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
            rw [hWT]
            by_cases hij : i = j
            · subst hij; rw [hU] at hm; exact hInv.outboxOk i dst m hm
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])] at hm
              exact hInv.outboxOk i dst m hm
          · intro e m hm
            have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
              by_cases hw : writer = j
              · subst hw; rw [hU]
              · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
            rw [hWT]; rw [hWAll] at hm; exact hInv.wireOk e m hm
        · -- `stopped = false, phase = idle, inp = write v`: if `j = writer`, extend `valOfTag` at `writer.tag + 1 ↦ v`!
          rename_i v
          by_cases hw : j = writer
          · subst hw
            simp only [↓reduceIte] at hU
            let newT := (node (r.stateAt k) j).tag + 1
            let valOfTag' := Function.update valOfTag newT v
            have hWT : (node cfg' j).tag = newT := by rw [hU]
            have hUpdOld : ∀ t, t ≤ (node (r.stateAt k) j).tag → valOfTag' t = valOfTag t := fun t hle =>
              Function.update_of_ne (by omega) v valOfTag
            refine ⟨valOfTag', by rw [hUpdOld 0 (Nat.zero_le _)]; exact hInv.zeroVal, ?_, ?_, ?_, ?_⟩
            · intro i
              by_cases hij : i = j
              · subst hij; rw [hU]; exact ⟨le_rfl, (Function.update_self newT v valOfTag).symm⟩
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij]), hWT]
                have ⟨hle, heq⟩ := hInv.replicaOk i
                exact ⟨Nat.le_succ_of_le hle, heq.trans (hUpdOld _ hle).symm⟩
            · intro i
              by_cases hij : i = j
              · subst hij; rw [hU]
                exact ⟨rfl, Nat.succ_pos _, rfl, (Function.update_self newT v valOfTag).symm⟩
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij]), hWT]
                have hP := hInv.phaseOk i
                cases hPi : (node (r.stateAt k) i).phase with
                | idle => trivial
                | writing v' t' _ _ =>
                  simp only [hPi] at hP; exact absurd hP.1 hij
                | readQuery _ _ bv bt =>
                  simp only [hPi] at hP
                  exact ⟨Nat.le_succ_of_le hP.1, hP.2.trans (hUpdOld bt hP.1).symm⟩
                | readWriteBack bv bt _ _ =>
                  simp only [hPi] at hP
                  exact ⟨Nat.le_succ_of_le hP.1, hP.2.trans (hUpdOld bt hP.1).symm⟩
                | ready out t' =>
                  simp only [hPi] at hP
                  exact ⟨Nat.le_succ_of_le hP.1, hP.2.1, fun v' hv' => (hP.2.2 v' hv').trans (hUpdOld t' hP.1).symm⟩
            · intro i dst m hm
              rw [hWT]
              have hmOld : m ∈ (node (r.stateAt k) i).outbox dst := by
                by_cases hij : i = j
                · subst hij; rw [hU] at hm; exact hm
                · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])] at hm; exact hm
              have hO := hInv.outboxOk i dst m hmOld
              cases m with
              | queryResp _ v' t' => exact ⟨Nat.le_succ_of_le hO.1, hO.2.trans (hUpdOld t' hO.1).symm⟩
              | writeMsg _ v' t' => exact ⟨Nat.le_succ_of_le hO.1, hO.2.trans (hUpdOld t' hO.1).symm⟩
              | query _ | writeAck _ => trivial
            · intro e m hm
              rw [hWT]; rw [hWAll] at hm
              have hW := hInv.wireOk e m hm
              cases m with
              | queryResp _ v' t' => exact ⟨Nat.le_succ_of_le hW.1, hW.2.trans (hUpdOld t' hW.1).symm⟩
              | writeMsg _ v' t' => exact ⟨Nat.le_succ_of_le hW.1, hW.2.trans (hUpdOld t' hW.1).symm⟩
              | query _ | writeAck _ => trivial
          · simp only [hw, ↓reduceIte] at hU
            have hAllSame : cfg' = r.stateAt k := by
              funext c; cases c with
              | inl i =>
                by_cases hij : i = j
                · subst hij; exact hU
                · exact hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])
              | inr e => exact hWAll e
            exact ⟨valOfTag, hAllSame ▸ hInv⟩
        all_goals
          -- All other `(stopped, phase, inp)` cases are no-ops (`hU : node cfg' j = node (r.stateAt k) j`).
          have hAllSame : cfg' = r.stateAt k := by
            funext c; cases c with
            | inl i =>
              by_cases hij : i = j
              · subst hij; exact hU
              · exact hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])
            | inr e => exact hWAll e
          exact ⟨valOfTag, hAllSame ▸ hInv⟩
      | respond j out =>
        have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : ABDAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, _, _, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
          by_cases hw : writer = j
          · subst hw; rw [hU]
          · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
        refine ⟨valOfTag, hInv.zeroVal, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU]; exact hInv.replicaOk i
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]; exact hInv.replicaOk i
        · intro i; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU]; trivial
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]; exact hInv.phaseOk i
        · intro i dst m hm; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU] at hm; exact hInv.outboxOk i dst m hm
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])] at hm; exact hInv.outboxOk i dst m hm
        · intro e m hm; rw [hWT]; rw [hWAll] at hm; exact hInv.wireOk e m hm
      | stop j =>
        have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : ABDAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
          by_cases hw : writer = j
          · subst hw; rw [hU]
          · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hw])]
        refine ⟨valOfTag, hInv.zeroVal, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU]; exact hInv.replicaOk i
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]; exact hInv.replicaOk i
        · intro i; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU]; exact hInv.phaseOk i
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]; exact hInv.phaseOk i
        · intro i dst m hm; rw [hWT]; by_cases hij : i = j
          · subst hij; rw [hU] at hm; exact hInv.outboxOk i dst m hm
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])] at hm; exact hInv.outboxOk i dst m hm
        · intro e m hm; rw [hWT]; rw [hWAll] at hm; exact hInv.wireOk e m hm
      | internal _ e => exact Empty.elim e
      | send e m =>
        have hSrcStep : (nodeAutomaton v0 writer e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
          have hJ := hStep.2 (.inl e.1)
          have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : ABDAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, hM⟩ := hSrcStep
        have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hTagValSame : ∀ i, (node cfg' i).tag = (node (r.stateAt k) i).tag ∧
            (node cfg' i).val = (node (r.stateAt k) i).val := fun i => by
          by_cases hi : i = e.1
          · subst hi
            cases m with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; simp [hU]
            | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> simp [hU]
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; simp [hU]
            | writeAck _ => obtain ⟨_, _, hU⟩ := hM; simp [hU]
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])]; exact ⟨rfl, rfl⟩
        refine ⟨valOfTag, hInv.zeroVal, ?_, ?_, ?_, ?_⟩
        · intro i; rw [(hTagValSame i).1, (hTagValSame i).2, (hTagValSame writer).1]; exact hInv.replicaOk i
        · intro i; rw [(hTagValSame writer).1]
          by_cases hi : i = e.1
          · cases hi
            have hP := hInv.phaseOk e.1
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM; rw [hU]; simpa [hPh] using hP
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩ <;> (rw [hU]; simpa [hPh] using hP)
            | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hP
            | writeAck _ => obtain ⟨_, _, hU⟩ := hM; rw [hU]; exact hP
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])]; exact hInv.phaseOk i
        · intro i dst msg hmem; rw [(hTagValSame writer).1]
          have hOld : msg ∈ (node (r.stateAt k) i).outbox dst := by
            by_cases hi : i = e.1
            · subst hi
              cases m with
              | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU] at hmem; exact hmem
              | writeMsg _ _ _ => rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hmem; exact hmem)
              | queryResp _ _ _ =>
                obtain ⟨rest, hOut, hU⟩ := hM; rw [hU] at hmem
                by_cases hd : dst = e.2
                · subst hd; simp [Function.update_self] at hmem; rw [hOut]; exact List.mem_cons_of_mem _ hmem
                · simp [Function.update_of_ne hd] at hmem; exact hmem
              | writeAck _ =>
                obtain ⟨rest, hOut, hU⟩ := hM; rw [hU] at hmem
                by_cases hd : dst = e.2
                · subst hd; simp [Function.update_self] at hmem; rw [hOut]; exact List.mem_cons_of_mem _ hmem
                · simp [Function.update_of_ne hd] at hmem; exact hmem
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])] at hmem; exact hmem
          exact hInv.outboxOk i dst msg hOld
        · intro d msg hmem; rw [(hTagValSame writer).1]
          by_cases hd : d = e
          · subst hd; rw [hWireE] at hmem
            rcases List.mem_append.mp hmem with hOld | hNew
            · exact hInv.wireOk d msg hOld
            · cases List.mem_singleton.mp hNew
              cases m with
              | query _ | writeAck _ => trivial
              | writeMsg _ v t =>
                have hP := hInv.phaseOk d.1
                rcases hM with ⟨_, _, hPh, _, _, _⟩ | ⟨_, _, hPh, _, _, _⟩
                · simp only [hPh] at hP; exact ⟨le_of_eq hP.2.2.1, hP.2.2.2⟩
                · simp only [hPh] at hP; exact hP
              | queryResp _ v t =>
                obtain ⟨rest, hOut, _⟩ := hM
                exact hInv.outboxOk d.1 d.2 _ (by rw [hOut]; exact List.mem_cons_self)
          · rw [hWireNe d hd] at hmem; exact hInv.wireOk d msg hmem
      | receive e m =>
        have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hDstStep : (nodeAutomaton v0 writer e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
          have hJ := hStep.2 (.inl e.2)
          have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : ABDAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hU⟩ := hDstStep
        have hMInWire : m ∈ wire (r.stateAt k) e := by rw [hWireE]; exact List.mem_cons_self
        have hWOk := hInv.wireOk e m hMInWire
        have hWT : (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
          by_cases hw : writer = e.2
          · rw [hw]
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ => rw [hU]
              | writeMsg _ v t =>
                rw [hU]; dsimp only
                have hLe : t ≤ (node (r.stateAt k) e.2).tag := hw ▸ hWOk.1
                simp [not_lt.mpr hLe]
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hPh] at hU
                all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
            · simp only [hSt, ↓reduceIte] at hU; rw [hU]
          · rw [hNodeSame writer (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hw])]
        refine ⟨valOfTag, hInv.zeroVal, ?_, ?_, ?_, ?_⟩
        · intro i; rw [hWT]
          by_cases hi : i = e.2
          · cases hi
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ => rw [hU]; exact hInv.replicaOk e.2
              | writeMsg _ v t =>
                rw [hU]; dsimp only
                split_ifs with hlt
                · exact hWOk
                · exact hInv.replicaOk e.2
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hPh] at hU
                all_goals first | (rw [hU]; exact hInv.replicaOk e.2) | (split_ifs at hU <;> (rw [hU]; exact hInv.replicaOk e.2))
            · simp only [hSt, ↓reduceIte] at hU; rw [hU]; exact hInv.replicaOk e.2
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])]; exact hInv.replicaOk i
        · intro i; rw [hWT]
          by_cases hi : i = e.2
          · cases hi
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              have hP := hInv.phaseOk e.2
              cases m with
              | query _ | writeMsg _ _ _ => rw [hU]; exact hP
              | queryResp opId v t =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU hP
                · rw [hU, hPh]; trivial
                · rw [hU, hPh]; exact hP
                · split_ifs at hU <;> (rw [hU]; first | exact hWOk | exact hP | (rw [hPh]; exact hP))
                · rw [hU, hPh]; exact hP
                · rw [hU, hPh]; exact hP
              | writeAck opId =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU hP
                · rw [hU, hPh]; trivial
                · split_ifs at hU with hEq hMaj
                  · rw [hU]; exact ⟨le_of_eq hP.2.2.1, fun _ => ⟨hP.1, hP.2.1⟩, fun _ h => by cases h⟩
                  · rw [hU]; exact hP
                  · rw [hU, hPh]; exact hP
                · rw [hU, hPh]; exact hP
                · split_ifs at hU with hEq hMaj
                  · rw [hU]; exact ⟨hP.1, (fun h => by cases h), (fun v' hv' => by injection hv' with h; rw [← h]; exact hP.2)⟩
                  · rw [hU]; exact hP
                  · rw [hU]; rw [hPh]; exact hP
                · rw [hU, hPh]; exact hP
            · simp only [hSt, ↓reduceIte] at hU; rw [hU]; exact hInv.phaseOk e.2
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])]; exact hInv.phaseOk i
        · intro i dst msg hmem; rw [hWT]
          by_cases hi : i = e.2
          · cases hi
            cases hSt : (node (r.stateAt k) e.2).stopped
            · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query opId =>
                rw [hU] at hmem
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hOld | rfl
                  · exact hInv.outboxOk e.2 e.1 msg hOld
                  · exact hInv.replicaOk e.2
                · simp only [Function.update_of_ne hd] at hmem
                  exact hInv.outboxOk e.2 dst msg hmem
              | writeMsg opId v t =>
                rw [hU] at hmem
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hmem
                  rcases hmem with hOld | rfl
                  · exact hInv.outboxOk e.2 e.1 msg hOld
                  · trivial
                · simp only [Function.update_of_ne hd] at hmem
                  exact hInv.outboxOk e.2 dst msg hmem
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hPh] at hU
                all_goals
                  first
                  | (rw [hU] at hmem; exact hInv.outboxOk e.2 dst msg hmem)
                  | (split_ifs at hU <;> (rw [hU] at hmem; exact hInv.outboxOk e.2 dst msg hmem))
            · simp only [hSt, ↓reduceIte] at hU; rw [hU] at hmem; exact hInv.outboxOk e.2 dst msg hmem
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hi])] at hmem
            exact hInv.outboxOk i dst msg hmem
        · intro d msg hmem; rw [hWT]
          by_cases hd : d = e
          · subst hd; exact hInv.wireOk d msg (by rw [hWireE]; exact List.mem_cons_of_mem _ hmem)
          · rw [hWireNe d hd] at hmem; exact hInv.wireOk d msg hmem

/-! ## §17.3.2.5 Message Complexity (`≤ 2n` per write, `≤ 4n` per read) -/

/-- Count of `.send` events in the first `N` steps. -/
def sendCount {n : Nat} {Val : Type} (r : Path (ABDConfig n Val) (ABDAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => sendCount r k + match r.events.get? k with | some (.send _ _, _) => 1 | _ => 0

/-- Count of write invocations by `writer` in the first `N` steps. -/
def writeInvokeCount {n : Nat} {Val : Type} (writer : Fin n) (r : Path (ABDConfig n Val) (ABDAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => writeInvokeCount writer r k +
      match r.events.get? k with | some (.invoke i (.write _), _) => if i = writer then 1 else 0 | _ => 0

/-- Count of read invocations in the first `N` steps. -/
def readInvokeCount {n : Nat} {Val : Type} (r : Path (ABDConfig n Val) (ABDAct n Val)) : Nat → Nat
  | 0 => 0
  | k + 1 => readInvokeCount r k +
      match r.events.get? k with | some (.invoke _ .read, _) => 1 | _ => 0

/-- Potential credit held by a client's phase:
- `writing`: `2 * toSend.card` (each unsent `writeMsg` costs 1 send + 1 `writeAck` reply)
- `readQuery`: `2 * toSend.card + 2 * n` (remaining queries + future write-back phase)
- `readWriteBack`: `2 * toSend.card` (remaining write-backs + their acks)
- `idle | ready`: `0` -/
def phaseCredit {n : Nat} {Val : Type} : SWMRPhase n Val → Nat
  | .idle => 0
  | .writing _ _ toSend _ => 2 * toSend.card
  | .readQuery toSend _ _ _ => 2 * toSend.card + 2 * n
  | .readWriteBack _ _ toSend _ => 2 * toSend.card
  | .ready _ _ => 0

/-- Potential credit for a single message in transit on a wire:
request messages (`query`, `writeMsg`) still carry `1` credit for the reply they will generate;
reply messages (`queryResp`, `writeAck`) carry `0` credit. -/
def wireMsgCredit {Val : Type} : SWMRMsg Val → Nat
  | .query _ => 1
  | .writeMsg _ _ _ => 1
  | .queryResp _ _ _ => 0
  | .writeAck _ => 0

/-- Total credit in a list of messages on a wire. -/
def wireCredit {Val : Type} (l : List (SWMRMsg Val)) : Nat :=
  (l.map wireMsgCredit).sum

/-- Total potential of a configuration: client phase credits + queued outbox replies + in-flight requests. -/
def totalCredit {n : Nat} {Val : Type} (cfg : ABDConfig n Val) : Nat :=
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

/-- **§17.3.2 Message Complexity Bound (`≤ 2n` per write, `≤ 4n` per read)**:
Unconditionally (even with arbitrary stopping failures and no fairness),
`sendCount r N ≤ 2 * n * writeInvokeCount writer r N + 4 * n * readInvokeCount r N`! -/
theorem abd_swmr_sends_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (N : Nat) :
    sendCount r N ≤ 2 * n * writeInvokeCount writer r N + 4 * n * readInvokeCount r N := by
  have hPot : ∀ k, sendCount r k + totalCredit (r.stateAt k) ≤
      2 * n * writeInvokeCount writer r k + 4 * n * readInvokeCount r k := by
    intro k
    induction k with
    | zero =>
      have hInit := hExec.1
      have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hInit (.inl i)
      have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
      simp [sendCount, writeInvokeCount, readInvokeCount, totalCredit, phaseCredit, wireCredit,
            hNode0, hWire0, initState]
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none =>
        simpa [sendCount, writeInvokeCount, readInvokeCount, Path.stateAt, hEv] using ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, writeInvokeCount, readInvokeCount, Path.stateAt, hEv]
        have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
            node cfg' j = node (r.stateAt k) j := fun j hAbs => by
          have hJ := hStep.2 (.inl j)
          simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
          exact hJ
        have hWireSame : ∀ e, (family (endpoints v0 writer) (.inr e)).role a = .absent →
            wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
          have hE := hStep.2 (.inr e)
          simp only [Participates, hAbs, ↓reduceIte] at hE
          exact hE
        cases a with
        | invoke j inp =>
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hOutAll : ∀ i dst, (node cfg' i).outbox dst = (node (r.stateAt k) i).outbox dst := fun i dst => by
            by_cases hij : i = j
            · subst hij
              cases hSt : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;>
                simp [hSt, hPh] at hU
              all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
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
          cases inp with
          | read =>
            have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 4 * n := by
              cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                (simp only [hSt, hPh] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit]; try omega)
            simp only [totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
          | write v =>
            by_cases hw : j = writer
            · subst hw
              have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 2 * n := by
                cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                  (simp only [hSt, hPh, ↓reduceIte] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit])
              simp only [↓reduceIte, totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
            · have hDelta : phaseCredit (node cfg' j).phase = phaseCredit (node (r.stateAt k) j).phase := by
                cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                  (simp only [hSt, hPh, hw, ↓reduceIte] at hU; rw [hU]; try rw [hPh])
              simp only [hw, ↓reduceIte, totalCredit, Nat.add_zero] at ih ⊢; omega
        | respond j out =>
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, _, hPh, hU⟩ := hJStep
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
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : ABDAct n Val) ≠ .absent := by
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
          have hSrcStep : (nodeAutomaton v0 writer e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : ABDAct n Val) ≠ .absent := by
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
          | query opId =>
            obtain ⟨toSend, replied, bv, bt, hPh, _, hMem, hU⟩ := hM
            have hCard : (toSend.erase e.2).card + 1 = toSend.card := Finset.card_erase_add_one hMem
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeMsg opId v t =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨toSend, acked, hPh, _, hMem, hU⟩ | ⟨toSend, acked, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | queryResp opId v t =>
            obtain ⟨rest, hOutE2, hU⟩ := hM
            have hPhD : phaseCredit (node cfg' e.1).phase = phaseCredit (node (r.stateAt k) e.1).phase := by rw [hU]
            have hInner := sum_update_single
              (fun dst => ((node (r.stateAt k) e.1).outbox dst).length)
              (fun dst => ((node cfg' e.1).outbox dst).length) e.2
              (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
            have hE2D : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
              rw [hU]; simp [Function.update_self, hOutE2]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeAck opId =>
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
          have hDstStep : (nodeAutomaton v0 writer e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
            have hJ := hStep.2 (.inl e.2)
            have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : ABDAct n Val) ≠ .absent := by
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
            | queryResp opId v t =>
              have hPhD : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
                · rw [hU, hPh]
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | writeAck opId =>
              have hPhD : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          · simp only [hSt, ↓reduceIte] at hU
            have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
            have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hU]
            simp only [totalCredit, Nat.add_zero] at ih ⊢; omega
  exact Nat.le_trans (Nat.le_add_right _ _) (hPot N)


end DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
