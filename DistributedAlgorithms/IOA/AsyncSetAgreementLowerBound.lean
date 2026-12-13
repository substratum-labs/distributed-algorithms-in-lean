import Mathlib.Tactic
import DistributedAlgorithms.SharedMemory.ReadWriteWaitFree
import DistributedAlgorithms.SharedMemory.ReadWriteSetAgreementImpossibility

/-!
# Asynchronous k-set agreement lower bound

The network in Lynch §21.5 is modeled with environment-controlled FIFO
deliveries and local process steps. A local step may send a finite batch
or emit a decision. The scheduler may deliver any queued channel head
between local steps. Receivers handle each occurrence individually.

The compiler uses one append-only register per sender. Live actors alternate
local steps with cyclic receive polls. The projection erases empty polls,
marks finitely scheduled actors as crashed, and drains queued occurrences to
those actors. It preserves the actor and value of every decision. The
resulting admissible execution delivers every queued occurrence, including
messages sent by a process before it crashed. The contradiction is the
read/write schedule lower bound from §12.5.
-/

namespace DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound

open DistributedAlgorithms.SharedMemory
open DistributedAlgorithms.SharedMemory.ReadWriteWaitFree (Program Config Schedule Cofinal)

/-! ## §1. List Helpers & Per-Destination Filtering -/

/-- Extract the FIFO subsequence of messages in `msgs` addressed to `dst`. -/
def msgsFor {n : Nat} {M : Type} (dst : Fin n) (msgs : List (Fin n × M)) : List M :=
  msgs.filterMap (fun p => if p.1 = dst then some p.2 else none)

private lemma msgsFor_append {n : Nat} {M : Type} (dst : Fin n)
    (l₁ l₂ : List (Fin n × M)) :
    msgsFor dst (l₁ ++ l₂) = msgsFor dst l₁ ++ msgsFor dst l₂ := by
  simp [msgsFor, List.filterMap_append]

private lemma list_take_succ {α : Type} :
    ∀ (l : List α) (j : ℕ) (hj : j < l.length),
      l.take (j + 1) = l.take j ++ [l[j]]
  | [], _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | x :: xs, j + 1, hj =>
    congrArg (x :: ·) (list_take_succ xs j (Nat.lt_of_succ_lt_succ hj))

private lemma head?_drop_append {α : Type} :
    ∀ (l suf : List α) (k : ℕ) (hk : k < l.length),
      ((l ++ suf).drop k).head? = some l[k]
  | [], _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ :: _, _, 0, _ => rfl
  | _ :: xs, suf, k + 1, hk =>
    head?_drop_append xs suf k (Nat.lt_of_succ_lt_succ hk)

/-! ## §2. Asynchronous Point-to-Point FIFO Network Model with Crashes -/

/-- Locally controlled action of process `i` in an asynchronous point-to-point FIFO network.
- `send msgs next`: append each `(dst, msg)` in `msgs` to FIFO channel `(i, dst)` in order
  and transition to `next`. (`msgs = []` is an internal noop; `msgs = [(dst, m)]` is a single
  unicast send; arbitrary lists model multi-destination output batches.)
- `decide val next`: emit decision `val : V` and transition to `next`. -/
inductive ProcOp (n : Nat) (M V State : Type) where
  | send (msgs : List (Fin n × M)) (next : State)
  | decide (val : V) (next : State)

/-- A deterministic asynchronous point-to-point FIFO network protocol on `Fin n`
with message alphabet `M`, input/decision value type `V`, and local state type `State`.
- `initState i v`: initial local state of process `i` given input `v`.
- `onRecv i s src m`: input-enabled receive handler invoked when channel `(src, i)` delivers
  `m` to non-crashed process `i` in state `s`.
- `stepOp i s`: next locally controlled step of non-crashed process `i` in state `s`. -/
structure AsyncNetProtocol (n : Nat) (M V State : Type) where
  initState : Fin n → V → State
  onRecv : Fin n → State → Fin n → M → State
  stepOp : Fin n → State → ProcOp n M V State

/-- Global configuration of the asynchronous FIFO network with crash flags. -/
structure NetConfig (n : Nat) (M State : Type) where
  locals : Fin n → State
  queues : (Fin n × Fin n) → List M
  crashed : Fin n → Bool

/-- Atomic transition actions of the asynchronous FIFO network with crash failures.
- `proc i`: locally controlled step of non-crashed process `i`.
- `deliver src dst`: FIFO channel `(src, dst)` delivers its head message to `dst`
  (enabled whenever `queues (src, dst) ≠ []`; ignored if `dst` has crashed).
- `crash i`: process `i` crashes/stops (enabled whenever `crashed i = false`). -/
inductive NetStep (n : Nat) where
  | proc (i : Fin n)
  | deliver (src dst : Fin n)
  | crash (i : Fin n)
  deriving DecidableEq

/-- Initial network configuration on input vector `inputs : Fin n → V`:
all FIFO channels are empty and no process is crashed. -/
def AsyncNetProtocol.initConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) : NetConfig n M State where
  locals i := Net.initState i (inputs i)
  queues _ := []
  crashed _ := false

/-- Precondition for `step` to be enabled in configuration `c`. -/
def AsyncNetProtocol.Enabled {n : Nat} {M V State : Type}
    (_Net : AsyncNetProtocol n M V State) (c : NetConfig n M State) : NetStep n → Prop
  | .proc i => c.crashed i = false
  | .deliver src dst => c.queues (src, dst) ≠ []
  | .crash i => c.crashed i = false

/-- Transition function executing one `NetStep` in configuration `c`. -/
def AsyncNetProtocol.stepConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (c : NetConfig n M State) :
    NetStep n → NetConfig n M State
  | .proc i =>
    if c.crashed i then c
    else
      match Net.stepOp i (c.locals i) with
      | .send msgs next =>
        { c with
          locals := Function.update c.locals i next
          queues := fun e =>
            if e.1 = i then c.queues e ++ msgsFor e.2 msgs else c.queues e }
      | .decide _ next =>
        { c with locals := Function.update c.locals i next }
  | .deliver src dst =>
    match c.queues (src, dst) with
    | [] => c
    | m :: rest =>
      { c with
        locals :=
          if c.crashed dst then c.locals
          else Function.update c.locals dst (Net.onRecv dst (c.locals dst) src m)
        queues := Function.update c.queues (src, dst) rest }
  | .crash i =>
    { c with crashed := Function.update c.crashed i true }

/-- Observable `(actor, value)` decision emitted by a single `NetStep` in configuration `c`. -/
def AsyncNetProtocol.stepDecision {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (c : NetConfig n M State) :
    NetStep n → Option (Fin n × V)
  | .proc i =>
    if c.crashed i then none
    else
      match Net.stepOp i (c.locals i) with
      | .decide val _ => some (i, val)
      | .send _ _ => none
  | .deliver _ _ => none
  | .crash _ => none

/-- Execute a finite list of network steps from configuration `c`. -/
def AsyncNetProtocol.runConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) :
    NetConfig n M State → List (NetStep n) → NetConfig n M State
  | c, [] => c
  | c, s :: rest => Net.runConfig (Net.stepConfig c s) rest

/-- Predicate: every step in `steps` is enabled when executed sequentially from `c`. -/
def AsyncNetProtocol.AllEnabled {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) :
    NetConfig n M State → List (NetStep n) → Prop
  | _, [] => True
  | c, s :: rest => Net.Enabled c s ∧ Net.AllEnabled (Net.stepConfig c s) rest

private lemma runConfig_append {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (c : NetConfig n M State)
    (l₁ l₂ : List (NetStep n)) :
    Net.runConfig c (l₁ ++ l₂) = Net.runConfig (Net.runConfig c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => rfl
  | cons s rest ih => exact ih (Net.stepConfig c s)

private lemma allEnabled_append {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (c : NetConfig n M State)
    (l₁ l₂ : List (NetStep n)) :
    Net.AllEnabled c (l₁ ++ l₂) ↔
      Net.AllEnabled c l₁ ∧ Net.AllEnabled (Net.runConfig c l₁) l₂ := by
  induction l₁ generalizing c with
  | nil => simp [AsyncNetProtocol.AllEnabled, AsyncNetProtocol.runConfig]
  | cons s rest ih =>
    simp only [List.cons_append, AsyncNetProtocol.AllEnabled, AsyncNetProtocol.runConfig]
    rw [ih (Net.stepConfig c s), and_assoc]

private lemma allEnabled_getElem {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) :
    ∀ (l : List (NetStep n)) (c : NetConfig n M State),
      Net.AllEnabled c l →
      ∀ (j : ℕ) (hj : j < l.length),
        Net.Enabled (Net.runConfig c (l.take j)) l[j]
  | [], _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | _ :: _, _, h, 0, _ => h.1
  | s :: rest, c, h, j + 1, hj =>
    allEnabled_getElem Net rest (Net.stepConfig c s) h.2 j (Nat.lt_of_succ_lt_succ hj)

/-- Configuration at step `t` of infinite network execution `exec : ℕ → NetStep n`. -/
def AsyncNetProtocol.execConfig {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n) :
    ℕ → NetConfig n M State
  | 0 => Net.initConfig inputs
  | t + 1 => Net.stepConfig (Net.execConfig inputs exec t) (exec t)

/-- Observable `(actor, value)` decision emitted at step `t` of execution `exec`. -/
def AsyncNetProtocol.execDecisionAt {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n) (t : ℕ) :
    Option (Fin n × V) :=
  Net.stepDecision (Net.execConfig inputs exec t) (exec t)

/-- An infinite execution is legal iff every step is enabled in its pre-state. -/
def AsyncNetProtocol.LegalExec {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n) : Prop :=
  ∀ t : ℕ, Net.Enabled (Net.execConfig inputs exec t) (exec t)

/-! ## §3. Crash Bound, Process Fairness, Delivery Fairness, and `k`-Set Agreement Spec -/

/-- Process `i` crashes at some step of `exec`. -/
def CrashedIn {n : Nat} (exec : ℕ → NetStep n) (i : Fin n) : Prop :=
  ∃ t : ℕ, exec t = .crash i

/-- At most `k` distinct processes crash in `exec`. -/
def AtMostKCrashes {n : Nat} (k : Nat) (exec : ℕ → NetStep n) : Prop :=
  ∃ crashed : Finset (Fin n), crashed.card ≤ k ∧ ∀ i : Fin n, CrashedIn exec i → i ∈ crashed

/-- Every non-crashed process takes infinitely many locally controlled `proc` steps. -/
def ProcessFair {n : Nat} (exec : ℕ → NetStep n) : Prop :=
  ∀ i : Fin n, ¬ CrashedIn exec i → ∀ t : ℕ, ∃ t' : ℕ, t ≤ t' ∧ exec t' = .proc i

/-- Number of `deliver src dst` steps strictly before step `t`. -/
def deliveredCount {n : Nat} (exec : ℕ → NetStep n) (src dst : Fin n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => deliveredCount exec src dst t + if exec t = .deliver src dst then 1 else 0

/-- Messages enqueued on channel `(src, dst)` by a single step. -/
def AsyncNetProtocol.sentLogStep {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (c : NetConfig n M State)
    (src dst : Fin n) : NetStep n → List M
  | .proc i =>
    if i = src ∧ c.crashed i = false then
      match Net.stepOp i (c.locals i) with
      | .send msgs _ => msgsFor dst msgs
      | .decide _ _ => []
    else []
  | .deliver _ _ => []
  | .crash _ => []

/-- Append-only log of all messages enqueued on channel `(src, dst)` strictly before step `t`. -/
def AsyncNetProtocol.sentLog {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n)
    (src dst : Fin n) : ℕ → List M
  | 0 => []
  | t + 1 =>
    Net.sentLog inputs exec src dst t ++
      Net.sentLogStep (Net.execConfig inputs exec t) src dst (exec t)

/-- Weak/channel delivery fairness: whenever channel `(src, dst)` is non-empty at step `t`,
some step `t' ≥ t` executes `deliver src dst`. -/
def AsyncNetProtocol.ChannelDeliveryFair {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n) : Prop :=
  ∀ (src dst : Fin n) (t : ℕ),
    (Net.execConfig inputs exec t).queues (src, dst) ≠ [] →
    ∃ t' : ℕ, t ≤ t' ∧ exec t' = .deliver src dst

/-- **Full FIFO delivery fairness**: every queued message occurrence at every step `t`,
every channel `(src, dst)`, and every queue position `p < queue.length` is eventually
consumed at its exact destination `dst` by a `deliver src dst` step at exact delivery
sequence number `deliveredCount t + p` whose head message equals that exact occurrence. -/
def AsyncNetProtocol.DeliveryFair {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n) : Prop :=
  ∀ (src dst : Fin n) (t p : ℕ)
    (hp : p < ((Net.execConfig inputs exec t).queues (src, dst)).length),
    ∃ t' : ℕ, t ≤ t' ∧
      exec t' = .deliver src dst ∧
      deliveredCount exec src dst t' = deliveredCount exec src dst t + p ∧
      ((Net.execConfig inputs exec t').queues (src, dst)).head? =
        some (((Net.execConfig inputs exec t).queues (src, dst))[p]'hp)

private lemma legalExec_queue_eq_drop_sentLog {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n)
    (hLegal : Net.LegalExec inputs exec) (src dst : Fin n) (t : ℕ) :
    deliveredCount exec src dst t ≤ (Net.sentLog inputs exec src dst t).length ∧
    (Net.sentLog inputs exec src dst t).drop (deliveredCount exec src dst t) =
      (Net.execConfig inputs exec t).queues (src, dst) := by
  induction t with
  | zero => exact ⟨Nat.le_refl 0, rfl⟩
  | succ t ih =>
    obtain ⟨hLe, hDrop⟩ := ih
    simp only [AsyncNetProtocol.sentLog, AsyncNetProtocol.execConfig, deliveredCount]
    cases hStep : exec t with
    | proc i =>
      have hNe : NetStep.proc i ≠ NetStep.deliver src dst := by simp
      simp only [hNe, ite_false, Nat.add_zero, AsyncNetProtocol.sentLogStep,
        AsyncNetProtocol.stepConfig]
      cases hCr : (Net.execConfig inputs exec t).crashed i with
      | true =>
        simp [hLe, hDrop]
      | false =>
        simp only [Bool.false_eq_true, ite_false, and_true]
        cases hOp : Net.stepOp i ((Net.execConfig inputs exec t).locals i) with
        | send msgs next =>
          by_cases hi : i = src
          · subst hi
            simp only [ite_true]
            constructor
            · rw [List.length_append]
              exact Nat.le_trans hLe (Nat.le_add_right _ _)
            · rw [List.drop_append_of_le_length hLe, hDrop]
          · have hi' : src ≠ i := Ne.symm hi
            simp [hi, hi', hLe, hDrop]
        | decide val next =>
          by_cases hi : i = src <;> simp [hi, hLe, hDrop]
    | deliver s d =>
      simp only [AsyncNetProtocol.sentLogStep, List.append_nil, AsyncNetProtocol.stepConfig]
      by_cases hEq : s = src ∧ d = dst
      · obtain ⟨rfl, rfl⟩ := hEq
        simp only [ite_true]
        have hEn : (Net.execConfig inputs exec t).queues (s, d) ≠ [] := by
          have := hLegal t
          simpa [AsyncNetProtocol.Enabled, hStep] using this
        cases hQ : (Net.execConfig inputs exec t).queues (s, d) with
        | nil => exact absurd hQ hEn
        | cons m rest =>
          have hLt : deliveredCount exec s d t < (Net.sentLog inputs exec s d t).length := by
            by_contra hGe
            have hNil : (Net.sentLog inputs exec s d t).drop (deliveredCount exec s d t) = [] :=
              List.drop_eq_nil_of_le (by omega)
            rw [hDrop, hQ] at hNil
            cases hNil
          refine ⟨hLt, ?_⟩
          simp only [Function.update_self]
          have hTail : ((Net.sentLog inputs exec s d t).drop (deliveredCount exec s d t)).tail =
              rest := by
            rw [hDrop, hQ]; rfl
          rw [← List.tail_drop, hTail]
      · have hNeStep : NetStep.deliver s d ≠ NetStep.deliver src dst := by
          intro h
          cases h
          exact hEq ⟨rfl, rfl⟩
        have hNePair : (src, dst) ≠ (s, d) := by
          intro h
          exact hEq ⟨(Prod.mk.inj h).1.symm, (Prod.mk.inj h).2.symm⟩
        simp only [hNeStep, ite_false, Nat.add_zero]
        cases (Net.execConfig inputs exec t).queues (s, d) with
        | nil => exact ⟨hLe, hDrop⟩
        | cons m rest =>
          simp only [Function.update_of_ne hNePair]
          exact ⟨hLe, hDrop⟩
    | crash i =>
      have hNe : NetStep.crash i ≠ NetStep.deliver src dst := by simp
      simp [hNe, AsyncNetProtocol.sentLogStep, AsyncNetProtocol.stepConfig, hLe, hDrop]

private lemma sentLog_prefix {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n)
    (src dst : Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ∃ suf : List M, Net.sentLog inputs exec src dst t₂ =
      Net.sentLog inputs exec src dst t₁ ++ suf := by
  induction hle with
  | refl => exact ⟨[], by simp⟩
  | @step t₂ _ ih =>
    obtain ⟨suf, hsuf⟩ := ih
    refine ⟨suf ++ Net.sentLogStep (Net.execConfig inputs exec t₂) src dst (exec t₂), ?_⟩
    simp [AsyncNetProtocol.sentLog, hsuf, List.append_assoc]

private lemma deliveredCount_unchanged {n : Nat} (exec : ℕ → NetStep n) (src dst : Fin n)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hNo : ∀ s, t₁ ≤ s → s < t₂ → exec s ≠ .deliver src dst) :
    deliveredCount exec src dst t₂ = deliveredCount exec src dst t₁ := by
  induction hle with
  | refl => rfl
  | @step t₂ hm ih =>
    have hne : exec t₂ ≠ .deliver src dst := hNo t₂ hm (Nat.lt_succ_self t₂)
    have hprev := ih (fun s h1 h2 => hNo s h1 (Nat.lt_succ_of_lt h2))
    simp [deliveredCount, hne, hprev]

private lemma next_deliver_step {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n)
    (hFair : Net.ChannelDeliveryFair inputs exec) (src dst : Fin n) (t : ℕ)
    (hNe : (Net.execConfig inputs exec t).queues (src, dst) ≠ []) :
    ∃ s : ℕ, t ≤ s ∧
      exec s = .deliver src dst ∧
      deliveredCount exec src dst s = deliveredCount exec src dst t ∧
      deliveredCount exec src dst (s + 1) = deliveredCount exec src dst t + 1 := by
  have hEx : ∃ t', t ≤ t' ∧ exec t' = .deliver src dst := hFair src dst t hNe
  let s := Nat.find hEx
  have hs : t ≤ s ∧ exec s = .deliver src dst := Nat.find_spec hEx
  have hUnch : deliveredCount exec src dst s = deliveredCount exec src dst t := by
    refine deliveredCount_unchanged exec src dst hs.1 ?_
    intro u hu1 hu2 heq
    exact Nat.find_min hEx hu2 ⟨hu1, heq⟩
  refine ⟨s, hs.1, hs.2, hUnch, ?_⟩
  simp [deliveredCount, hs.2, hUnch]

/-- On any legal execution, channel delivery fairness implies full occurrence-level
FIFO delivery fairness (`DeliveryFair`). -/
theorem channelDeliveryFair_imp_deliveryFair {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (inputs : Fin n → V) (exec : ℕ → NetStep n)
    (hLegal : Net.LegalExec inputs exec)
    (hFair : Net.ChannelDeliveryFair inputs exec) :
    Net.DeliveryFair inputs exec := by
  have hFind :
      ∀ (src dst : Fin n) (p t : ℕ),
        p < ((Net.execConfig inputs exec t).queues (src, dst)).length →
        ∃ t' : ℕ, t ≤ t' ∧
          exec t' = .deliver src dst ∧
          deliveredCount exec src dst t' = deliveredCount exec src dst t + p := by
    intro src dst p
    induction p with
    | zero =>
      intro t hp
      have hNe : (Net.execConfig inputs exec t).queues (src, dst) ≠ [] := by
        intro hNil; rw [hNil] at hp; exact Nat.not_lt_zero _ hp
      obtain ⟨s, hle, hEq, hDel, _⟩ := next_deliver_step Net inputs exec hFair src dst t hNe
      exact ⟨s, hle, hEq, by simpa using hDel⟩
    | succ p ih =>
      intro t hp
      have hNe : (Net.execConfig inputs exec t).queues (src, dst) ≠ [] := by
        intro hNil; rw [hNil] at hp; exact Nat.not_lt_zero _ hp
      obtain ⟨s, hle, _, _, hDelSucc⟩ := next_deliver_step Net inputs exec hFair src dst t hNe
      obtain ⟨hLeT, hDropT⟩ := legalExec_queue_eq_drop_sentLog Net inputs exec hLegal src dst t
      obtain ⟨_, hDropS⟩ := legalExec_queue_eq_drop_sentLog Net inputs exec hLegal src dst (s + 1)
      obtain ⟨suf, hsuf⟩ := sentLog_prefix Net inputs exec src dst (Nat.le_succ_of_le hle)
      have hp' : p < ((Net.execConfig inputs exec (s + 1)).queues (src, dst)).length := by
        rw [← hDropT, List.length_drop] at hp
        rw [← hDropS, List.length_drop, hsuf, List.length_append, hDelSucc]
        omega
      obtain ⟨t', hle', hEq', hDel'⟩ := ih (s + 1) hp'
      refine ⟨t', Nat.le_trans (Nat.le_succ_of_le hle) hle', hEq', ?_⟩
      rw [hDel', hDelSucc]
      omega
  intro src dst t p hp
  obtain ⟨t', hle, hEq, hDel⟩ := hFind src dst p t hp
  obtain ⟨hLeT, hDropT⟩ := legalExec_queue_eq_drop_sentLog Net inputs exec hLegal src dst t
  obtain ⟨_, hDropT'⟩ := legalExec_queue_eq_drop_sentLog Net inputs exec hLegal src dst t'
  obtain ⟨suf, hsuf⟩ := sentLog_prefix Net inputs exec src dst hle
  have hdp : deliveredCount exec src dst t + p < (Net.sentLog inputs exec src dst t).length := by
    have hLen := hp
    rw [← hDropT, List.length_drop] at hLen
    omega
  have hEqElem :
      ((Net.execConfig inputs exec t).queues (src, dst))[p]'hp =
        (Net.sentLog inputs exec src dst t)[deliveredCount exec src dst t + p]'hdp := by
    have h1 :
        ((Net.execConfig inputs exec t).queues (src, dst))[p]? =
          ((Net.sentLog inputs exec src dst t).drop (deliveredCount exec src dst t))[p]? := by
      rw [hDropT]
    have hpDrop :
        p < ((Net.sentLog inputs exec src dst t).drop (deliveredCount exec src dst t)).length := by
      rw [hDropT]; exact hp
    rw [List.getElem?_eq_getElem hp, List.getElem?_eq_getElem hpDrop] at h1
    exact (Option.some.inj h1).trans (by simp [List.getElem_drop])
  refine ⟨t', hle, hEq, hDel, ?_⟩
  rw [← hDropT', hsuf, hDel, head?_drop_append _ suf _ hdp, hEqElem]

/-- **Asynchronous Crash `k`-Set Agreement Specification (`NetKSetAgreement Net k f`)**:
- `consistent`: on every legal execution, no process emits two distinct decisions.
- `validity`: on every legal execution, every decided value equals some process's input.
- `agreement`: on every legal execution, all decided values lie in some finite set of size `≤ k`.
- `termination`: on every legal execution with at most `f` crashes, process fairness, and full
  FIFO delivery fairness (`DeliveryFair`), every non-crashed process eventually decides. -/
structure NetKSetAgreement {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (k : Nat) (f : Nat := k) : Prop where
  consistent :
    ∀ (inputs : Fin n → V) (exec : ℕ → NetStep n),
      Net.LegalExec inputs exec →
      ∀ (t₁ t₂ : ℕ) (i : Fin n) (v₁ v₂ : V),
        Net.execDecisionAt inputs exec t₁ = some (i, v₁) →
        Net.execDecisionAt inputs exec t₂ = some (i, v₂) →
        v₁ = v₂
  validity :
    ∀ (inputs : Fin n → V) (exec : ℕ → NetStep n),
      Net.LegalExec inputs exec →
      ∀ (t : ℕ) (i : Fin n) (v : V),
        Net.execDecisionAt inputs exec t = some (i, v) →
        ∃ j : Fin n, v = inputs j
  agreement :
    ∀ (inputs : Fin n → V) (exec : ℕ → NetStep n),
      Net.LegalExec inputs exec →
      ∃ S : Finset V, S.card ≤ k ∧
        ∀ (t : ℕ) (i : Fin n) (v : V),
          Net.execDecisionAt inputs exec t = some (i, v) →
          v ∈ S
  termination :
    ∀ (inputs : Fin n → V) (exec : ℕ → NetStep n),
      Net.LegalExec inputs exec →
      AtMostKCrashes f exec →
      ProcessFair exec →
      Net.DeliveryFair inputs exec →
      ∀ i : Fin n, ¬ CrashedIn exec i →
        ∃ t : ℕ, ∃ v : V, Net.execDecisionAt inputs exec t = some (i, v)

/-! ## §4. Cyclic-Receive, Single-Append-Per-Sender Read/Write Compiler (`compileNetToRW`) -/

/-- Round-robin successor on `Fin n` (for `0 < n`). -/
def nextFin {n : Nat} (hn : 0 < n) (s : Fin n) : Fin n :=
  ⟨(s.val + 1) % n, Nat.mod_lt _ hn⟩

/-- `d`-fold round-robin advance on `Fin n`. -/
def iterNextFin {n : Nat} (hn : 0 < n) (s : Fin n) (d : ℕ) : Fin n :=
  ⟨(s.val + d) % n, Nat.mod_lt _ hn⟩

private lemma iterNextFin_zero {n : Nat} (hn : 0 < n) (s : Fin n) :
    iterNextFin hn s 0 = s := by
  ext
  simp [iterNextFin, Nat.mod_eq_of_lt s.isLt]

private lemma iterNextFin_nextFin {n : Nat} (hn : 0 < n) (s : Fin n) (d : ℕ) :
    iterNextFin hn (nextFin hn s) d = iterNextFin hn s (d + 1) := by
  ext
  simp only [iterNextFin, nextFin]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc, Nat.add_comm 1 d]

private lemma exists_iterNextFin_eq {n : Nat} (hn : 0 < n) (s src : Fin n) :
    ∃ d : ℕ, iterNextFin hn s d = src := by
  refine ⟨(src.val + n - s.val) % n, ?_⟩
  ext
  simp only [iterNextFin]
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have hEq : s.val + (src.val + n - s.val) = src.val + n := by omega
  rw [hEq, Nat.add_mod_right, Nat.mod_eq_of_lt src.isLt]

/-- Local state of process `i` in the shared-memory simulation of `AsyncNetProtocol`:
- `inner`: simulated local state of `i` in `Net`.
- `outLog`: cached append-only log of all `(dst, msg)` pairs sent by `i` (equals register `i`).
- `delivered src`: number of messages `i` has delivered from channel `(src, i)`.
- `doRecv`: phase bit (`false` = execute `Net.stepOp`, `true` = poll `(nextSrc, i)`).
- `nextSrc`: round-robin cursor cycling through all senders `0, 1, ..., n - 1`. -/
structure DriverState (n : Nat) (M State : Type) where
  inner : State
  outLog : List (Fin n × M)
  delivered : Fin n → ℕ
  doRecv : Bool
  nextSrc : Fin n

/-- Compile any asynchronous FIFO network protocol `Net` into a deterministic atomic read/write
shared-memory program on `n` SWMR log registers (one register per sender `Fin n`, storing
`List (Fin n × M)`), using a cyclic receive driver that alternates local steps with
round-robin channel polls. -/
def compileNetToRW {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n) :
    Program n (Fin n) (List (Fin n × M)) (DriverState n M State) V where
  initState i v :=
    { inner := Net.initState i v
      outLog := []
      delivered := fun _ => 0
      doRecv := false
      nextSrc := ⟨0, hn⟩ }
  initHeap _ := []
  stepOp i s :=
    if s.doRecv then
      .read s.nextSrc (fun log =>
        match (msgsFor i log).drop (s.delivered s.nextSrc) with
        | [] =>
          { s with
            doRecv := false
            nextSrc := nextFin hn s.nextSrc }
        | m :: _ =>
          { s with
            inner := Net.onRecv i s.inner s.nextSrc m
            delivered := Function.update s.delivered s.nextSrc (s.delivered s.nextSrc + 1)
            doRecv := false
            nextSrc := nextFin hn s.nextSrc })
    else
      match Net.stepOp i s.inner with
      | .send msgs next =>
        let newLog := s.outLog ++ msgs
        .write i newLog
          { s with
            inner := next
            outLog := newLog
            doRecv := true }
      | .decide val next =>
        .decide val
          { s with
            inner := next
            doRecv := true }

private lemma compileNetToRW_stepConfig_other {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (c : Config n (Fin n) (List (Fin n × M)) (DriverState n M State))
    {i j : Fin n} (hne : j ≠ i) :
    ((compileNetToRW Net hn).stepConfig c i).locals j = c.locals j := by
  simp only [Program.stepConfig, compileNetToRW]
  cases hR : (c.locals i).doRecv
  · simp only [Bool.false_eq_true, ite_false]
    cases Net.stepOp i (c.locals i).inner <;> simp [Function.update_of_ne hne]
  · simp only [ite_true]
    simp [Function.update_of_ne hne]

private lemma compileNetToRW_stepConfig_doRecv {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (c : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)) (i : Fin n) :
    (((compileNetToRW Net hn).stepConfig c i).locals i).doRecv = !((c.locals i).doRecv) := by
  simp only [Program.stepConfig, compileNetToRW]
  cases hR : (c.locals i).doRecv
  · simp only [Bool.false_eq_true, ite_false]
    cases Net.stepOp i (c.locals i).inner <;> simp [Function.update_self]
  · simp only [ite_true]
    cases (msgsFor i (c.heap (c.locals i).nextSrc)).drop
        ((c.locals i).delivered (c.locals i).nextSrc) <;>
      simp [Function.update_self]

private lemma compileNetToRW_stepConfig_nextSrc_false {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (c : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)) (i : Fin n)
    (hR : (c.locals i).doRecv = false) :
    (((compileNetToRW Net hn).stepConfig c i).locals i).nextSrc = (c.locals i).nextSrc := by
  simp only [Program.stepConfig, compileNetToRW, hR, Bool.false_eq_true, ite_false]
  cases Net.stepOp i (c.locals i).inner <;> simp [Function.update_self]

private lemma compileNetToRW_stepConfig_nextSrc_true {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (c : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)) (i : Fin n)
    (hR : (c.locals i).doRecv = true) :
    (((compileNetToRW Net hn).stepConfig c i).locals i).nextSrc =
      nextFin hn (c.locals i).nextSrc := by
  simp only [Program.stepConfig, compileNetToRW, hR, ite_true]
  cases (msgsFor i (c.heap (c.locals i).nextSrc)).drop
      ((c.locals i).delivered (c.locals i).nextSrc) <;>
    simp [Function.update_self]

private lemma compileNetToRW_stepDecision {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (c : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)) (i : Fin n) :
    ((compileNetToRW Net hn).stepEvent c i).decisionVal? =
      if (c.locals i).doRecv then none
      else match Net.stepOp i (c.locals i).inner with
           | .send _ _ => none
           | .decide v _ => some v := by
  simp only [Program.stepEvent, compileNetToRW]
  cases hR : (c.locals i).doRecv
  · simp only [Bool.false_eq_true, ite_false]
    cases Net.stepOp i (c.locals i).inner <;> simp [ReadWriteWaitFree.Event.decisionVal?]
  · simp [ReadWriteWaitFree.Event.decisionVal?]

private lemma local_unchanged_between {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n) (u : Fin n → V) (σ : Schedule n)
    (i : Fin n) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hNo : ∀ t, t₁ ≤ t → t < t₂ → σ t ≠ i) :
    ((compileNetToRW Net hn).execConfig u σ t₂).locals i =
      ((compileNetToRW Net hn).execConfig u σ t₁).locals i := by
  induction hle with
  | refl => rfl
  | @step t₂ hm ih =>
    have hne : i ≠ σ t₂ := Ne.symm (hNo t₂ hm (Nat.lt_succ_self t₂))
    rw [Program.execConfig_succ, compileNetToRW_stepConfig_other Net hn _ hne]
    exact ih (fun t h1 h2 => hNo t h1 (Nat.lt_succ_of_lt h2))

private lemma first_step_ge {n : Nat} (σ : Schedule n) (i : Fin n)
    (hCof : Cofinal σ i) (t₀ : ℕ) :
    ∃ t : ℕ, t₀ ≤ t ∧ σ t = i ∧ ∀ s, t₀ ≤ s → s < t → σ s ≠ i := by
  classical
  have hEx : ∃ t : ℕ, t₀ ≤ t ∧ σ t = i := hCof t₀
  let t := Nat.find hEx
  have ht : t₀ ≤ t ∧ σ t = i := Nat.find_spec hEx
  refine ⟨t, ht.1, ht.2, ?_⟩
  intro s hs1 hs2 heq
  exact Nat.find_min hEx hs2 ⟨hs1, heq⟩

private lemma cofinal_iter_poll {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n) (u : Fin n → V) (σ : Schedule n)
    (dst : Fin n) (hCof : Cofinal σ dst) :
    ∀ (d t₀ : ℕ),
      (((compileNetToRW Net hn).execConfig u σ t₀).locals dst).doRecv = true →
      ∃ t : ℕ, t₀ ≤ t ∧ σ t = dst ∧
        (((compileNetToRW Net hn).execConfig u σ t).locals dst).doRecv = true ∧
        (((compileNetToRW Net hn).execConfig u σ t).locals dst).nextSrc =
          iterNextFin hn (((compileNetToRW Net hn).execConfig u σ t₀).locals dst).nextSrc d
  | 0, t₀, hR0 => by
    obtain ⟨t, hle, hAct, hNo⟩ := first_step_ge σ dst hCof t₀
    have hLoc := local_unchanged_between Net hn u σ dst hle hNo
    exact ⟨t, hle, hAct, by rw [hLoc]; exact hR0, by rw [hLoc, iterNextFin_zero]⟩
  | d + 1, t₀, hR0 => by
    obtain ⟨t₁, hle₁, hAct₁, hNo₁⟩ := first_step_ge σ dst hCof t₀
    have hLoc₁ := local_unchanged_between Net hn u σ dst hle₁ hNo₁
    have hR₁ : (((compileNetToRW Net hn).execConfig u σ t₁).locals dst).doRecv = true := by
      rw [hLoc₁]; exact hR0
    have hR₁' : (((compileNetToRW Net hn).execConfig u σ (t₁ + 1)).locals dst).doRecv = false := by
      rw [Program.execConfig_succ, hAct₁, compileNetToRW_stepConfig_doRecv, hR₁]; rfl
    have hSrc₁' :
        (((compileNetToRW Net hn).execConfig u σ (t₁ + 1)).locals dst).nextSrc =
          nextFin hn (((compileNetToRW Net hn).execConfig u σ t₀).locals dst).nextSrc := by
      rw [Program.execConfig_succ, hAct₁, compileNetToRW_stepConfig_nextSrc_true Net hn _ dst hR₁,
        hLoc₁]
    obtain ⟨t₂, hle₂, hAct₂, hNo₂⟩ := first_step_ge σ dst hCof (t₁ + 1)
    have hLoc₂ := local_unchanged_between Net hn u σ dst hle₂ hNo₂
    have hR₂ : (((compileNetToRW Net hn).execConfig u σ t₂).locals dst).doRecv = false := by
      rw [hLoc₂]; exact hR₁'
    have hR₂' : (((compileNetToRW Net hn).execConfig u σ (t₂ + 1)).locals dst).doRecv = true := by
      rw [Program.execConfig_succ, hAct₂, compileNetToRW_stepConfig_doRecv, hR₂]; rfl
    have hSrc₂' :
        (((compileNetToRW Net hn).execConfig u σ (t₂ + 1)).locals dst).nextSrc =
          nextFin hn (((compileNetToRW Net hn).execConfig u σ t₀).locals dst).nextSrc := by
      rw [Program.execConfig_succ, hAct₂, compileNetToRW_stepConfig_nextSrc_false Net hn _ dst hR₂,
        hLoc₂, hSrc₁']
    obtain ⟨t, hle, hAct, hRt, hSrct⟩ := cofinal_iter_poll Net hn u σ dst hCof d (t₂ + 1) hR₂'
    refine ⟨t, by omega, hAct, hRt, ?_⟩
    rw [hSrct, hSrc₂', iterNextFin_nextFin]

/-- Any cofinal process `dst` polls every sender `src` arbitrarily late in the read/write run. -/
private lemma cofinal_hits_poll_src {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n) (u : Fin n → V) (σ : Schedule n)
    (dst : Fin n) (hCof : Cofinal σ dst) (t₀ : ℕ) (src : Fin n) :
    ∃ t : ℕ, t₀ ≤ t ∧ σ t = dst ∧
      (((compileNetToRW Net hn).execConfig u σ t).locals dst).doRecv = true ∧
      (((compileNetToRW Net hn).execConfig u σ t).locals dst).nextSrc = src := by
  have hReachTrue :
      ∃ t₁ : ℕ, t₀ ≤ t₁ ∧
        (((compileNetToRW Net hn).execConfig u σ t₁).locals dst).doRecv = true := by
    cases hR : (((compileNetToRW Net hn).execConfig u σ t₀).locals dst).doRecv
    · obtain ⟨t', hle, hAct, hNo⟩ := first_step_ge σ dst hCof t₀
      have hLoc := local_unchanged_between Net hn u σ dst hle hNo
      refine ⟨t' + 1, by omega, ?_⟩
      rw [Program.execConfig_succ, hAct, compileNetToRW_stepConfig_doRecv, hLoc, hR]
      rfl
    · exact ⟨t₀, Nat.le_refl _, hR⟩
  obtain ⟨t₁, hle₁, hR₁⟩ := hReachTrue
  obtain ⟨d, hd⟩ := exists_iterNextFin_eq hn
    (((compileNetToRW Net hn).execConfig u σ t₁).locals dst).nextSrc src
  obtain ⟨t, hle₂, hAct, hRt, hSrct⟩ := cofinal_iter_poll Net hn u σ dst hCof d t₁ hR₁
  exact ⟨t, Nat.le_trans hle₁ hle₂, hAct, hRt, hSrct.trans hd⟩

/-! ## §5. Batch Flattening & Step-by-Step Simulation Invariant -/

/-- Cumulative length of batches `0, 1, ..., t - 1`. -/
def cumLen {α : Type} (batch : ℕ → List α) : ℕ → ℕ
  | 0 => 0
  | t + 1 => cumLen batch t + (batch t).length

private lemma cumLen_mono {α : Type} (batch : ℕ → List α) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    cumLen batch t₁ ≤ cumLen batch t₂ := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step t₂ _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

private lemma cumLen_unbounded {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) :
    ∀ m : ℕ, ∃ t : ℕ, m < cumLen batch t := by
  intro m
  induction m with
  | zero =>
    obtain ⟨t', _, hne⟩ := hInf 0
    have hpos : 0 < (batch t').length := by cases h : batch t' <;> simp_all
    exact ⟨t' + 1, by simp [cumLen]; omega⟩
  | succ m ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨t', hle, hne⟩ := hInf t
    have hpos : 0 < (batch t').length := by cases h : batch t' <;> simp_all
    have hmono := cumLen_mono batch hle
    exact ⟨t' + 1, by simp [cumLen]; omega⟩

/-- Index of the block containing flattened position `m`. -/
def blockIdx {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) (m : ℕ) : ℕ :=
  Nat.find (cumLen_unbounded batch hInf m) - 1

private lemma blockIdx_spec {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) (m : ℕ) :
    cumLen batch (blockIdx batch hInf m) ≤ m ∧
    m < cumLen batch (blockIdx batch hInf m + 1) := by
  set k := Nat.find (cumLen_unbounded batch hInf m)
  have hk : m < cumLen batch k := Nat.find_spec (cumLen_unbounded batch hInf m)
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0] at hk
    simp [cumLen] at hk
  have hsub : k - 1 + 1 = k := by omega
  have hmin : ¬ (m < cumLen batch (k - 1)) :=
    Nat.find_min (cumLen_unbounded batch hInf m) (by omega)
  change cumLen batch (k - 1) ≤ m ∧ m < cumLen batch (k - 1 + 1)
  exact ⟨Nat.le_of_not_gt hmin, hsub.symm ▸ hk⟩

private lemma blockIdx_unique {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) {t m : ℕ}
    (hlo : cumLen batch t ≤ m) (hhi : m < cumLen batch (t + 1)) :
    blockIdx batch hInf m = t := by
  obtain ⟨hlo', hhi'⟩ := blockIdx_spec batch hInf m
  set b := blockIdx batch hInf m
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact (Nat.not_lt_of_ge ((cumLen_mono batch (show b + 1 ≤ t from hlt)).trans hlo)) hhi'
  · exact (Nat.not_lt_of_ge ((cumLen_mono batch (show t + 1 ≤ b from hgt)).trans hlo')) hhi

/-- Flatten an infinite stream of finite lists (infinitely many non-empty) into `ℕ → α`. -/
def flatten {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) (m : ℕ) : α :=
  let t := blockIdx batch hInf m
  let h := blockIdx_spec batch hInf m
  (batch t)[m - cumLen batch t]'(by
    have low : cumLen batch t ≤ m := h.1
    have high : m < cumLen batch t + (batch t).length := h.2
    omega)

private lemma flatten_at {α : Type} (batch : ℕ → List α)
    (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) (t j : ℕ) (hj : j < (batch t).length) :
    flatten batch hInf (cumLen batch t + j) = (batch t)[j] := by
  have hlo : cumLen batch t ≤ cumLen batch t + j := Nat.le_add_right _ _
  have hhi : cumLen batch t + j < cumLen batch (t + 1) := by simp [cumLen]; omega
  have hb : blockIdx batch hInf (cumLen batch t + j) = t :=
    blockIdx_unique batch hInf hlo hhi
  unfold flatten
  dsimp only
  have hsub : cumLen batch t + j - cumLen batch t = j := Nat.add_sub_cancel_left _ _
  generalize_proofs hp
  revert hp
  rw [hb, hsub]
  intro hp
  rfl

private lemma execConfig_add_take {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (u : Fin n → V)
    (batch : ℕ → List (NetStep n)) (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ [])
    (t : ℕ) :
    ∀ j ≤ (batch t).length,
      Net.execConfig u (flatten batch hInf) (cumLen batch t + j) =
        Net.runConfig (Net.execConfig u (flatten batch hInf) (cumLen batch t)) ((batch t).take j)
  | 0, _ => by simp [AsyncNetProtocol.runConfig]
  | j + 1, hj => by
    have hjlt : j < (batch t).length := Nat.lt_of_succ_le hj
    have ih := execConfig_add_take Net u batch hInf t j (Nat.le_of_lt hjlt)
    rw [show cumLen batch t + (j + 1) = (cumLen batch t + j) + 1 by omega]
    simp only [AsyncNetProtocol.execConfig]
    rw [ih, flatten_at batch hInf t j hjlt, list_take_succ (batch t) j hjlt, runConfig_append]
    rfl

private lemma execConfig_cumLen_succ {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (u : Fin n → V)
    (batch : ℕ → List (NetStep n)) (hInf : ∀ t, ∃ t' ≥ t, batch t' ≠ []) (t : ℕ) :
    Net.execConfig u (flatten batch hInf) (cumLen batch (t + 1)) =
      Net.runConfig (Net.execConfig u (flatten batch hInf) (cumLen batch t)) (batch t) := by
  have h := execConfig_add_take Net u batch hInf t (batch t).length (Nat.le_refl _)
  simpa [cumLen, List.take_length] using h

/-- Network step list (length 0 or 1) corresponding to one read/write step of actor `i`. -/
def smStepNetBatch {n : Nat} {M State : Type}
    (cSM : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)) (i : Fin n) :
    List (NetStep n) :=
  if (cSM.locals i).doRecv then
    let src := (cSM.locals i).nextSrc
    match (msgsFor i (cSM.heap src)).drop ((cSM.locals i).delivered src) with
    | [] => []
    | _ :: _ => [.deliver src i]
  else
    [.proc i]

/-- Simulation invariant linking a shared-memory configuration of `compileNetToRW Net hn`
to a network configuration `cNet`, parameterized by whether the crash batch for `nonCofinal`
has fired (`crashedPhase`). -/
def FairSimInv {n : Nat} {M State : Type}
    (crashedPhase : Bool) (nonCofinal : Finset (Fin n))
    (cSM : Config n (Fin n) (List (Fin n × M)) (DriverState n M State))
    (cNet : NetConfig n M State) : Prop :=
  (∀ i : Fin n, cNet.crashed i = (crashedPhase && decide (i ∈ nonCofinal))) ∧
  (∀ i : Fin n, cNet.crashed i = false → (cSM.locals i).inner = cNet.locals i) ∧
  (∀ i : Fin n, (cSM.locals i).outLog = cSM.heap i) ∧
  (∀ src dst : Fin n, cNet.crashed dst = false →
    (cSM.locals dst).delivered src ≤ (msgsFor dst (cSM.heap src)).length) ∧
  (∀ src dst : Fin n, cNet.crashed dst = false →
    (msgsFor dst (cSM.heap src)).drop ((cSM.locals dst).delivered src) = cNet.queues (src, dst))

private lemma fairSimInv_init {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (nonCofinal : Finset (Fin n)) (u : Fin n → V) :
    FairSimInv false nonCofinal ((compileNetToRW Net hn).initConfig u) (Net.initConfig u) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ _ => Nat.le_refl 0, fun _ _ _ => rfl⟩

private lemma fairSimInv_smStep {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    {crashedPhase : Bool} {nonCofinal : Finset (Fin n)}
    {cSM : Config n (Fin n) (List (Fin n × M)) (DriverState n M State)}
    {cNet : NetConfig n M State}
    (hInv : FairSimInv crashedPhase nonCofinal cSM cNet)
    (i : Fin n) (hUnc : cNet.crashed i = false) :
    Net.AllEnabled cNet (smStepNetBatch cSM i) ∧
    FairSimInv crashedPhase nonCofinal
      ((compileNetToRW Net hn).stepConfig cSM i)
      (Net.runConfig cNet (smStepNetBatch cSM i)) := by
  obtain ⟨hCr, hIn, hOut, hLe, hDrop⟩ := hInv
  unfold smStepNetBatch
  cases hR : (cSM.locals i).doRecv with
  | false =>
    simp only [Bool.false_eq_true, ite_false, AsyncNetProtocol.AllEnabled,
      AsyncNetProtocol.runConfig, AsyncNetProtocol.Enabled, hUnc, and_true]
    refine ⟨True.intro, ?_⟩
    simp only [Program.stepConfig, compileNetToRW, hR, Bool.false_eq_true, ite_false,
      AsyncNetProtocol.stepConfig, hUnc, hIn i hUnc]
    cases hOp : Net.stepOp i (cNet.locals i) with
    | send msgs next =>
      simp only
      refine ⟨hCr, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji, hIn j hj]
      · intro j
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji, hOut j]
      · intro src dst hdst
        have hDel :
            ((Function.update cSM.locals i
              { cSM.locals i with
                inner := next
                outLog := (cSM.locals i).outLog ++ msgs
                doRecv := true }) dst).delivered src = (cSM.locals dst).delivered src := by
          by_cases hdi : dst = i
          · subst hdi; simp [Function.update_self]
          · simp [Function.update_of_ne hdi]
        rw [hDel]
        by_cases hsi : src = i
        · subst hsi
          simp only [Function.update_self, hOut src, msgsFor_append, List.length_append]
          exact Nat.le_trans (hLe src dst hdst) (Nat.le_add_right _ _)
        · simp only [Function.update_of_ne hsi]
          exact hLe src dst hdst
      · intro src dst hdst
        have hDel :
            ((Function.update cSM.locals i
              { cSM.locals i with
                inner := next
                outLog := (cSM.locals i).outLog ++ msgs
                doRecv := true }) dst).delivered src = (cSM.locals dst).delivered src := by
          by_cases hdi : dst = i
          · subst hdi; simp [Function.update_self]
          · simp [Function.update_of_ne hdi]
        rw [hDel]
        by_cases hsi : src = i
        · subst hsi
          simp only [Function.update_self, ite_true, hOut src, msgsFor_append]
          rw [List.drop_append_of_le_length (hLe src dst hdst), hDrop src dst hdst]
        · simp only [Function.update_of_ne hsi, ite_eq_right hsi]
          exact hDrop src dst hdst
    | decide val next =>
      simp only
      refine ⟨hCr, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [Function.update_self]
        · simp [Function.update_of_ne hji, hIn j hj]
      · intro j
        by_cases hji : j = i
        · subst hji; simp [Function.update_self, hOut j]
        · simp [Function.update_of_ne hji, hOut j]
      · intro src dst hdst
        by_cases hdi : dst = i
        · subst hdi; simp [Function.update_self, hLe src dst hdst]
        · simp [Function.update_of_ne hdi, hLe src dst hdst]
      · intro src dst hdst
        by_cases hdi : dst = i
        · subst hdi; simp [Function.update_self, hDrop src dst hdst]
        · simp [Function.update_of_ne hdi, hDrop src dst hdst]
  | true =>
    simp only [ite_true]
    set src := (cSM.locals i).nextSrc with hsrc
    have hQeq : (msgsFor i (cSM.heap src)).drop ((cSM.locals i).delivered src) =
        cNet.queues (src, i) := hDrop src i hUnc
    cases hQ : (msgsFor i (cSM.heap src)).drop ((cSM.locals i).delivered src) with
    | nil =>
      refine ⟨trivial, ?_⟩
      simp only [AsyncNetProtocol.runConfig, Program.stepConfig, compileNetToRW, hR, ite_true,
        ← hsrc, hQ]
      refine ⟨hCr, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [Function.update_self, hIn j hj]
        · simp [Function.update_of_ne hji, hIn j hj]
      · intro j
        by_cases hji : j = i
        · subst hji; simp [Function.update_self, hOut j]
        · simp [Function.update_of_ne hji, hOut j]
      · intro s d hd
        by_cases hdi : d = i
        · subst hdi; simp [Function.update_self, hLe s d hd]
        · simp [Function.update_of_ne hdi, hLe s d hd]
      · intro s d hd
        by_cases hdi : d = i
        · subst hdi; simp [Function.update_self, hDrop s d hd]
        · simp [Function.update_of_ne hdi, hDrop s d hd]
    | cons m rest =>
      have hNetQ : cNet.queues (src, i) = m :: rest := by rw [← hQeq, hQ]
      have hEn : Net.Enabled cNet (.deliver src i) := by
        simp [AsyncNetProtocol.Enabled, hNetQ]
      refine ⟨⟨hEn, trivial⟩, ?_⟩
      simp only [AsyncNetProtocol.runConfig, Program.stepConfig, compileNetToRW, hR, ite_true,
        ← hsrc, hQ, AsyncNetProtocol.stepConfig, hNetQ, hUnc, Bool.false_eq_true, ite_false]
      have hLtLen : (cSM.locals i).delivered src < (msgsFor i (cSM.heap src)).length := by
        by_contra hGe
        have hNil : (msgsFor i (cSM.heap src)).drop ((cSM.locals i).delivered src) = [] :=
          List.drop_eq_nil_of_le (by omega)
        rw [hQ] at hNil
        cases hNil
      refine ⟨hCr, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hji : j = i
        · subst hji; simp [Function.update_self, hIn j hj]
        · simp [Function.update_of_ne hji, hIn j hj]
      · intro j
        by_cases hji : j = i
        · subst hji; simp [Function.update_self, hOut j]
        · simp [Function.update_of_ne hji, hOut j]
      · intro s d hd
        by_cases hdi : d = i
        · subst hdi
          by_cases hss : s = src
          · subst hss; simp [Function.update_self]; exact hLtLen
          · simp [Function.update_self, Function.update_of_ne hss, hLe s d hd]
        · simp [Function.update_of_ne hdi, hLe s d hd]
      · intro s d hd
        by_cases hdi : d = i
        · subst hdi
          by_cases hss : s = src
          · subst hss
            simp only [Function.update_self]
            have hTail : ((msgsFor d (cSM.heap src)).drop ((cSM.locals d).delivered src)).tail =
                rest := by
              rw [hQ]; rfl
            rw [← List.tail_drop, hTail]
          · have hne : (s, d) ≠ (src, d) := fun h => hss (congrArg Prod.fst h)
            simp [Function.update_self, Function.update_of_ne hss, Function.update_of_ne hne,
              hDrop s d hd]
        · have hne : (s, d) ≠ (src, i) := fun h => hdi (congrArg Prod.snd h)
          simp [Function.update_of_ne hdi, Function.update_of_ne hne, hDrop s d hd]

/-! ## §6. Crash Batch & Crashed-Destination Drain Batch -/

private lemma crashList_spec {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) :
    ∀ (l : List (Fin n)) (c : NetConfig n M State),
      l.Nodup →
      (∀ i ∈ l, c.crashed i = false) →
      let steps := l.map NetStep.crash
      Net.AllEnabled c steps ∧
      (∀ s ∈ steps, ∃ x, s = .crash x) ∧
      (Net.runConfig c steps).locals = c.locals ∧
      (Net.runConfig c steps).queues = c.queues ∧
      (∀ i, (Net.runConfig c steps).crashed i = if i ∈ l then true else c.crashed i)
  | [], c, _, _ =>
    ⟨trivial, fun _ h => by simp at h, rfl, rfl, fun _ => by simp [AsyncNetProtocol.runConfig]⟩
  | a :: rest, c, hnd, hunc => by
    rw [List.nodup_cons] at hnd
    have ha : c.crashed a = false := hunc a List.mem_cons_self
    let c' := Net.stepConfig c (.crash a)
    have hunc' : ∀ i ∈ rest, c'.crashed i = false := by
      intro i hi
      have hne : i ≠ a := fun h => hnd.1 (h ▸ hi)
      simp [c', AsyncNetProtocol.stepConfig, Function.update_of_ne hne,
        hunc i (List.mem_cons_of_mem a hi)]
    have ih := crashList_spec Net rest c' hnd.2 hunc'
    refine ⟨⟨ha, ih.1⟩, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | htl
      · exact ⟨a, rfl⟩
      · exact ih.2.1 s htl
    · simpa [AsyncNetProtocol.runConfig, c', AsyncNetProtocol.stepConfig] using ih.2.2.1
    · simpa [AsyncNetProtocol.runConfig, c', AsyncNetProtocol.stepConfig] using ih.2.2.2.1
    · intro i
      have h1 := ih.2.2.2.2 i
      simp only [AsyncNetProtocol.runConfig, List.map_cons]
      rw [h1]
      by_cases hi : i ∈ rest
      · simp [hi]
      · by_cases hia : i = a
        · subst hia; simp [c', AsyncNetProtocol.stepConfig, Function.update_self]
        · simp [hia, c', AsyncNetProtocol.stepConfig]

private lemma drainOne_spec {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (src dst : Fin n) :
    ∀ (k : ℕ) (c : NetConfig n M State),
      c.crashed dst = true →
      (c.queues (src, dst)).length = k →
      let steps := List.replicate k (.deliver src dst)
      Net.AllEnabled c steps ∧
      (Net.runConfig c steps).locals = c.locals ∧
      (Net.runConfig c steps).crashed = c.crashed ∧
      (Net.runConfig c steps).queues (src, dst) = [] ∧
      (∀ e, e ≠ (src, dst) → (Net.runConfig c steps).queues e = c.queues e)
  | 0, c, _, hlen =>
    ⟨trivial, rfl, rfl, List.eq_nil_of_length_eq_zero hlen, fun _ _ => rfl⟩
  | k + 1, c, hcr, hlen => by
    cases hq : c.queues (src, dst) with
    | nil => rw [hq] at hlen; simp at hlen
    | cons m rest =>
      have hlen' : rest.length = k := by rw [hq] at hlen; simpa using hlen
      have hEn : Net.Enabled c (.deliver src dst) := by simp [AsyncNetProtocol.Enabled, hq]
      have hStep : Net.stepConfig c (.deliver src dst) =
          { c with queues := Function.update c.queues (src, dst) rest } := by
        simp [AsyncNetProtocol.stepConfig, hq, hcr]
      have hcr' : (Net.stepConfig c (.deliver src dst)).crashed dst = true := by
        rw [hStep]; exact hcr
      have hq' : (Net.stepConfig c (.deliver src dst)).queues (src, dst) = rest := by
        rw [hStep]; simp [Function.update_self]
      have ih := drainOne_spec Net src dst k (Net.stepConfig c (.deliver src dst)) hcr'
        (by rw [hq']; exact hlen')
      refine ⟨⟨hEn, ih.1⟩, ?_, ?_, ih.2.2.2.1, ?_⟩
      · simpa [List.replicate_succ, AsyncNetProtocol.runConfig, hStep] using ih.2.1
      · simpa [List.replicate_succ, AsyncNetProtocol.runConfig, hStep] using ih.2.2.1
      · intro e hne
        have h1 := ih.2.2.2.2 e hne
        simpa [List.replicate_succ, AsyncNetProtocol.runConfig, hStep, Function.update_of_ne hne] using h1

/-- Drain all currently queued messages on the listed `(src, dst)` channels. -/
def drainPairs {n : Nat} {M V State : Type} (Net : AsyncNetProtocol n M V State) :
    List (Fin n × Fin n) → NetConfig n M State → List (NetStep n)
  | [], _ => []
  | (src, dst) :: rest, c =>
    let steps := List.replicate (c.queues (src, dst)).length (.deliver src dst)
    steps ++ drainPairs Net rest (Net.runConfig c steps)

private lemma drainPairs_spec {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) :
    ∀ (pairs : List (Fin n × Fin n)) (c : NetConfig n M State),
      (∀ p ∈ pairs, c.crashed p.2 = true) →
      let steps := drainPairs Net pairs c
      Net.AllEnabled c steps ∧
      (∀ s ∈ steps, ∃ x y, s = .deliver x y) ∧
      (Net.runConfig c steps).locals = c.locals ∧
      (Net.runConfig c steps).crashed = c.crashed ∧
      (∀ p ∈ pairs, (Net.runConfig c steps).queues p = []) ∧
      (∀ e, e ∉ pairs → (Net.runConfig c steps).queues e = c.queues e)
  | [], c, _ =>
    ⟨trivial, fun _ h => False.elim (List.not_mem_nil h), rfl, rfl,
      fun _ h => False.elim (List.not_mem_nil h), fun _ _ => rfl⟩
  | (src, dst) :: rest, c, hcr => by
    have hcr0 : c.crashed dst = true := hcr (src, dst) List.mem_cons_self
    let s₁ := List.replicate (c.queues (src, dst)).length (NetStep.deliver src dst)
    let c₁ := Net.runConfig c s₁
    have h1 := drainOne_spec Net src dst (c.queues (src, dst)).length c hcr0 rfl
    have hcrRest : ∀ p ∈ rest, c₁.crashed p.2 = true := by
      intro p hp
      rw [h1.2.2.1]
      exact hcr p (List.mem_cons_of_mem _ hp)
    have h2 := drainPairs_spec Net rest c₁ hcrRest
    simp only [drainPairs]
    refine ⟨(allEnabled_append Net c s₁ _).mpr ⟨h1.1, h2.1⟩, ?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases List.mem_append.mp hs with hL | hR
      · exact ⟨src, dst, (List.mem_replicate.mp hL).2⟩
      · exact h2.2.1 s hR
    · rw [runConfig_append]; exact h2.2.2.1.trans h1.2.1
    · rw [runConfig_append]; exact h2.2.2.2.1.trans h1.2.2.1
    · intro p hp
      rw [runConfig_append]
      by_cases hpr : p ∈ rest
      · exact h2.2.2.2.2.1 p hpr
      · rcases List.mem_cons.mp hp with rfl | htl
        · rw [h2.2.2.2.2.2 (src, dst) hpr]; exact h1.2.2.2.1
        · exact absurd htl hpr
    · intro e he
      rw [runConfig_append]
      have hne : e ≠ (src, dst) := fun h => he (h ▸ List.mem_cons_self)
      have hnr : e ∉ rest := fun h => he (List.mem_cons_of_mem _ h)
      rw [h2.2.2.2.2.2 e hnr, h1.2.2.2.2 e hne]

/-- All directed edges `(src, dst)` whose destination lies in `nonCofinal`. -/
noncomputable def crashedPairs {n : Nat} (nonCofinal : Finset (Fin n)) : List (Fin n × Fin n) :=
  (Finset.univ : Finset (Fin n)).toList.flatMap (fun src =>
    nonCofinal.toList.map (fun dst => (src, dst)))

private lemma mem_crashedPairs {n : Nat} (nonCofinal : Finset (Fin n)) (src dst : Fin n) :
    (src, dst) ∈ crashedPairs nonCofinal ↔ dst ∈ nonCofinal := by
  simp [crashedPairs, List.mem_flatMap, Finset.mem_toList]

/-! ## §7. Unified Read/Write-to-Network Execution Projection -/

/-- Crash prefix emitted at the start of block `t`: crashes all processes in `nonCofinal`
at the single boundary `t = T_crash`. -/
noncomputable def preSteps {n : Nat} (nonCofinal : Finset (Fin n)) (T_crash t : ℕ) :
    List (NetStep n) :=
  if t = T_crash then nonCofinal.toList.map NetStep.crash else []

/-- Network configuration at the start of SM block `t`. -/
noncomputable def blockCfg {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ) :
    ℕ → NetConfig n M State
  | 0 => Net.initConfig u
  | t + 1 =>
    let c₀ := blockCfg Net hn u σ nonCofinal T_crash t
    let c₁ := Net.runConfig c₀ (preSteps nonCofinal T_crash t)
    let c₂ := Net.runConfig c₁ (smStepNetBatch ((compileNetToRW Net hn).execConfig u σ t) (σ t))
    let post := if T_crash ≤ t then drainPairs Net (crashedPairs nonCofinal) c₂ else []
    Net.runConfig c₂ post

/-- Network step list emitted for SM block `t`: `(pre ++ mid) ++ post`. -/
noncomputable def blockBatch {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (t : ℕ) : List (NetStep n) :=
  let c₀ := blockCfg Net hn u σ nonCofinal T_crash t
  let pre := preSteps nonCofinal T_crash t
  let mid := smStepNetBatch ((compileNetToRW Net hn).execConfig u σ t) (σ t)
  let c₂ := Net.runConfig (Net.runConfig c₀ pre) mid
  let post := if T_crash ≤ t then drainPairs Net (crashedPairs nonCofinal) c₂ else []
  (pre ++ mid) ++ post

private lemma blockCfg_succ_eq {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash t : ℕ) :
    blockCfg Net hn u σ nonCofinal T_crash (t + 1) =
      Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash t)
        (blockBatch Net hn u σ nonCofinal T_crash t) := by
  simp only [blockCfg, blockBatch, runConfig_append]

/-- Every infinite schedule `σ : Schedule n` emits infinitely many non-empty blocks
(by pigeonhole on `Fin n` and `doRecv` alternation). -/
private lemma blockBatch_inf {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ) :
    ∀ t₀ : ℕ, ∃ t ≥ t₀, blockBatch Net hn u σ nonCofinal T_crash t ≠ [] := by
  intro t₀
  have hCard : Fintype.card (Fin n) < Fintype.card (Fin (n + 1)) := by simp
  obtain ⟨x, y, hne, hEq⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun j : Fin (n + 1) => σ (t₀ + j.val)) hCard
  have hPair : ∃ a b : ℕ, t₀ ≤ a ∧ a < b ∧ σ a = σ b := by
    have hval : x.val ≠ y.val := fun h => hne (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hval with hlt | hgt
    · exact ⟨t₀ + x.val, t₀ + y.val, Nat.le_add_right _ _, by omega, hEq⟩
    · exact ⟨t₀ + y.val, t₀ + x.val, Nat.le_add_right _ _, by omega, hEq.symm⟩
  obtain ⟨a, b, ha, hab, hσeq⟩ := hPair
  set i := σ a
  have hNeOfFalse : ∀ t, σ t = i →
      (((compileNetToRW Net hn).execConfig u σ t).locals i).doRecv = false →
      blockBatch Net hn u σ nonCofinal T_crash t ≠ [] := by
    intro t hAct hF
    simp only [blockBatch, smStepNetBatch, hAct, hF, Bool.false_eq_true, ite_false]
    intro hNil
    have hLen := congrArg List.length hNil
    simp at hLen
  cases hR : (((compileNetToRW Net hn).execConfig u σ a).locals i).doRecv
  · exact ⟨a, ha, hNeOfFalse a rfl hR⟩
  · classical
    have hEx : ∃ t : ℕ, a + 1 ≤ t ∧ σ t = i := ⟨b, Nat.succ_le_of_lt hab, hσeq.symm⟩
    let t₁ := Nat.find hEx
    have ht₁ : a + 1 ≤ t₁ ∧ σ t₁ = i := Nat.find_spec hEx
    have hNo : ∀ s, a + 1 ≤ s → s < t₁ → σ s ≠ i := by
      intro s hs1 hs2 heq
      exact Nat.find_min hEx hs2 ⟨hs1, heq⟩
    have hLoc := local_unchanged_between Net hn u σ i ht₁.1 hNo
    have hR₁ : (((compileNetToRW Net hn).execConfig u σ t₁).locals i).doRecv = false := by
      rw [hLoc, Program.execConfig_succ]
      change (((compileNetToRW Net hn).stepConfig ((compileNetToRW Net hn).execConfig u σ a) i).locals i).doRecv = false
      rw [compileNetToRW_stepConfig_doRecv, hR]
      rfl
    exact ⟨t₁, by omega, hNeOfFalse t₁ ht₁.2 hR₁⟩

/-- The projected unstuttered infinite network execution derived from the read/write run. -/
noncomputable def projExec {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ) :
    ℕ → NetStep n :=
  flatten (blockBatch Net hn u σ nonCofinal T_crash)
    (blockBatch_inf Net hn u σ nonCofinal T_crash)

private lemma projExec_config_cumLen {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ) :
    ∀ t : ℕ,
      Net.execConfig u (projExec Net hn u σ nonCofinal T_crash)
        (cumLen (blockBatch Net hn u σ nonCofinal T_crash) t) =
      blockCfg Net hn u σ nonCofinal T_crash t
  | 0 => rfl
  | t + 1 => by
    unfold projExec
    rw [execConfig_cumLen_succ]
    change Net.runConfig
      (Net.execConfig u (projExec Net hn u σ nonCofinal T_crash)
        (cumLen (blockBatch Net hn u σ nonCofinal T_crash) t))
      (blockBatch Net hn u σ nonCofinal T_crash t) = _
    rw [projExec_config_cumLen Net hn u σ nonCofinal T_crash t, ← blockCfg_succ_eq]

/-- Master block invariant: at every block `t`,
1. `FairSimInv (decide (T_crash < t)) nonCofinal (P.execConfig u σ t) (blockCfg t)`;
2. After `preSteps t`, `FairSimInv (decide (T_crash ≤ t)) nonCofinal (P.execConfig u σ t) cMid`
   and `cMid.crashed (σ t) = false`;
3. `Net.AllEnabled (blockCfg t) (blockBatch t)`;
4. If `T_crash ≤ t`, then at `blockCfg (t + 1)` every channel `(src, dst)` with
   `dst ∈ nonCofinal` is empty. -/
private lemma block_invariant {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j) :
    ∀ t : ℕ,
      FairSimInv (decide (T_crash < t)) nonCofinal
        ((compileNetToRW Net hn).execConfig u σ t)
        (blockCfg Net hn u σ nonCofinal T_crash t) ∧
      FairSimInv (decide (T_crash ≤ t)) nonCofinal
        ((compileNetToRW Net hn).execConfig u σ t)
        (Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash t) (preSteps nonCofinal T_crash t)) ∧
      (Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash t)
        (preSteps nonCofinal T_crash t)).crashed (σ t) = false ∧
      Net.AllEnabled (blockCfg Net hn u σ nonCofinal T_crash t)
        (blockBatch Net hn u σ nonCofinal T_crash t) ∧
      (T_crash ≤ t → ∀ src : Fin n, ∀ dst ∈ nonCofinal,
        (blockCfg Net hn u σ nonCofinal T_crash (t + 1)).queues (src, dst) = []) := by
  suffices hMain : ∀ t : ℕ,
      FairSimInv (decide (T_crash < t)) nonCofinal
        ((compileNetToRW Net hn).execConfig u σ t)
        (blockCfg Net hn u σ nonCofinal T_crash t) by
    intro t
    have hInv0 := hMain t
    set cSM := (compileNetToRW Net hn).execConfig u σ t
    set c₀ := blockCfg Net hn u σ nonCofinal T_crash t
    set pre := preSteps nonCofinal T_crash t
    set c₁ := Net.runConfig c₀ pre
    set mid := smStepNetBatch cSM (σ t)
    set c₂ := Net.runConfig c₁ mid
    set post := if T_crash ≤ t then drainPairs Net (crashedPairs nonCofinal) c₂ else []
    have hPre : Net.AllEnabled c₀ pre ∧ FairSimInv (decide (T_crash ≤ t)) nonCofinal cSM c₁ := by
      by_cases ht : t = T_crash
      · subst ht
        have hlt : decide (t < t) = false := by simp
        have hle : decide (t ≤ t) = true := by simp
        have hAllFalse : ∀ i : Fin n, c₀.crashed i = false := by
          intro i; simpa [hlt] using hInv0.1 i
        have hCrash := crashList_spec Net nonCofinal.toList c₀ (Finset.nodup_toList nonCofinal)
          (fun i _ => hAllFalse i)
        have hpreEq : pre = nonCofinal.toList.map NetStep.crash := by simp [pre, preSteps]
        refine ⟨by rw [hpreEq]; exact hCrash.1, ?_⟩
        refine ⟨?_, ?_, hInv0.2.2.1, ?_, ?_⟩
        · intro i
          simp only [c₁, hpreEq, hCrash.2.2.2.2, hAllFalse, Finset.mem_toList, hle, Bool.true_and]
          by_cases hi : i ∈ nonCofinal <;> simp [hi]
        · intro i _
          simp only [c₁, hpreEq, hCrash.2.2.1]
          exact hInv0.2.1 i (hAllFalse i)
        · intro src dst _
          exact hInv0.2.2.2.1 src dst (hAllFalse dst)
        · intro src dst _
          simp only [c₁, hpreEq, hCrash.2.2.2.1]
          exact hInv0.2.2.2.2 src dst (hAllFalse dst)
      · have hpreEq : pre = [] := by simp [pre, preSteps, ht]
        have hDecEq : decide (T_crash ≤ t) = decide (T_crash < t) := by
          by_cases h : T_crash < t
          · simp [h, Nat.le_of_lt h]
          · have h' : ¬ T_crash ≤ t := by omega
            simp [h, h']
        refine ⟨by rw [hpreEq]; trivial, ?_⟩
        simpa [c₁, hpreEq, AsyncNetProtocol.runConfig, hDecEq] using hInv0
    have hUnc : c₁.crashed (σ t) = false := by
      rw [hPre.2.1 (σ t)]
      by_cases hle : T_crash ≤ t
      · have hNotMem : σ t ∉ nonCofinal := fun hm => hStop (σ t) hm t hle rfl
        simp [hle, hNotMem]
      · simp [hle]
    have hMid := fairSimInv_smStep Net hn hPre.2 (σ t) hUnc
    have hPost : Net.AllEnabled c₂ post ∧
        (T_crash ≤ t → ∀ src : Fin n, ∀ dst ∈ nonCofinal,
          (Net.runConfig c₂ post).queues (src, dst) = []) := by
      by_cases hle : T_crash ≤ t
      · have hCrTrue : ∀ p ∈ crashedPairs nonCofinal, c₂.crashed p.2 = true := by
          intro ⟨s, d⟩ hp
          have hd : d ∈ nonCofinal := (mem_crashedPairs nonCofinal s d).mp hp
          rw [hMid.2.1 d]
          simp [hle, hd]
        have hDr := drainPairs_spec Net (crashedPairs nonCofinal) c₂ hCrTrue
        refine ⟨by simp [post, hle]; exact hDr.1, ?_⟩
        intro _ src dst hdst
        simp only [post, hle, ite_true]
        exact hDr.2.2.2.2.1 (src, dst) ((mem_crashedPairs nonCofinal src dst).mpr hdst)
      · exact ⟨by simp [post, hle, AsyncNetProtocol.AllEnabled], fun h => absurd h hle⟩
    have hAll : Net.AllEnabled c₀ (blockBatch Net hn u σ nonCofinal T_crash t) := by
      change Net.AllEnabled c₀ ((pre ++ mid) ++ post)
      rw [allEnabled_append, allEnabled_append, runConfig_append]
      exact ⟨⟨hPre.1, hMid.1⟩, hPost.1⟩
    refine ⟨hInv0, hPre.2, hUnc, hAll, ?_⟩
    intro hle src dst hdst
    change (Net.runConfig c₂ post).queues (src, dst) = []
    exact hPost.2 hle src dst hdst
  intro t
  induction t with
  | zero =>
    have hlt : decide (T_crash < 0) = false := by simp
    rw [hlt]
    exact fairSimInv_init Net hn nonCofinal u
  | succ t ih =>
    set cSM := (compileNetToRW Net hn).execConfig u σ t
    set c₀ := blockCfg Net hn u σ nonCofinal T_crash t
    set pre := preSteps nonCofinal T_crash t
    set c₁ := Net.runConfig c₀ pre
    set mid := smStepNetBatch cSM (σ t)
    set c₂ := Net.runConfig c₁ mid
    set post := if T_crash ≤ t then drainPairs Net (crashedPairs nonCofinal) c₂ else []
    have hPreInv : FairSimInv (decide (T_crash ≤ t)) nonCofinal cSM c₁ := by
      by_cases ht : t = T_crash
      · subst ht
        have hlt : decide (t < t) = false := by simp
        have hle : decide (t ≤ t) = true := by simp
        have hAllFalse : ∀ i : Fin n, c₀.crashed i = false := by
          intro i; simpa [hlt] using ih.1 i
        have hCrash := crashList_spec Net nonCofinal.toList c₀ (Finset.nodup_toList nonCofinal)
          (fun i _ => hAllFalse i)
        have hpreEq : pre = nonCofinal.toList.map NetStep.crash := by simp [pre, preSteps]
        refine ⟨?_, ?_, ih.2.2.1, ?_, ?_⟩
        · intro i
          simp only [c₁, hpreEq, hCrash.2.2.2.2, hAllFalse, Finset.mem_toList, hle, Bool.true_and]
          by_cases hi : i ∈ nonCofinal <;> simp [hi]
        · intro i _
          simp only [c₁, hpreEq, hCrash.2.2.1]
          exact ih.2.1 i (hAllFalse i)
        · intro src dst _
          exact ih.2.2.2.1 src dst (hAllFalse dst)
        · intro src dst _
          simp only [c₁, hpreEq, hCrash.2.2.2.1]
          exact ih.2.2.2.2 src dst (hAllFalse dst)
      · have hpreEq : pre = [] := by simp [pre, preSteps, ht]
        have hDecEq : decide (T_crash ≤ t) = decide (T_crash < t) := by
          by_cases h : T_crash < t
          · simp [h, Nat.le_of_lt h]
          · have h' : ¬ T_crash ≤ t := by omega
            simp [h, h']
        simpa [c₁, hpreEq, AsyncNetProtocol.runConfig, hDecEq] using ih
    have hUnc : c₁.crashed (σ t) = false := by
      rw [hPreInv.1 (σ t)]
      by_cases hle : T_crash ≤ t
      · have hNotMem : σ t ∉ nonCofinal := fun hm => hStop (σ t) hm t hle rfl
        simp [hle, hNotMem]
      · simp [hle]
    have hMidInv := (fairSimInv_smStep Net hn hPreInv (σ t) hUnc).2
    have hDecSucc : decide (T_crash < t + 1) = decide (T_crash ≤ t) := by
      by_cases h : T_crash ≤ t
      · simp [h, Nat.lt_succ_of_le h]
      · have h' : ¬ T_crash < t + 1 := by omega
        simp [h, h']
    rw [hDecSucc, Program.execConfig_succ]
    change FairSimInv (decide (T_crash ≤ t)) nonCofinal
      ((compileNetToRW Net hn).stepConfig cSM (σ t)) (Net.runConfig c₂ post)
    by_cases hle : T_crash ≤ t
    · have hCrTrue : ∀ p ∈ crashedPairs nonCofinal, c₂.crashed p.2 = true := by
        intro ⟨s, d⟩ hp
        have hd : d ∈ nonCofinal := (mem_crashedPairs nonCofinal s d).mp hp
        rw [hMidInv.1 d]
        simp [hle, hd]
      have hDr := drainPairs_spec Net (crashedPairs nonCofinal) c₂ hCrTrue
      have hpostEq : post = drainPairs Net (crashedPairs nonCofinal) c₂ := by simp [post, hle]
      rw [hpostEq]
      refine ⟨?_, ?_, hMidInv.2.2.1, ?_, ?_⟩
      · intro i; rw [hDr.2.2.2.1]; exact hMidInv.1 i
      · intro i hi
        rw [hDr.2.2.2.1] at hi
        rw [hDr.2.2.1]
        exact hMidInv.2.1 i hi
      · intro src dst hdst
        rw [hDr.2.2.2.1] at hdst
        exact hMidInv.2.2.2.1 src dst hdst
      · intro src dst hdst
        rw [hDr.2.2.2.1] at hdst
        have hNotIn : (src, dst) ∉ crashedPairs nonCofinal := by
          rw [mem_crashedPairs]
          intro hmem
          have hT : c₂.crashed dst = true := by rw [hMidInv.1 dst]; simp [hle, hmem]
          rw [hT] at hdst; cases hdst
        rw [hDr.2.2.2.2.2 (src, dst) hNotIn]
        exact hMidInv.2.2.2.2 src dst hdst
    · have hpostEq : post = [] := by simp [post, hle]
      simpa [hpostEq, AsyncNetProtocol.runConfig] using hMidInv

/-- Every projected execution is legal (every step is enabled). -/
private lemma projExec_legal {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j) :
    Net.LegalExec u (projExec Net hn u σ nonCofinal T_crash) := by
  intro m
  set batch := blockBatch Net hn u σ nonCofinal T_crash
  set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
  set t := blockIdx batch hInf m
  have hSpec := blockIdx_spec batch hInf m
  set j := m - cumLen batch t
  have hj : j < (batch t).length := by
    have high : m < cumLen batch t + (batch t).length := hSpec.2
    have low : cumLen batch t ≤ m := hSpec.1
    change m - cumLen batch t < (batch t).length
    omega
  have hm : m = cumLen batch t + j := (Nat.add_sub_of_le hSpec.1).symm
  have hCfg :
      Net.execConfig u (projExec Net hn u σ nonCofinal T_crash) m =
        Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash t) ((batch t).take j) := by
    rw [hm]
    unfold projExec
    rw [execConfig_add_take Net u batch hInf t j (Nat.le_of_lt hj)]
    have hPrefix := projExec_config_cumLen Net hn u σ nonCofinal T_crash t
    exact congrArg (fun c => Net.runConfig c ((batch t).take j)) hPrefix
  have hStep : projExec Net hn u σ nonCofinal T_crash m = (batch t)[j] := by
    rw [hm]; exact flatten_at batch hInf t j hj
  rw [hCfg, hStep]
  exact allEnabled_getElem Net (batch t) (blockCfg Net hn u σ nonCofinal T_crash t)
    (block_invariant Net hn u σ nonCofinal T_crash hStop t).2.2.2.1 j hj

/-! ## §8. Exact Decision Correspondence Between Read/Write and Network Executions -/

/-- Forward decision transport: every read/write decision `(σ r, v)` occurs as an exact
network decision at step `cumLen r + (preSteps r).length` of `projExec`. -/
private lemma proj_sm_decision_to_net {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j)
    (r : ℕ) (v : V)
    (hDec : (compileNetToRW Net hn).execDecision u σ r = some v) :
    ∃ m : ℕ,
      Net.execDecisionAt u (projExec Net hn u σ nonCofinal T_crash) m = some (σ r, v) := by
  set cSM := (compileNetToRW Net hn).execConfig u σ r
  have hEv : ((compileNetToRW Net hn).stepEvent cSM (σ r)).decisionVal? = some v := hDec
  rw [compileNetToRW_stepDecision] at hEv
  cases hR : (cSM.locals (σ r)).doRecv with
  | true => simp [hR] at hEv
  | false =>
    simp only [hR, Bool.false_eq_true, ite_false] at hEv
    cases hOp : Net.stepOp (σ r) (cSM.locals (σ r)).inner with
    | send _ _ => rw [hOp] at hEv; cases hEv
    | decide val next =>
      rw [hOp] at hEv
      have hv : val = v := Option.some.inj hEv
      subst hv
      set batch := blockBatch Net hn u σ nonCofinal T_crash
      set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
      set pre := preSteps nonCofinal T_crash r
      set post := if T_crash ≤ r then
        drainPairs Net (crashedPairs nonCofinal)
          (Net.runConfig (Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash r) pre)
            (smStepNetBatch cSM (σ r))) else []
      have hMid : smStepNetBatch cSM (σ r) = [.proc (σ r)] := by
        simp [smStepNetBatch, hR]
      have hBatch : batch r = (pre ++ [.proc (σ r)]) ++ post :=
        show (pre ++ smStepNetBatch cSM (σ r)) ++ post = _ by rw [hMid]
      have hj : pre.length < (batch r).length := by
        rw [hBatch]; simp
      refine ⟨cumLen batch r + pre.length, ?_⟩
      unfold AsyncNetProtocol.execDecisionAt
      have hCfg :
          Net.execConfig u (projExec Net hn u σ nonCofinal T_crash) (cumLen batch r + pre.length) =
            Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash r) pre := by
        unfold projExec
        rw [execConfig_add_take Net u batch hInf r pre.length (Nat.le_of_lt hj)]
        change Net.runConfig (Net.execConfig u (projExec Net hn u σ nonCofinal T_crash)
          (cumLen batch r)) ((batch r).take pre.length) = _
        rw [projExec_config_cumLen]
        have hTake : (batch r).take pre.length = pre := by
          rw [hBatch, List.take_append_of_le_length (by simp), List.take_left]
        rw [hTake]
      have hStep :
          projExec Net hn u σ nonCofinal T_crash (cumLen batch r + pre.length) = .proc (σ r) := by
        unfold projExec
        rw [flatten_at batch hInf r pre.length hj]
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hj, hBatch, List.append_assoc,
          List.getElem?_append_right (Nat.le_refl _)]
        simp
      rw [hCfg, hStep]
      have hBI := block_invariant Net hn u σ nonCofinal T_crash hStop r
      have hInvMid := hBI.2.1
      have hUnc : (Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash r) pre).crashed
          (σ r) = false := hBI.2.2.1
      simp only [AsyncNetProtocol.stepDecision, hUnc, Bool.false_eq_true, ite_false]
      rw [← hInvMid.2.1 (σ r) hUnc, hOp]

/-- Backward decision transport: every network decision `(i, v)` emitted in `projExec`
corresponds to an exact read/write step `r` with `σ r = i` and `execDecision u σ r = some v`. -/
private lemma proj_net_decision_to_sm {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j)
    (m : ℕ) (i : Fin n) (v : V)
    (hDec : Net.execDecisionAt u (projExec Net hn u σ nonCofinal T_crash) m = some (i, v)) :
    ∃ r : ℕ, σ r = i ∧ (compileNetToRW Net hn).execDecision u σ r = some v := by
  set batch := blockBatch Net hn u σ nonCofinal T_crash
  set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
  set r := blockIdx batch hInf m
  have hSpec := blockIdx_spec batch hInf m
  set j := m - cumLen batch r
  have hj : j < (batch r).length := by
    have high : m < cumLen batch r + (batch r).length := hSpec.2
    have low : cumLen batch r ≤ m := hSpec.1
    change m - cumLen batch r < (batch r).length
    omega
  have hm : m = cumLen batch r + j := (Nat.add_sub_of_le hSpec.1).symm
  set cSM := (compileNetToRW Net hn).execConfig u σ r
  set pre := preSteps nonCofinal T_crash r
  set mid := smStepNetBatch cSM (σ r)
  set c₀ := blockCfg Net hn u σ nonCofinal T_crash r
  set c₁ := Net.runConfig c₀ pre
  set c₂ := Net.runConfig c₁ mid
  set post := if T_crash ≤ r then drainPairs Net (crashedPairs nonCofinal) c₂ else []
  have hBatch : batch r = (pre ++ mid) ++ post := rfl
  have hCfg :
      Net.execConfig u (projExec Net hn u σ nonCofinal T_crash) m =
        Net.runConfig c₀ ((batch r).take j) := by
    rw [hm]
    unfold projExec
    rw [execConfig_add_take Net u batch hInf r j (Nat.le_of_lt hj)]
    exact congrArg (fun c => Net.runConfig c ((batch r).take j))
      (projExec_config_cumLen Net hn u σ nonCofinal T_crash r)
  have hStep : projExec Net hn u σ nonCofinal T_crash m = (batch r)[j] := by
    rw [hm]; exact flatten_at batch hInf r j hj
  unfold AsyncNetProtocol.execDecisionAt at hDec
  rw [hCfg, hStep] at hDec
  have hPreCrash : ∀ s ∈ pre, ∃ x, s = .crash x := by
    intro s hs
    by_cases hr : r = T_crash
    · simp only [pre, preSteps, hr, ite_true, List.mem_map] at hs
      obtain ⟨x, _, rfl⟩ := hs
      exact ⟨x, rfl⟩
    · simp [pre, preSteps, hr] at hs
  have hPostDel : ∀ s ∈ post, ∃ x y, s = .deliver x y := by
    intro s hs
    by_cases hr : T_crash ≤ r
    · simp only [post, hr, ite_true] at hs
      have hBI := block_invariant Net hn u σ nonCofinal T_crash hStop r
      have hMidInv := (fairSimInv_smStep Net hn hBI.2.1 (σ r) hBI.2.2.1).2
      have hCrTrue : ∀ p ∈ crashedPairs nonCofinal, c₂.crashed p.2 = true := by
        intro ⟨s', d'⟩ hp
        have hd : d' ∈ nonCofinal := (mem_crashedPairs nonCofinal s' d').mp hp
        rw [hMidInv.1 d']
        simp [hr, hd]
      exact (drainPairs_spec Net (crashedPairs nonCofinal) c₂ hCrTrue).2.1 s hs
    · simp [post, hr] at hs
  have hGePre : pre.length ≤ j := by
    by_contra hlt
    have hjPre : j < pre.length := by omega
    have hltPM : j < (pre ++ mid).length := by simp; omega
    have hAt : (batch r)[j]'hj = pre[j]'hjPre := by
      have h1 : (batch r)[j]'hj = ((pre ++ mid) ++ post)[j]'(by rw [← hBatch]; exact hj) := rfl
      rw [h1, List.getElem_append_left hltPM, List.getElem_append_left hjPre]
    rw [hAt] at hDec
    obtain ⟨x, hx⟩ := hPreCrash _ (List.getElem_mem hjPre)
    rw [hx] at hDec
    simp [AsyncNetProtocol.stepDecision] at hDec
  have hLtPM : j < pre.length + mid.length := by
    by_contra hge
    have hGePM : (pre ++ mid).length ≤ j := by simp; omega
    have hjPost : j - (pre ++ mid).length < post.length := by
      have := hj; rw [hBatch, List.length_append] at this; omega
    have hAt : (batch r)[j]'hj = post[j - (pre ++ mid).length]'hjPost := by
      have h1 : (batch r)[j]'hj = ((pre ++ mid) ++ post)[j]'(by rw [← hBatch]; exact hj) := rfl
      rw [h1, List.getElem_append_right hGePM]
    rw [hAt] at hDec
    obtain ⟨x, y, hxy⟩ := hPostDel _ (List.getElem_mem hjPost)
    rw [hxy] at hDec
    simp [AsyncNetProtocol.stepDecision] at hDec
  have hMidNe : mid ≠ [] := by
    intro hNil; rw [hNil] at hLtPM; simp at hLtPM; omega
  have hRfalse : (cSM.locals (σ r)).doRecv = false := by
    by_contra hT
    have hRt : (cSM.locals (σ r)).doRecv = true := by
      cases h : (cSM.locals (σ r)).doRecv <;> simp_all
    have hMidCase : mid = [] ∨ ∃ src, mid = [.deliver src (σ r)] := by
      unfold mid smStepNetBatch
      simp only [hRt, ite_true]
      cases (msgsFor (σ r) (cSM.heap (cSM.locals (σ r)).nextSrc)).drop
          ((cSM.locals (σ r)).delivered (cSM.locals (σ r)).nextSrc) with
      | nil => exact Or.inl rfl
      | cons _ _ => exact Or.inr ⟨(cSM.locals (σ r)).nextSrc, rfl⟩
    rcases hMidCase with hNil | ⟨src, hDel⟩
    · exact hMidNe hNil
    · have hjEq : j = pre.length := by rw [hDel] at hLtPM; simp at hLtPM; omega
      have hltPM' : j < (pre ++ mid).length := by simp; omega
      have hAt : (batch r)[j]'hj = .deliver src (σ r) := by
        have h1 : (batch r)[j]'hj = ((pre ++ mid) ++ post)[j]'(by rw [← hBatch]; exact hj) := rfl
        rw [h1, List.getElem_append_left hltPM', List.getElem_append_right hGePre]
        have hSub : j - pre.length = 0 := by omega
        generalize_proofs hp
        revert hp
        rw [hDel, hSub]
        intro _; rfl
      rw [hAt] at hDec
      simp [AsyncNetProtocol.stepDecision] at hDec
  have hMidEq : mid = [.proc (σ r)] := by simp [mid, smStepNetBatch, hRfalse]
  have hjEq : j = pre.length := by rw [hMidEq] at hLtPM; simp at hLtPM; omega
  have hTake : (batch r).take j = pre := by
    rw [hjEq, hBatch, List.take_append_of_le_length (by simp), List.take_left]
  have hAt : (batch r)[j]'hj = .proc (σ r) := by
    have hltPM' : j < (pre ++ mid).length := by simp; omega
    have h1 : (batch r)[j]'hj = ((pre ++ mid) ++ post)[j]'(by rw [← hBatch]; exact hj) := rfl
    rw [h1, List.getElem_append_left hltPM', List.getElem_append_right hGePre]
    have hSub : j - pre.length = 0 := by omega
    generalize_proofs hp
    revert hp
    rw [hMidEq, hSub]
    intro _; rfl
  rw [hTake, hAt] at hDec
  have hBI := block_invariant Net hn u σ nonCofinal T_crash hStop r
  have hInvMid := hBI.2.1
  have hUnc : (Net.runConfig c₀ pre).crashed (σ r) = false := hBI.2.2.1
  simp only [AsyncNetProtocol.stepDecision, hUnc, Bool.false_eq_true, ite_false] at hDec
  rw [← hInvMid.2.1 (σ r) hUnc] at hDec
  cases hOp : Net.stepOp (σ r) (cSM.locals (σ r)).inner with
  | send _ _ => rw [hOp] at hDec; cases hDec
  | decide val next =>
    rw [hOp] at hDec
    have hPair := Option.some.inj hDec
    have hAct : σ r = i := (Prod.mk.inj hPair).1
    have hVal : val = v := (Prod.mk.inj hPair).2
    refine ⟨r, hAct, ?_⟩
    change ((compileNetToRW Net hn).stepEvent cSM (σ r)).decisionVal? = some v
    rw [compileNetToRW_stepDecision, hRfalse]
    simp [hOp, hVal]

/-! ## §9. Fairness Proofs for the Projected Execution -/

private lemma queue_length_le_of_no_deliver {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (u : Fin n → V) (exec : ℕ → NetStep n)
    (src dst : Fin n) {m₀ m₁ : ℕ} (hle : m₀ ≤ m₁)
    (hNo : ∀ m, m₀ ≤ m → m < m₁ → exec m ≠ .deliver src dst) :
    ((Net.execConfig u exec m₀).queues (src, dst)).length ≤
      ((Net.execConfig u exec m₁).queues (src, dst)).length := by
  induction hle with
  | refl => exact Nat.le_refl _
  | @step m₁ hm₁ ih =>
    have hstep :
        ((Net.execConfig u exec m₁).queues (src, dst)).length ≤
          ((Net.execConfig u exec (m₁ + 1)).queues (src, dst)).length := by
      have hne : exec m₁ ≠ .deliver src dst := hNo m₁ hm₁ (Nat.lt_succ_self m₁)
      simp only [AsyncNetProtocol.execConfig]
      cases hE : exec m₁ with
      | proc i =>
        simp only [AsyncNetProtocol.stepConfig]
        cases (Net.execConfig u exec m₁).crashed i
        · simp only [Bool.false_eq_true, ite_false]
          cases Net.stepOp i ((Net.execConfig u exec m₁).locals i) with
          | send msgs next =>
            dsimp only
            by_cases hi : src = i <;> simp [hi]
          | decide _ _ => exact Nat.le_refl _
        · simp
      | deliver s d =>
        have hpair : (src, dst) ≠ (s, d) := by
          intro hp
          exact hne (by rw [hE, (Prod.mk.inj hp).1, (Prod.mk.inj hp).2])
        simp only [AsyncNetProtocol.stepConfig]
        cases (Net.execConfig u exec m₁).queues (s, d) with
        | nil => exact Nat.le_refl _
        | cons _ _ => simp [Function.update_of_ne hpair]
      | crash i =>
        simp [AsyncNetProtocol.stepConfig]
    exact (ih (fun m hm1 hm2 => hNo m hm1 (Nat.lt_succ_of_lt hm2))).trans hstep

private lemma projExec_crashedIn_iff {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j) (i : Fin n) :
    CrashedIn (projExec Net hn u σ nonCofinal T_crash) i ↔ i ∈ nonCofinal := by
  set batch := blockBatch Net hn u σ nonCofinal T_crash
  set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
  constructor
  · rintro ⟨m, hm⟩
    set r := blockIdx batch hInf m
    have hSpec := blockIdx_spec batch hInf m
    set j := m - cumLen batch r
    have hj : j < (batch r).length := by
      have low : cumLen batch r ≤ m := hSpec.1
      have high : m < cumLen batch r + (batch r).length := hSpec.2
      change m - cumLen batch r < (batch r).length
      omega
    have hMem : NetStep.crash i ∈ batch r := by
      have hEq : projExec Net hn u σ nonCofinal T_crash m = (batch r)[j] := by
        rw [show m = cumLen batch r + j from (Nat.add_sub_of_le hSpec.1).symm]; exact flatten_at batch hInf r j hj
      rw [← hm, hEq]
      exact List.getElem_mem hj
    change NetStep.crash i ∈ (preSteps nonCofinal T_crash r ++
      smStepNetBatch ((compileNetToRW Net hn).execConfig u σ r) (σ r)) ++ _ at hMem
    rcases List.mem_append.mp hMem with hPM | hPost
    · rcases List.mem_append.mp hPM with hPre | hMid
      · by_cases hr : r = T_crash
        · simp only [preSteps, hr, ite_true, List.mem_map] at hPre
          obtain ⟨x, hx, hEq⟩ := hPre
          cases hEq
          exact Finset.mem_toList.mp hx
        · simp [preSteps, hr] at hPre
      · unfold smStepNetBatch at hMid
        split at hMid
        · dsimp only at hMid
          split at hMid <;> simp at hMid
        · simp at hMid
    · by_cases hr : T_crash ≤ r
      · simp only [hr, ite_true] at hPost
        have hBI := block_invariant Net hn u σ nonCofinal T_crash hStop r
        have hMidInv := (fairSimInv_smStep Net hn hBI.2.1 (σ r) hBI.2.2.1).2
        have hCrTrue : ∀ p ∈ crashedPairs nonCofinal,
            (Net.runConfig (Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash r)
              (preSteps nonCofinal T_crash r))
              (smStepNetBatch ((compileNetToRW Net hn).execConfig u σ r) (σ r))).crashed p.2 =
            true := by
          intro ⟨s', d'⟩ hp
          have hd : d' ∈ nonCofinal := (mem_crashedPairs nonCofinal s' d').mp hp
          rw [hMidInv.1 d']
          simp [hr, hd]
        obtain ⟨x, y, hxy⟩ := (drainPairs_spec Net (crashedPairs nonCofinal) _ hCrTrue).2.1 _ hPost
        cases hxy
      · simp [hr] at hPost
  · intro hi
    have hPre : NetStep.crash i ∈ preSteps nonCofinal T_crash T_crash := by
      simp only [preSteps, ite_true, List.mem_map]
      exact ⟨i, Finset.mem_toList.mpr hi, rfl⟩
    have hMem : NetStep.crash i ∈ batch T_crash :=
      List.mem_append_left _ (List.mem_append_left _ hPre)
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hMem
    refine ⟨cumLen batch T_crash + j, ?_⟩
    unfold projExec
    rw [flatten_at batch hInf T_crash j hj, hEq]

private lemma projExec_processFair {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j)
    (hCofOfNotMem : ∀ i : Fin n, i ∉ nonCofinal → Cofinal σ i) :
    ProcessFair (projExec Net hn u σ nonCofinal T_crash) := by
  intro i hNotCr m₀
  have hNotMem : i ∉ nonCofinal := fun hm =>
    hNotCr ((projExec_crashedIn_iff Net hn u σ nonCofinal T_crash hStop i).mpr hm)
  have hCof : Cofinal σ i := hCofOfNotMem i hNotMem
  set batch := blockBatch Net hn u σ nonCofinal T_crash
  set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
  set t₁ := blockIdx batch hInf m₀ + 1
  have hm₀ : m₀ < cumLen batch t₁ := (blockIdx_spec batch hInf m₀).2
  have hFindFalse : ∃ t : ℕ, t₁ ≤ t ∧ σ t = i ∧
      (((compileNetToRW Net hn).execConfig u σ t).locals i).doRecv = false := by
    obtain ⟨t', hle, hAct, _⟩ := first_step_ge σ i hCof t₁
    cases hR : (((compileNetToRW Net hn).execConfig u σ t').locals i).doRecv
    · exact ⟨t', hle, hAct, hR⟩
    · obtain ⟨t, hle2, hAct2, hNo2⟩ := first_step_ge σ i hCof (t' + 1)
      have hLoc := local_unchanged_between Net hn u σ i hle2 hNo2
      refine ⟨t, by omega, hAct2, ?_⟩
      rw [hLoc, Program.execConfig_succ, hAct, compileNetToRW_stepConfig_doRecv, hR]
      rfl
  obtain ⟨t, hle, hAct, hRf⟩ := hFindFalse
  have hMid : smStepNetBatch ((compileNetToRW Net hn).execConfig u σ t) (σ t) = [.proc i] := by
    simp [smStepNetBatch, hAct, hRf]
  have hMem : NetStep.proc i ∈ batch t := by
    change NetStep.proc i ∈ (preSteps nonCofinal T_crash t ++
      smStepNetBatch ((compileNetToRW Net hn).execConfig u σ t) (σ t)) ++ _
    rw [hMid]
    exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
  obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hMem
  have hCumLe : cumLen batch t₁ ≤ cumLen batch t := cumLen_mono batch hle
  refine ⟨cumLen batch t + j, by omega, ?_⟩
  unfold projExec
  rw [flatten_at batch hInf t j hj, hEq]

private lemma projExec_channelDeliveryFair {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (nonCofinal : Finset (Fin n)) (T_crash : ℕ)
    (hStop : ∀ j ∈ nonCofinal, ∀ t ≥ T_crash, σ t ≠ j)
    (hCofOfNotMem : ∀ i : Fin n, i ∉ nonCofinal → Cofinal σ i) :
    Net.ChannelDeliveryFair u (projExec Net hn u σ nonCofinal T_crash) := by
  intro src dst m₀ hNe
  set batch := blockBatch Net hn u σ nonCofinal T_crash
  set hInf := blockBatch_inf Net hn u σ nonCofinal T_crash
  set exec := projExec Net hn u σ nonCofinal T_crash
  by_contra hNoEx
  have hNo : ∀ m, m₀ ≤ m → exec m ≠ .deliver src dst := by
    intro m hm heq; exact hNoEx ⟨m, hm, heq⟩
  have hPos0 : 0 < ((Net.execConfig u exec m₀).queues (src, dst)).length := by
    cases hq : (Net.execConfig u exec m₀).queues (src, dst)
    · exact absurd hq hNe
    · simp
  set t₀ := blockIdx batch hInf m₀
  have hm₀ : m₀ < cumLen batch (t₀ + 1) := (blockIdx_spec batch hInf m₀).2
  by_cases hDst : dst ∈ nonCofinal
  · set T := max t₀ T_crash
    have hLeM : m₀ ≤ cumLen batch (T + 1) :=
      hm₀.le.trans (cumLen_mono batch (Nat.succ_le_succ (Nat.le_max_left _ _)))
    have hLenLe := queue_length_le_of_no_deliver Net u exec src dst hLeM
      (fun m hm _ => hNo m hm)
    have hEmpty : (Net.execConfig u exec (cumLen batch (T + 1))).queues (src, dst) = [] := by
      rw [projExec_config_cumLen]
      exact (block_invariant Net hn u σ nonCofinal T_crash hStop T).2.2.2.2
        (Nat.le_max_right _ _) src dst hDst
    rw [hEmpty] at hLenLe
    exact (Nat.not_lt_of_ge hLenLe) hPos0
  · have hCof : Cofinal σ dst := hCofOfNotMem dst hDst
    obtain ⟨t, hle, hAct, hRt, hSrc⟩ := cofinal_hits_poll_src Net hn u σ dst hCof (t₀ + 1) src
    set pre := preSteps nonCofinal T_crash t
    set cSM := (compileNetToRW Net hn).execConfig u σ t
    set cMid := Net.runConfig (blockCfg Net hn u σ nonCofinal T_crash t) pre
    set m₂ := cumLen batch t + pre.length
    have hLeM : m₀ ≤ m₂ :=
      hm₀.le.trans ((cumLen_mono batch hle).trans (Nat.le_add_right _ _))
    have hLenLe := queue_length_le_of_no_deliver Net u exec src dst hLeM
      (fun m hm _ => hNo m hm)
    have hPreLe : pre.length ≤ (batch t).length := by
      change pre.length ≤ ((pre ++ _) ++ _).length
      simp
    have hCfgMid : Net.execConfig u exec m₂ = cMid := by
      unfold exec projExec
      rw [execConfig_add_take Net u batch hInf t pre.length hPreLe]
      change Net.runConfig (Net.execConfig u exec (cumLen batch t))
        ((batch t).take pre.length) = _
      rw [projExec_config_cumLen]
      have hTake : (batch t).take pre.length = pre := by
        change ((pre ++ _) ++ _).take pre.length = pre
        rw [List.take_append_of_le_length (by simp), List.take_left]
      rw [hTake]
    have hQNe : cMid.queues (src, dst) ≠ [] := by
      rw [hCfgMid] at hLenLe
      intro hNil; rw [hNil] at hLenLe
      exact (Nat.not_lt_of_ge hLenLe) hPos0
    have hBI := block_invariant Net hn u σ nonCofinal T_crash hStop t
    have hInvMid := hBI.2.1
    have hUncDst : cMid.crashed dst = false := by
      rw [hInvMid.1 dst]; simp [hDst]
    have hDropNe : (msgsFor dst (cSM.heap src)).drop ((cSM.locals dst).delivered src) ≠ [] := by
      rw [hInvMid.2.2.2.2 src dst hUncDst]; exact hQNe
    have hMid : smStepNetBatch cSM (σ t) = [.deliver src dst] := by
      unfold smStepNetBatch
      rw [hAct]
      simp only [hRt, ite_true, hSrc]
      cases hq : (msgsFor dst (cSM.heap src)).drop ((cSM.locals dst).delivered src)
      · exact absurd hq hDropNe
      · rfl
    have hj : pre.length < (batch t).length := by
      change pre.length < ((pre ++ smStepNetBatch cSM (σ t)) ++ _).length
      rw [hMid]; simp
    have hStepEq : exec m₂ = .deliver src dst := by
      unfold exec projExec
      rw [flatten_at batch hInf t pre.length hj]
      have hb : batch t = (pre ++ [.deliver src dst]) ++
          (if T_crash ≤ t then drainPairs Net (crashedPairs nonCofinal)
            (Net.runConfig cMid (smStepNetBatch cSM (σ t))) else []) :=
        show (pre ++ smStepNetBatch cSM (σ t)) ++ _ = _ by rw [hMid]
      apply Option.some.inj
      rw [← List.getElem?_eq_getElem hj, hb, List.append_assoc,
        List.getElem?_append_right (Nat.le_refl _)]
      simp
    exact hNo m₂ hLeM hStepEq

/-! ## §10. Transporting `NetKSetAgreement` to `ReadWriteSetAgreement.ScheduledSolution` -/

/-- Stopping bound for a single process in schedule `σ` (if it occurs only finitely often). -/
noncomputable def stopBound {n : Nat} (σ : Schedule n) (j : Fin n) : ℕ :=
  open Classical in
  if h : ∃ b : ℕ, ∀ t ≥ b, σ t ≠ j then Classical.choose h else 0

private lemma stopBound_spec {n : Nat} (σ : Schedule n) (j : Fin n) (hNotCof : ¬ Cofinal σ j) :
    ∀ t ≥ stopBound σ j, σ t ≠ j := by
  classical
  have hEx : ∃ b : ℕ, ∀ t ≥ b, σ t ≠ j := by
    unfold Cofinal at hNotCof
    push Not at hNotCof
    exact hNotCof
  have hEq : stopBound σ j = Classical.choose hEx := by
    unfold stopBound
    exact dite_eq_left hEx
  rw [hEq]
  exact Classical.choose_spec hEx

/-- Exact actor-indexed observations of the compiled shared-memory execution. -/
def SameDecisions {n : Nat} {M V State : Type} (Net : AsyncNetProtocol n M V State)
    (hn : 0 < n) (u : Fin n → V) (σ : Schedule n) (exec : ℕ → NetStep n) : Prop :=
  ∀ i v, (∃ r, σ r = i ∧ (compileNetToRW Net hn).execDecision u σ r = some v) ↔
    ∃ m, Net.execDecisionAt u exec m = some (i, v)

private theorem projExec_sameDecisions {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n)) (cutoff : ℕ)
    (hStop : ∀ i ∈ stopped, ∀ t ≥ cutoff, σ t ≠ i) :
    SameDecisions Net hn u σ (projExec Net hn u σ stopped cutoff) := by
  intro i v
  constructor
  · rintro ⟨r, rfl, hdec⟩
    exact proj_sm_decision_to_net Net hn u σ stopped cutoff hStop r v hdec
  · rintro ⟨m, hdec⟩
    exact proj_net_decision_to_sm Net hn u σ stopped cutoff hStop m i v hdec

/-- All schedules, even unfair ones, project to legal FIFO executions for safety. -/
theorem fifo_projection {n : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) :
    ∃ exec, Net.LegalExec u exec ∧ SameDecisions Net hn u σ exec := by
  have hStop : ∀ i ∈ (∅ : Finset (Fin n)), ∀ t ≥ 0, σ t ≠ i := by simp
  exact ⟨_, projExec_legal Net hn u σ ∅ 0 hStop,
    projExec_sameDecisions Net hn u σ ∅ 0 hStop⟩

/-- The same process IDs and inputs are kept in the legal FIFO projection.
The exact crash set consists of the noncofinal register actors. Every queued
occurrence is delivered, including sends made before the sender crashed. -/
theorem fair_fifo_projection {n f : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hn : 0 < n)
    (u : Fin n → V) (σ : Schedule n) (stopped : Finset (Fin n))
    (hcard : stopped.card ≤ f) (hcof : ∀ i, i ∉ stopped → Cofinal σ i) :
    ∃ exec, Net.LegalExec u exec ∧ AtMostKCrashes f exec ∧
      ProcessFair exec ∧ Net.DeliveryFair u exec ∧
      (∀ i, CrashedIn exec i ↔ ¬ Cofinal σ i) ∧ SameDecisions Net hn u σ exec := by
  classical
  let dead := Finset.univ.filter (fun i : Fin n => ¬ Cofinal σ i)
  have hdead (i : Fin n) : i ∈ dead ↔ ¬ Cofinal σ i := by simp [dead]
  have hsub : dead ⊆ stopped := by
    intro i hi
    by_contra h
    exact (hdead i).mp hi (hcof i h)
  let cutoff := dead.sup (stopBound σ)
  have hStop : ∀ i ∈ dead, ∀ t ≥ cutoff, σ t ≠ i := by
    intro i hi t ht
    exact stopBound_spec σ i ((hdead i).mp hi) t ((Finset.le_sup hi).trans ht)
  let exec := projExec Net hn u σ dead cutoff
  have hlegal := projExec_legal Net hn u σ dead cutoff hStop
  have hcrash i := projExec_crashedIn_iff Net hn u σ dead cutoff hStop i
  have hlive i (hi : i ∉ dead) : Cofinal σ i := by
    by_contra hncof
    exact hi ((hdead i).mpr hncof)
  exact ⟨exec, hlegal, ⟨dead, (Finset.card_le_card hsub).trans hcard,
      fun i hi => (hcrash i).mp hi⟩,
    projExec_processFair Net hn u σ dead cutoff hStop hlive,
    channelDeliveryFair_imp_deliveryFair Net u exec hlegal
      (projExec_channelDeliveryFair Net hn u σ dead cutoff hStop hlive),
    fun i => (hcrash i).trans (hdead i),
    projExec_sameDecisions Net hn u σ dead cutoff hStop⟩

/-- **Simulation Transport Theorem**: if an asynchronous FIFO network protocol `Net` solves
`k`-set agreement tolerating `k` crash failures (`NetKSetAgreement Net k`), then its compiled
shared-memory read/write program `compileNetToRW Net hn` satisfies §12.5's
`ReadWriteSetAgreement.ScheduledSolution`. -/
theorem compileNetToRW_scheduledSolution
    {n k : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State)
    (hk : 0 < k) (hkn : k < n)
    (hSol : NetKSetAgreement Net k) :
    ReadWriteSetAgreement.ScheduledSolution (compileNetToRW Net (Nat.zero_lt_of_lt hkn)) hk := by
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  refine ⟨?_, ?_⟩
  · intro u σ
    obtain ⟨exec, hLegal, hObs⟩ := fifo_projection Net hn u σ
    have hCons := hSol.consistent u exec hLegal
    have hVal := hSol.validity u exec hLegal
    obtain ⟨S, hScard, hAgr⟩ := hSol.agreement u exec hLegal
    classical
    by_cases hAny : ∃ m i v, Net.execDecisionAt u exec m = some (i, v)
    · rcases hAny with ⟨m₀, i₀, v₀, hv₀⟩
      let d : Fin n → V := fun i =>
        if h : ∃ v, ∃ m, Net.execDecisionAt u exec m = some (i, v) then
          Classical.choose h
        else
          v₀
      have hd_dec : ∀ i, ∃ m j, Net.execDecisionAt u exec m = some (j, d i) := by
        intro i
        by_cases h : ∃ v, ∃ m, Net.execDecisionAt u exec m = some (i, v)
        · have hd_eq : d i = Classical.choose h := dite_eq_left h
          obtain ⟨m, hm⟩ := Classical.choose_spec h
          exact ⟨m, i, hd_eq.symm ▸ hm⟩
        · have hd_eq : d i = v₀ := dite_eq_right h
          exact ⟨m₀, i₀, hd_eq.symm ▸ hv₀⟩
      refine ⟨d, ⟨?_, ?_⟩, ?_⟩
      · intro i
        obtain ⟨m, j, hm⟩ := hd_dec i
        exact hVal m j (d i) hm
      · have hSub : SetAgreement.vectorImage d ⊆ S := by
          intro v hv
          obtain ⟨i, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
          obtain ⟨m, j, hm⟩ := hd_dec i
          exact hAgr m j (d i) hm
        exact (Finset.card_le_card hSub).trans hScard
      · intro r v hr
        obtain ⟨m, hm⟩ := (hObs (σ r) v).mp ⟨r, rfl, hr⟩
        have hex : ∃ w, ∃ m', Net.execDecisionAt u exec m' = some (σ r, w) := ⟨v, m, hm⟩
        have hd_eq : d (σ r) = Classical.choose hex := dite_eq_left hex
        obtain ⟨m', hm'⟩ := Classical.choose_spec hex
        rw [hd_eq]
        exact hCons m' m (σ r) (Classical.choose hex) v hm' hm
    · let i₀ : Fin n := ⟨0, hn⟩
      let d : Fin n → V := fun _ => u i₀
      refine ⟨d, ⟨fun _ => ⟨i₀, rfl⟩, ?_⟩, ?_⟩
      · have hSub : SetAgreement.vectorImage d ⊆ {u i₀} := by
          intro v hv
          obtain ⟨_, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
          exact Finset.mem_singleton_self (u i₀)
        have hLe : (SetAgreement.vectorImage d).card ≤ 1 := by
          simpa using Finset.card_le_card hSub
        omega
      · intro r v hr
        obtain ⟨m, hm⟩ := (hObs (σ r) v).mp ⟨r, rfl, hr⟩
        exact absurd ⟨m, σ r, v, hm⟩ hAny
  · intro u σ stopped hcard hcof i hi
    obtain ⟨exec, hlegal, hcrashes, hprocess, hdelivery, hcrash, hobs⟩ :=
      fair_fifo_projection Net hn u σ stopped hcard hcof
    have hcorrect : ¬ CrashedIn exec i := fun hc => (hcrash i).mp hc hi
    obtain ⟨m, v, hm⟩ := hSol.termination u exec hlegal hcrashes hprocess hdelivery i hcorrect
    obtain ⟨r, hr, hdec⟩ := (hobs i v).mpr ⟨m, hm⟩
    exact ⟨r, hr, v, hdec⟩

/-! ## Impossibility Theorem -/

/-- **Lynch §21.5 Asynchronous Crash `k`-Set Agreement Lower Bound**:
For positive `k < n` and at least `k + 1` input/decision values (`labels : Fin (k + 1) ↪ V`),
no deterministic asynchronous point-to-point FIFO network protocol solves `k`-set agreement
tolerating `k` crash failures (`NetKSetAgreement Net k`), even when termination is only
required on legal executions with at most `k` crashes, process fairness, and full FIFO
delivery fairness (every queued message occurrence eventually consumed at its destination). -/
theorem async_crash_k_set_agreement_impossibility
    {n k : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State)
    (hk : 0 < k) (hkn : k < n) (labels : Fin (k + 1) ↪ V) :
    ¬ NetKSetAgreement Net k := by
  intro hSol
  have hn : 0 < n := Nat.zero_lt_of_lt hkn
  have hRW : ReadWriteSetAgreement.ScheduledSolution (compileNetToRW Net hn) hk :=
    compileNetToRW_scheduledSolution Net hk hkn hSol
  let : Inhabited V := ⟨labels 0⟩
  exact ReadWriteSetAgreementImpossibility.scheduled_impossibility _ hk hkn labels hRW

/-- Any larger failure budget includes the runs with at most `k` crashes
used by the lower bound. -/
theorem async_k_set_agreement_impossible_of_le {n k f : Nat} {M V State : Type}
    (Net : AsyncNetProtocol n M V State) (hk : 0 < k) (hkn : k < n) (hfk : k ≤ f)
    (labels : Fin (k + 1) ↪ V) : ¬ NetKSetAgreement Net k f := by
  intro solves
  apply async_crash_k_set_agreement_impossibility Net hk hkn labels
  refine ⟨solves.consistent, solves.validity, solves.agreement, ?_⟩
  intro inputs exec legal crashes processFair deliveryFair i live
  obtain ⟨stopped, budget, covers⟩ := crashes
  exact solves.termination inputs exec legal ⟨stopped, budget.trans hfk, covers⟩
    processFair deliveryFair i live

end DistributedAlgorithms.IOA.AsyncSetAgreementLowerBound
