import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Clock-Cut Audit of a Closed Decentralized Banking System

## Scope and Architecture

This module formalizes a closed decentralized banking system with Lamport logical
clocks and a clock-cut distributed audit over a finite complete directed network
`P` (`[Fintype P] [DecidableEq P]`), with self-channels modeled uniformly.

The module is organized into five parts inside
`DistributedAlgorithms.LogicalTime.Banking`:

1. `Helpers`: Small, reusable `Finset.sum`, `Function.update`, `List.Pairwise`,
   and trace-timing lemmas.
2. `Base`: A genuine, uninstrumented closed banking system (`bal : P → Nat`,
   `q : P → P → List Nat`) with affordable `send` (debit + FIFO enqueue, including
   zero-valued heartbeats) and `recv` (FIFO head dequeue + credit), together with
   its raw physical money conservation theorem (`Base.reachable_preserves_totalMoney`).
3. `Model`: The logical-clock audited system. Each process maintains purely local
   state (`NodeState P`: balance, Lamport clock, local cutoff copy, cutoff balance,
   incoming crossing-transfer counter, per-sender channel-passed markers, wake bit,
   and an optional once-only `Report`).
   - Logical clocks advance concretely by `clk + 1` on sends and
     `max clk pkt.ts + 1` on receives (strictly increasing at the acting process
     and strictly exceeding the paired send timestamp on delivery).
   - Sending or receiving at timestamp `≤ cutoff` belongs to the cut; packets sent
     at `≤ cutoff` and received at `> cutoff` are counted in `crossTotal`.
   - Observer counters (`cutBal`, `crossTotal`, `passed`) are maintained from
     initialization so late audit initiation (strictly after cutoff) is supported.
   - `localReportGuard` and `localReportValue` take only `NodeState P`, making it
     structurally impossible for reporting to inspect global balances, queues,
     initial totals, or other nodes.
   - Noninterference is proved in both directions: every audited step projects to a
     genuine `Base.Step` or a stutter (`noninterference_step`,
     `noninterference_reachable`), and every legal `Base.Step` enabled on the
     projected state can execute immediately in the audited system with no
     trigger/report/cutoff gate (`noninterference_unblocked_base_step`).
4. `Conservation`: Prefix safety with no fairness premises, under explicit cutoff
   agreement (`CutoffAgreed cutoff cut`). Proves `BalCutAgree` (justifying `Nat`
   debits in `cutBal`), FIFO timestamp strictness and channel closure
   (`passedClosed`), potential conservation (`auditPotential = ∑ initBal`),
   separate raw physical conservation (`reachable_physical_conservation`), freezing
   and persistence of closed cut state and individual report components, and the
   universal theorem `audit_total`.
5. `Progress` and `Examples`:
   - `Progress`: Infinite traces over real legal steps. Proves exact trace-history
     characterization of individual report components (`trace_cutBal_history`,
     `trace_crossTotal_history`, `trace_report_components_correct_and_frozen`).
     Derives per-packet FIFO delivery from weak FIFO head service (`ReliableFIFO`),
     and proves eventual all-node wake propagation, clock advancement past cutoff,
     per-channel closure, report readiness, and all-node reporting
     (`eventually_all_report`, `eventually_all_report_with_audit_total`) from:
     at least one local trigger (`EventuallyTriggered`), recurring zero heartbeats
     (`RecurringHeartbeats`), reliable FIFO head delivery (`ReliableFIFO`), and
     fair execution of continuously enabled reports (`FairReport`).
   - `Examples`: A concrete two-process execution (`BankNode.alice`, `BankNode.bob`)
     with money in transit across the cutoff in both directions, initiation strictly
     after cutoff, a post-cut transfer, `> cut` zero heartbeats on every incoming
     channel, and actual once-only report steps, plus universal and concrete
     negative controls for early reporting, duplicate reporting, late-packet
     double-counting, receive-at-cut classification, and unfunded transfers.
-/

namespace DistributedAlgorithms.LogicalTime.Banking

/-! ## Helpers -/

namespace Helpers

def updateEdge {P α : Type*} [DecidableEq P]
    (q : P → P → α) (s r : P) (v : α) : P → P → α :=
  Function.update q s (Function.update (q s) r v)

lemma updateEdge_self {P α : Type*} [DecidableEq P]
    (q : P → P → α) (s r : P) (v : α) :
    updateEdge q s r v s r = v := by
  simp [updateEdge]

lemma updateEdge_ne {P α : Type*} [DecidableEq P]
    (q : P → P → α) (s r x y : P) (v : α) (h : x ≠ s ∨ y ≠ r) :
    updateEdge q s r v x y = q x y := by
  rcases h with hx | hy
  · simp [updateEdge, hx]
  · by_cases hx : x = s
    · subst hx
      simp [updateEdge, hy]
    · simp [updateEdge, hx]

lemma sum_update_proj {P α : Type*} [Fintype P] [DecidableEq P]
    (g : P → α) (proj : α → Nat) (p : P) (v : α) :
    (∑ x : P, proj (Function.update g p v x)) + proj (g p) =
      (∑ x : P, proj (g x)) + proj v := by
  have h1 := Finset.sum_erase_add Finset.univ
    (fun x => proj (Function.update g p v x)) (Finset.mem_univ p)
  have h2 := Finset.sum_erase_add Finset.univ
    (fun x => proj (g x)) (Finset.mem_univ p)
  have hEq :
      ∑ x ∈ Finset.univ.erase p, proj (Function.update g p v x) =
        ∑ x ∈ Finset.univ.erase p, proj (g x) := by
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hne : x ≠ p := (Finset.mem_erase.mp hx).1
    simp [hne]
  have hself : proj (Function.update g p v p) = proj v := by simp
  rw [hEq, hself] at h1
  rw [← h1, ← h2]
  omega

lemma sum_updateEdge_proj {P α : Type*} [Fintype P] [DecidableEq P]
    (q : P → P → α) (proj : α → Nat) (s r : P) (v : α) :
    (∑ x : P, ∑ y : P, proj (updateEdge q s r v x y)) + proj (q s r) =
      (∑ x : P, ∑ y : P, proj (q x y)) + proj v := by
  have hOuter :
      (∑ x : P, ∑ y : P, proj (updateEdge q s r v x y)) + (∑ y : P, proj (q s y)) =
        (∑ x : P, ∑ y : P, proj (q x y)) + (∑ y : P, proj (Function.update (q s) r v y)) := by
    simpa only [updateEdge] using
      sum_update_proj q (fun row => ∑ y : P, proj (row y)) s (Function.update (q s) r v)
  have hInner :
      (∑ y : P, proj (Function.update (q s) r v y)) + proj (q s r) =
        (∑ y : P, proj (q s y)) + proj v :=
    sum_update_proj (q s) proj r v
  omega

lemma pairwise_append_singleton {α : Type*} {R : α → α → Prop} {l : List α} {a : α}
    (hl : l.Pairwise R) (ha : ∀ x ∈ l, R x a) :
    (l ++ [a]).Pairwise R := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.cons_append, List.pairwise_cons]
    rw [List.pairwise_cons] at hl
    refine ⟨?_, ih hl.2 (fun y hy => ha y (by simp [hy]))⟩
    intro y hy
    rcases List.mem_append.mp hy with hy' | hy'
    · exact hl.1 y hy'
    · rw [List.mem_singleton.mp hy']
      exact ha x (by simp)

lemma exists_least_ge (Q : Nat → Prop) {t m : Nat} (htm : t ≤ m) (hm : Q m) :
    ∃ k, t ≤ k ∧ Q k ∧ ∀ j, t ≤ j → j < k → ¬ Q j := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : ∃ j, t ≤ j ∧ j < m ∧ Q j
    · obtain ⟨j, htj, hjm, hj⟩ := h
      exact ih j hjm htj hj
    · refine ⟨m, htm, hm, ?_⟩
      intro j htj hjm hQj
      exact h ⟨j, htj, hjm, hQj⟩

lemma exists_uniform_time_finset {P : Type*} [DecidableEq P]
    (s : Finset P) (Q : P → Nat → Prop)
    (hMono : ∀ p m n, m ≤ n → Q p m → Q p n)
    (hEx : ∀ p ∈ s, ∃ n, Q p n) :
    ∃ N, ∀ p ∈ s, Q p N := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by cases h⟩
  | @insert a s ha ih =>
    obtain ⟨n₁, hn₁⟩ := hEx a (Finset.mem_insert_self a s)
    obtain ⟨n₂, hn₂⟩ := ih (fun p hp => hEx p (Finset.mem_insert_of_mem hp))
    refine ⟨max n₁ n₂, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact hMono p n₁ (max n₁ n₂) (Nat.le_max_left _ _) hn₁
    · exact hMono p n₂ (max n₁ n₂) (Nat.le_max_right _ _) (hn₂ p hp')

end Helpers

open Helpers

/-! ## Base Uninstrumented Banking System -/

namespace Base

structure State (P : Type*) where
  bal : P → Nat
  q : P → P → List Nat

def init {P : Type*} (initBal : P → Nat) : State P where
  bal := initBal
  q := fun _ _ => []

inductive Action (P : Type*) where
  | send (s r : P) (amt : Nat)
  | recv (s r : P)
  deriving DecidableEq, Repr

def applySend {P : Type*} [DecidableEq P]
    (st : State P) (s r : P) (amt : Nat) : State P where
  bal := Function.update st.bal s (st.bal s - amt)
  q := updateEdge st.q s r (st.q s r ++ [amt])

def applyRecv {P : Type*} [DecidableEq P]
    (st : State P) (s r : P) (amt : Nat) (rest : List Nat) : State P where
  bal := Function.update st.bal r (st.bal r + amt)
  q := updateEdge st.q s r rest

inductive Step {P : Type*} [DecidableEq P] : State P → Action P → State P → Prop where
  | send {st : State P} {s r : P} {amt : Nat}
      (hbal : amt ≤ st.bal s) :
      Step st (Action.send s r amt) (applySend st s r amt)
  | recv {st : State P} {s r : P} {amt : Nat} {rest : List Nat}
      (hq : st.q s r = amt :: rest) :
      Step st (Action.recv s r) (applyRecv st s r amt rest)

def StepOrStutter {P : Type*} [DecidableEq P] (st st' : State P) : Prop :=
  (∃ act, Step st act st') ∨ st' = st

inductive Reachable {P : Type*} [DecidableEq P] (initBal : P → Nat) : State P → Prop where
  | refl : Reachable initBal (init initBal)
  | step {st st' : State P} {act : Action P} :
      Reachable initBal st → Step st act st' → Reachable initBal st'

def totalMoney {P : Type*} [Fintype P] (st : State P) : Nat :=
  (∑ p : P, st.bal p) + ∑ s : P, ∑ r : P, (st.q s r).sum

lemma totalMoney_init {P : Type*} [Fintype P] (initBal : P → Nat) :
    totalMoney (init initBal) = ∑ p : P, initBal p := by
  simp [totalMoney, init]

theorem step_preserves_totalMoney {P : Type*} [Fintype P] [DecidableEq P]
    {st st' : State P} {act : Action P} (h : Step st act st') :
    totalMoney st' = totalMoney st := by
  cases h with
  | @send s r amt hbal =>
    have hBal := sum_update_proj st.bal id s (st.bal s - amt)
    have hQ := sum_updateEdge_proj st.q List.sum s r (st.q s r ++ [amt])
    simp only [id, List.sum_append, List.sum_cons, List.sum_nil, add_zero] at hBal hQ
    simp only [totalMoney, applySend]
    omega
  | @recv s r amt rest hq =>
    have hBal := sum_update_proj st.bal id r (st.bal r + amt)
    have hQ := sum_updateEdge_proj st.q List.sum s r rest
    simp only [id] at hBal
    rw [hq, List.sum_cons] at hQ
    simp only [totalMoney, applyRecv]
    omega

theorem reachable_preserves_totalMoney {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {st : State P} (h : Reachable initBal st) :
    totalMoney st = ∑ p : P, initBal p := by
  induction h with
  | refl => exact totalMoney_init initBal
  | step _ hstep ih =>
    rw [step_preserves_totalMoney hstep, ih]

end Base

/-! ## Logical-Clock Audited Banking Model -/

namespace Model

/-- A tagged FIFO message carrying transfer amount, send logical time, and audit wake bit. -/
structure Packet where
  amt : Nat
  ts : Nat
  wake : Bool
  deriving DecidableEq, Repr

/-- Observable once-only local audit output with individually verifiable components. -/
structure Report where
  cutBalance : Nat
  inTransit : Nat
  deriving DecidableEq, Repr

def Report.total (r : Report) : Nat :=
  r.cutBalance + r.inTransit

/-- Purely local state of a single process in the audited banking network. -/
structure NodeState (P : Type*) where
  bal : Nat
  clk : Nat
  cutoff : Nat
  cutBal : Nat
  crossTotal : Nat
  passed : P → Bool
  awake : Bool
  report : Option Report

/-- Global configuration of the audited system. -/
structure AuditState (P : Type*) where
  nodes : P → NodeState P
  q : P → P → List Packet

/-- Explicit premise stating all processes agree on a shared cutoff timestamp. -/
def CutoffAgreed {P : Type*} (cutoff : P → Nat) (cut : Nat) : Prop :=
  ∀ p : P, cutoff p = cut

/-- Initial state with clocks at `0`, empty FIFO channels, and observer counters initialized. -/
def init {P : Type*} (initBal : P → Nat) (cutoff : P → Nat) : AuditState P where
  nodes := fun p =>
    { bal := initBal p
      clk := 0
      cutoff := cutoff p
      cutBal := initBal p
      crossTotal := 0
      passed := fun _ => false
      awake := false
      report := none }
  q := fun _ _ => []

/-- Purely local guard for emitting a once-only audit report: inspects only `NodeState P`. -/
def localReportGuard {P : Type*} (ns : NodeState P) : Prop :=
  ns.awake = true ∧
  ns.cutoff < ns.clk ∧
  (∀ s : P, ns.passed s = true) ∧
  ns.report = none

/-- Purely local report value: reads only the node's own `cutBal` and `crossTotal`. -/
def localReportValue {P : Type*} (ns : NodeState P) : Report :=
  { cutBalance := ns.cutBal, inTransit := ns.crossTotal }

inductive Action (P : Type*) where
  | send (s r : P) (amt : Nat)
  | recv (s r : P)
  | trigger (p : P)
  | report (p : P)
  deriving DecidableEq, Repr

def applySend {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (amt : Nat) : AuditState P :=
  let ns := st.nodes s
  let t := ns.clk + 1
  let pkt : Packet := { amt := amt, ts := t, wake := ns.awake }
  let ns' : NodeState P :=
    { ns with
      bal := ns.bal - amt
      clk := t
      cutBal := if t ≤ ns.cutoff then ns.cutBal - amt else ns.cutBal }
  { nodes := Function.update st.nodes s ns'
    q := updateEdge st.q s r (st.q s r ++ [pkt]) }

def applyRecv {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (pkt : Packet) (rest : List Packet) : AuditState P :=
  let nr := st.nodes r
  let t := max nr.clk pkt.ts + 1
  let nr' : NodeState P :=
    { nr with
      bal := nr.bal + pkt.amt
      clk := t
      cutBal := if t ≤ nr.cutoff then nr.cutBal + pkt.amt else nr.cutBal
      crossTotal :=
        if pkt.ts ≤ nr.cutoff ∧ nr.cutoff < t then nr.crossTotal + pkt.amt else nr.crossTotal
      passed := if nr.cutoff < pkt.ts then Function.update nr.passed s true else nr.passed
      awake := nr.awake || pkt.wake }
  { nodes := Function.update st.nodes r nr'
    q := updateEdge st.q s r rest }

def applyTrigger {P : Type*} [DecidableEq P]
    (st : AuditState P) (p : P) : AuditState P :=
  let np := st.nodes p
  { st with nodes := Function.update st.nodes p { np with awake := true } }

def applyReport {P : Type*} [DecidableEq P]
    (st : AuditState P) (p : P) : AuditState P :=
  let np := st.nodes p
  { st with nodes := Function.update st.nodes p { np with report := some (localReportValue np) } }

/-- Legal atomic transitions of the audited decentralized banking system.
    Money steps (`send`, `recv`) have no trigger, report, or cutoff gate. -/
inductive Step {P : Type*} [DecidableEq P] : AuditState P → Action P → AuditState P → Prop where
  | send {st : AuditState P} {s r : P} {amt : Nat}
      (hbal : amt ≤ (st.nodes s).bal) :
      Step st (Action.send s r amt) (applySend st s r amt)
  | recv {st : AuditState P} {s r : P} {pkt : Packet} {rest : List Packet}
      (hq : st.q s r = pkt :: rest) :
      Step st (Action.recv s r) (applyRecv st s r pkt rest)
  | trigger {st : AuditState P} {p : P} :
      Step st (Action.trigger p) (applyTrigger st p)
  | report {st : AuditState P} {p : P}
      (hguard : localReportGuard (st.nodes p)) :
      Step st (Action.report p) (applyReport st p)

inductive ReachableFrom {P : Type*} [DecidableEq P] : AuditState P → AuditState P → Prop where
  | refl {st : AuditState P} : ReachableFrom st st
  | step {st₁ st₂ st₃ : AuditState P} {act : Action P} :
      ReachableFrom st₁ st₂ → Step st₂ act st₃ → ReachableFrom st₁ st₃

def Reachable {P : Type*} [DecidableEq P]
    (initBal : P → Nat) (cutoff : P → Nat) (st : AuditState P) : Prop :=
  ReachableFrom (init initBal cutoff) st

/-! ### Basic Monotonicity and Clock Laws -/

lemma step_cutoff_eq {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st') (p : P) :
    (st'.nodes p).cutoff = (st.nodes p).cutoff := by
  cases h with
  | @send s _ _ _ =>
    by_cases hp : p = s <;> simp [applySend, hp]
  | @recv _ r₀ _ _ _ =>
    by_cases hp : p = r₀ <;> simp [applyRecv, hp]
  | @trigger u =>
    by_cases hp : p = u <;> simp [applyTrigger, hp]
  | @report u _ =>
    by_cases hp : p = u <;> simp [applyReport, hp]

lemma step_clk_mono {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st') (p : P) :
    (st.nodes p).clk ≤ (st'.nodes p).clk := by
  cases h with
  | @send s _ _ _ =>
    by_cases hp : p = s
    · subst hp; simp [applySend]
    · simp [applySend, hp]
  | @recv _ r₀ _ _ _ =>
    by_cases hp : p = r₀
    · subst hp; simp [applyRecv]; omega
    · simp [applyRecv, hp]
  | @trigger u =>
    by_cases hp : p = u <;> simp [applyTrigger, hp]
  | @report u _ =>
    by_cases hp : p = u <;> simp [applyReport, hp]

lemma step_send_clk_strict {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (amt : Nat) :
    (st.nodes s).clk < ((applySend st s r amt).nodes s).clk := by
  simp [applySend]

lemma step_recv_clk_strict_local {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (pkt : Packet) (rest : List Packet) :
    (st.nodes r).clk < ((applyRecv st s r pkt rest).nodes r).clk := by
  simp [applyRecv]

lemma step_recv_clk_strict_send {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (pkt : Packet) (rest : List Packet) :
    pkt.ts < ((applyRecv st s r pkt rest).nodes r).clk := by
  simp [applyRecv]

lemma step_awake_mono {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st')
    {p : P} (haw : (st.nodes p).awake = true) :
    (st'.nodes p).awake = true := by
  cases h with
  | @send s _ _ _ =>
    by_cases hp : p = s
    · subst hp; simp [applySend, haw]
    · simp [applySend, hp, haw]
  | @recv _ r₀ _ _ _ =>
    by_cases hp : p = r₀
    · subst hp; simp [applyRecv, haw]
    · simp [applyRecv, hp, haw]
  | @trigger u =>
    by_cases hp : p = u
    · subst hp; simp [applyTrigger]
    · simp [applyTrigger, hp, haw]
  | @report u _ =>
    by_cases hp : p = u
    · subst hp; simp [applyReport, haw]
    · simp [applyReport, hp, haw]

lemma step_passed_mono {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st')
    {r s : P} (hp : (st.nodes r).passed s = true) :
    (st'.nodes r).passed s = true := by
  cases h with
  | @send s _ _ _ =>
    by_cases hr : r = s
    · subst hr; simp [applySend, hp]
    · simp [applySend, hr, hp]
  | @recv s₀ r₀ pkt rest _ =>
    by_cases hr : r = r₀
    · subst hr
      simp only [applyRecv, Function.update_self]
      split_ifs
      · by_cases hs : s = s₀
        · subst hs; simp
        · simp [hs, hp]
      · exact hp
    · simp [applyRecv, hr, hp]
  | @trigger u =>
    by_cases hr : r = u
    · subst hr; simp [applyTrigger, hp]
    · simp [applyTrigger, hr, hp]
  | @report u _ =>
    by_cases hr : r = u
    · subst hr; simp [applyReport, hp]
    · simp [applyReport, hr, hp]

lemma step_report_persist {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st')
    {p : P} {rep : Report} (hrep : (st.nodes p).report = some rep) :
    (st'.nodes p).report = some rep := by
  cases h with
  | @send s _ _ _ =>
    by_cases hp : p = s
    · subst hp; simp [applySend, hrep]
    · simp [applySend, hp, hrep]
  | @recv _ r₀ _ _ _ =>
    by_cases hp : p = r₀
    · subst hp; simp [applyRecv, hrep]
    · simp [applyRecv, hp, hrep]
  | @trigger u =>
    by_cases hp : p = u
    · subst hp; simp [applyTrigger, hrep]
    · simp [applyTrigger, hp, hrep]
  | @report p₀ hguard =>
    by_cases hp : p = p₀
    · subst hp
      rw [hguard.2.2.2] at hrep
      cases hrep
    · simp [applyReport, hp, hrep]

lemma reachableFrom_cutoff_eq {P : Type*} [DecidableEq P]
    {st₁ st₂ : AuditState P} (h : ReachableFrom st₁ st₂) (p : P) :
    (st₂.nodes p).cutoff = (st₁.nodes p).cutoff := by
  induction h with
  | refl => rfl
  | step _ hstep ih => rw [step_cutoff_eq hstep p, ih]

lemma reachableFrom_clk_mono {P : Type*} [DecidableEq P]
    {st₁ st₂ : AuditState P} (h : ReachableFrom st₁ st₂) (p : P) :
    (st₁.nodes p).clk ≤ (st₂.nodes p).clk := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ hstep ih => exact Nat.le_trans ih (step_clk_mono hstep p)

lemma reachableFrom_awake_mono {P : Type*} [DecidableEq P]
    {st₁ st₂ : AuditState P} (h : ReachableFrom st₁ st₂)
    {p : P} (haw : (st₁.nodes p).awake = true) :
    (st₂.nodes p).awake = true := by
  induction h with
  | refl => exact haw
  | step _ hstep ih => exact step_awake_mono hstep ih

lemma reachableFrom_passed_mono {P : Type*} [DecidableEq P]
    {st₁ st₂ : AuditState P} (h : ReachableFrom st₁ st₂)
    {r s : P} (hp : (st₁.nodes r).passed s = true) :
    (st₂.nodes r).passed s = true := by
  induction h with
  | refl => exact hp
  | step _ hstep ih => exact step_passed_mono hstep ih

lemma reachableFrom_report_persist {P : Type*} [DecidableEq P]
    {st₁ st₂ : AuditState P} (h : ReachableFrom st₁ st₂)
    {p : P} {rep : Report} (hrep : (st₁.nodes p).report = some rep) :
    (st₂.nodes p).report = some rep := by
  induction h with
  | refl => exact hrep
  | step _ hstep ih => exact step_report_persist hstep ih

/-! ### Projection to Genuine Base Banking System and Noninterference -/

def project {P : Type*} (st : AuditState P) : Base.State P where
  bal := fun p => (st.nodes p).bal
  q := fun s r => (st.q s r).map Packet.amt

lemma project_init {P : Type*} (initBal : P → Nat) (cutoff : P → Nat) :
    project (init initBal cutoff) = Base.init initBal :=
  rfl

lemma project_applySend {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (amt : Nat) :
    project (applySend st s r amt) = Base.applySend (project st) s r amt := by
  cases st
  simp only [project, applySend, Base.applySend]
  congr 1
  · funext x
    by_cases hx : x = s <;> simp [hx]
  · funext x y
    by_cases hx : x = s
    · subst hx
      by_cases hy : y = r
      · subst hy
        simp [updateEdge]
      · simp [updateEdge, hy]
    · simp [updateEdge, hx]

lemma project_applyRecv {P : Type*} [DecidableEq P]
    (st : AuditState P) (s r : P) (pkt : Packet) (rest : List Packet) :
    project (applyRecv st s r pkt rest) =
      Base.applyRecv (project st) s r pkt.amt (rest.map Packet.amt) := by
  cases st
  simp only [project, applyRecv, Base.applyRecv]
  congr 1
  · funext x
    by_cases hx : x = r <;> simp [hx]
  · funext x y
    by_cases hx : x = s
    · subst hx
      by_cases hy : y = r
      · subst hy
        simp [updateEdge]
      · simp [updateEdge, hy]
    · simp [updateEdge, hx]

lemma project_applyTrigger {P : Type*} [DecidableEq P]
    (st : AuditState P) (p : P) :
    project (applyTrigger st p) = project st := by
  cases st
  simp only [project, applyTrigger]
  congr 1
  funext x
  by_cases hx : x = p <;> simp [hx]

lemma project_applyReport {P : Type*} [DecidableEq P]
    (st : AuditState P) (p : P) :
    project (applyReport st p) = project st := by
  cases st
  simp only [project, applyReport]
  congr 1
  funext x
  by_cases hx : x = p <;> simp [hx]

/-- Forward noninterference: every audited step projects to a genuine base step or a stutter. -/
theorem noninterference_step {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st') :
    Base.StepOrStutter (project st) (project st') := by
  cases h with
  | @send s r amt hbal =>
    left
    refine ⟨Base.Action.send s r amt, ?_⟩
    rw [project_applySend]
    exact Base.Step.send hbal
  | @recv s r pkt rest hq =>
    left
    refine ⟨Base.Action.recv s r, ?_⟩
    rw [project_applyRecv]
    exact Base.Step.recv (by simp [project, hq])
  | @trigger p =>
    right
    exact project_applyTrigger st p
  | @report p _ =>
    right
    exact project_applyReport st p

/-- Every reachable audited state projects to a reachable state of the genuine base system. -/
theorem noninterference_reachable {P : Type*} [DecidableEq P]
    {initBal : P → Nat} {cutoff : P → Nat} {st : AuditState P}
    (h : Reachable initBal cutoff st) :
    Base.Reachable initBal (project st) := by
  induction h with
  | refl =>
    rw [project_init]
    exact Base.Reachable.refl
  | step _ hstep ih =>
    rcases noninterference_step hstep with ⟨bact, hbstep⟩ | hstut
    · exact Base.Reachable.step ih hbstep
    · rw [hstut]
      exact ih

/-- Backward responsiveness (no audit gate on money steps): every base step enabled on
    `project st` can execute immediately in the audited system regardless of trigger,
    report, or cutoff state. -/
theorem noninterference_unblocked_base_step {P : Type*} [DecidableEq P]
    (st : AuditState P) {bact : Base.Action P} {b' : Base.State P}
    (hb : Base.Step (project st) bact b') :
    ∃ (act : Action P) (st' : AuditState P), Step st act st' ∧ project st' = b' := by
  cases hb with
  | @send s r amt hbal =>
    exact ⟨Action.send s r amt, applySend st s r amt, Step.send hbal, project_applySend st s r amt⟩
  | @recv s r amt rest hq =>
    cases hqs : st.q s r with
    | nil =>
      simp [project, hqs] at hq
    | cons pkt prest =>
      simp [project, hqs] at hq
      rcases hq with ⟨hamt, hrest⟩
      refine ⟨Action.recv s r, applyRecv st s r pkt prest, Step.recv hqs, ?_⟩
      rw [project_applyRecv, hamt, hrest]

end Model

/-! ## Conservation, Prefix Safety, and Audit Correctness -/

namespace Conservation

open Model

def eligibleAmt (cut : Nat) (pkt : Packet) : Nat :=
  if pkt.ts ≤ cut then pkt.amt else 0

def queueEligibleSum (cut : Nat) (l : List Packet) : Nat :=
  (l.map (eligibleAmt cut)).sum

def auditPotential {P : Type*} [Fintype P] (cut : Nat) (st : AuditState P) : Nat :=
  (∑ p : P, (st.nodes p).cutBal) +
  (∑ p : P, (st.nodes p).crossTotal) +
  (∑ s : P, ∑ r : P, queueEligibleSum cut (st.q s r))

def queueRawSum (l : List Packet) : Nat :=
  (l.map Packet.amt).sum

def physicalTotal {P : Type*} [Fintype P] (st : AuditState P) : Nat :=
  (∑ p : P, (st.nodes p).bal) +
  (∑ s : P, ∑ r : P, queueRawSum (st.q s r))

lemma physicalTotal_eq_base {P : Type*} [Fintype P] (st : AuditState P) :
    physicalTotal st = Base.totalMoney (project st) :=
  rfl

lemma queueEligibleSum_eq_zero {cut : Nat} {l : List Packet}
    (h : ∀ pkt ∈ l, cut < pkt.ts) :
    queueEligibleSum cut l = 0 := by
  induction l with
  | nil => simp [queueEligibleSum]
  | cons pkt rest ih =>
    have h1 : cut < pkt.ts := h pkt (by simp)
    have hnot : ¬ pkt.ts ≤ cut := by omega
    have h2 : queueEligibleSum cut rest = 0 :=
      ih (fun p hp => h p (by simp [hp]))
    simp only [queueEligibleSum] at h2 ⊢
    simp [eligibleAmt, hnot, h2]

/-- Separate raw physical money conservation lifted from `Base` via noninterference. -/
theorem reachable_physical_conservation {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cutoff : P → Nat} {st : AuditState P}
    (h : Reachable initBal cutoff st) :
    physicalTotal st = ∑ p : P, initBal p := by
  rw [physicalTotal_eq_base]
  exact Base.reachable_preserves_totalMoney (noninterference_reachable h)

/-- Inductive prefix-safety invariant of the audited banking system (no fairness needed). -/
structure Invariant {P : Type*} [Fintype P] (initBal : P → Nat) (cut : Nat) (st : AuditState P) : Prop where
  cutoffAgreed : ∀ p : P, (st.nodes p).cutoff = cut
  balCutAgree : ∀ p : P, (st.nodes p).clk ≤ cut → (st.nodes p).cutBal = (st.nodes p).bal
  queueUpper : ∀ s r : P, ∀ pkt ∈ st.q s r, pkt.ts ≤ (st.nodes s).clk
  queueSorted : ∀ s r : P, (st.q s r).Pairwise (fun p₁ p₂ => p₁.ts < p₂.ts)
  passedClosed : ∀ s r : P, (st.nodes r).passed s = true →
    cut < (st.nodes s).clk ∧ ∀ pkt ∈ st.q s r, cut < pkt.ts
  reportValid : ∀ p : P, ∀ rep : Report, (st.nodes p).report = some rep →
    (st.nodes p).awake = true ∧
    cut < (st.nodes p).clk ∧
    (∀ s : P, (st.nodes p).passed s = true) ∧
    rep.cutBalance = (st.nodes p).cutBal ∧
    rep.inTransit = (st.nodes p).crossTotal
  auditConservation : auditPotential cut st = ∑ p : P, initBal p

lemma init_invariant {P : Type*} [Fintype P]
    (initBal : P → Nat) {cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut) :
    Invariant initBal cut (init initBal cutoff) where
  cutoffAgreed := hAgree
  balCutAgree := fun _ _ => rfl
  queueUpper := fun _ _ _ hp => by cases hp
  queueSorted := fun _ _ => List.Pairwise.nil
  passedClosed := fun _ _ hp => by cases hp
  reportValid := fun _ _ hr => by cases hr
  auditConservation := by
    simp [auditPotential, init, queueEligibleSum]

lemma step_preserves_balCutAgree {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    ∀ p : P, (st'.nodes p).clk ≤ cut → (st'.nodes p).cutBal = (st'.nodes p).bal := by
  intro p hclk
  cases hstep with
  | @send s r amt hbal =>
    by_cases hp : p = s
    · subst hp
      simp only [applySend, Function.update_self] at hclk ⊢
      have hcut := hInv.cutoffAgreed p
      have hprev : (st.nodes p).clk ≤ cut := by omega
      have hag := hInv.balCutAgree p hprev
      simp [hcut, hclk, hag]
    · simp only [applySend, hp, Function.update_of_ne, ne_eq, not_false_eq_true] at hclk ⊢
      exact hInv.balCutAgree p hclk
  | @recv s r pkt rest hq =>
    by_cases hp : p = r
    · subst hp
      simp only [applyRecv, Function.update_self] at hclk ⊢
      have hcut := hInv.cutoffAgreed p
      have hprev : (st.nodes p).clk ≤ cut := by omega
      have hag := hInv.balCutAgree p hprev
      simp [hcut, hclk, hag]
    · simp only [applyRecv, hp, Function.update_of_ne, ne_eq, not_false_eq_true] at hclk ⊢
      exact hInv.balCutAgree p hclk
  | @trigger p₀ =>
    by_cases hp : p = p₀
    · subst hp
      simp only [applyTrigger, Function.update_self] at hclk ⊢
      exact hInv.balCutAgree p hclk
    · simp only [applyTrigger, hp, Function.update_of_ne, ne_eq, not_false_eq_true] at hclk ⊢
      exact hInv.balCutAgree p hclk
  | @report p₀ _ =>
    by_cases hp : p = p₀
    · subst hp
      simp only [applyReport, Function.update_self] at hclk ⊢
      exact hInv.balCutAgree p hclk
    · simp only [applyReport, hp, Function.update_of_ne, ne_eq, not_false_eq_true] at hclk ⊢
      exact hInv.balCutAgree p hclk

lemma step_preserves_queueUpper {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    ∀ s r : P, ∀ pkt ∈ st'.q s r, pkt.ts ≤ (st'.nodes s).clk := by
  intro s r pkt hpkt
  have hmono := step_clk_mono hstep s
  cases hstep with
  | @send s₀ r₀ amt _ =>
    by_cases hsr : s = s₀ ∧ r = r₀
    · rcases hsr with ⟨rfl, rfl⟩
      simp only [applySend, updateEdge_self, Function.update_self] at hpkt ⊢
      rcases List.mem_append.mp hpkt with hmem | hmem
      · have hle := hInv.queueUpper s r pkt hmem
        omega
      · rw [List.mem_singleton.mp hmem]
    · have hne : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right; intro hr; exact hsr ⟨hs, hr⟩
        · left; exact hs
      have hqeq : (applySend st s₀ r₀ amt).q s r = st.q s r :=
        updateEdge_ne st.q s₀ r₀ s r _ hne
      rw [hqeq] at hpkt
      exact Nat.le_trans (hInv.queueUpper s r pkt hpkt) hmono
  | @recv s₀ r₀ hd rest hq =>
    by_cases hsr : s = s₀ ∧ r = r₀
    · rcases hsr with ⟨rfl, rfl⟩
      simp only [applyRecv, updateEdge_self] at hpkt
      have hmem : pkt ∈ st.q s r := by rw [hq]; simp [hpkt]
      exact Nat.le_trans (hInv.queueUpper s r pkt hmem) hmono
    · have hne : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right; intro hr; exact hsr ⟨hs, hr⟩
        · left; exact hs
      have hqeq : (applyRecv st s₀ r₀ hd rest).q s r = st.q s r :=
        updateEdge_ne st.q s₀ r₀ s r _ hne
      rw [hqeq] at hpkt
      exact Nat.le_trans (hInv.queueUpper s r pkt hpkt) hmono
  | trigger =>
    exact Nat.le_trans (hInv.queueUpper s r pkt hpkt) hmono
  | report _ =>
    exact Nat.le_trans (hInv.queueUpper s r pkt hpkt) hmono

lemma step_preserves_queueSorted {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    ∀ s r : P, (st'.q s r).Pairwise (fun p₁ p₂ => p₁.ts < p₂.ts) := by
  intro s r
  cases hstep with
  | @send s₀ r₀ amt _ =>
    by_cases hsr : s = s₀ ∧ r = r₀
    · rcases hsr with ⟨rfl, rfl⟩
      simp only [applySend, updateEdge_self]
      refine pairwise_append_singleton (hInv.queueSorted s r) ?_
      intro p hp
      have hle := hInv.queueUpper s r p hp
      dsimp only
      omega
    · have hne : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right; intro hr; exact hsr ⟨hs, hr⟩
        · left; exact hs
      rw [show (applySend st s₀ r₀ amt).q s r = st.q s r from
        updateEdge_ne st.q s₀ r₀ s r _ hne]
      exact hInv.queueSorted s r
  | @recv s₀ r₀ hd rest hq =>
    by_cases hsr : s = s₀ ∧ r = r₀
    · rcases hsr with ⟨rfl, rfl⟩
      simp only [applyRecv, updateEdge_self]
      have hsort := hInv.queueSorted s r
      rw [hq, List.pairwise_cons] at hsort
      exact hsort.2
    · have hne : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right; intro hr; exact hsr ⟨hs, hr⟩
        · left; exact hs
      rw [show (applyRecv st s₀ r₀ hd rest).q s r = st.q s r from
        updateEdge_ne st.q s₀ r₀ s r _ hne]
      exact hInv.queueSorted s r
  | trigger => exact hInv.queueSorted s r
  | report _ => exact hInv.queueSorted s r

lemma step_preserves_passedClosed {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    ∀ s r : P, (st'.nodes r).passed s = true →
      cut < (st'.nodes s).clk ∧ ∀ pkt ∈ st'.q s r, cut < pkt.ts := by
  intro s r hpass
  have hmono := step_clk_mono hstep s
  cases hstep with
  | @send s₀ r₀ amt _ =>
    have hprev : (st.nodes r).passed s = true := by
      by_cases hr : r = s₀
      · subst hr; simpa [applySend] using hpass
      · simpa [applySend, hr] using hpass
    obtain ⟨hclk, hq⟩ := hInv.passedClosed s r hprev
    refine ⟨Nat.lt_of_lt_of_le hclk hmono, ?_⟩
    intro pkt hpkt
    by_cases hsr : s = s₀ ∧ r = r₀
    · rcases hsr with ⟨rfl, rfl⟩
      simp only [applySend, updateEdge_self] at hpkt
      rcases List.mem_append.mp hpkt with hmem | hmem
      · exact hq pkt hmem
      · rw [List.mem_singleton.mp hmem]
        dsimp only
        omega
    · have hne : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right; intro hr; exact hsr ⟨hs, hr⟩
        · left; exact hs
      rw [show (applySend st s₀ r₀ amt).q s r = st.q s r from
        updateEdge_ne st.q s₀ r₀ s r _ hne] at hpkt
      exact hq pkt hpkt
  | @recv s₀ r₀ hd rest hq =>
    by_cases hr : r = r₀
    · subst hr
      by_cases hs : s = s₀
      · subst hs
        simp only [applyRecv, updateEdge_self]
        by_cases hlt : cut < hd.ts
        · have hup := hInv.queueUpper s r hd (by rw [hq]; simp)
          refine ⟨Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hlt hup) hmono, ?_⟩
          intro pkt hpkt
          have hsort := hInv.queueSorted s r
          rw [hq, List.pairwise_cons] at hsort
          exact Nat.lt_trans hlt (hsort.1 pkt hpkt)
        · have hprev : (st.nodes r).passed s = true := by
            have hcut := hInv.cutoffAgreed r
            simpa [applyRecv, hcut, hlt] using hpass
          obtain ⟨hclk, hqs⟩ := hInv.passedClosed s r hprev
          refine ⟨Nat.lt_of_lt_of_le hclk hmono, ?_⟩
          intro pkt hpkt
          exact hqs pkt (by rw [hq]; simp [hpkt])
      · have hprev : (st.nodes r).passed s = true := by
          simp only [applyRecv, Function.update_self] at hpass
          split_ifs at hpass
          · simpa [hs] using hpass
          · exact hpass
        obtain ⟨hclk, hqs⟩ := hInv.passedClosed s r hprev
        refine ⟨Nat.lt_of_lt_of_le hclk hmono, ?_⟩
        intro pkt hpkt
        rw [show (applyRecv st s₀ r hd rest).q s r = st.q s r from
          updateEdge_ne st.q s₀ r s r _ (Or.inl hs)] at hpkt
        exact hqs pkt hpkt
    · have hprev : (st.nodes r).passed s = true := by
        simpa [applyRecv, hr] using hpass
      obtain ⟨hclk, hqs⟩ := hInv.passedClosed s r hprev
      refine ⟨Nat.lt_of_lt_of_le hclk hmono, ?_⟩
      intro pkt hpkt
      rw [show (applyRecv st s₀ r₀ hd rest).q s r = st.q s r from
        updateEdge_ne st.q s₀ r₀ s r _ (Or.inr hr)] at hpkt
      exact hqs pkt hpkt
  | @trigger p₀ =>
    have hprev : (st.nodes r).passed s = true := by
      by_cases hr : r = p₀
      · subst hr; simpa [applyTrigger] using hpass
      · simpa [applyTrigger, hr] using hpass
    exact ⟨Nat.lt_of_lt_of_le (hInv.passedClosed s r hprev).1 hmono,
      (hInv.passedClosed s r hprev).2⟩
  | @report p₀ _ =>
    have hprev : (st.nodes r).passed s = true := by
      by_cases hr : r = p₀
      · subst hr; simpa [applyReport] using hpass
      · simpa [applyReport, hr] using hpass
    exact ⟨Nat.lt_of_lt_of_le (hInv.passedClosed s r hprev).1 hmono,
      (hInv.passedClosed s r hprev).2⟩

/-- Once a process's local clock exceeds `cut`, its `cutBal` is frozen across all steps. -/
lemma step_cutBal_frozen {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st')
    {p : P} (hclk : cut < (st.nodes p).clk) :
    (st'.nodes p).cutBal = (st.nodes p).cutBal := by
  have hcut := hInv.cutoffAgreed p
  cases hstep with
  | @send s r amt _ =>
    by_cases hp : p = s
    · subst hp
      have hnot : ¬ (st.nodes p).clk + 1 ≤ cut := by omega
      simp [applySend, hcut, hnot]
    · simp [applySend, hp]
  | @recv s r pkt rest _ =>
    by_cases hp : p = r
    · subst hp
      have hnot : ¬ max (st.nodes p).clk pkt.ts + 1 ≤ cut := by omega
      simp [applyRecv, hcut, hnot]
    · simp [applyRecv, hp]
  | @trigger p₀ =>
    by_cases hp : p = p₀
    · subst hp; simp [applyTrigger]
    · simp [applyTrigger, hp]
  | @report p₀ _ =>
    by_cases hp : p = p₀
    · subst hp; simp [applyReport]
    · simp [applyReport, hp]

/-- Once all incoming channels at `p` have passed `cut`, `p`'s `crossTotal` is frozen across all steps. -/
lemma step_crossTotal_frozen {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st')
    {p : P} (hpass : ∀ s : P, (st.nodes p).passed s = true) :
    (st'.nodes p).crossTotal = (st.nodes p).crossTotal := by
  have hcut := hInv.cutoffAgreed p
  cases hstep with
  | @send s r amt _ =>
    by_cases hp : p = s
    · subst hp; simp [applySend]
    · simp [applySend, hp]
  | @recv s r pkt rest hq =>
    by_cases hp : p = r
    · subst hp
      have hgt : cut < pkt.ts :=
        (hInv.passedClosed s p (hpass s)).2 pkt (by rw [hq]; simp)
      have hnot : ¬ pkt.ts ≤ cut := by omega
      simp [applyRecv, hcut, hnot]
    · simp [applyRecv, hp]
  | @trigger p₀ =>
    by_cases hp : p = p₀
    · subst hp; simp [applyTrigger]
    · simp [applyTrigger, hp]
  | @report p₀ _ =>
    by_cases hp : p = p₀
    · subst hp; simp [applyReport]
    · simp [applyReport, hp]

lemma step_preserves_reportValid {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    ∀ p : P, ∀ rep : Report, (st'.nodes p).report = some rep →
      (st'.nodes p).awake = true ∧
      cut < (st'.nodes p).clk ∧
      (∀ s : P, (st'.nodes p).passed s = true) ∧
      rep.cutBalance = (st'.nodes p).cutBal ∧
      rep.inTransit = (st'.nodes p).crossTotal := by
  intro p rep hrep
  have hcarry : (st.nodes p).report = some rep →
      (st'.nodes p).awake = true ∧
      cut < (st'.nodes p).clk ∧
      (∀ s : P, (st'.nodes p).passed s = true) ∧
      rep.cutBalance = (st'.nodes p).cutBal ∧
      rep.inTransit = (st'.nodes p).crossTotal := by
    intro hprev
    obtain ⟨haw, hclk, hpass, hcb, hct⟩ := hInv.reportValid p rep hprev
    refine ⟨step_awake_mono hstep haw,
      Nat.lt_of_lt_of_le hclk (step_clk_mono hstep p),
      fun s => step_passed_mono hstep (hpass s), ?_, ?_⟩
    · rw [step_cutBal_frozen hInv hstep hclk, hcb]
    · rw [step_crossTotal_frozen hInv hstep hpass, hct]
  cases hstep with
  | @send s _ _ _ =>
    apply hcarry
    by_cases hp : p = s
    · subst hp; simpa [applySend] using hrep
    · simpa [applySend, hp] using hrep
  | @recv _ r₀ _ _ _ =>
    apply hcarry
    by_cases hp : p = r₀
    · subst hp; simpa [applyRecv] using hrep
    · simpa [applyRecv, hp] using hrep
  | @trigger u =>
    apply hcarry
    by_cases hp : p = u
    · subst hp; simpa [applyTrigger] using hrep
    · simpa [applyTrigger, hp] using hrep
  | @report p₀ hguard =>
    by_cases hp : p = p₀
    · subst hp
      simp only [applyReport, Function.update_self] at hrep ⊢
      have heq : rep = localReportValue (st.nodes p) := by
        injection hrep with h
        exact h.symm
      subst heq
      obtain ⟨haw, hclk, hpass, _⟩ := hguard
      rw [hInv.cutoffAgreed p] at hclk
      exact ⟨haw, hclk, hpass, rfl, rfl⟩
    · apply hcarry
      simpa [applyReport, hp] using hrep

lemma step_preserves_auditPotential {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    auditPotential cut st' = auditPotential cut st := by
  cases hstep with
  | @send s r amt hbal =>
    let ns := st.nodes s
    let t := ns.clk + 1
    let pkt : Packet := { amt := amt, ts := t, wake := ns.awake }
    let ns' : NodeState P :=
      { ns with
        bal := ns.bal - amt
        clk := t
        cutBal := if t ≤ ns.cutoff then ns.cutBal - amt else ns.cutBal }
    have hCut := sum_update_proj st.nodes NodeState.cutBal s ns'
    have hCross := sum_update_proj st.nodes NodeState.crossTotal s ns'
    have hQ := sum_updateEdge_proj st.q (queueEligibleSum cut) s r (st.q s r ++ [pkt])
    have hQapp : queueEligibleSum cut (st.q s r ++ [pkt]) =
        queueEligibleSum cut (st.q s r) + eligibleAmt cut pkt := by
      simp [queueEligibleSum]
    rw [hQapp] at hQ
    have hcut := hInv.cutoffAgreed s
    simp only [auditPotential, applySend]
    change (∑ p : P, (Function.update st.nodes s ns' p).cutBal) +
        (∑ p : P, (Function.update st.nodes s ns' p).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (updateEdge st.q s r (st.q s r ++ [pkt]) x y)) =
      (∑ p : P, (st.nodes p).cutBal) +
        (∑ p : P, (st.nodes p).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y))
    have hCrossEq : ns'.crossTotal = (st.nodes s).crossTotal := rfl
    by_cases ht : t ≤ cut
    · have hprev : (st.nodes s).clk ≤ cut := by
        change (st.nodes s).clk + 1 ≤ cut at ht
        omega
      have hag := hInv.balCutAgree s hprev
      have hcb : ns'.cutBal = (st.nodes s).cutBal - amt := by
        simp [ns', ns, hcut, ht]
      have helig : eligibleAmt cut pkt = amt := by
        simp [eligibleAmt, pkt, ht]
      omega
    · have hcb : ns'.cutBal = (st.nodes s).cutBal := by
        simp [ns', ns, hcut, ht]
      have helig : eligibleAmt cut pkt = 0 := by
        simp [eligibleAmt, pkt, ht]
      omega
  | @recv s r pkt rest hq =>
    let nr := st.nodes r
    let t := max nr.clk pkt.ts + 1
    let nr' : NodeState P :=
      { nr with
        bal := nr.bal + pkt.amt
        clk := t
        cutBal := if t ≤ nr.cutoff then nr.cutBal + pkt.amt else nr.cutBal
        crossTotal :=
          if pkt.ts ≤ nr.cutoff ∧ nr.cutoff < t then nr.crossTotal + pkt.amt else nr.crossTotal
        passed := if nr.cutoff < pkt.ts then Function.update nr.passed s true else nr.passed
        awake := nr.awake || pkt.wake }
    have hCut := sum_update_proj st.nodes NodeState.cutBal r nr'
    have hCross := sum_update_proj st.nodes NodeState.crossTotal r nr'
    have hQ := sum_updateEdge_proj st.q (queueEligibleSum cut) s r rest
    have hQcons : queueEligibleSum cut (st.q s r) =
        eligibleAmt cut pkt + queueEligibleSum cut rest := by
      rw [hq]
      simp [queueEligibleSum]
    rw [hQcons] at hQ
    have hcut := hInv.cutoffAgreed r
    simp only [auditPotential, applyRecv]
    change (∑ p : P, (Function.update st.nodes r nr' p).cutBal) +
        (∑ p : P, (Function.update st.nodes r nr' p).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (updateEdge st.q s r rest x y)) =
      (∑ p : P, (st.nodes p).cutBal) +
        (∑ p : P, (st.nodes p).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y))
    by_cases hts : pkt.ts ≤ cut
    · by_cases ht : t ≤ cut
      · have hnotlt : ¬ cut < t := by omega
        have hcb : nr'.cutBal = (st.nodes r).cutBal + pkt.amt := by
          simp [nr', nr, hcut, ht]
        have hct : nr'.crossTotal = (st.nodes r).crossTotal := by
          simp [nr', nr, hcut, hnotlt]
        have helig : eligibleAmt cut pkt = pkt.amt := by
          simp [eligibleAmt, hts]
        omega
      · have hlt : cut < t := by omega
        have hcb : nr'.cutBal = (st.nodes r).cutBal := by
          simp [nr', nr, hcut, ht]
        have hct : nr'.crossTotal = (st.nodes r).crossTotal + pkt.amt := by
          simp [nr', nr, hcut, hts, hlt]
        have helig : eligibleAmt cut pkt = pkt.amt := by
          simp [eligibleAmt, hts]
        omega
    · have hnotlt : ¬ t ≤ cut := by
        change ¬ max nr.clk pkt.ts + 1 ≤ cut; omega
      have hcb : nr'.cutBal = (st.nodes r).cutBal := by
        simp [nr', nr, hcut, hnotlt]
      have hct : nr'.crossTotal = (st.nodes r).crossTotal := by
        simp [nr', nr, hcut, hts]
      have helig : eligibleAmt cut pkt = 0 := by
        simp [eligibleAmt, hts]
      omega
  | @trigger p =>
    let np := st.nodes p
    let np' : NodeState P := { np with awake := true }
    have hCut := sum_update_proj st.nodes NodeState.cutBal p np'
    have hCross := sum_update_proj st.nodes NodeState.crossTotal p np'
    simp only [auditPotential, applyTrigger]
    change (∑ x : P, (Function.update st.nodes p np' x).cutBal) +
        (∑ x : P, (Function.update st.nodes p np' x).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y)) =
      (∑ x : P, (st.nodes x).cutBal) +
        (∑ x : P, (st.nodes x).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y))
    have hcb : np'.cutBal = (st.nodes p).cutBal := rfl
    have hct : np'.crossTotal = (st.nodes p).crossTotal := rfl
    omega
  | @report p _ =>
    let np := st.nodes p
    let np' : NodeState P := { np with report := some (localReportValue np) }
    have hCut := sum_update_proj st.nodes NodeState.cutBal p np'
    have hCross := sum_update_proj st.nodes NodeState.crossTotal p np'
    simp only [auditPotential, applyReport]
    change (∑ x : P, (Function.update st.nodes p np' x).cutBal) +
        (∑ x : P, (Function.update st.nodes p np' x).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y)) =
      (∑ x : P, (st.nodes x).cutBal) +
        (∑ x : P, (st.nodes x).crossTotal) +
        (∑ x : P, ∑ y : P, queueEligibleSum cut (st.q x y))
    have hcb : np'.cutBal = (st.nodes p).cutBal := rfl
    have hct : np'.crossTotal = (st.nodes p).crossTotal := rfl
    omega

theorem step_preserves_invariant {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st st' : AuditState P} {act : Action P}
    (hInv : Invariant initBal cut st) (hstep : Step st act st') :
    Invariant initBal cut st' where
  cutoffAgreed := fun p => by rw [step_cutoff_eq hstep p, hInv.cutoffAgreed p]
  balCutAgree := step_preserves_balCutAgree hInv hstep
  queueUpper := step_preserves_queueUpper hInv hstep
  queueSorted := step_preserves_queueSorted hInv hstep
  passedClosed := step_preserves_passedClosed hInv hstep
  reportValid := step_preserves_reportValid hInv hstep
  auditConservation := by
    rw [step_preserves_auditPotential hInv hstep, hInv.auditConservation]

theorem reachableFrom_preserves_invariant {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cut : Nat} {st₁ st₂ : AuditState P}
    (hInv : Invariant initBal cut st₁) (h : ReachableFrom st₁ st₂) :
    Invariant initBal cut st₂ := by
  induction h with
  | refl => exact hInv
  | step _ hstep ih => exact step_preserves_invariant ih hstep

theorem reachable_invariant {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cutoff : P → Nat} {cut : Nat} {st : AuditState P}
    (hAgree : CutoffAgreed cutoff cut) (hReach : Reachable initBal cutoff st) :
    Invariant initBal cut st :=
  reachableFrom_preserves_invariant (init_invariant initBal hAgree) hReach

/-- Persistence and component correctness of any observable individual report across
    all future reachable states. -/
theorem reachableFrom_report_components_persist {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cutoff : P → Nat} {cut : Nat}
    {st st' : AuditState P} {p : P} {rep : Report}
    (hAgree : CutoffAgreed cutoff cut)
    (hReach : Reachable initBal cutoff st)
    (hFuture : ReachableFrom st st')
    (hRep : (st.nodes p).report = some rep) :
    (st'.nodes p).report = some rep ∧
    rep.cutBalance = (st'.nodes p).cutBal ∧
    rep.inTransit = (st'.nodes p).crossTotal ∧
    (st'.nodes p).cutBal = (st.nodes p).cutBal ∧
    (st'.nodes p).crossTotal = (st.nodes p).crossTotal := by
  have hInv := reachable_invariant hAgree hReach
  have hInv' := reachableFrom_preserves_invariant hInv hFuture
  have hRep' := reachableFrom_report_persist hFuture hRep
  obtain ⟨_, _, _, hcb, hct⟩ := hInv.reportValid p rep hRep
  obtain ⟨_, _, _, hcb', hct'⟩ := hInv'.reportValid p rep hRep'
  exact ⟨hRep', hcb', hct', by omega, by omega⟩

/-- Universal audit total theorem (prefix safety, no fairness needed):
    under explicit cutoff agreement, whenever every process has emitted its local
    once-only report, each report equals `(cutBal, crossTotal)` and the sum of
    reported totals equals the initial system assets. -/
theorem audit_total {P : Type*} [Fintype P] [DecidableEq P]
    {initBal : P → Nat} {cutoff : P → Nat} {cut : Nat}
    {st : AuditState P} {reps : P → Report}
    (hAgree : CutoffAgreed cutoff cut)
    (hReach : Reachable initBal cutoff st)
    (hAll : ∀ p : P, (st.nodes p).report = some (reps p)) :
    (∀ p : P, (reps p).cutBalance = (st.nodes p).cutBal ∧
              (reps p).inTransit = (st.nodes p).crossTotal) ∧
    (∑ p : P, (reps p).total) = ∑ p : P, initBal p := by
  have hInv := reachable_invariant hAgree hReach
  have hComp : ∀ p : P,
      (reps p).cutBalance = (st.nodes p).cutBal ∧
      (reps p).inTransit = (st.nodes p).crossTotal := by
    intro p
    obtain ⟨_, _, _, hcb, hct⟩ := hInv.reportValid p (reps p) (hAll p)
    exact ⟨hcb, hct⟩
  have hQZero : (∑ s : P, ∑ r : P, queueEligibleSum cut (st.q s r)) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    refine Finset.sum_eq_zero fun r _ => ?_
    obtain ⟨_, _, hpass, _, _⟩ := hInv.reportValid r (reps r) (hAll r)
    exact queueEligibleSum_eq_zero (hInv.passedClosed s r (hpass s)).2
  have hSum : (∑ p : P, (reps p).total) = ∑ p : P, initBal p := by
    calc
      ∑ p : P, (reps p).total
          = ∑ p : P, ((st.nodes p).cutBal + (st.nodes p).crossTotal) := by
            refine Finset.sum_congr rfl ?_
            intro p _
            rcases hComp p with ⟨hcb, hct⟩
            simp [Report.total, hcb, hct]
      _ = (∑ p : P, (st.nodes p).cutBal) + (∑ p : P, (st.nodes p).crossTotal) :=
            Finset.sum_add_distrib
      _ = auditPotential cut st := by
            simp [auditPotential, hQZero]
      _ = ∑ p : P, initBal p := hInv.auditConservation
  exact ⟨hComp, hSum⟩

end Conservation

/-! ## Trace History Verification and Eventual Audit Progress -/

namespace Progress

open Model Conservation

/-- An infinite execution over real legal `Model.Step` transitions. -/
structure Trace (P : Type*) [DecidableEq P] where
  state : Nat → AuditState P
  action : Nat → Action P
  valid : ∀ n : Nat, Step (state n) (action n) (state (n + 1))

lemma trace_reachableFrom {P : Type*} [DecidableEq P] (T : Trace P) :
    ∀ {m n : Nat}, m ≤ n → ReachableFrom (T.state m) (T.state n) := by
  intro m n hmn
  induction n with
  | zero =>
    have : m = 0 := by omega
    subst this
    exact ReachableFrom.refl
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact ReachableFrom.refl
    · exact ReachableFrom.step (ih (by omega)) (T.valid n)

lemma trace_reachable {P : Type*} [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat}
    (hInit : T.state 0 = init initBal cutoff) (n : Nat) :
    Reachable initBal cutoff (T.state n) := by
  rw [Reachable, ← hInit]
  exact trace_reachableFrom T (Nat.zero_le n)

/-! ### Trace-History Semantics of Individual Report Components -/

def preCutSentAt {P : Type*} [DecidableEq P]
    (cut : Nat) (st : AuditState P) (act : Action P) (p : P) : Nat :=
  match act with
  | Action.send s _ amt =>
      if s = p ∧ (st.nodes s).clk + 1 ≤ cut then amt else 0
  | _ => 0

def preCutRecvAt {P : Type*} [DecidableEq P]
    (cut : Nat) (st : AuditState P) (act : Action P) (p : P) : Nat :=
  match act with
  | Action.recv s r =>
      match st.q s r with
      | pkt :: _ =>
          if r = p ∧ max (st.nodes r).clk pkt.ts + 1 ≤ cut then pkt.amt else 0
      | [] => 0
  | _ => 0

def crossingRecvAt {P : Type*} [DecidableEq P]
    (cut : Nat) (st : AuditState P) (act : Action P) (p : P) : Nat :=
  match act with
  | Action.recv s r =>
      match st.q s r with
      | pkt :: _ =>
          if r = p ∧ pkt.ts ≤ cut ∧ cut < max (st.nodes r).clk pkt.ts + 1 then pkt.amt else 0
      | [] => 0
  | _ => 0

/-- Exact history equation for `cutBal`: at every step `n`, `cutBal p` equals
    `initBal p + (pre-cut receives at p) - (pre-cut sends at p)`. -/
theorem trace_cutBal_history {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff) (p : P) (n : Nat) :
    ((T.state n).nodes p).cutBal +
      (∑ k ∈ Finset.range n, preCutSentAt cut (T.state k) (T.action k) p) =
    initBal p +
      (∑ k ∈ Finset.range n, preCutRecvAt cut (T.state k) (T.action k) p) := by
  induction n with
  | zero =>
    simp [hInit, init]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hInv := reachable_invariant hAgree (trace_reachable T hInit n)
    have hstep := T.valid n
    generalize T.action n = act at hstep ⊢
    generalize T.state (n + 1) = next at hstep ⊢
    cases hstep with
    | @send s r amt hbal =>
      have hcut := hInv.cutoffAgreed s
      by_cases hp : s = p
      · subst hp
        by_cases ht : ((T.state n).nodes s).clk + 1 ≤ cut
        · have hprev : ((T.state n).nodes s).clk ≤ cut := by omega
          have hag := hInv.balCutAgree s hprev
          have hcb : ((applySend (T.state n) s r amt).nodes s).cutBal =
              ((T.state n).nodes s).cutBal - amt := by
            simp [applySend, hcut, ht]
          have hps : preCutSentAt cut (T.state n) (Action.send s r amt) s = amt := by
            simp [preCutSentAt, ht]
          have hpr : preCutRecvAt cut (T.state n) (Action.send s r amt) s = 0 := rfl
          rw [hcb, hps, hpr]
          omega
        · have hcb : ((applySend (T.state n) s r amt).nodes s).cutBal =
              ((T.state n).nodes s).cutBal := by
            simp [applySend, hcut, ht]
          have hps : preCutSentAt cut (T.state n) (Action.send s r amt) s = 0 := by
            simp [preCutSentAt, ht]
          have hpr : preCutRecvAt cut (T.state n) (Action.send s r amt) s = 0 := rfl
          rw [hcb, hps, hpr]
          omega
      · have hne : p ≠ s := Ne.symm hp
        have hcb : ((applySend (T.state n) s r amt).nodes p).cutBal =
            ((T.state n).nodes p).cutBal := by
          simp [applySend, hne]
        have hps : preCutSentAt cut (T.state n) (Action.send s r amt) p = 0 := by
          simp [preCutSentAt, hp]
        have hpr : preCutRecvAt cut (T.state n) (Action.send s r amt) p = 0 := rfl
        rw [hcb, hps, hpr]
        omega
    | @recv s r pkt rest hq =>
      have hcut := hInv.cutoffAgreed r
      by_cases hp : r = p
      · subst hp
        by_cases ht : max ((T.state n).nodes r).clk pkt.ts + 1 ≤ cut
        · have hcb : ((applyRecv (T.state n) s r pkt rest).nodes r).cutBal =
              ((T.state n).nodes r).cutBal + pkt.amt := by
            simp [applyRecv, hcut, ht]
          have hps : preCutSentAt cut (T.state n) (Action.recv s r) r = 0 := rfl
          have hpr : preCutRecvAt cut (T.state n) (Action.recv s r) r = pkt.amt := by
            simp [preCutRecvAt, hq, ht]
          rw [hcb, hps, hpr]
          omega
        · have hcb : ((applyRecv (T.state n) s r pkt rest).nodes r).cutBal =
              ((T.state n).nodes r).cutBal := by
            simp [applyRecv, hcut, ht]
          have hps : preCutSentAt cut (T.state n) (Action.recv s r) r = 0 := rfl
          have hpr : preCutRecvAt cut (T.state n) (Action.recv s r) r = 0 := by
            simp [preCutRecvAt, hq, ht]
          rw [hcb, hps, hpr]
          omega
      · have hne : p ≠ r := Ne.symm hp
        have hcb : ((applyRecv (T.state n) s r pkt rest).nodes p).cutBal =
            ((T.state n).nodes p).cutBal := by
          simp [applyRecv, hne]
        have hps : preCutSentAt cut (T.state n) (Action.recv s r) p = 0 := rfl
        have hpr : preCutRecvAt cut (T.state n) (Action.recv s r) p = 0 := by
          simp [preCutRecvAt, hq, hp]
        rw [hcb, hps, hpr]
        omega
    | @trigger p₀ =>
      have hcb : ((applyTrigger (T.state n) p₀).nodes p).cutBal =
          ((T.state n).nodes p).cutBal := by
        by_cases hp : p = p₀
        · subst hp; simp [applyTrigger]
        · simp [applyTrigger, hp]
      have hps : preCutSentAt cut (T.state n) (Action.trigger p₀) p = 0 := rfl
      have hpr : preCutRecvAt cut (T.state n) (Action.trigger p₀) p = 0 := rfl
      rw [hcb, hps, hpr]
      omega
    | @report p₀ _ =>
      have hcb : ((applyReport (T.state n) p₀).nodes p).cutBal =
          ((T.state n).nodes p).cutBal := by
        by_cases hp : p = p₀
        · subst hp; simp [applyReport]
        · simp [applyReport, hp]
      have hps : preCutSentAt cut (T.state n) (Action.report p₀) p = 0 := rfl
      have hpr : preCutRecvAt cut (T.state n) (Action.report p₀) p = 0 := rfl
      rw [hcb, hps, hpr]
      omega

/-- Exact history equation for `crossTotal`: at every step `n`, `crossTotal p` equals
    the exact sum of incoming transfers sent at `≤ cut` and received at `> cut`. -/
theorem trace_crossTotal_history {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff) (p : P) (n : Nat) :
    ((T.state n).nodes p).crossTotal =
      ∑ k ∈ Finset.range n, crossingRecvAt cut (T.state k) (T.action k) p := by
  induction n with
  | zero =>
    simp [hInit, init]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hInv := reachable_invariant hAgree (trace_reachable T hInit n)
    have hstep := T.valid n
    generalize T.action n = act at hstep ⊢
    generalize T.state (n + 1) = next at hstep ⊢
    cases hstep with
    | @send s r amt _ =>
      have hct : ((applySend (T.state n) s r amt).nodes p).crossTotal =
          ((T.state n).nodes p).crossTotal := by
        by_cases hp : p = s
        · subst hp; simp [applySend]
        · simp [applySend, hp]
      have hcr : crossingRecvAt cut (T.state n) (Action.send s r amt) p = 0 := rfl
      rw [hct, hcr]
      omega
    | @recv s r pkt rest hq =>
      have hcut := hInv.cutoffAgreed r
      by_cases hp : r = p
      · subst hp
        by_cases hcross : pkt.ts ≤ cut ∧ cut < max ((T.state n).nodes r).clk pkt.ts + 1
        · have hct : ((applyRecv (T.state n) s r pkt rest).nodes r).crossTotal =
              ((T.state n).nodes r).crossTotal + pkt.amt := by
            simp [applyRecv, hcut, hcross.1, hcross.2]
          have hcr : crossingRecvAt cut (T.state n) (Action.recv s r) r = pkt.amt := by
            simp [crossingRecvAt, hq, hcross.1, hcross.2]
          rw [hct, hcr]
          omega
        · have hct : ((applyRecv (T.state n) s r pkt rest).nodes r).crossTotal =
              ((T.state n).nodes r).crossTotal := by
            simp only [applyRecv, Function.update_self, hcut, ite_eq_right hcross]
          have hcr : crossingRecvAt cut (T.state n) (Action.recv s r) r = 0 := by
            simp only [crossingRecvAt, hq, true_and, ite_eq_right hcross, eq_self]
          rw [hct, hcr]
          omega
      · have hne : p ≠ r := Ne.symm hp
        have hct : ((applyRecv (T.state n) s r pkt rest).nodes p).crossTotal =
            ((T.state n).nodes p).crossTotal := by
          simp [applyRecv, hne]
        have hcr : crossingRecvAt cut (T.state n) (Action.recv s r) p = 0 := by
          simp [crossingRecvAt, hq, hp]
        rw [hct, hcr]
        omega
    | @trigger p₀ =>
      have hct : ((applyTrigger (T.state n) p₀).nodes p).crossTotal =
          ((T.state n).nodes p).crossTotal := by
        by_cases hp : p = p₀
        · subst hp; simp [applyTrigger]
        · simp [applyTrigger, hp]
      have hcr : crossingRecvAt cut (T.state n) (Action.trigger p₀) p = 0 := rfl
      rw [hct, hcr]
      omega
    | @report p₀ _ =>
      have hct : ((applyReport (T.state n) p₀).nodes p).crossTotal =
          ((T.state n).nodes p).crossTotal := by
        by_cases hp : p = p₀
        · subst hp; simp [applyReport]
        · simp [applyReport, hp]
      have hcr : crossingRecvAt cut (T.state n) (Action.report p₀) p = 0 := rfl
      rw [hct, hcr]
      omega

/-- Once node `p` reports `rep` at time `n`, for all future times `m ≥ n` the report
    persists, its components satisfy the exact history equations over `0 .. m`, and no
    step `k ≥ n` ever produces a pre-cut send, pre-cut receive, or crossing receive at `p`. -/
theorem trace_report_components_correct_and_frozen {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff)
    {p : P} {n : Nat} {rep : Report}
    (hRep : ((T.state n).nodes p).report = some rep) :
    (∀ m ≥ n,
      ((T.state m).nodes p).report = some rep ∧
      rep.cutBalance +
        (∑ k ∈ Finset.range m, preCutSentAt cut (T.state k) (T.action k) p) =
        initBal p +
        (∑ k ∈ Finset.range m, preCutRecvAt cut (T.state k) (T.action k) p) ∧
      rep.inTransit =
        ∑ k ∈ Finset.range m, crossingRecvAt cut (T.state k) (T.action k) p) ∧
    (∀ k ≥ n,
      preCutSentAt cut (T.state k) (T.action k) p = 0 ∧
      preCutRecvAt cut (T.state k) (T.action k) p = 0 ∧
      crossingRecvAt cut (T.state k) (T.action k) p = 0) := by
  constructor
  · intro m hmn
    have hPers := reachableFrom_report_components_persist hAgree
      (trace_reachable T hInit n) (trace_reachableFrom T hmn) hRep
    have hcbHist := trace_cutBal_history T hAgree hInit p m
    have hctHist := trace_crossTotal_history T hAgree hInit p m
    refine ⟨hPers.1, ?_, ?_⟩
    · rw [hPers.2.1]; exact hcbHist
    · rw [hPers.2.2.1]; exact hctHist
  · intro k hnk
    have hInv := reachable_invariant hAgree (trace_reachable T hInit k)
    have hRepk := reachableFrom_report_persist (trace_reachableFrom T hnk) hRep
    obtain ⟨_, hclk, hpass, _, _⟩ := hInv.reportValid p rep hRepk
    cases hact : T.action k with
    | send s r amt =>
      refine ⟨?_, rfl, rfl⟩
      by_cases hs : s = p
      · subst hs
        have hnot : ¬ ((T.state k).nodes s).clk + 1 ≤ cut := by omega
        simp [preCutSentAt, hnot]
      · simp [preCutSentAt, hs]
    | recv s r =>
      refine ⟨rfl, ?_, ?_⟩
      · cases hq : (T.state k).q s r with
        | nil => simp [preCutRecvAt, hq]
        | cons pkt rest =>
          by_cases hr : r = p
          · subst hr
            have hnot : ¬ max ((T.state k).nodes r).clk pkt.ts + 1 ≤ cut := by omega
            simp [preCutRecvAt, hq, hnot]
          · simp [preCutRecvAt, hq, hr]
      · cases hq : (T.state k).q s r with
        | nil => simp [crossingRecvAt, hq]
        | cons pkt rest =>
          by_cases hr : r = p
          · subst hr
            have hgt : cut < pkt.ts :=
              (hInv.passedClosed s r (hpass s)).2 pkt (by rw [hq]; simp)
            have hnot : ¬ pkt.ts ≤ cut := by omega
            simp [crossingRecvAt, hq, hnot]
          · simp [crossingRecvAt, hq, hr]
    | trigger _ => exact ⟨rfl, rfl, rfl⟩
    | report _ => exact ⟨rfl, rfl, rfl⟩

/-! ### Progress Premises (Weak, Non-Circular) -/

/-- At least one process eventually executes a local audit trigger step. -/
def EventuallyTriggered {P : Type*} [DecidableEq P] (T : Trace P) : Prop :=
  ∃ p₀ : P, ∃ n : Nat, T.action n = Action.trigger p₀

/-- Zero-valued heartbeats are sent recurrently on every directed link. -/
def RecurringHeartbeats {P : Type*} [DecidableEq P] (T : Trace P) : Prop :=
  ∀ (s r : P) (n : Nat), ∃ m ≥ n, T.action m = Action.send s r 0

/-- Reliable FIFO head delivery: whenever queue `(s, r)` is non-empty, `recv s r`
    eventually executes. Per-message delivery is proved from this below. -/
def ReliableFIFO {P : Type*} [DecidableEq P] (T : Trace P) : Prop :=
  ∀ (s r : P) (n : Nat),
    (T.state n).q s r ≠ [] →
    ∃ m ≥ n, T.action m = Action.recv s r

/-- Continuous-enablement fairness for local report tasks. -/
def FairReport {P : Type*} [DecidableEq P] (T : Trace P) : Prop :=
  ∀ (p : P) (n : Nat),
    (∀ m ≥ n, localReportGuard ((T.state m).nodes p)) →
    ∃ m ≥ n, T.action m = Action.report p

/-! ### Per-Message FIFO Delivery Proved from Weak FIFO Service -/

lemma queue_prefix_preserved_until_recv {P : Type*} [DecidableEq P]
    (T : Trace P) (s r : P) (pkt : Packet) (t : Nat) (l₁ l₂ : List Packet)
    (hinit : (T.state t).q s r = l₁ ++ pkt :: l₂) :
    ∀ d : Nat,
      (∀ j, t ≤ j → j < t + d → T.action j ≠ Action.recv s r) →
      ∃ l₂' : List Packet, (T.state (t + d)).q s r = l₁ ++ pkt :: l₂' := by
  intro d
  induction d with
  | zero =>
    intro _
    exact ⟨l₂, by simpa using hinit⟩
  | succ d ih =>
    intro hno
    obtain ⟨l₂', hl₂'⟩ := ih (fun j htj hjd => hno j htj (by omega))
    have hne : T.action (t + d) ≠ Action.recv s r := hno (t + d) (by omega) (by omega)
    have hstep := T.valid (t + d)
    generalize T.action (t + d) = act at hstep hne
    rw [← Nat.add_assoc]
    generalize T.state (t + d + 1) = next at hstep ⊢
    cases hstep with
    | @send s₀ r₀ amt _ =>
      by_cases hsr : s = s₀ ∧ r = r₀
      · rcases hsr with ⟨rfl, rfl⟩
        refine ⟨l₂' ++ [{ amt := amt, ts := ((T.state (t + d)).nodes s).clk + 1,
                           wake := ((T.state (t + d)).nodes s).awake }], ?_⟩
        simp [applySend, updateEdge_self, hl₂', List.append_assoc]
      · have hne' : s ≠ s₀ ∨ r ≠ r₀ := by
          by_cases hs : s = s₀
          · right; intro hr; exact hsr ⟨hs, hr⟩
          · left; exact hs
        refine ⟨l₂', ?_⟩
        simpa [applySend, updateEdge_ne _ s₀ r₀ s r _ hne'] using hl₂'
    | @recv s₀ r₀ hd rest _ =>
      have hne' : s ≠ s₀ ∨ r ≠ r₀ := by
        by_cases hs : s = s₀
        · right
          intro hr
          exact hne (by rw [hs, hr])
        · left; exact hs
      refine ⟨l₂', ?_⟩
      simpa [applyRecv, updateEdge_ne _ s₀ r₀ s r _ hne'] using hl₂'
    | trigger =>
      exact ⟨l₂', by simpa [applyTrigger] using hl₂'⟩
    | report _ =>
      exact ⟨l₂', by simpa [applyReport] using hl₂'⟩

/-- Every packet already in a FIFO queue is eventually delivered at the head. -/
lemma eventually_delivered {P : Type*} [DecidableEq P]
    (T : Trace P) (hFifo : ReliableFIFO T) (s r : P) (pkt : Packet) :
    ∀ (d t : Nat) (l₁ l₂ : List Packet),
      l₁.length = d →
      (T.state t).q s r = l₁ ++ pkt :: l₂ →
      ∃ m ≥ t, ∃ rest, T.action m = Action.recv s r ∧ (T.state m).q s r = pkt :: rest := by
  intro d
  induction d with
  | zero =>
    intro t l₁ l₂ hlen hq
    cases l₁ with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.nil_append] at hq
      have hne : (T.state t).q s r ≠ [] := by rw [hq]; simp
      obtain ⟨m₁, htm₁, hm₁⟩ := hFifo s r t hne
      obtain ⟨m, htm, hm_act, hm_min⟩ :=
        exists_least_ge (fun k => T.action k = Action.recv s r) htm₁ hm₁
      have hsub : t + (m - t) = m := by omega
      obtain ⟨l₂', hl₂'⟩ := queue_prefix_preserved_until_recv T s r pkt t [] l₂
        (by simpa using hq) (m - t) (fun j htj hjm => hm_min j htj (by omega))
      rw [hsub, List.nil_append] at hl₂'
      exact ⟨m, htm, l₂', hm_act, hl₂'⟩
  | succ d ih =>
    intro t l₁ l₂ hlen hq
    cases l₁ with
    | nil => simp at hlen
    | cons hd l₁' =>
      have hne : (T.state t).q s r ≠ [] := by rw [hq]; simp
      obtain ⟨m₁, htm₁, hm₁⟩ := hFifo s r t hne
      obtain ⟨m, htm, hm_act, hm_min⟩ :=
        exists_least_ge (fun k => T.action k = Action.recv s r) htm₁ hm₁
      have hsub : t + (m - t) = m := by omega
      obtain ⟨l₂', hl₂'⟩ := queue_prefix_preserved_until_recv T s r pkt t (hd :: l₁') l₂
        hq (m - t) (fun j htj hjm => hm_min j htj (by omega))
      rw [hsub, List.cons_append] at hl₂'
      have hstep := T.valid m
      rw [hm_act] at hstep
      have hq_next : (T.state (m + 1)).q s r = l₁' ++ pkt :: l₂' := by
        generalize T.state (m + 1) = next at hstep ⊢
        cases hstep with
        | @recv _ _ hd' rest' hq' =>
          rw [hl₂'] at hq'
          injection hq' with _ hrest
          simp [applyRecv, updateEdge_self, hrest]
      have hlen' : l₁'.length = d := by simpa using hlen
      obtain ⟨m', hm', rest, hact', hq'⟩ := ih (m + 1) l₁' l₂' hlen' hq_next
      exact ⟨m', by omega, rest, hact', hq'⟩

/-- Every packet sent at step `k` on `(s, r)` is eventually delivered at the head of `(s, r)`. -/
lemma send_eventually_delivered {P : Type*} [DecidableEq P]
    (T : Trace P) (hFifo : ReliableFIFO T)
    {k : Nat} {s r : P} {amt : Nat} (hact : T.action k = Action.send s r amt) :
    let pkt : Packet :=
      { amt := amt
        ts := ((T.state k).nodes s).clk + 1
        wake := ((T.state k).nodes s).awake }
    ∃ m ≥ k + 1, ∃ rest, T.action m = Action.recv s r ∧ (T.state m).q s r = pkt :: rest := by
  intro pkt
  have hstep := T.valid k
  rw [hact] at hstep
  have hq : (T.state (k + 1)).q s r = (T.state k).q s r ++ pkt :: [] := by
    generalize T.state (k + 1) = next at hstep ⊢
    cases hstep with
    | send _ =>
      simp [applySend, updateEdge_self, pkt]
  exact eventually_delivered T hFifo s r pkt ((T.state k).q s r).length (k + 1)
    ((T.state k).q s r) [] rfl hq

/-! ### Deriving All-Node Wake, Clock Closure, Channel Closure, and Eventual Reports -/

lemma eventually_all_awake {P : Type*} [DecidableEq P]
    (T : Trace P) (hTrig : EventuallyTriggered T)
    (hHb : RecurringHeartbeats T) (hFifo : ReliableFIFO T) :
    ∀ r : P, ∃ n : Nat, ((T.state n).nodes r).awake = true := by
  obtain ⟨p₀, n₀, htrig⟩ := hTrig
  have haw₀ : ((T.state (n₀ + 1)).nodes p₀).awake = true := by
    have hstep := T.valid n₀
    rw [htrig] at hstep
    generalize T.state (n₀ + 1) = next at hstep ⊢
    cases hstep with
    | trigger => simp [applyTrigger]
  intro r
  obtain ⟨k, hk, hsend⟩ := hHb p₀ r (n₀ + 1)
  have haw_k : ((T.state k).nodes p₀).awake = true :=
    reachableFrom_awake_mono (trace_reachableFrom T hk) haw₀
  obtain ⟨m, _, rest, hrecv, hqm⟩ := send_eventually_delivered T hFifo hsend
  refine ⟨m + 1, ?_⟩
  have hstep := T.valid m
  rw [hrecv] at hstep
  generalize T.state (m + 1) = next at hstep ⊢
  cases hstep with
  | @recv _ _ pkt' rest' hq' =>
    rw [hqm] at hq'
    injection hq' with hpkt _
    rw [← hpkt]
    simp [applyRecv, haw_k]

lemma eventually_clk_ge {P : Type*} [DecidableEq P]
    (T : Trace P) (hHb : RecurringHeartbeats T) (s : P) :
    ∀ target : Nat, ∃ n : Nat, target ≤ ((T.state n).nodes s).clk := by
  intro target
  induction target with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hnm, hsend⟩ := hHb s s n
    have hm_clk : k ≤ ((T.state m).nodes s).clk :=
      Nat.le_trans hn (reachableFrom_clk_mono (trace_reachableFrom T hnm) s)
    refine ⟨m + 1, ?_⟩
    have hstep := T.valid m
    rw [hsend] at hstep
    generalize T.state (m + 1) = next at hstep ⊢
    cases hstep with
    | send _ =>
      simp [applySend]
      omega

lemma eventually_passed {P : Type*} [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff)
    (hHb : RecurringHeartbeats T) (hFifo : ReliableFIFO T)
    (s r : P) :
    ∃ n : Nat, ((T.state n).nodes r).passed s = true := by
  obtain ⟨n₁, hn₁⟩ := eventually_clk_ge T hHb s (cut + 1)
  obtain ⟨k, hnk, hsend⟩ := hHb s r n₁
  have hk_clk : cut + 1 ≤ ((T.state k).nodes s).clk :=
    Nat.le_trans hn₁ (reachableFrom_clk_mono (trace_reachableFrom T hnk) s)
  obtain ⟨m, _, rest, hrecv, hqm⟩ := send_eventually_delivered T hFifo hsend
  refine ⟨m + 1, ?_⟩
  have hcut : ((T.state m).nodes r).cutoff = cut := by
    have hEq := reachableFrom_cutoff_eq (trace_reachableFrom T (Nat.zero_le m)) r
    rw [hEq, hInit]
    exact hAgree r
  have hstep := T.valid m
  rw [hrecv] at hstep
  generalize T.state (m + 1) = next at hstep ⊢
  cases hstep with
  | @recv _ _ pkt' rest' hq' =>
    rw [hqm] at hq'
    injection hq' with hpkt _
    rw [← hpkt]
    have hlt : ((T.state m).nodes r).cutoff < ((T.state k).nodes s).clk + 1 := by omega
    simp [applyRecv, hlt]

lemma eventually_node_reports {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff)
    (hTrig : EventuallyTriggered T)
    (hHb : RecurringHeartbeats T)
    (hFifo : ReliableFIFO T)
    (hFair : FairReport T)
    (p : P) :
    ∃ n : Nat, ∃ rep : Report, ((T.state n).nodes p).report = some rep := by
  obtain ⟨nAw, hnAw⟩ := eventually_all_awake T hTrig hHb hFifo p
  obtain ⟨nClk, hnClk⟩ := eventually_clk_ge T hHb p (cut + 1)
  obtain ⟨nPass, hnPass⟩ :=
    exists_uniform_time_finset (Finset.univ : Finset P)
      (fun s n => ((T.state n).nodes p).passed s = true)
      (fun s _ _ hle hp => reachableFrom_passed_mono (trace_reachableFrom T hle) hp)
      (fun s _ => eventually_passed T hAgree hInit hHb hFifo s p)
  let nReady := max nAw (max nClk nPass)
  have hReady : ∀ m ≥ nReady,
      ((T.state m).nodes p).awake = true ∧
      ((T.state m).nodes p).cutoff < ((T.state m).nodes p).clk ∧
      (∀ s : P, ((T.state m).nodes p).passed s = true) := by
    intro m hm
    have hcut : ((T.state m).nodes p).cutoff = cut := by
      have hEq := reachableFrom_cutoff_eq (trace_reachableFrom T (Nat.zero_le m)) p
      rw [hEq, hInit]
      exact hAgree p
    have haw : ((T.state m).nodes p).awake = true :=
      reachableFrom_awake_mono (trace_reachableFrom T (by omega)) hnAw
    have hclk : cut + 1 ≤ ((T.state m).nodes p).clk :=
      Nat.le_trans hnClk (reachableFrom_clk_mono (trace_reachableFrom T (by omega)) p)
    have hpass : ∀ s : P, ((T.state m).nodes p).passed s = true := fun s =>
      reachableFrom_passed_mono (trace_reachableFrom T (by omega)) (hnPass s (Finset.mem_univ s))
    exact ⟨haw, by omega, hpass⟩
  by_contra hNoRep
  have hNone : ∀ m : Nat, ((T.state m).nodes p).report = none := by
    intro m
    cases hr : ((T.state m).nodes p).report with
    | none => rfl
    | some rep => exact False.elim (hNoRep ⟨m, rep, hr⟩)
  have hEnabled : ∀ m ≥ nReady, localReportGuard ((T.state m).nodes p) := by
    intro m hm
    obtain ⟨haw, hclk, hpass⟩ := hReady m hm
    exact ⟨haw, hclk, hpass, hNone m⟩
  obtain ⟨m, _, hrepAct⟩ := hFair p nReady hEnabled
  have hstep := T.valid m
  rw [hrepAct] at hstep
  have hSome : ((T.state (m + 1)).nodes p).report =
      some (localReportValue ((T.state m).nodes p)) := by
    generalize T.state (m + 1) = next at hstep ⊢
    cases hstep with
    | report _ => simp [applyReport]
  rw [hNone (m + 1)] at hSome
  cases hSome

/-- Eventual all-node audit completion: derived from at least one local trigger,
    recurring zero heartbeats, weak FIFO head delivery, and fair report execution. -/
theorem eventually_all_report {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff)
    (hTrig : EventuallyTriggered T)
    (hHb : RecurringHeartbeats T)
    (hFifo : ReliableFIFO T)
    (hFair : FairReport T) :
    ∃ N : Nat, ∃ reps : P → Report,
      ∀ p : P, ((T.state N).nodes p).report = some (reps p) := by
  obtain ⟨N, hN⟩ :=
    exists_uniform_time_finset (Finset.univ : Finset P)
      (fun p n => ∃ rep : Report, ((T.state n).nodes p).report = some rep)
      (fun p _ _ hle ⟨rep, hrep⟩ =>
        ⟨rep, reachableFrom_report_persist (trace_reachableFrom T hle) hrep⟩)
      (fun p _ => eventually_node_reports T hAgree hInit hTrig hHb hFifo hFair p)
  choose reps hreps using fun p => hN p (Finset.mem_univ p)
  exact ⟨N, reps, hreps⟩

/-- Combined end-to-end liveness + safety theorem: eventually every node reports,
    every individual component matches its cutoff balance and crossing transfers,
    and the global reported total equals initial assets. -/
theorem eventually_all_report_with_audit_total {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initBal cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut)
    (hInit : T.state 0 = init initBal cutoff)
    (hTrig : EventuallyTriggered T)
    (hHb : RecurringHeartbeats T)
    (hFifo : ReliableFIFO T)
    (hFair : FairReport T) :
    ∃ N : Nat, ∃ reps : P → Report,
      (∀ p : P, ((T.state N).nodes p).report = some (reps p)) ∧
      (∀ p : P, (reps p).cutBalance = ((T.state N).nodes p).cutBal ∧
                (reps p).inTransit = ((T.state N).nodes p).crossTotal) ∧
      (∑ p : P, (reps p).total) = ∑ p : P, initBal p := by
  obtain ⟨N, reps, hreps⟩ :=
    eventually_all_report T hAgree hInit hTrig hHb hFifo hFair
  have hAudit := audit_total hAgree (trace_reachable T hInit N) hreps
  exact ⟨N, reps, hreps, hAudit.1, hAudit.2⟩

/-- The external observation at a report step, including its locally computed value. -/
def outputAt {P : Type*} [DecidableEq P] (T : Trace P) (n : Nat) : Option (P × Report) :=
  match T.action n with
  | .report p => some (p, localReportValue ((T.state n).nodes p))
  | _ => none

private theorem first_report_step {P : Type*} [DecidableEq P]
    {st st' : AuditState P} {act : Action P} (h : Step st act st')
    {p : P} {rep : Report} (hn : (st.nodes p).report = none)
    (hs : (st'.nodes p).report = some rep) :
    act = .report p ∧ localReportValue (st.nodes p) = rep := by
  cases h with
  | @send s _ _ _ =>
    by_cases hp : p = s
    · subst p; simp [applySend, hn] at hs
    · simp [applySend, hp, hn] at hs
  | @recv _ r _ _ _ =>
    by_cases hp : p = r
    · subst p; simp [applyRecv, hn] at hs
    · simp [applyRecv, hp, hn] at hs
  | @trigger q =>
    by_cases hp : p = q
    · subst p; simp [applyTrigger, hn] at hs
    · simp [applyTrigger, hp, hn] at hs
  | @report q _ =>
    by_cases hp : p = q
    · subst q
      exact ⟨rfl, by simpa [applyReport] using hs⟩
    · simp [applyReport, hp, hn] at hs

private theorem report_after_event {P : Type*} [DecidableEq P]
    (T : Trace P) {k : Nat} {p : P} (ha : T.action k = .report p) :
    ((T.state k).nodes p).report = none ∧
      ((T.state (k + 1)).nodes p).report = some (localReportValue ((T.state k).nodes p)) := by
  have step := T.valid k
  rw [ha] at step
  generalize T.state (k + 1) = next at step ⊢
  cases step with
  | report hg => exact ⟨hg.2.2.2, by simp [applyReport]⟩

/-- Every stored result in an initialized execution comes from a visible report. -/
theorem report_has_output {P : Type*} [DecidableEq P] (T : Trace P)
    {initial cutoff : P → Nat} (hInit : T.state 0 = init initial cutoff)
    {p : P} {report : Report} (n : Nat)
    (h : ((T.state n).nodes p).report = some report) :
    ∃ k < n, outputAt T k = some (p, report) := by
  induction n with
  | zero => simp [hInit, init] at h
  | succ n ih =>
    cases he : ((T.state n).nodes p).report with
    | none =>
      obtain ⟨ha, hv⟩ := first_report_step (T.valid n) he h
      exact ⟨n, Nat.lt_succ_self n, by simp [outputAt, ha, hv]⟩
    | some old =>
      have hp := step_report_persist (T.valid n) he
      have hm : old = report := Option.some.inj (hp.symm.trans h)
      subst old
      obtain ⟨k, hk, hv⟩ := ih he
      exact ⟨k, Nat.lt_trans hk (Nat.lt_succ_self n), hv⟩

/-- No execution can emit a second report at the same process. -/
theorem output_at_most_once {P : Type*} [DecidableEq P] (T : Trace P)
    {i j : Nat} {p : P} {x y : Report}
    (hx : outputAt T i = some (p, x)) (hy : outputAt T j = some (p, y)) :
    i = j := by
  have label (k : Nat) (v : Report)
      (h : outputAt T k = some (p, v)) : T.action k = .report p := by
    cases ha : T.action k with
    | send | recv | trigger => simp [outputAt, ha] at h
    | report q =>
      have hpair : q = p ∧ localReportValue ((T.state k).nodes q) = v := by
        simpa [outputAt, ha] using h
      simp [hpair.1]
  have noLater (i j : Nat) (hij : i < j)
      (hi : T.action i = .report p) (hj : T.action j = .report p) : False := by
    have h := reachableFrom_report_persist
      (trace_reachableFrom T (Nat.succ_le_of_lt hij)) (report_after_event T hi).2
    rw [(report_after_event T hj).1] at h
    cases h
  rcases lt_trichotomy i j with hij | hij | hji
  · exact (noLater i j hij (label i x hx) (label j y hy)).elim
  · exact hij
  · exact (noLater j i hji (label j y hy) (label i x hx)).elim

/-- A triggered fair audit emits one visible result per process by a finite execution
    position, and the sum of those results is the initial total. -/
theorem eventually_observable_audit {P : Type*} [Fintype P] [DecidableEq P]
    (T : Trace P) {initial cutoff : P → Nat} {cut : Nat}
    (hAgree : CutoffAgreed cutoff cut) (hInit : T.state 0 = init initial cutoff)
    (hTrig : EventuallyTriggered T) (hHb : RecurringHeartbeats T)
    (hFifo : ReliableFIFO T) (hFair : FairReport T) :
    ∃ N : Nat, ∃ report : P → Report,
      (∀ p, ∃ k < N, outputAt T k = some (p, report p)) ∧
      (∑ p : P, (report p).total) = ∑ p : P, initial p := by
  obtain ⟨N, report, hr, _, ht⟩ :=
    eventually_all_report_with_audit_total T hAgree hInit hTrig hHb hFifo hFair
  exact ⟨N, report, fun p => report_has_output T hInit N (hr p), ht⟩

end Progress

/-! ## Top-Level Re-Exports in `DistributedAlgorithms.LogicalTime.Banking` -/

export Conservation (audit_total reachable_physical_conservation
  reachableFrom_report_components_persist)
export Progress (eventually_all_report eventually_all_report_with_audit_total
  trace_report_components_correct_and_frozen)

end DistributedAlgorithms.LogicalTime.Banking
