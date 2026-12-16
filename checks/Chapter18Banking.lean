import DistributedAlgorithms.IOA.AsyncBanking

namespace DistributedAlgorithms.LogicalTime.Banking

open Helpers

/-! ## Concrete Two-Process Positive Example and Negative Controls -/

namespace Examples

open Model Conservation

inductive BankNode where
  | alice
  | bob
  deriving DecidableEq, Repr

instance : Fintype BankNode where
  elems := {BankNode.alice, BankNode.bob}
  complete := by
    intro x
    cases x <;> simp

lemma sum_bankNode (f : BankNode → Nat) :
    (∑ p : BankNode, f p) = f .alice + f .bob := by
  show (∑ p ∈ ({BankNode.alice, BankNode.bob} : Finset BankNode), f p) = f .alice + f .bob
  exact Finset.sum_pair (by decide)

def exInitBal : BankNode → Nat
  | .alice => 100
  | .bob => 50

def exCutoff : BankNode → Nat := fun _ => 1

lemma exCutoff_agreed : CutoffAgreed exCutoff 1 := fun _ => rfl

/-!
### Positive Two-Process Execution (`cut = 1`, initial total `150`)

- `s0`: Initial state (`alice = 100`, `bob = 50`, all clocks `0`).
- `s1`: `alice → bob` sends `30` at `ts = 1 ≤ 1` (pre-cut send; `30` in transit at cutoff).
- `s2`: `bob → alice` sends `10` at `ts = 1 ≤ 1` (pre-cut send; `10` in transit at cutoff).
- `s3`: `bob` receives `30` at `t = 2 > 1` (crossing transfer: `bob.crossTotal = 30`).
- `s4`: `alice` receives `10` at `t = 2 > 1` (crossing transfer: `alice.crossTotal = 10`).
- `s5`: **Late trigger** at `alice` (`trigger .alice`) when BOTH clocks are already `2 > 1`.
- `s6`: Post-cut money transfer `alice → bob` of `25` at `ts = 3 > 1` (`wake = true`).
- `s7`: `bob` receives `25` at `t = 4 > 1` (neither `cutBal` nor `crossTotal` changes; `bob` wakes).
- `s8 .. s15`: Explicit `> cut` zero-valued heartbeats sent and delivered on all four
  incoming channels `(alice, bob)`, `(alice, alice)`, `(bob, alice)`, `(bob, bob)`.
- `s16`: Once-only `report .alice` yields `{ cutBalance := 70, inTransit := 10 }` (total `80`).
- `s17`: Once-only `report .bob` yields `{ cutBalance := 40, inTransit := 30 }` (total `70`).
-/

def s0 : AuditState BankNode := init exInitBal exCutoff
def s1 : AuditState BankNode := applySend s0 .alice .bob 30
def s2 : AuditState BankNode := applySend s1 .bob .alice 10
def s3 : AuditState BankNode := applyRecv s2 .alice .bob ⟨30, 1, false⟩ []
def s4 : AuditState BankNode := applyRecv s3 .bob .alice ⟨10, 1, false⟩ []
def s5 : AuditState BankNode := applyTrigger s4 .alice
def s6 : AuditState BankNode := applySend s5 .alice .bob 25
def s7 : AuditState BankNode := applyRecv s6 .alice .bob ⟨25, 3, true⟩ []
def s8 : AuditState BankNode := applySend s7 .alice .bob 0
def s9 : AuditState BankNode := applyRecv s8 .alice .bob ⟨0, 4, true⟩ []
def s10 : AuditState BankNode := applySend s9 .alice .alice 0
def s11 : AuditState BankNode := applyRecv s10 .alice .alice ⟨0, 5, true⟩ []
def s12 : AuditState BankNode := applySend s11 .bob .alice 0
def s13 : AuditState BankNode := applyRecv s12 .bob .alice ⟨0, 6, true⟩ []
def s14 : AuditState BankNode := applySend s13 .bob .bob 0
def s15 : AuditState BankNode := applyRecv s14 .bob .bob ⟨0, 7, true⟩ []
def s16 : AuditState BankNode := applyReport s15 .alice
def s17 : AuditState BankNode := applyReport s16 .bob

theorem example_late_trigger_after_cutoff :
    1 < (s4.nodes .alice).clk ∧ 1 < (s4.nodes .bob).clk ∧
    (s4.nodes .alice).awake = false ∧ (s5.nodes .alice).awake = true := by
  decide

theorem example_reachable_s17 : Reachable exInitBal exCutoff s17 := by
  have r0 : Reachable exInitBal exCutoff s0 := ReachableFrom.refl
  have r1 : Reachable exInitBal exCutoff s1 :=
    ReachableFrom.step r0 (Step.send (by decide))
  have r2 : Reachable exInitBal exCutoff s2 :=
    ReachableFrom.step r1 (Step.send (by decide))
  have r3 : Reachable exInitBal exCutoff s3 :=
    ReachableFrom.step r2 (Step.recv rfl)
  have r4 : Reachable exInitBal exCutoff s4 :=
    ReachableFrom.step r3 (Step.recv rfl)
  have r5 : Reachable exInitBal exCutoff s5 :=
    ReachableFrom.step r4 Step.trigger
  have r6 : Reachable exInitBal exCutoff s6 :=
    ReachableFrom.step r5 (Step.send (by decide))
  have r7 : Reachable exInitBal exCutoff s7 :=
    ReachableFrom.step r6 (Step.recv rfl)
  have r8 : Reachable exInitBal exCutoff s8 :=
    ReachableFrom.step r7 (Step.send (by decide))
  have r9 : Reachable exInitBal exCutoff s9 :=
    ReachableFrom.step r8 (Step.recv rfl)
  have r10 : Reachable exInitBal exCutoff s10 :=
    ReachableFrom.step r9 (Step.send (by decide))
  have r11 : Reachable exInitBal exCutoff s11 :=
    ReachableFrom.step r10 (Step.recv rfl)
  have r12 : Reachable exInitBal exCutoff s12 :=
    ReachableFrom.step r11 (Step.send (by decide))
  have r13 : Reachable exInitBal exCutoff s13 :=
    ReachableFrom.step r12 (Step.recv rfl)
  have r14 : Reachable exInitBal exCutoff s14 :=
    ReachableFrom.step r13 (Step.send (by decide))
  have r15 : Reachable exInitBal exCutoff s15 :=
    ReachableFrom.step r14 (Step.recv rfl)
  have r16 : Reachable exInitBal exCutoff s16 :=
    ReachableFrom.step r15
      (Step.report ⟨by decide, by decide, fun s => by cases s <;> decide, by decide⟩)
  exact ReachableFrom.step r16
    (Step.report ⟨by decide, by decide, fun s => by cases s <;> decide, by decide⟩)

def exReports : BankNode → Report
  | .alice => { cutBalance := 70, inTransit := 10 }
  | .bob => { cutBalance := 40, inTransit := 30 }

theorem example_reports_and_total :
    (∀ p : BankNode, (s17.nodes p).report = some (exReports p)) ∧
    (∑ p : BankNode, (exReports p).total) = ∑ p : BankNode, exInitBal p ∧
    (s17.nodes .alice).bal = 55 ∧ (s17.nodes .bob).bal = 95 := by
  have hAll : ∀ p : BankNode, (s17.nodes p).report = some (exReports p) := by
    intro p; cases p <;> rfl
  have hTot := (audit_total exCutoff_agreed example_reachable_s17 hAll).2
  exact ⟨hAll, hTot, rfl, rfl⟩

/-! ### Negative Controls -/

/-- Control 1a (universal): reporting is rejected if local clock has not passed cutoff. -/
theorem control_reject_early_report_clock {P : Type*} [DecidableEq P]
    {st : AuditState P} {p : P} (hclk : (st.nodes p).clk ≤ (st.nodes p).cutoff) :
    ¬ ∃ st', Step st (Action.report p) st' := by
  intro ⟨st', hstep⟩
  cases hstep with
  | report hguard =>
    have := hguard.2.1
    omega

/-- Control 1b (universal): reporting is rejected if any incoming channel has not passed cutoff. -/
theorem control_reject_early_report_channel {P : Type*} [DecidableEq P]
    {st : AuditState P} {p s : P} (hnot : (st.nodes p).passed s = false) :
    ¬ ∃ st', Step st (Action.report p) st' := by
  intro ⟨st', hstep⟩
  cases hstep with
  | report hguard =>
    have := hguard.2.2.1 s
    rw [hnot] at this
    cases this

/-- Control 1c (universal): reporting is rejected if the node has not been woken. -/
theorem control_reject_early_report_not_awake {P : Type*} [DecidableEq P]
    {st : AuditState P} {p : P} (hnot : (st.nodes p).awake = false) :
    ¬ ∃ st', Step st (Action.report p) st' := by
  intro ⟨st', hstep⟩
  cases hstep with
  | report hguard =>
    have := hguard.1
    rw [hnot] at this
    cases this

/-- Control 1d (concrete): at `s12`, `alice` is awake with `clk > cut` and `passed .alice = true`,
    but `passed .bob = false`, so reporting early at `alice` is rejected. -/
theorem control_concrete_reject_early_report_s12 :
    (s12.nodes .alice).awake = true ∧
    (s12.nodes .alice).cutoff < (s12.nodes .alice).clk ∧
    (s12.nodes .alice).passed .bob = false ∧
    ¬ ∃ st', Step s12 (Action.report .alice) st' := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact control_reject_early_report_channel (s := .bob) (by decide)

/-- Control 2 (universal + concrete): reporting is once-only; duplicate reports are rejected. -/
theorem control_reject_duplicate_report {P : Type*} [DecidableEq P]
    {st : AuditState P} {p : P} {rep : Report} (hrep : (st.nodes p).report = some rep) :
    ¬ ∃ st', Step st (Action.report p) st' := by
  intro ⟨st', hstep⟩
  cases hstep with
  | report hguard =>
    rw [hguard.2.2.2] at hrep
    cases hrep

theorem control_concrete_reject_duplicate_report_s17 :
    ¬ ∃ st', Step s17 (Action.report .alice) st' :=
  control_reject_duplicate_report (rep := exReports .alice) rfl

/-- Control 3 (universal + concrete): receiving a post-cut (`pkt.ts > cutoff`) packet
    never modifies `cutBal` or `crossTotal` (no late-packet double-counting). -/
theorem control_no_late_packet_double_counting {P : Type*} [DecidableEq P]
    {st : AuditState P} {s r : P} {pkt : Packet} {rest : List Packet}
    (hgt : (st.nodes r).cutoff < pkt.ts) :
    ((applyRecv st s r pkt rest).nodes r).cutBal = (st.nodes r).cutBal ∧
    ((applyRecv st s r pkt rest).nodes r).crossTotal = (st.nodes r).crossTotal := by
  have h1 : ¬ max (st.nodes r).clk pkt.ts + 1 ≤ (st.nodes r).cutoff := by omega
  have h2 : ¬ pkt.ts ≤ (st.nodes r).cutoff := by omega
  simp [applyRecv, h1, h2]

theorem control_concrete_post_cut_transfer_not_double_counted :
    (s7.nodes .bob).bal = 95 ∧
    (s7.nodes .bob).cutBal = (s6.nodes .bob).cutBal ∧
    (s7.nodes .bob).crossTotal = (s6.nodes .bob).crossTotal := by
  decide

/-- Control 4 (universal + concrete): receiving a packet at *exactly* the cutoff
    (`t = cutoff`) credits `cutBal` and does NOT increment `crossTotal`. -/
theorem control_receive_at_cut_belongs_to_cut {P : Type*} [DecidableEq P]
    {st : AuditState P} {s r : P} {pkt : Packet} {rest : List Packet}
    (hat : max (st.nodes r).clk pkt.ts + 1 = (st.nodes r).cutoff) :
    ((applyRecv st s r pkt rest).nodes r).cutBal = (st.nodes r).cutBal + pkt.amt ∧
    ((applyRecv st s r pkt rest).nodes r).crossTotal = (st.nodes r).crossTotal := by
  have hle : max (st.nodes r).clk pkt.ts + 1 ≤ (st.nodes r).cutoff := by omega
  have hnotlt : ¬ (st.nodes r).cutoff < max (st.nodes r).clk pkt.ts + 1 := by omega
  simp [applyRecv, hle, hnotlt]

def atCut0 : AuditState BankNode := init exInitBal (fun _ => 2)
def atCut1 : AuditState BankNode := applySend atCut0 .alice .bob 30
def atCut2 : AuditState BankNode := applyRecv atCut1 .alice .bob ⟨30, 1, false⟩ []

theorem control_concrete_receive_at_cut :
    (atCut2.nodes .bob).clk = 2 ∧
    (atCut2.nodes .bob).cutBal = 80 ∧
    (atCut2.nodes .bob).crossTotal = 0 ∧
    ¬ ∃ st', Step atCut2 (Action.report .bob) st' := by
  refine ⟨rfl, rfl, rfl, ?_⟩
  exact control_reject_early_report_clock (by decide)

/-- Control 5 (universal + concrete): unfunded transfers (`bal < amt`) are rejected. -/
theorem control_reject_unfunded_transfer {P : Type*} [DecidableEq P]
    {st : AuditState P} {s r : P} {amt : Nat} (hunf : (st.nodes s).bal < amt) :
    ¬ ∃ st', Step st (Action.send s r amt) st' := by
  intro ⟨st', hstep⟩
  cases hstep with
  | send hbal => omega

theorem control_concrete_reject_unfunded_transfer :
    ¬ ∃ st', Step s0 (Action.send .alice .bob 101) st' :=
  control_reject_unfunded_transfer (by decide)

end Examples

namespace FairWitness

open Model Progress

private def soloInit : AuditState Unit := init (fun _ => 7) (fun _ => 0)
private def soloAwake : AuditState Unit := applyTrigger soloInit ()
private def soloSent : AuditState Unit := applySend soloAwake () () 0
private def soloDelivered : AuditState Unit := applyRecv soloSent () () ⟨0, 1, true⟩ []
private def soloReported : AuditState Unit := applyReport soloDelivered ()

private def heartbeat (st : AuditState Unit) : Packet :=
  ⟨0, (st.nodes ()).clk + 1, (st.nodes ()).awake⟩

private def roundStart : Nat → AuditState Unit
  | 0 => soloReported
  | k + 1 =>
    let st := roundStart k
    applyRecv (applySend st () () 0) () () (heartbeat st) []

private theorem round_empty (k : Nat) : (roundStart k).q () () = [] := by
  cases k with
  | zero => rfl
  | succ k => simp [roundStart, applyRecv, updateEdge_self]

private def soloState : Nat → AuditState Unit
  | 0 => soloInit
  | 1 => soloAwake
  | 2 => soloSent
  | 3 => soloDelivered
  | k + 4 =>
    if k % 2 = 0 then roundStart (k / 2) else applySend (roundStart (k / 2)) () () 0

private def soloAction : Nat → Action Unit
  | 0 => .trigger ()
  | 1 => .send () () 0
  | 2 => .recv () ()
  | 3 => .report ()
  | k + 4 => if k % 2 = 0 then .send () () 0 else .recv () ()

private theorem solo_tail_even (k : Nat) : soloAction (2 * k + 4) = .send () () 0 := by
  simp [soloAction]

private theorem solo_tail_odd (k : Nat) : soloAction (2 * k + 1 + 4) = .recv () () := by
  simp [soloAction]

private theorem solo_state_even (k : Nat) : soloState (2 * k + 4) = roundStart k := by
  have hd : (2 * k) / 2 = k := by omega
  simp [soloState, hd]

private theorem solo_state_odd (k : Nat) :
    soloState (2 * k + 1 + 4) = applySend (roundStart k) () () 0 := by
  have hd : (2 * k + 1) / 2 = k := by omega
  simp [soloState, hd]

private theorem solo_step (k : Nat) : Step (soloState k) (soloAction k) (soloState (k + 1)) := by
  match k with
  | 0 => exact Step.trigger
  | 1 => exact Step.send (Nat.zero_le _)
  | 2 => exact Step.recv rfl
  | 3 =>
    exact Step.report ⟨rfl, by decide, fun u => by cases u; rfl, rfl⟩
  | n + 4 =>
    have h : ∃ m, n = 2 * m ∨ n = 2 * m + 1 :=
      ⟨n / 2, by omega⟩
    obtain ⟨m, he | ho⟩ := h
    · rw [he, solo_tail_even, solo_state_even,
        show 2 * m + 4 + 1 = 2 * m + 1 + 4 by omega, solo_state_odd]
      exact Step.send (Nat.zero_le _)
    · rw [ho, solo_tail_odd, solo_state_odd,
        show 2 * m + 1 + 4 + 1 = 2 * (m + 1) + 4 by omega, solo_state_even]
      exact Step.recv (by simp [applySend, heartbeat, updateEdge_self, round_empty])

def soloTrace : Trace Unit := ⟨soloState, soloAction, solo_step⟩

theorem singleton_fair_audit :
    soloTrace.state 0 = init (fun _ => 7) (fun _ => 0) ∧
    EventuallyTriggered soloTrace ∧ RecurringHeartbeats soloTrace ∧
    ReliableFIFO soloTrace ∧ FairReport soloTrace ∧
    outputAt soloTrace 3 = some ((), ⟨7, 0⟩) := by
  refine ⟨rfl, ⟨(), 0, rfl⟩, ?_, ?_, ?_, rfl⟩
  · rintro ⟨⟩ ⟨⟩ n
    exact ⟨2 * n + 4, by omega, solo_tail_even n⟩
  · rintro ⟨⟩ ⟨⟩ n _
    exact ⟨2 * n + 1 + 4, by omega, solo_tail_odd n⟩
  · rintro ⟨⟩ n enabled
    have start : ((soloTrace.state 4).nodes ()).report = some ⟨7, 0⟩ := rfl
    have later := reachableFrom_report_persist
      (trace_reachableFrom soloTrace (show 4 ≤ n + 4 by omega)) start
    have never := (enabled (n + 4) (by omega)).2.2.2
    rw [later] at never
    cases never

end FairWitness

end DistributedAlgorithms.LogicalTime.Banking

/-! ## Kernel dependency checks -/

#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.updateEdge_self
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.updateEdge_ne
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.sum_update_proj
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.sum_updateEdge_proj
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.pairwise_append_singleton
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.exists_least_ge
#print axioms DistributedAlgorithms.LogicalTime.Banking.Helpers.exists_uniform_time_finset
#print axioms DistributedAlgorithms.LogicalTime.Banking.Base.totalMoney_init
#print axioms DistributedAlgorithms.LogicalTime.Banking.Base.step_preserves_totalMoney
#print axioms DistributedAlgorithms.LogicalTime.Banking.Base.reachable_preserves_totalMoney
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_cutoff_eq
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_clk_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_send_clk_strict
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_recv_clk_strict_local
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_recv_clk_strict_send
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_awake_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_passed_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.step_report_persist
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.reachableFrom_cutoff_eq
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.reachableFrom_clk_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.reachableFrom_awake_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.reachableFrom_passed_mono
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.reachableFrom_report_persist
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.project_init
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.project_applySend
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.project_applyRecv
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.project_applyTrigger
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.project_applyReport
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.noninterference_step
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.noninterference_reachable
#print axioms DistributedAlgorithms.LogicalTime.Banking.Model.noninterference_unblocked_base_step
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.physicalTotal_eq_base
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.queueEligibleSum_eq_zero
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.reachable_physical_conservation
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.init_invariant
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_balCutAgree
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_queueUpper
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_queueSorted
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_passedClosed
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_cutBal_frozen
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_crossTotal_frozen
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_reportValid
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_auditPotential
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.step_preserves_invariant
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.reachableFrom_preserves_invariant
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.reachable_invariant
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.reachableFrom_report_components_persist
#print axioms DistributedAlgorithms.LogicalTime.Banking.Conservation.audit_total
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.trace_reachableFrom
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.trace_reachable
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.trace_cutBal_history
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.trace_crossTotal_history
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.trace_report_components_correct_and_frozen
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.queue_prefix_preserved_until_recv
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_delivered
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.send_eventually_delivered
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_all_awake
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_clk_ge
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_passed
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_node_reports
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_all_report
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_all_report_with_audit_total
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.report_has_output
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.output_at_most_once
#print axioms DistributedAlgorithms.LogicalTime.Banking.Progress.eventually_observable_audit
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.sum_bankNode
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.exCutoff_agreed
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.example_late_trigger_after_cutoff
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.example_reachable_s17
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.example_reports_and_total
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_reject_early_report_clock
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_reject_early_report_channel
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_reject_early_report_not_awake
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_concrete_reject_early_report_s12
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_reject_duplicate_report
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_concrete_reject_duplicate_report_s17
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_no_late_packet_double_counting
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_concrete_post_cut_transfer_not_double_counted
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_receive_at_cut_belongs_to_cut
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_concrete_receive_at_cut
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_reject_unfunded_transfer
#print axioms DistributedAlgorithms.LogicalTime.Banking.Examples.control_concrete_reject_unfunded_transfer
#print axioms DistributedAlgorithms.LogicalTime.Banking.FairWitness.singleton_fair_audit
