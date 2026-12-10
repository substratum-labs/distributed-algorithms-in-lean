import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseClockBound
import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseLimit

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

omit [Countable Node] [Countable Edge] [Fintype Edge] in
private theorem same_phase_completion_unique (run : r.IsExecution (network G root))
    {a b h : Nat} {i : Node} (first : CompletedAt r i h a) (second : CompletedAt r i h b) : a = b := by
  have impossible {j k : Nat} (before : j < k)
      (earlier : CompletedAt r i h j) (later : CompletedAt r i h k) : False :=
    phase_complete_deactivates run earlier
      (active_between run earlier.1 later.1 (Nat.le_succ j) before)
  rcases lt_trichotomy a b with earlier | same | later
  · exact (impossible earlier first second).elim
  · exact same
  · exact (impossible later second first).elim

/-- Absolute budget after completing `phases` phases from initialization.
The first term counts packet-service intervals and the second counts local
phase-start and phase-completion budgets along each critical path. -/
noncomputable def phaseSeriesBudget (phases : Nat) (delta ell : ℝ≥0) : ℝ≥0 :=
  (phases : ℝ≥0) * ((phases : ℝ≥0)+1) * delta +
  (phases : ℝ≥0) * ((phases : ℝ≥0)+3) * ell / 2

theorem phaseSeriesBudget_succ (n : Nat) (delta ell : ℝ≥0) :
    phaseSeriesBudget (n+1) delta ell =
      phaseSeriesBudget n delta ell + ell + roundDuration n delta ell := by
  simp only [phaseSeriesBudget,roundDuration,Nat.cast_add,Nat.cast_one]
  ring

/-- Every actual root close of phase h has the cumulative deadline for
phases zero through h, including each actual root begin. -/
theorem root_completion_within_cumulative_budget
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell)
    {b h : Nat} (closed : CompletedAt r root h b) :
    time (b+1) ≤ phaseSeriesBudget (h+1) delta ell.val := by
  induction h generalizing b with
  | zero =>
    have initial : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    have ready : (node (r.stateAt 0) root).mode = .advance 0 := by simp [initial,start]
    obtain ⟨j,_,did,deadline⟩ :=
      root_advance_completes_by run live clock delivery beginCap completeCap ready
    have eq := same_phase_completion_unique run did closed
    subst j
    rw [phaseSeriesBudget_succ]
    simpa [clock.origin,phaseSeriesBudget] using deadline
  | succ h ih =>
    obtain ⟨a,earlier,ready⟩ := root_active_has_advance run closed.1
    obtain ⟨p,previous,old⟩ := root_advance_has_previous_completion run ready
    have previousDeadline := ih old
    rcases root_completion_outcome run old with finished | next
    · obtain ⟨_,t,hit,done⟩ := finished
      have firstDone : (node (r.stateAt (p+1)) root).mode = .done :=
        (congrArg (fun s => (node s root).mode) (Path.poststate hit)).trans done
      have impossible := done_persists run (previous.trans earlier) firstDone
      rw [closed.1] at impossible
      cases impossible
    · obtain ⟨j,_,did,deadline⟩ :=
        root_advance_completes_by run live clock delivery beginCap completeCap next.2
      have eq := same_phase_completion_unique run did closed
      subst j
      rw [phaseSeriesBudget_succ]
      exact deadline.trans (add_le_add (add_le_add previousDeadline le_rfl) le_rfl)

variable [Finite Node]

/-- In the explicit service-cap model, a fair finite layered BFS execution
reaches an actual certified root finish within the quadratic phase budget. -/
theorem layered_bfs_root_finish_time
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time)
    {delta : ℝ≥0} {ell : Duration}
    (delivery : PendingDeliveryCap G r time delta)
    (beginCap : bound (clockCommandTask G root root .begin) = some ell)
    (completeCap : ∀ i, bound (clockCommandTask G root i .complete) = some ell) :
    ∃ b H, RootFinishesAt r root b H ∧ IsEccentricity G root H ∧
      time (b+1) ≤ phaseSeriesBudget (H+1) delta ell.val := by
  obtain ⟨b,H,finish⟩ := root_eventually_finishes fair live
  refine ⟨b,H,finish,terminal_phase_is_eccentricity fair.1 live finish,?_⟩
  obtain ⟨active,t,hit,_⟩ := finish
  exact root_completion_within_cumulative_budget fair.1 live clock delivery beginCap completeCap
    ⟨active,t,hit⟩

omit [Finite Node] in
/-- The ideal-local-time specialization. If the same event clock admits
arbitrarily small positive begin and completion deadlines, the local
command term vanishes. This uses a fixed clock and a fixed wire-service cap. -/
theorem root_finish_time_of_negligible_local_commands
    (run : r.IsExecution (network G root)) (live : NoStops r)
    {delta : ℝ≥0} (delivery : PendingDeliveryCap G r time delta)
    (ideal : ∀ ell : Duration, ∃ limits : (tasks G root).Task → Option Duration,
      r.Admissible (tasks G root) limits time ∧
      limits (clockCommandTask G root root .begin) = some ell ∧
      ∀ i, limits (clockCommandTask G root i .complete) = some ell)
    {b H : Nat} (finish : RootFinishesAt r root b H) :
    time (b+1) ≤ (↑(H+1) : ℝ≥0) * ((↑(H+1) : ℝ≥0)+1) * delta := by
  let m : ℝ≥0 := (↑(H+1) : ℝ≥0)
  let base := m*(m+1)*delta
  let factor := m*(m+3)/2
  change time (b+1) ≤ base
  by_contra! large
  let gap := time (b+1)-base
  have positive : 0 < gap := tsub_pos_of_lt large
  have divisor : 0 < factor+1 := by positivity
  let ell : Duration := ⟨gap/(factor+1),div_pos positive divisor⟩
  obtain ⟨limits,clock,beginCap,completeCap⟩ := ideal ell
  have actual : CompletedAt r root H b := by
    obtain ⟨active,t,event,_⟩ := finish
    exact ⟨active,t,event⟩
  have due := root_completion_within_cumulative_budget run live clock delivery beginCap completeCap actual
  have expand : phaseSeriesBudget (H+1) delta ell.val = base+factor*ell.val := by
    simp only [phaseSeriesBudget,base,factor,m]
    ring
  rw [expand] at due
  have below : factor*ell.val < gap := by
    change factor*(gap/(factor+1)) < gap
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ divisor).mpr
    have more : factor < factor+1 := lt_add_one _
    simpa [mul_comm] using mul_lt_mul_of_pos_right more positive
  have sum : base+gap = time (b+1) := add_tsub_cancel_of_le large.le
  exact (not_lt_of_ge due) (sum ▸ add_lt_add_right below base)

end DistributedAlgorithms.LayeredBFS
