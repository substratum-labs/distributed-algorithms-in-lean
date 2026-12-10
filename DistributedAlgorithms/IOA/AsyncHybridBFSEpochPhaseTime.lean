import DistributedAlgorithms.IOA.AsyncHybridBFSEpochClockGap
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochWindowCost
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedEventCount

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {width epoch : Nat}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

omit [DecidableEq Node] in
private theorem sum_block_send_ports
    (path : Path (Integrated.Config Node Edge) (Integrated.Act Node Edge)) (n : Nat) :
    (∑ e : Edge, Integrated.sentOn e (fun _ => true) path n) = PointToPoint.sendCount path n := by
  have single (d : Edge) : (∑ e : Edge, if d = e then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single d]
    · simp
    · intro e _ off
      simp [Ne.symm off]
    · simp
  induction n with
  | zero => simp [Integrated.sentOn,PointToPoint.sendCount,Word.count,Word.rank]
  | succ n ih =>
    simp only [Integrated.sentOn,PointToPoint.sendCount,Word.count,Word.rank,Finset.sum_add_distrib] at ih ⊢
    rw [ih]
    congr 1
    rcases Option.eq_none_or_eq_some (path.events.get? n) with absent | ⟨⟨a,t⟩,hit⟩
    · simp [absent]
    · cases a with
      | invoke _ x => exact x.elim
      | internal | respond | stop | receive => simp [hit]
      | send d f => simp [hit,single d]

variable [Fintype Node]

def roundEventBudget (nodes ports width : Nat) : Nat :=
  2 * nodes + 3 * roundSendBudget ports width + 1

/-- The bound counts actual event positions, including every local action
and receipt, before a phase's advance or finish decision. -/
theorem actual_phase_event_count_bound {first length : Nat} (run : r.IsExecution (network G root width))
    (noStops : NoStops r) (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base) :
    length ≤ 2 * Fintype.card Node + 3 * roundSendBudget (Fintype.card Edge) width := by
  obtain ⟨path,legal,nonstop,states,events⟩ := actual_phase_execution run noStops start window init
  have present (k : Nat) (inside : k < length) : (path.events.get? k).isSome := by
    obtain ⟨⟨a,t⟩,hit⟩ := Option.isSome_iff_exists.mp (window.present k inside)
    obtain ⟨label,mapped⟩ := actual_phase_action_maps run noStops start window inside hit
    rw [events]
    simp [inside,hit,phaseEvent,mapped]
  have transmissions := Integrated.total_physical_sends_bound legal nonstop oldWithin length
  rw [sum_block_send_ports] at transmissions
  exact (Integrated.present_block_event_count legal nonstop length present).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_left 3 transmissions) _)

variable [Countable Node] [Countable Edge]
variable {time : Nat → ℝ≥0} {bound : (tasks G root width).Task → Option Duration}

/-- A conservative bound on the elapsed time of an actual block window
for an admissible clock with uniformly bounded physical tasks. -/
theorem actual_phase_elapsed_bound {first length : Nat}
    (run : r.IsExecution (network G root width)) (noStops : NoStops r)
    (start : InBlock G root epoch old parents (r.stateAt first))
    (window : PhaseWindow r root epoch first length)
    (init : (Integrated.network G root (blockAt width epoch) old parents).initial
      (blockConfig epoch (r.stateAt first)))
    (oldWithin : ∀ i d, old i = some d → d ≤ (blockAt width epoch).base)
    (clock : r.Admissible (tasks G root width) bound time)
    {δ : ℝ≥0} (cap : ∀ c, ∃ b, bound c = some b ∧ b.val ≤ δ) :
    time (first+length) ≤ time first+
      ((2 * Fintype.card Node + 3 * roundSendBudget (Fintype.card Edge) width : Nat) : ℝ≥0)*δ := by
  have count := actual_phase_event_count_bound run noStops start window init oldWithin
  have elapsed := actual_window_time_bound run noStops clock cap first length window.present
  apply elapsed.trans
  gcongr


end DistributedAlgorithms.HybridBFS.Epochs

