import DistributedAlgorithms.IOA.AsyncGHSOutboxOrigin
import Mathlib.Order.WithBot

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- None is the empty candidate, compared as infinity. -/
def candidateWeight : Option Nat → WithTop Nat
  | none => ⊤
  | some w => w

theorem improves_iff_lt (a b : Option Nat) :
    improves a b = true ↔ candidateWeight a < candidateWeight b := by
  cases a <;> cases b <;> simp [improves, candidateWeight]

theorem update_best_minimum (s : State Port) (p : Port) (incoming : Option Nat) :
    candidateWeight (updateBest s p incoming).bestWeight =
      min (candidateWeight s.bestWeight) (candidateWeight incoming) := by
  unfold updateBest
  split
  · rename_i better
    exact (min_eq_right ((improves_iff_lt ..).mp better).le).symm
  · rename_i notBetter
    exact (min_eq_left (le_of_not_gt (fun less => notBetter ((improves_iff_lt ..).mpr less)))).symm

theorem update_best_keeps_hop_on_tie (s : State Port) (p : Port) (incoming : Option Nat)
    (tie : candidateWeight s.bestWeight = candidateWeight incoming) :
    (updateBest s p incoming).bestHop = s.bestHop := by
  have noBetter : ¬ improves incoming s.bestWeight = true := by
    rw [improves_iff_lt, tie]
    exact lt_irrefl _
  simp [updateBest, noBetter]

private theorem relay_keeps_candidate (s : State Port) :
    (relayReport s).bestWeight = s.bestWeight := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

private theorem relay_keeps_testing (s : State Port) :
    (relayReport s).testing = s.testing := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

private theorem relay_keeps_report_count (s : State Port) :
    (relayReport s).reportsDue = s.reportsDue := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

private theorem update_best_keeps_testing (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).testing = s.testing := by
  unfold updateBest
  split <;> rfl

private theorem update_best_keeps_report_count (s : State Port) (p : Port) (w : Option Nat) :
    (updateBest s p w).reportsDue = s.reportsDue := by
  unfold updateBest
  split <;> rfl

variable [DecidableEq Node] [DecidableEq Port] {G : Links Node Port}

/-- Read the actual endpoint poststate at a service event in terms of its
particular inbox head. -/
theorem service_head_effect {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i t p m tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,m) :: tail) :
    t (.inl i) = dispatch (G.incident i) G.weight
      {r.stateAt n (.inl i) with inbox := tail} p m := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) :=
    (run n _ t event).2 (.inl i)
  have localMove : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
    simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
  obtain ⟨_, _, _, _, _, after⟩ := localMove
  unfold handle at after
  rw [head] at after
  exact after

/-- A serviced Accept clears the test slot and contributes the edge weight
to the process's existing minimum. The message provenance is separate. -/
theorem serviced_accept_minimum {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i t p tail}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.accept) :: tail) :
    (t (.inl i)).testing = none ∧
      candidateWeight (t (.inl i)).bestWeight =
        min (candidateWeight (r.stateAt n (.inl i)).bestWeight) (G.weight p : WithTop Nat) := by
  rw [service_head_effect run event head]
  refine ⟨by simp only [dispatch, relay_keeps_testing, update_best_keeps_testing], ?_⟩
  simp only [dispatch, relay_keeps_candidate]
  exact update_best_minimum _ p (some (G.weight p))

/-- The nonparent Report branch accumulates the reported candidate and
removes one pending report, with the model's natural-number subtraction. -/
theorem serviced_nonparent_report_minimum {r : Path (Config Node Port) (Action Node Port)}
    (run : r.Legal (network G)) {n i t p tail value}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.report value) :: tail)
    (nonparent : (r.stateAt n (.inl i)).parent ≠ some p) :
    (t (.inl i)).reportsDue = (r.stateAt n (.inl i)).reportsDue - 1 ∧
      candidateWeight (t (.inl i)).bestWeight =
        min (candidateWeight (r.stateAt n (.inl i)).bestWeight) (candidateWeight value) := by
  rw [service_head_effect run event head]
  simp [dispatch, receiveReport, nonparent, relay_keeps_report_count, update_best_keeps_report_count,
    relay_keeps_candidate, update_best_minimum]


end DistributedAlgorithms.GHS.Protocol

