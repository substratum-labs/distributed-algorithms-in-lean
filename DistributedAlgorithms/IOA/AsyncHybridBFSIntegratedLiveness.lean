import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedQuiet
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedReportSnapshot
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedExhaustion

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def remainingControls (s : LocalState Edge) : Nat :=
  (if s.search.started then 0 else 1) +
    (if s.engagedVia.isSome then 1 else 0) +
    (if s.reported then 0 else 1)

private theorem local_control_spends {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (noCommunication : channelPort a = none)
    (live : ∀ j, a ≠ .stop j) :
    remainingControls t + 1 = remainingControls s := by
  cases a with
  | invoke _ x => exact x.elim
  | send | receive => contradiction
  | stop j => exact (live j rfl).elim
  | respond j u =>
    cases u
    obtain ⟨_,_,_,_,_,notReported,rfl⟩ := move
    simp [remainingControls,notReported]
  | internal j c =>
    cases c with
    | begin =>
      obtain ⟨_,_,_,notStarted,rfl⟩ := move
      simp [activate,remainingControls,DelayedSeed.activate,notStarted]
      omega
    | release =>
      obtain ⟨_,_,_,_,e,engagement,rfl⟩ := move
      simp [remainingControls,engagement]
      omega

variable [Fintype Node]

def controlMeasure (s : Config Node Edge) : Nat :=
  ∑ i, remainingControls (node s i)

theorem control_measure_drops {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) (noCommunication : channelPort a = none)
    (live : ∀ j, a ≠ .stop j) :
    controlMeasure t + 1 = controlMeasure s := by
  have owner := local_control_spends (actor_step move) noCommunication live
  have point (i : Node) : remainingControls (node s i) =
      remainingControls (node t i) + if i = actor G a then 1 else 0 := by
    by_cases here : i = actor G a
    · subst i
      simp [owner]
    · rw [other_endpoint move (Ne.symm here)]
      simp [here]
  have one : (∑ i : Node, if i = actor G a then (1 : Nat) else 0) = 1 := by
    rw [Finset.sum_eq_single (actor G a)]
    · simp
    · intro i _ other
      simp [other]
    · simp
  unfold controlMeasure
  rw [← one,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact (point i).symm

private theorem controls_exhaust_after_communication (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) {cut : Nat}
    (past : ∀ k ≥ cut, ∀ a t, r.events.get? k = some (a,t) → channelPort a = none) :
    ∃ k ≥ cut, r.events.get? k = none := by
  by_contra! never
  let measure := controlMeasure (r.stateAt cut)
  have falls (d : Nat) : controlMeasure (r.stateAt (cut+d)) + d = measure := by
    induction d with
    | zero => rfl
    | succ d ih =>
      cases hit : r.events.get? (cut+d) with
      | none => exact (never (cut+d) (by omega) hit).elim
      | some event =>
        obtain ⟨a,t⟩ := event
        have spends := control_measure_drops (run.2 _ _ _ hit) (past _ (by omega) _ _ hit)
          (fun j same => live (cut+d) j t (same ▸ hit))
        have post : r.stateAt (cut+(d+1)) = t := Path.poststate hit
        rw [post]
        omega
  have impossible := falls (measure+1)
  omega

variable [Fintype Edge]

/-- The initialized controller has a finite quiet suffix in any
stop-free execution, before imposing weak fairness. -/
theorem actual_controller_exhausts (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ cut, ∀ k ≥ cut, r.events.get? k = none := by
  obtain ⟨cut,noCommunication⟩ := actual_communication_exhausts run live oldWithin
  obtain ⟨k,_,firstEmpty⟩ := controls_exhaust_after_communication run live noCommunication
  exact ⟨k,fun j after => r.events.none_of_le firstEmpty after⟩

variable [Countable Node] [Countable Edge]

/-- Every fair stop-free block reaches a real root report. The proof
derives finite activity from actual message and command budgets, then
uses weak fairness to rule out an unfinished quiet suffix. -/
theorem fair_controller_reports (fair : r.IsFairExecution (tasks G root b old parents))
    (live : NoStops r) (oldWithin : ∀ i d, old i = some d → d ≤ b.base) :
    ∃ n t, r.events.get? n = some (.respond root (),t) := by
  obtain ⟨_,quiet⟩ := actual_controller_exhausts fair.1 live oldWithin
  obtain ⟨n,_,t,report⟩ := fair_quiet_has_report fair live quiet
  exact ⟨n,t,report⟩

/-- A fair controlled block reaches an actual root report with exact
depths through the new radius, shortest parent ports for the newly
reached nodes, the old parent ports intact, and reciprocal child flags. -/
theorem fair_controller_exact_registered_snapshot
    (fair : r.IsFairExecution (tasks G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents) :
    ∃ n t, r.events.get? n = some (.respond root (),t) ∧
      (∀ i d, (node (r.stateAt n) i).search.work.distance = some d ↔
        d ≤ b.limit ∧ i ∈ frontier G root d) ∧
      (∀ i d, old i = some d → (node (r.stateAt n) i).search.work.parent = parents i) ∧
      (∀ i d, b.base < d → (node (r.stateAt n) i).search.work.distance = some d →
        ∃ e p, (node (r.stateAt n) i).search.work.parent = some e ∧ G.target e = i ∧ p+1 = d ∧
          (node (r.stateAt n) (G.source e)).search.work.distance = some p) ∧
      (∀ e, (node (r.stateAt n) (G.source e)).children e = true ↔
        (node (r.stateAt n) (G.target e)).search.work.parent = some e) := by
  obtain ⟨n,t,reports⟩ := fair_controller_reports fair live
    (fun i d has => ((oldExact i d).mp has).1)
  exact ⟨n,t,reports,(actual_report_exact_registered_snapshot fair.1 live oldExact oldParents reports).2⟩


end DistributedAlgorithms.HybridBFS.Integrated

