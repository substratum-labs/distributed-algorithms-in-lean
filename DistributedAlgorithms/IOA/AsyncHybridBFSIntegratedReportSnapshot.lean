import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedReport
import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedRegistration

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

/-- One actual report certifies the next ball and reciprocal registration
in the same stop-free execution. -/
theorem actual_report_exact_registered_snapshot
    {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t)) :
    i = root ∧
      (∀ j d, (node (r.stateAt n) j).search.work.distance = some d ↔
        d ≤ b.limit ∧ j ∈ frontier G root d) ∧
      (∀ j d, old j = some d → (node (r.stateAt n) j).search.work.parent = parents j) ∧
      (∀ j d, b.base < d → (node (r.stateAt n) j).search.work.distance = some d →
        ∃ e p, (node (r.stateAt n) j).search.work.parent = some e ∧ G.target e = j ∧ p+1 = d ∧
          (node (r.stateAt n) (G.source e)).search.work.distance = some p) ∧
      (∀ e, (node (r.stateAt n) (G.source e)).children e = true ↔
        (node (r.stateAt n) (G.target e)).search.work.parent = some e) := by
  obtain ⟨atRoot, exactDepths, oldStable, newShortest⟩ :=
    actual_report_exact_with_parents run live oldExact oldParents report
  exact ⟨atRoot, exactDepths, oldStable, newShortest,
    (integrated_report_registrations_reciprocal run live report).2⟩


end DistributedAlgorithms.HybridBFS.Integrated

