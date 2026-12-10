import DistributedAlgorithms.IOA.AsyncHybridBFSRegistrationSafety
import DistributedAlgorithms.IOA.AsyncHybridBFSControlReport

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

abbrev reportLabels (s : Control.Config Node Edge) (i : Node) : Option Nat :=
  (Control.node s i).search.work.distance

abbrev reportParents (s : Control.Config Node Edge) (i : Node) : Option Edge :=
  (Control.node s i).search.work.parent

/-- The completed block has the parent edges required by the next
block: old edges remain valid and each added node has a parent at the
previous exact depth. -/
theorem Control.report_builds_next_parents {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Control.Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t)) :
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) := by
  obtain ⟨_,exact,unchanged,added⟩ := Control.actual_report_exact_with_parents run live oldExact oldParents report
  intro j d label
  by_cases within : d+1 ≤ b.base
  · have depth := (exact j (d+1)).mp label
    have before := (oldExact j (d+1)).mpr ⟨within,depth.2⟩
    obtain ⟨e,chosen,target,sourceLabel⟩ := oldParents j d before
    have sourceDepth := (oldExact (G.source e) d).mp sourceLabel
    exact ⟨e,(unchanged j _ before).trans chosen,target,
      (exact (G.source e) d).mpr ⟨sourceDepth.1.trans (Nat.le_add_right _ _),sourceDepth.2⟩⟩
  · obtain ⟨e,p,chosen,target,length,atSource⟩ := added j (d+1) (Nat.lt_of_not_ge within) label
    have same : p = d := Nat.add_right_cancel length
    subst p
    exact ⟨e,chosen,target,atSource⟩

/-- Use an actual drained registration execution whose final parent
choices agree with the completed block. Both exactness and reciprocal
child flags are available to seed the next phase. -/
theorem next_snapshot_after_report_and_registration
    {r : Path (Control.Config Node Edge) (Control.Act Node Edge)}
    (run : r.IsExecution (Control.network G root b old parents)) (live : Control.NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : Control.OldParentsCorrect G old parents)
    {n : Nat} {i : Node} {t : Control.Config Node Edge}
    (report : r.events.get? n = some (.respond i (),t))
    {q : Path (Registration.Config Node Edge) (Registration.Act Node Edge)} {registered : Edge → Bool}
    (registrations : q.IsExecution (Registration.network G parents registered))
    (initially : ∀ e, registered e = decide (parents (G.target e) = some e)) {k : Nat}
    (empty : ∀ e, (Registration.node (q.stateAt k) (G.source e)).pending e = [] ∧
    Registration.transit (q.stateAt k) e = [])
    (finalParents : ∀ i, (Registration.node (q.stateAt k) i).parent = reportParents (r.stateAt n) i) :
    (∀ j d, reportLabels (r.stateAt n) j = some d ↔ d ≤ b.limit ∧ j ∈ frontier G root d) ∧
    Control.OldParentsCorrect G (reportLabels (r.stateAt n)) (reportParents (r.stateAt n)) ∧
    ∀ e, (Registration.node (q.stateAt k) (G.source e)).children e = true ↔
    reportParents (r.stateAt n) (G.target e) = some e := by
  have reportCorrect := Control.actual_report_exact_with_parents run live oldExact oldParents report
  have ready := Registration.drained_registrations_are_reciprocal registrations initially empty
  refine ⟨reportCorrect.2.1,Control.report_builds_next_parents run live oldExact oldParents report,?_⟩
  intro e
  rw [← finalParents]
  exact ready e

end DistributedAlgorithms.HybridBFS
