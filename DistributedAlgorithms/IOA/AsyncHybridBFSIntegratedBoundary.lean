import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedLiveness

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem ready_clears_outstanding {s : Config Node Edge}
    (valid : CreditInvariant G root s) (rootReady : ready G root (node s root)) :
    ∀ i e, G.source e = i → (node s i).outstanding e = 0 := by
  intro i
  induction i using valid.acyclic.induction with
  | h i predecessors =>
    intro e source
    by_cases isRoot : i = root
    · rw [isRoot]
      exact (rootReady e (source.trans isRoot)).2.2.2
    · by_contra! nonzero
      have owner := valid.debtOwned e (by simpa only [source] using (show 0 < (node s i).outstanding e by omega))
      rw [source] at owner
      rcases owner with atRoot | engaged
      · exact isRoot atRoot
      · cases parent : (node s i).engagedVia with
        | none => simp [parent] at engaged
        | some p =>
          have target := valid.incoming i p parent
          have empty := predecessors (G.source p) ⟨p,rfl,parent⟩ p rfl
          have debt := valid.balanced p
          unfold credit at debt
          rw [target,parent,ite_eq_left rfl,empty] at debt
          omega

private theorem wire_empty_of_two_counts (frames : List Frame)
    (work : frames.countP isWork = 0) (ack : frames.countP isAck = 0) : frames = [] := by
  cases frames with
  | nil => rfl
  | cons head tail =>
    cases head <;> simp [isWork,isAck] at work ack

/-- The actual report cuts every physical FIFO at an empty boundary.
The same boundary has no pending acknowledgments and no credit debt. -/
theorem actual_report_physically_drained (run : r.IsExecution (network G root b old parents))
    (live : NoStops r) {n : Nat} {t : Config Node Edge}
    (report : r.events.get? n = some (.respond root (),t)) :
    ∀ e, transit (r.stateAt n) e = [] ∧
      (node (r.stateAt n) (G.source e)).acks e = 0 ∧
      (node (r.stateAt n) (G.source e)).outstanding e = 0 := by
  let s := r.stateAt n
  have localReport : localStep G root b old parents root (node s root) (.respond root ()) (node t root) :=
    actor_step (run.2 _ _ _ report)
  have valid := actual_credits run live n
  have debtZero := ready_clears_outstanding valid localReport.2.2.2.2.1
  intro e
  have workOnE := valid.balanced e
  rw [debtZero (G.source e) e rfl] at workOnE
  have ackOnE := valid.balanced (G.reverse e)
  rw [debtZero (G.source (G.reverse e)) _ rfl] at ackOnE
  unfold credit at workOnE ackOnE
  rw [G.reverse_reverse,G.target_reverse] at ackOnE
  exact ⟨wire_empty_of_two_counts _ (by omega) (by omega),by omega,debtZero _ e rfl⟩

private abbrev boundaryDepths (s : Config Node Edge) (i : Node) :=
  (node s i).search.work.distance

private abbrev boundaryParents (s : Config Node Edge) (i : Node) :=
  (node s i).search.work.parent

/-- The next block inherits the parent-depth invariant from that same
report. No change of model or auxiliary schedule is needed at the cut. -/
theorem actual_report_next_parents (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    (oldExact : ∀ i d, old i = some d ↔ d ≤ b.base ∧ i ∈ frontier G root d)
    (oldParents : OldParentsCorrect G old parents) {n : Nat} {t : Config Node Edge}
    (report : r.events.get? n = some (.respond root (),t)) :
    OldParentsCorrect G (boundaryDepths (r.stateAt n)) (boundaryParents (r.stateAt n)) := by
  obtain ⟨_,depths,stable,added⟩ := actual_report_exact_with_parents run live oldExact oldParents report
  intro j d label
  by_cases within : d+1 ≤ b.base
  · have depth := (depths j (d+1)).mp label
    have before := (oldExact j (d+1)).mpr ⟨within,depth.2⟩
    obtain ⟨e,chosen,target,sourceLabel⟩ := oldParents j d before
    have sourceDepth := (oldExact (G.source e) d).mp sourceLabel
    exact ⟨e,(stable j _ before).trans chosen,target,
      (depths (G.source e) d).mpr ⟨sourceDepth.1.trans (Nat.le_add_right _ _),sourceDepth.2⟩⟩
  · obtain ⟨e,p,chosen,target,length,atSource⟩ := added j (d+1) (Nat.lt_of_not_ge within) label
    have same : p = d := Nat.add_right_cancel length
    subst p
    exact ⟨e,chosen,target,atSource⟩


end DistributedAlgorithms.HybridBFS.Integrated

