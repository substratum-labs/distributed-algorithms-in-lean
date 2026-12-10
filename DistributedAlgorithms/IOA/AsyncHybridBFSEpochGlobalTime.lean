import DistributedAlgorithms.IOA.AsyncHybridBFSEpochGlobalCost
import DistributedAlgorithms.IOA.AsyncHybridBFSEpochTerminalTime

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)
open LayeredBFS (frontier)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge]
variable [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root width).Task → Option Duration}

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge] [Countable Node] [Countable Edge] in
private theorem hop_allowance_decreases {H : Nat} (positive : 0 < width)
    (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H)
    {h : Nat} (layer : ∃ i d, (blockAt width h).base < d ∧ i ∈ frontier G root d) :
    (H+width-1)/width-(h+1) < (H+width-1)/width-h := by
  obtain ⟨i,d,beyond,found⟩ := layer
  have within := reachableWithin i d found
  change h*width < d at beyond
  have nextFits : h+1 ≤ (H+width-1)/width := by
    apply (Nat.le_div_iff_mul_le positive).mpr
    rw [Nat.add_mul,Nat.one_mul]
    omega
  omega

omit [DecidableEq Node] [DecidableEq Edge] [Fintype Node] [Fintype Edge]
    [Countable Node] [Countable Edge] in
private theorem prefix_present_at {first last : Nat} {a : Act Node Edge} {t : Config Node Edge}
    (hit : r.events.get? last = some (a,t)) {k : Nat} (before : first+k ≤ last) :
    (r.events.get? (first+k)).isSome := by
  have existsLast : (r.events.get? last).isSome := by simp [hit]
  rcases eq_or_lt_of_le before with equal | earlier
  · simpa [equal] using existsLast
  · exact r.events.noHoles earlier existsLast

/-- A conservative explicit end-to-end time bound. H bounds true minimum-hop
depths. All physical task deadlines are bounded by δ. The result includes
the actual root finish and every actual shortest-hop response. -/
theorem fair_hybrid_outputs_elapsed_bound
    (fair : r.IsFairExecution (tasks G root width)) (noStops : NoStops r) (positive : 0 < width)
    (clock : r.Admissible (tasks G root width) bound time)
    {δ : ℝ≥0} (deadlines : ∀ c, ∃ b, bound c = some b ∧ b.val ≤ δ)
    (H : Nat) (reachableWithin : ∀ i d, i ∈ frontier G root d → d ≤ H) :
    let rounds := (H+width-1)/width+1
    let rootBudget := rounds * roundEventBudget (Fintype.card Node) (Fintype.card Edge) width
    let finishBudget := 2*Fintype.card Edge + Fintype.card Node
    ∃ n, finishedAt r G root n ∧ time (n+1) ≤ (rootBudget : ℝ≥0)*δ ∧
      ∀ i d, i ∈ frontier G root d →
        ∃ k > n, ∃ t, r.events.get? k = some (.respond i d,t) ∧
          time (k+1) ≤ ((rootBudget+finishBudget : Nat) : ℝ≥0)*δ := by
  let rounds := (H+width-1)/width+1
  let rootBudget := rounds * roundEventBudget (Fintype.card Node) (Fintype.card Edge) width
  let finishBudget := 2*Fintype.card Edge + Fintype.card Node
  change ∃ n, finishedAt r G root n ∧ time (n+1) ≤ (rootBudget : ℝ≥0)*δ ∧
      ∀ i d, i ∈ frontier G root d →
        ∃ k > n, ∃ t, r.events.get? k = some (.respond i d,t) ∧
          time (k+1) ≤ ((rootBudget+finishBudget : Nat) : ℝ≥0)*δ
  obtain ⟨n,_,finished,_,eventBound⟩ := budget_until_finish fair noStops positive
    (fun h _ => (H+width-1)/width - h)
    (fun _ _ _ _ _ layer => hop_allowance_decreases positive reachableWithin layer)
    (initial_phase_seed fair.1)
  have rootLength : n+1 ≤ rootBudget := by
    simpa only [Nat.sub_zero] using eventBound
  obtain ⟨t,finish⟩ := finished.1
  have untilRoot := actual_window_time_bound fair.1 noStops clock deadlines 0 (n+1)
    (fun k before => prefix_present_at finish (show 0+k ≤ n by omega))
  rw [Nat.zero_add,clock.origin,zero_add] at untilRoot
  have rootDue : time (n+1) ≤ (rootBudget : ℝ≥0)*δ := by
    apply untilRoot.trans
    gcongr
  refine ⟨n,finished,rootDue,?_⟩
  intro i d shortest
  have known := (finished.2.1.1 i d).mpr shortest
  obtain ⟨k,after,u,output⟩ := labeled_vertex_eventually_outputs fair noStops finished known
  let length := k-n
  have seen (j : Nat) (within : j < length) : (r.events.get? (n+1+j)).isSome :=
    prefix_present_at output (by dsimp [length] at within; omega)
  have terminal := terminal_window_elapsed_bound fair.1 noStops clock deadlines finished length seen
  have same : n+1+length = k+1 := by dsimp [length]; omega
  rw [same] at terminal
  refine ⟨k,after,u,output,terminal.trans ?_⟩
  have together := add_le_add rootDue (le_refl ((finishBudget : ℝ≥0)*δ))
  exact together.trans (by simp [Nat.cast_add,add_mul,finishBudget])


end DistributedAlgorithms.HybridBFS.Epochs

