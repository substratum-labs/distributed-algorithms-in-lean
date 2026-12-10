import DistributedAlgorithms.IOA.AsyncLayeredBFSAnswerCost

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def IsEccentricity (G : Wiring Node Edge) (root : Node) (h : Nat) : Prop :=
  (∃ i, i ∈ frontier G root h) ∧ ∀ i d, i ∈ frontier G root d → d ≤ h

private theorem terminal_flag_clear (run : r.IsExecution (network G root))
    {b h : Nat} (finish : RootFinishesAt r root b h) :
    (node (r.stateAt b) root).found = false := by
  obtain ⟨_,t,hit,done⟩ := finish
  obtain ⟨_,_,_,g,_,move⟩ := actor_step (run.2 _ _ _ hit)
  change closeLayer G root root g (node (r.stateAt b) root) (node t root) at move
  apply Bool.eq_false_of_not_eq_true
  intro yes
  simp only [closeLayer,ite_true,ite_eq_left yes] at move
  rw [move] at done
  cases done

/-- The zero-based root terminal phase is exactly the root eccentricity
of the reachable component. The phase index is derived from actual closes. -/
theorem terminal_phase_is_eccentricity (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h) :
    IsEccentricity G root h := by
  have active := finish.1
  have finished := finish
  obtain ⟨_,t,hit,done⟩ := finished
  let closed : CompletedAt r root h b := ⟨active,t,hit⟩
  have globallyExact := root_finish_certifies_shortest_hops run live hit active done
  have stateExact := (every_root_completion_exact run live closed).1
  refine ⟨?_,?_⟩
  · cases h with
    | zero => exact ⟨root,.zero,fun _ early => (Nat.not_lt_zero _ early).elim⟩
    | succ h =>
      obtain ⟨a,earlier,ready⟩ := root_active_has_advance run active
      obtain ⟨j,prior,previous⟩ := root_advance_has_previous_completion run ready
      rcases root_completion_outcome run previous with prevFinish | next
      · obtain ⟨_,u,occurred,wasDone⟩ := prevFinish
        have priorDone : (node (r.stateAt (j+1)) root).mode = .done :=
          (congrArg (fun s => (node s root).mode) (Path.poststate occurred)).trans wasDone
        have impossible := done_persists run (prior.trans earlier) priorDone
        rw [active] at impossible
        cases impossible
      · exact (root_discovery_flag_exact run live previous).mp next.1
  · intro i d layer
    have stored := (globallyExact i d).mpr layer
    have upper := ((stateExact i d).mp stored).1
    by_contra! larger
    have same : d = h+1 := by omega
    subst d
    have yes := (root_discovery_flag_exact run live closed).mpr ⟨i,layer⟩
    rw [terminal_flag_clear run finish] at yes
    cases yes

private theorem stamp_fixed_once_done (run : r.IsExecution (network G root))
    {i : Node} {a b : Nat} (later : a ≤ b) (done : (node (r.stateAt a) i).mode = .done) :
    stamp (node (r.stateAt b) i) = stamp (node (r.stateAt a) i) := by
  induction later with
  | refl => rfl
  | @step k prior ih =>
    have step := actual_clock_step run k i (actual_clock_ok run k i)
    have pos : (node (r.stateAt (k+1)) i).mode = .done :=
      done_persists run (Nat.le_trans prior (Nat.le_succ _)) done
    refine (Nat.le_antisymm (Nat.le_of_not_gt ?_) step.2.1).trans ih
    intro increased
    obtain ⟨j,active⟩ := step.2.2.2 increased
    rw [pos] at active
    cases active

/-- Across the entire execution, including terminal notification, all
phase stamps are bounded by one plus the root's terminal phase index. -/
theorem terminal_phase_caps_all_stamps (run : r.IsExecution (network G root))
    {b h : Nat} (finish : RootFinishesAt r root b h) (k : Nat) (i : Node) :
    stamp (node (r.stateAt k) i) ≤ h+1 := by
  have active := finish.1
  have equal := active_stamp run active
  apply (root_stamp_dominates run k i).trans
  by_cases prior : k ≤ b
  · exact (actual_stamp_mono run root prior).trans equal.le
  · obtain ⟨_,t,hit,done⟩ := finish
    have rootDone : (node (r.stateAt (b+1)) root).mode = .done :=
      (congrArg (fun s => (node s root).mode) (Path.poststate hit)).trans done
    have upper : stamp (node (r.stateAt (b+1)) root) ≤ h+1 := by
      by_contra! larger
      have rise : stamp (node (r.stateAt b) root) < stamp (node (r.stateAt (b+1)) root) := by
        rwa [equal]
      obtain ⟨g,next⟩ := (actual_clock_step run b root (actual_clock_ok run b root)).2.2.2 rise
      rw [rootDone] at next
      cases next
    exact (stamp_fixed_once_done run (Nat.lt_of_not_ge prior) rootDone).le.trans upper

end DistributedAlgorithms.LayeredBFS
