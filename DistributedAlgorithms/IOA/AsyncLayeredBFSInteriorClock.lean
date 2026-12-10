import DistributedAlgorithms.IOA.AsyncLayeredBFSFrontierClock
import DistributedAlgorithms.IOA.AsyncLayeredBFSFairInterior

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

/-- If every registered child in an interior phase completes by one
absolute time, then the parent finishes by that time plus one return
delivery and one completion-task deadline. -/
theorem interior_completes_by_of_child_completions
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {a h : Nat} {i : Node} {s : Local Edge} {ell : Duration} {limit : ℝ≥0}
    (completeCap : bound (clockCommandTask G root i .complete) = some ell)
    (entry : node (r.stateAt a) i = startLayer G i h s) (interior : s.depth ≠ some h)
    (startOnTime : time a ≤ limit)
    (children : ∀ e, childPort G i s e →
      ∃ b ≥ a, CompletedAt r (G.target e) h b ∧
        (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root ∧
        time (b+1) ≤ limit) :
    ∃ b ≥ a, CompletedAt r i h b ∧ time (b+1) ≤ limit+delta+ell.val := by
  classical
  by_contra! absent
  have first : (node (r.stateAt a) i).mode = .active h := by rw [entry]; simp [startLayer,interior]
  have noEarlier (b : Nat) (due : time b ≤ limit+delta) :
      ∀ j, a ≤ j → j < b → ¬ CompletedAt r i h j := by
    intro j lower upper completed
    exact (not_lt_of_ge ((clock.mono upper).trans (due.trans (le_self_add ..)))) (absent j lower completed)
  have witness (e : Edge) :
      ∃ q ≥ a, time q ≤ limit+delta ∧ waiting .child (node (r.stateAt q) i) e = false := by
    by_cases child : childPort G i s e
    · obtain ⟨j,after,closed,parent,nonroot,byChild⟩ := children e child
      have queued := child_completion_queues_return run nonroot closed parent
      obtain ⟨k,later,t,returned,byReturn⟩ := delivery (G.reverse e) (j+1) _ queued
      have afterReply : a ≤ k := after.trans ((Nat.le_succ j).trans later)
      have due : time (k+1) ≤ limit+delta := by
        exact byReturn.trans (add_le_add byChild le_rfl)
      have beforeReply := active_stays_until_completion run afterReply first
        (noEarlier k ((clock.mono (Nat.le_succ _)).trans due))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [child.1]
        exact beforeReply.1
      have cleared := delivered_reply_clears_wait run live .child (e := e)
        (found := (node (r.stateAt j) (G.target e)).found) (t := t) returned pre
      rw [child.1] at cleared
      exact ⟨k+1,afterReply.trans (Nat.le_succ k),due,cleared⟩
    · refine ⟨a,le_rfl,startOnTime.trans (le_self_add ..),?_⟩
      rw [entry]
      simp [waiting,startLayer,interior,child]
  choose cut after timed cleared using witness
  obtain ⟨b,afterB,upper,due⟩ := finite_boundary_max (startOnTime.trans (le_self_add ..)) cut timed
  have untilB := noEarlier b due
  have active := (active_stays_until_completion run afterB first untilB).1
  have allReady : localDone G i (node (r.stateAt b) i) := by
    intro e _
    have atCut := (active_stays_until_completion run (after e) first (fun j lo hi =>
      untilB j lo (hi.trans_le (upper e)))).1
    have preserve := active_stays_until_completion run (upper e) atCut
      (fun j lo hi => untilB j ((after e).trans lo) hi)
    have searchClear : waiting .search (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,interior]
    exact ⟨(active_stays_until_completion run afterB first untilB).2 .search e searchClear,
      preserve.2 .child e (cleared e)⟩
  obtain ⟨j,later,done,deadline⟩ := active_completes_by run live clock i completeCap active allReady
  exact (not_lt_of_ge (deadline.trans (add_le_add due le_rfl))) (absent j (afterB.trans later) done)

end DistributedAlgorithms.LayeredBFS
