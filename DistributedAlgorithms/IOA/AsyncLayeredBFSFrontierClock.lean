import DistributedAlgorithms.IOA.AsyncLayeredBFSCommandClock
import DistributedAlgorithms.IOA.AsyncLayeredBFSFairFrontier

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Countable Node] [Countable Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}
variable {time : Nat → ℝ≥0} {bound : (tasks G root).Task → Option Duration}

/-- An explicit end-to-end service cap for frames already present in local
pending queues. This includes local sending and physical delivery. -/
def PendingDeliveryCap (G : Wiring Node Edge) (r : Path (Config Node Edge) (Act Node Edge))
    (time : Nat → ℝ≥0) (d : ℝ≥0) : Prop :=
  ∀ e a m, m ∈ (node (r.stateAt a) (G.source e)).pending e →
    ∃ j ≥ a, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time a+d

/-- The per-frame wire hypothesis and a bound on each local FIFO length
give an end-to-end service cap for every already pending frame. -/
theorem pending_cap_from_wire
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) (Q : Nat)
    {ell : Duration} {d : ℝ≥0}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) e) = some ell)
    (wire : WireDeliveryCap r time d)
    (size : ∀ a e, ((node (r.stateAt a) (G.source e)).pending e).length ≤ Q) :
    PendingDeliveryCap G r time (Q*ell.val+d) := by
  intro e a m pending
  obtain ⟨ahead,tail,queue⟩ := List.append_of_mem pending
  obtain ⟨j,later,t,delivery,due⟩ :=
    pending_delivered_by_of_wire_cap run live clock e (sendCap e) wire ahead queue
  have slots := size a e
  rw [queue,List.length_append,List.length_cons] at slots
  have mul : (↑(ahead.length+1) : ℝ≥0)*ell.val ≤ Q*ell.val := by
    gcongr
    exact_mod_cast (show ahead.length+1 ≤ Q by omega)
  have enlarged : time a + (↑(ahead.length+1) : ℝ≥0)*ell.val + d ≤
      time a + (↑Q : ℝ≥0)*ell.val + d :=
    add_le_add (add_le_add (le_rfl : time a ≤ time a) mul) (le_rfl : d ≤ d)
  exact ⟨j,later,t,delivery,by simpa only [add_assoc] using due.trans enlarged⟩

omit [DecidableEq Edge] [DecidableEq Node] in
theorem finite_boundary_max {I : Type} [Fintype I] {a : Nat} {limit : ℝ≥0}
    (onTime : time a ≤ limit) (cut : I → Nat)
    (bounded : ∀ i, time (cut i) ≤ limit) :
    ∃ b ≥ a, (∀ i, cut i ≤ b) ∧ time b ≤ limit := by
  classical
  let last := Finset.univ.sup cut
  refine ⟨max a last,Nat.le_max_left _ _,fun i => ?_,?_⟩
  · exact (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ i)).trans (Nat.le_max_right _ _)
  · by_cases nonempty : (Finset.univ : Finset I).Nonempty
    · obtain ⟨i,_,equals⟩ := (Finset.univ : Finset I).exists_mem_eq_sup nonempty cut
      change last = cut i at equals
      rw [equals]
      rcases le_total a (cut i) with le | le
      · simpa only [max_eq_right le] using bounded i
      · simpa only [max_eq_left le] using onTime
    · have empty : (Finset.univ : Finset I) = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
      have lastZero : last = 0 := by simp [last,empty]
      simpa [lastZero] using onTime

variable [Fintype Edge]

/-- With a uniform pending-frame delivery cap, a frontier phase completes
after at most two such intervals and its local completion-task deadline. -/
theorem frontier_completes_by_of_pending_cap
    (run : r.IsExecution (network G root)) (live : NoStops r)
    (clock : r.Admissible (tasks G root) bound time) {delta : ℝ≥0}
    (delivery : PendingDeliveryCap G r time delta)
    {a h : Nat} {i : Node} {s : Local Edge} {ell : Duration}
    (completeCap : bound (clockCommandTask G root i .complete) = some ell)
    (entry : node (r.stateAt a) i = startLayer G i h s) (frontier : s.depth = some h) :
    ∃ b ≥ a, CompletedAt r i h b ∧ time (b+1) ≤ time a+delta+delta+ell.val := by
  classical
  by_contra! absent
  have first : (node (r.stateAt a) i).mode = .active h := by rw [entry]; simp [startLayer,frontier]
  let limit := time a+delta+delta
  have onTime : time a ≤ limit := by unfold limit; exact (le_self_add ..).trans (le_self_add ..)
  have noEarlier (b : Nat) (due : time b ≤ limit) :
      ∀ j, a ≤ j → j < b → ¬ CompletedAt r i h j := by
    intro j lower upper completed
    exact (not_lt_of_ge ((clock.mono upper).trans (due.trans (le_self_add ..)))) (absent j lower completed)
  have witness (e : Edge) :
      ∃ q ≥ a, time q ≤ limit ∧ waiting .search (node (r.stateAt q) i) e = false := by
    by_cases eligible : searchEligible G i s e
    · have queued : Frame.search h ∈ (node (r.stateAt a) (G.source e)).pending e := by
        rw [eligible.1,entry]
        simp [startLayer,frontier,eligible]
      obtain ⟨j,after,_,search,bySend⟩ := delivery e a _ queued
      obtain ⟨found,replyQueued⟩ := delivered_search_queues_answer run live search
      obtain ⟨k,later,t,replyHit,byReply⟩ := delivery (G.reverse e) (j+1) _ replyQueued
      have afterReply : a ≤ k := after.trans ((Nat.le_succ j).trans later)
      have due : time (k+1) ≤ limit := by
        unfold limit
        exact byReply.trans (add_le_add bySend le_rfl)
      have beforeReply := active_stays_until_completion run afterReply first
        (noEarlier k ((clock.mono (Nat.le_succ _)).trans due))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [eligible.1]
        exact beforeReply.1
      have cleared := delivered_reply_clears_wait run live .search (e := e) (found := found)
        (t := t) replyHit pre
      rw [eligible.1] at cleared
      exact ⟨k+1,afterReply.trans (Nat.le_succ k),due,cleared⟩
    · refine ⟨a,le_rfl,onTime,?_⟩
      rw [entry]
      simp [waiting,startLayer,frontier,eligible]
  choose cut after timed cleared using witness
  obtain ⟨b,afterB,upper,due⟩ := finite_boundary_max onTime cut timed
  have untilB := noEarlier b due
  have active := (active_stays_until_completion run afterB first untilB).1
  have allReady : localDone G i (node (r.stateAt b) i) := by
    intro e _
    have atCut := (active_stays_until_completion run (after e) first (fun j lo hi =>
      untilB j lo (hi.trans_le (upper e)))).1
    have preserve := active_stays_until_completion run (upper e) atCut
      (fun j lo hi => untilB j ((after e).trans lo) hi)
    have childClear : waiting .child (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,frontier]
    exact ⟨preserve.2 .search e (cleared e),
      (active_stays_until_completion run afterB first untilB).2 .child e childClear⟩
  obtain ⟨j,later,done,deadline⟩ := active_completes_by run live clock i completeCap active allReady
  exact (not_lt_of_ge (deadline.trans (add_le_add due le_rfl))) (absent j (afterB.trans later) done)

end DistributedAlgorithms.LayeredBFS
