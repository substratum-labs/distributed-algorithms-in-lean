import DistributedAlgorithms.IOA.AsyncLayeredBFSWaitProgress

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- A live search delivery queues its answer on the actual reverse port,
whether the receiver is new or previously discovered. -/
theorem delivered_search_queues_answer (run : r.IsExecution (network G root)) (live : NoStops r)
    {k h : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.search h),t)) :
    ∃ found, Frame.answer h found ∈ (node (r.stateAt (k+1)) (G.source (G.reverse e))).pending (G.reverse e) := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at post
  rw [G.source_reverse,Path.poststate hit,post]
  have running := actual_running run live k (G.target e)
  simp only [receiveFrame,running,Bool.false_eq_true,ite_false,handleFrame,searchReceived]
  split
  · exact ⟨true,by simp [appendOn]⟩
  · exact ⟨false,by simp [appendOn]⟩

variable [Countable Node] [Countable Edge] [Fintype Edge]

/-- In every stop-free weakly fair execution, a started frontier node
actually completes its phase. All eligible searches are delivered, their
answers return, and there are finitely many port obligations. -/
theorem frontier_eventually_completes
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} {s : Local Edge}
    (entry : node (r.stateAt a) i = startLayer G i h s) (frontier : s.depth = some h) :
    ∃ b ≥ a, CompletedAt r i h b := by
  classical
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [entry]
    simp [startLayer,frontier]
  apply active_completion_of_clear_waits fair live first
  intro absent
  have stays {p q : Nat} (began : a ≤ p) (later : p ≤ q)
      (active : (node (r.stateAt p) i).mode = .active h) :=
    active_stays_until_completion fair.1 later active (fun k lo _ => absent k (began.trans lo))
  have activeAt (b : Nat) (after : a ≤ b) : (node (r.stateAt b) i).mode = .active h :=
    (stays (Nat.le_refl _) after first).1
  have clearSearch (e : Edge) : ∃ cut ≥ a, ∀ b ≥ cut, waiting .search (node (r.stateAt b) i) e = false := by
    by_cases eligible : searchEligible G i s e
    · have queued : Frame.search h ∈ (node (r.stateAt a) (G.source e)).pending e := by
        rw [eligible.1,entry]
        simp [startLayer,frontier,eligible]
      obtain ⟨j,after,_,search⟩ := pending_eventually_delivered fair live queued
      obtain ⟨found,replyQueued⟩ := delivered_search_queues_answer fair.1 live search
      obtain ⟨k,later,t,replyHit⟩ := pending_eventually_delivered fair live replyQueued
      have afterReply : a ≤ k+1 := after.trans ((Nat.le_succ j).trans (later.trans (Nat.le_succ k)))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [eligible.1]
        exact activeAt k (after.trans ((Nat.le_succ j).trans later))
      have cleared := delivered_reply_clears_wait fair.1 live .search (e := e) (found := found)
        (t := t) replyHit pre
      rw [eligible.1] at cleared
      exact ⟨k+1,afterReply,fun b later => (stays afterReply later (activeAt (k+1) afterReply)).2 .search e cleared⟩
    · have clear : waiting .search (node (r.stateAt a) i) e = false := by
        rw [entry]
        simp [waiting,startLayer,frontier,eligible]
      exact ⟨a,le_rfl,fun b later => (stays le_rfl later first).2 .search e clear⟩
  choose cut _ clears using clearSearch
  let last := max a (Finset.univ.sup cut)
  have later : a ≤ last := Nat.le_max_left _ _
  refine ⟨last,later,fun e _ => ⟨?_,?_⟩⟩
  · have sufficient : cut e ≤ last := le_trans (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ e))
      (Nat.le_max_right _ _)
    exact clears e last sufficient
  · have noChild : waiting .child (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,frontier]
    exact (stays le_rfl later first).2 .child e noChild

end DistributedAlgorithms.LayeredBFS
