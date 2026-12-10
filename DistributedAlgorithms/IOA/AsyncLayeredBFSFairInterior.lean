import DistributedAlgorithms.IOA.AsyncLayeredBFSFairFrontier

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- An actual nonroot completion queues its tagged return on the reverse
of the installed parent port. -/
theorem child_completion_queues_return (run : r.IsExecution (network G root))
    {k h : Nat} {e : Edge} (nonroot : G.target e ≠ root)
    (completed : CompletedAt r (G.target e) h k)
    (parent : (node (r.stateAt k) (G.target e)).parent = some e) :
    Frame.done h (node (r.stateAt k) (G.target e)).found ∈
      (node (r.stateAt (k+1)) (G.source (G.reverse e))).pending (G.reverse e) := by
  obtain ⟨active,t,hit⟩ := completed
  obtain ⟨_,_,_,j,was,closes⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at was closes
  rw [active] at was
  have same : h = j := Mode.active.inj was
  subst j
  unfold closeLayer at closes
  rw [ite_eq_right nonroot] at closes
  obtain ⟨d,stored,post⟩ := closes
  have equal : d = e := Option.some.inj (stored.symm.trans parent)
  subst d
  rw [Path.poststate hit,G.source_reverse,post]
  simp [appendOn]

/-- A delivered phase announcement really initializes the receiving child
when it is idle, its predecessor is the sender, and the tag is fresh. -/
theorem delivered_phase_enters (run : r.IsExecution (network G root)) (live : NoStops r)
    {j h d : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (.receive e (.phase h),t))
    (idle : (node (r.stateAt j) (G.target e)).mode = .idle)
    (parent : (node (r.stateAt j) (G.target e)).parent = some e)
    (depth : (node (r.stateAt j) (G.target e)).depth = some d) (within : d ≤ h)
    (fresh : stamp (node (r.stateAt j) (G.target e)) ≤ h) :
    node (r.stateAt (j+1)) (G.target e) = startLayer G (G.target e) h (node (r.stateAt j) (G.target e)) := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at post
  rw [Path.poststate hit,post]
  have running := actual_running run live j (G.target e)
  simp only [receiveFrame,running,Bool.false_eq_true,ite_false,handleFrame,phaseReceived,idle,parent,
    depth,Option.map_some,Option.getD_some,decide_eq_true_eq,within,true_and]
  cases known : (node (r.stateAt j) (G.target e)).lastPhase with
  | none => simp
  | some g =>
    have earlier : g < h := by simpa [stamp,known,Nat.succ_le_iff] using fresh
    simp [earlier]

variable [Countable Node] [Countable Edge] [Fintype Edge]

/-- An interior phase completes when all its children eventually complete
in that phase. Fair local sends and FIFO deliveries discharge the child
return obligations at the parent. -/
theorem interior_eventually_completes_of_children
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {a h : Nat} {i : Node} {s : Local Edge}
    (entry : node (r.stateAt a) i = startLayer G i h s) (interior : s.depth ≠ some h)
    (children : ∀ e, childPort G i s e →
      ∃ b ≥ a, CompletedAt r (G.target e) h b ∧
        (node (r.stateAt b) (G.target e)).parent = some e ∧ G.target e ≠ root) :
    ∃ b ≥ a, CompletedAt r i h b := by
  classical
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [entry]
    simp [startLayer,interior]
  apply active_completion_of_clear_waits fair live first
  intro absent
  have stays {p q : Nat} (began : a ≤ p) (later : p ≤ q)
      (active : (node (r.stateAt p) i).mode = .active h) :=
    active_stays_until_completion fair.1 later active (fun k lo _ => absent k (began.trans lo))
  have activeAt (b : Nat) (after : a ≤ b) : (node (r.stateAt b) i).mode = .active h :=
    (stays (Nat.le_refl _) after first).1
  have clearChild (e : Edge) : ∃ cut ≥ a, ∀ b ≥ cut, waiting .child (node (r.stateAt b) i) e = false := by
    by_cases child : childPort G i s e
    · obtain ⟨j,after,closed,parent,nonroot⟩ := children e child
      have queued := child_completion_queues_return fair.1 nonroot closed parent
      obtain ⟨k,later,t,replyHit⟩ := pending_eventually_delivered fair live queued
      have afterReply : a ≤ k+1 := after.trans ((Nat.le_succ j).trans (later.trans (Nat.le_succ k)))
      have pre : (node (r.stateAt k) (G.source e)).mode = .active h := by
        rw [child.1]
        exact activeAt k (after.trans ((Nat.le_succ j).trans later))
      have cleared := delivered_reply_clears_wait fair.1 live .child (e := e)
        (found := (node (r.stateAt j) (G.target e)).found) (t := t) replyHit pre
      rw [child.1] at cleared
      exact ⟨k+1,afterReply,fun b later => (stays afterReply later (activeAt (k+1) afterReply)).2 .child e cleared⟩
    · have clear : waiting .child (node (r.stateAt a) i) e = false := by
        rw [entry]
        simp [waiting,startLayer,interior,child]
      exact ⟨a,le_rfl,fun b later => (stays le_rfl later first).2 .child e clear⟩
  choose cut _ clears using clearChild
  let last := max a (Finset.univ.sup cut)
  have after : a ≤ last := Nat.le_max_left _ _
  refine ⟨last,after,fun e _ => ⟨?_,?_⟩⟩
  · have noSearch : waiting .search (node (r.stateAt a) i) e = false := by
      rw [entry]
      simp [waiting,startLayer,interior]
    exact (stays le_rfl after first).2 .search e noSearch
  · have sufficient : cut e ≤ last := le_trans (Finset.le_sup (s := Finset.univ) (f := cut) (Finset.mem_univ e))
      (Nat.le_max_right _ _)
    exact clears e last sufficient

/-- The root really completes phase zero in all stop-free weakly fair
executions, and its first boundary has exact radius-one distances. -/
theorem first_phase_completes_with_exact_layer
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r) :
    ∃ b, CompletedAt r root 0 b ∧
      ExactThrough (G := G) (root := root) (r.stateAt b) 1 := by
  have starting : node (r.stateAt 0) root = start root root := fair.1.1 (.inl root)
  have ready : (node (r.stateAt 0) root).mode = .advance 0 := by simp [starting,start]
  obtain ⟨j,_,t,hit,pre⟩ := root_advance_eventually_begins fair live ready
  obtain ⟨_,_,_,h,tag,post⟩ := actor_step (fair.1.2 _ _ _ hit)
  change (node (r.stateAt j) root).mode = .advance h at tag
  change node t root = startLayer G root h (node (r.stateAt j) root) at post
  rw [pre] at tag
  cases tag
  have firstDepth : (node (r.stateAt 0) root).depth = some 0 := by simp [starting,start]
  have frontier := depth_persists fair.1 (Nat.zero_le j) firstDepth
  have entry : node (r.stateAt (j+1)) root = startLayer G root 0 (node (r.stateAt j) root) :=
    (congrArg (fun s => node s root) (Path.poststate hit)).trans post
  obtain ⟨b,_,closed⟩ := frontier_eventually_completes fair live entry frontier
  exact ⟨b,closed,first_phase_exact fair.1 live closed⟩

end DistributedAlgorithms.LayeredBFS
