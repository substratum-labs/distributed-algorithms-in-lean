import DistributedAlgorithms.IOA.AsyncLayeredBFSRootTermination

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

theorem finished_root_entry (run : r.IsExecution (network G root))
    {b h : Nat} (finish : RootFinishesAt r root b h) :
    node (r.stateAt (b+1)) root = finishNotify G root (node (r.stateAt b) root) := by
  obtain ⟨_,t,hit,done⟩ := finish
  obtain ⟨_,_,_,j,_,closed⟩ := actor_step (run.2 _ _ _ hit)
  change closeLayer G root root j (node (r.stateAt b) root) (node t root) at closed
  simp only [closeLayer,ite_true] at closed
  split at closed
  · rw [closed] at done
    cases done
  · rw [Path.poststate hit,closed]

private theorem step_into_done_has_same_stamp (run : r.IsExecution (network G root)) (k : Nat) (i : Node)
    (done : (node (r.stateAt (k+1)) i).mode = .done) :
    stamp (node (r.stateAt (k+1)) i) = stamp (node (r.stateAt k) i) := by
  have step := actual_clock_step run k i (actual_clock_ok run k i)
  refine Nat.le_antisymm (Nat.le_of_not_gt ?_) step.2.1
  intro grows
  obtain ⟨j,active⟩ := step.2.2.2 grows
  rw [done] at active
  cases active

private theorem done_stamp_constant (run : r.IsExecution (network G root)) {a q : Nat} {i : Node}
    (after : a ≤ q) (done : (node (r.stateAt a) i).mode = .done) :
    stamp (node (r.stateAt q) i) = stamp (node (r.stateAt a) i) := by
  induction after with
  | refl => rfl
  | @step k lo ih =>
    exact (step_into_done_has_same_stamp run k i (done_persists run (Nat.le_trans lo (Nat.le_succ k)) done)).trans ih

theorem child_idle_or_done_after_root_finish (run : r.IsExecution (network G root))
    {b h k j : Nat} {i : Node} (finish : RootFinishesAt r root b h) (nonroot : i ≠ root)
    (closed : CompletedAt r i h k) (old : k ≤ b) (after : b+1 ≤ j) :
    (node (r.stateAt j) i).mode = .idle ∨ (node (r.stateAt j) i).mode = .done := by
  have entry := finished_root_entry run finish
  have done : (node (r.stateAt (b+1)) root).mode = .done := by rw [entry]; rfl
  have highest : stamp (node (r.stateAt j) root) = h+1 :=
    (done_stamp_constant run after done).trans
      ((step_into_done_has_same_stamp run b root done).trans (active_stamp run finish.1))
  cases mode : (node (r.stateAt j) i).mode with
  | idle => exact Or.inl rfl
  | done => exact Or.inr rfl
  | advance g => exact (nonroot_no_advance run j nonroot g mode).elim
  | active g =>
    have upper := root_stamp_dominates run j i
    rw [highest,active_stamp run mode] at upper
    have before : k+1 ≤ j := (Nat.succ_le_succ old).trans after
    have lower : stamp (node (r.stateAt k) i) ≤ stamp (node (r.stateAt j) i) :=
      actual_stamp_mono run i ((Nat.le_succ k).trans before)
    rw [active_stamp run closed.1,active_stamp run mode] at lower
    have eq : g = h := by omega
    subst g
    have still := active_between run closed.1 mode (Nat.le_succ _) before
    exact (phase_complete_deactivates run closed still).elim

omit [DecidableEq Edge] in
theorem finished_entry_queues_children {s : Local Edge} {i : Node} {e : Edge}
    (child : childPort G i s e) : Frame.finished ∈ (finishNotify G i s).pending e := by
  simp [finishNotify,child]

theorem idle_child_enters_finish (run : r.IsExecution (network G root)) (live : NoStops r)
    {j : Nat} {e : Edge} {t : Config Node Edge}
    (hit : r.events.get? j = some (.receive e .finished,t))
    (idle : (node (r.stateAt j) (G.target e)).mode = .idle)
    (parent : (node (r.stateAt j) (G.target e)).parent = some e) :
    node (r.stateAt (j+1)) (G.target e) = finishNotify G (G.target e) (node (r.stateAt j) (G.target e)) := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ hit)
  simp only [actor] at post
  rw [Path.poststate hit,post]
  have notMarked : (node (r.stateAt j) (G.target e)).notified = false := by
    apply Bool.eq_false_of_not_eq_true
    intro marked
    have impossible := notified_implies_done run j (G.target e) marked
    rw [idle] at impossible
    cases impossible
  simp [receiveFrame,actual_running run live j (G.target e),handleFrame,idle,parent,notMarked]

theorem reachable_in_terminal_old_ball (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h) {i : Node} {d : Nat}
    (path : HopWalk G root i d) :
    ∃ g ≤ h, i ∈ frontier G root g := by
  classical
  let hops (n : Nat) := HopWalk G root i n
  have existsPath : ∃ n, hops n := ⟨d,path⟩
  let g := Nat.find existsPath
  have minPath : i ∈ frontier G root g :=
    ⟨Nat.find_spec existsPath,fun _ small => Nat.find_min existsPath small⟩
  obtain ⟨active,t,hit,done⟩ := finish
  let closed : CompletedAt r root h b := ⟨active,t,hit⟩
  have exact := root_finish_certifies_shortest_hops run live hit active done
  have stored := (exact i g).mpr minPath
  have within := ((every_root_completion_exact run live closed).1 i g |>.mp stored).1
  refine ⟨g,?_ ,minPath⟩
  by_contra! larger
  have same : g = h+1 := by omega
  have found := (root_discovery_flag_exact run live closed).mpr ⟨i,same ▸ minPath⟩
  obtain ⟨_,_,_,j,_,outcome⟩ := actor_step (run.2 _ _ _ hit)
  change closeLayer G root root j (node (r.stateAt b) root) (node t root) at outcome
  simp only [closeLayer,ite_true,ite_eq_left found] at outcome
  rw [outcome] at done
  cases done

variable [Countable Node] [Countable Edge]

/-- Every root-reachable node receives the terminal decision and enters
its own finish transition in a weakly fair stop-free execution. The proof
uses the actual registered tree, queued frames and FIFO deliveries. -/
theorem root_finish_reaches_every_reachable_node
    (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {b h : Nat} (finish : RootFinishesAt r root b h)
    {i : Node} {d : Nat} (walk : HopWalk G root i d) :
    ∃ j ≥ b, node (r.stateAt (j+1)) i = finishNotify G i (node (r.stateAt j) i) := by
  have finished := finish
  obtain ⟨active,t,hit,_⟩ := finished
  let closure : CompletedAt r root h b := ⟨active,t,hit⟩
  obtain ⟨a,earlier,ready⟩ := root_active_has_advance fair.1 active
  obtain ⟨exactStart,reciprocal⟩ := every_root_advance_invariant fair.1 live ready
  obtain ⟨g,within,minPath⟩ := reachable_in_terminal_old_ball fair.1 live finish walk
  have known := (exactStart i g).mpr ⟨within,minPath⟩
  have tree := recorded_in_known_tree fair.1 reciprocal known within
  have before := root_entry_has_no_later_phase fair.1 ready
  clear walk minPath known
  induction tree with
  | refl => exact ⟨b,le_rfl,finished_root_entry fair.1 finish⟩
  | @tail p c prior link ih =>
    obtain ⟨q,after,entry⟩ := ih
    obtain ⟨e,depth,source,target,flag,registeredDepth,range⟩ := link
    have nonroot : c ≠ root := by
      obtain ⟨_,installed⟩ := registered_child_has_parent fair.1 live a p e flag
      intro equal
      rw [target,equal] at installed
      have init : node (r.stateAt 0) root = start root root := fair.1.1 (.inl root)
      have zero := depth_persists fair.1 (Nat.zero_le a) (i := root) (by simp [init,start] : _ = some 0)
      obtain ⟨_,g,_,childValue⟩ := actual_parent_depth fair.1 a installed
      rw [zero] at childValue
      cases childValue
    have reg := child_registration_persists fair.1 (earlier.le.trans after) flag
    have queued : Frame.finished ∈ (node (r.stateAt (q+1)) (G.source e)).pending e := by
      rw [source,entry]
      exact finished_entry_queues_children ⟨source,reg⟩
    obtain ⟨j,late,u,delivery⟩ := pending_eventually_delivered fair live queued
    by_cases already : (node (r.stateAt j) c).mode = .done
    · obtain ⟨k,_,opened,_⟩ := nonroot_done_has_finish_entry fair.1 nonroot already
      have kAfter : b ≤ k := by
        by_contra! old
        have became : (node (r.stateAt (k+1)) c).mode = .done := by rw [opened]; rfl
        have rootDone := terminal_node_implies_root_terminal fair.1 became
        have impossible := done_persists fair.1 old rootDone
        rw [active] at impossible
        cases impossible
      exact ⟨k,kAfter,opened⟩
    · have linked : Relation.ReflTransGen (KnownChild (G := G) (r.stateAt a) h) root c :=
        .tail prior ⟨e,depth,source,target,flag,registeredDepth,range⟩
      obtain ⟨k,old,childDone⟩ := root_completion_covers_known_tree fair.1 live before closure linked
      have idle := (child_idle_or_done_after_root_finish fair.1 finish nonroot childDone old
        ((Nat.succ_le_succ after).trans late)).resolve_right already
      obtain ⟨_,parent⟩ := registered_child_has_parent fair.1 live a p e flag
      have still := parent_persists fair.1 ((earlier.le.trans after).trans ((Nat.le_succ q).trans late)) parent
      have entered := idle_child_enters_finish fair.1 live delivery (target.symm ▸ idle) still
      rw [target] at entered
      exact ⟨j,after.trans ((Nat.le_succ q).trans late),entered⟩

end DistributedAlgorithms.LayeredBFS
