import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseClock

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

private theorem running_startLayer (s : Local Edge) (i : Node) (h : Nat)
    (running : s.stopped = false) : (startLayer G i h s).stopped = false := by
  unfold startLayer
  split <;> exact running

private theorem local_running {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (before : s.stopped = false)
    (live : ∀ j, a ≠ .stop j) : t.stopped = false := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j => exact (live j rfl).elim
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact before
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact before
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,rfl⟩ := move
      exact running_startLayer s i h before
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := move
      unfold closeLayer at closes
      split at closes
      · split at closes <;> subst t <;> exact before
      · obtain ⟨_,_,rfl⟩ := closes
        exact before
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    simp only [receiveFrame,before,Bool.false_eq_true,ite_false]
    cases m <;> simp only [handleFrame]
    case phase h =>
      unfold phaseReceived
      split
      · exact running_startLayer s i h before
      · exact before
    case search h => unfold searchReceived; split <;> exact before
    case answer h found => simp only [answerReceived]; split <;> exact before
    case done h found => simp only [doneReceived]; split <;> exact before
    case finished => split <;> exact before

theorem actual_running (run : r.IsExecution (network G root)) (live : NoStops r) (k : Nat) (i : Node) :
    (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init]
    rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact local_running (actor_step move) ih (fun j eq => live k j t (eq ▸ hit))
      · rwa [other_endpoint move here]

/-- A live delivery discovers an unseen target at depth h+1, or leaves
the already installed depth unchanged. -/
theorem received_search_discovery (run : r.IsExecution (network G root)) (live : NoStops r)
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (delivery : r.events.get? k = some (.receive e (.search h),t)) :
    (node t (G.target e)).depth =
      some ((node (r.stateAt k) (G.target e)).depth.getD (h+1)) := by
  obtain ⟨_,received⟩ := actor_step (run.2 _ _ _ delivery)
  have running := actual_running run live k (G.target e)
  change node t (G.target e) =
    receiveFrame G (G.target e) e (.search h) (node (r.stateAt k) (G.target e)) at received
  rw [received]
  simp only [receiveFrame,running,Bool.false_eq_true,ite_false,handleFrame,searchReceived]
  cases depth : (node (r.stateAt k) (G.target e)).depth <;> simp [depth,appendOn]

/-- Before a live frontier node can complete its phase, every eligible
neighbor has a stored depth. Earlier discoveries persist. -/
theorem frontier_neighbors_discovered {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (live : NoStops r) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (eligible : searchEligible G i s e) :
    ∃ g, (node (r.stateAt b) (G.target e)).depth = some g := by
  obtain ⟨j,l,k,gen,sent,_,before,_,u,_,_,received,_,_,_⟩ :=
    frontier_completed_searches run span began frontier closed last eligible
  have depth := received_search_discovery run live received
  rw [← Path.poststate received] at depth
  exact ⟨_,depth_persists run (by omega) depth⟩

/-- Every neighbor of a completed frontier node is discovered. The
omitted reverse parent port already leads to a discovered node. -/
theorem frontier_all_neighbors_discovered {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (live : NoStops r) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (frontier : s.depth = some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (port : G.source e = i) :
    ∃ g, (node (r.stateAt b) (G.target e)).depth = some g := by
  by_cases omitted : s.parent = some (G.reverse e)
  · have recorded : (node (r.stateAt a) i).parent = some (G.reverse e) := by
      rw [began]
      simp [startLayer,frontier,omitted]
    obtain ⟨_,g,parentDepth,_⟩ := actual_parent_depth run a recorded
    rw [G.source_reverse] at parentDepth
    exact ⟨g,depth_persists run span parentDepth⟩
  · exact frontier_neighbors_discovered run live span began frontier closed last ⟨port,omitted⟩

end DistributedAlgorithms.LayeredBFS
