import DistributedAlgorithms.IOA.AsyncLayeredBFSFinishOrigin

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem nonroot_no_advance_step {i : Node} {s t : Local Edge} {a : Act Node Edge} {h : Nat}
    (move : localStep G root i s a t) (nonroot : i ≠ root) (old : s.mode ≠ .advance h) :
    t.mode ≠ .advance h := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact old
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact old
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact old
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,atRoot,_,_,_,_⟩ := move
      exact (nonroot atRoot).elim
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := move
      unfold closeLayer at closes
      rw [ite_eq_right nonroot] at closes
      obtain ⟨_,_,rfl⟩ := closes
      simp [appendOn]
  | receive e frame =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact old
    · cases frame <;> simp only [handleFrame]
      case phase j =>
        unfold phaseReceived
        split
        · unfold startLayer
          split <;> simp
        · exact old
      case search j => unfold searchReceived; split <;> exact old
      case answer j found => simp only [answerReceived]; split <;> exact old
      case done j found => simp only [doneReceived]; split <;> exact old
      case finished =>
        split
        · simp [finishNotify]
        · exact old

theorem nonroot_no_advance (run : r.IsExecution (network G root)) (k : Nat)
    {i : Node} (nonroot : i ≠ root) (h : Nat) : (node (r.stateAt k) i).mode ≠ .advance h := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start,nonroot]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact nonroot_no_advance_step (actor_step move) nonroot ih
      · rwa [other_endpoint move here]

private theorem active_nonroot_depth (run : r.IsExecution (network G root))
    {k h : Nat} {i : Node} (nonroot : i ≠ root)
    (active : (node (r.stateAt k) i).mode = .active h) :
    ∃ d ≤ h, (node (r.stateAt k) i).depth = some d := by
  obtain ⟨j,earlier,_,_,_,_,trigger⟩ := active_has_activation run active
  rcases trigger with ⟨_,atRoot⟩ | ⟨_,_,_,d,within,depth⟩
  · exact (nonroot atRoot).elim
  · exact ⟨d,within,depth_persists run earlier.le depth⟩

theorem phase_complete_deactivates (run : r.IsExecution (network G root))
    {k h : Nat} {i : Node} (completed : CompletedAt r i h k) :
    (node (r.stateAt (k+1)) i).mode ≠ .active h := by
  obtain ⟨_,t,hit⟩ := completed
  obtain ⟨_,_,_,_,_,close⟩ := actor_step (run.2 _ _ _ hit)
  rw [Path.poststate hit]
  change closeLayer G root i _ (node (r.stateAt k) i) (node t i) at close
  unfold closeLayer at close
  split at close
  · split at close
    · rw [close]
      simp
    · rw [close]
      simp [finishNotify]
  · obtain ⟨_,_,post⟩ := close
    rw [post]
    simp [appendOn]

private theorem old_node_completed_previous_phase (run : r.IsExecution (network G root)) (live : NoStops r)
    {a h d : Nat} {i : Node} (ready : (node (r.stateAt a) root).mode = .advance (h+1))
    (known : (node (r.stateAt a) i).depth = some d) (within : d ≤ h) :
    ∃ k < a, CompletedAt r i h k := by
  have exactNow := (every_root_advance_invariant run live ready).1
  have minHop := ((exactNow i d).mp known).2
  obtain ⟨b,earlier,closed⟩ := root_advance_has_previous_completion run ready
  obtain ⟨begin,_,advance⟩ := root_active_has_advance run closed.1
  obtain ⟨exactThen,reciprocal⟩ := every_root_advance_invariant run live advance
  have earlierDepth := (exactThen i d).mpr ⟨within,minHop⟩
  have inTree := recorded_in_known_tree run reciprocal earlierDepth within
  obtain ⟨k,kBefore,completed⟩ :=
    root_completion_covers_known_tree run live (root_entry_has_no_later_phase run advance) closed inTree
  exact ⟨k,kBefore.trans_lt earlier,completed⟩

/-- During an active root phase the unique incoming announcement of that
phase admits any previously discovered child, on its actual parent port. -/
theorem started_root_phase_admits_child (run : r.IsExecution (network G root)) (live : NoStops r)
    {a j h d : Nat} {e : Edge} {t : Config Node Edge}
    (before : a ≤ j)
    (ready : (node (r.stateAt a) root).mode = .advance h)
    (rootActive : (node (r.stateAt j) root).mode = .active h)
    (nonroot : G.target e ≠ root)
    (oldDepth : (node (r.stateAt a) (G.target e)).depth = some d) (within : d ≤ h)
    (oldParent : (node (r.stateAt a) (G.target e)).parent = some e)
    (hit : r.events.get? j = some (.receive e (.phase h),t)) :
    node (r.stateAt (j+1)) (G.target e) = startLayer G (G.target e) h (node (r.stateAt j) (G.target e)) := by
  have parent := parent_persists run before oldParent
  have depth := depth_persists run before oldDepth
  have fresh : stamp (node (r.stateAt j) (G.target e)) ≤ h := by
    by_contra! prior
    have rootBound := root_stamp_dominates run j (G.target e)
    rw [active_stamp run rootActive] at rootBound
    have exactStamp : stamp (node (r.stateAt j) (G.target e)) = h+1 := by omega
    obtain ⟨k,earlier,g,active,tag⟩ :=
      recorded_stamp_activation run (G.target e) (Nat.zero_lt_succ h) exactStamp
    have same : h = g := Nat.succ.inj tag
    subst g
    obtain ⟨p,old,event,u,earlierHit,_,trigger⟩ := active_has_activation run active
    rcases trigger with ⟨_,atRoot⟩ | ⟨f,rfl,earlierParent,_⟩
    · exact nonroot atRoot
    · have still := parent_persists run (old.le.trans earlier) earlierParent
      have samePort : f = e := Option.some.inj (still.symm.trans parent)
      subst f
      have eq := probe_receive_unique run .phase earlierHit hit
      exact (Nat.ne_of_lt (old.trans_le earlier)) eq
  have idle : (node (r.stateAt j) (G.target e)).mode = .idle := by
    cases current : (node (r.stateAt j) (G.target e)).mode with
    | idle => rfl
    | advance g => exact (nonroot_no_advance run j nonroot g current).elim
    | done =>
      have impossible := terminal_node_implies_root_terminal run current
      rw [rootActive] at impossible
      cases impossible
    | active g =>
      have bounds := active_stamp run current
      rw [bounds] at fresh
      obtain ⟨d',range,installed⟩ := active_nonroot_depth run nonroot current
      have same := Option.some.inj (installed.symm.trans depth)
      subst d'
      cases h with
      | zero => omega
      | succ h =>
        obtain ⟨k,older,closed⟩ := old_node_completed_previous_phase run live ready oldDepth (by omega)
        have beforeJ := older.trans_le before
        have cap : stamp (node (r.stateAt k) (G.target e)) ≤ stamp (node (r.stateAt j) (G.target e)) :=
          actual_stamp_mono run (G.target e) beforeJ.le
        rw [active_stamp run closed.1,bounds] at cap
        have sameTag : g = h := by omega
        subst g
        exact (phase_complete_deactivates run closed
          (active_between run closed.1 current (Nat.le_succ _) beforeJ)).elim
  exact delivered_phase_enters run live hit idle parent depth within fresh

end DistributedAlgorithms.LayeredBFS
