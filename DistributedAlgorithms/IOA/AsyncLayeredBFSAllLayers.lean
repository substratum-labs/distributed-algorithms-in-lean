import DistributedAlgorithms.IOA.AsyncLayeredBFSPhaseInvariant

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem root_never_has_parent (run : r.IsExecution (network G root)) (k : Nat) (e : Edge) :
    (node (r.stateAt k) root).parent ≠ some e := by
  intro parent
  have init : node (r.stateAt 0) root = start root root := run.1 (.inl root)
  have first : (node (r.stateAt 0) root).depth = some 0 := by simp [init,start]
  have known := depth_persists run (Nat.zero_le k) first
  obtain ⟨_,d,_,depth⟩ := actual_parent_depth run k parent
  rw [known] at depth
  cases depth

theorem root_active_has_advance (run : r.IsExecution (network G root)) {b h : Nat}
    (active : (node (r.stateAt b) root).mode = .active h) :
    ∃ a < b, (node (r.stateAt a) root).mode = .advance h := by
  obtain ⟨a,before,x,t,hit,entry,trigger⟩ := active_has_activation run active
  rcases trigger with ⟨rfl,_⟩ | ⟨e,_,parent,_⟩
  · obtain ⟨_,_,_,j,ready,post⟩ := actor_step (run.2 _ _ _ hit)
    have eq : startLayer G root j (node (r.stateAt a) root) = startLayer G root h (node (r.stateAt a) root) :=
      post.symm.trans ((congrArg (fun s => node s root) (Path.poststate hit)).symm.trans entry)
    have first : (startLayer G root j (node (r.stateAt a) root)).mode = .active j := by
      unfold startLayer
      split <;> rfl
    have second : (startLayer G root h (node (r.stateAt a) root)).mode = .active h := by
      unfold startLayer
      split <;> rfl
    have tag := first.symm.trans ((congrArg Local.mode eq).trans second)
    cases tag
    exact ⟨a,before,ready⟩
  · exact (root_never_has_parent run a e parent).elim

private theorem local_advance_origin {s t : Local Edge} {a : Act Node Edge} {j : Nat}
    (move : localStep G root root s a t)
    (before : s.mode ≠ .advance (j+1)) (after : t.mode = .advance (j+1)) :
    a = .internal root .complete ∧ s.mode = .active j := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (before after).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,_,rfl⟩ := move
      unfold startLayer at after
      split at after <;> cases after
    | complete =>
      obtain ⟨rfl,_,_,h,active,closes⟩ := move
      simp only [closeLayer,ite_true] at closes
      split at closes
      · subst t
        have same : h+1 = j+1 := Mode.advance.inj after
        cases Nat.succ.inj same
        exact ⟨rfl,active⟩
      · subst t
        cases after
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at after
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at after
      exact (before after).elim
    · rw [ite_eq_right stopped] at after
      cases m <;> simp only [handleFrame] at after
      case phase h =>
        unfold phaseReceived at after
        split at after
        · unfold startLayer at after
          split at after <;> cases after
        · exact (before after).elim
      case search h =>
        unfold searchReceived at after
        split at after <;> exact (before after).elim
      case answer h found =>
        simp only [answerReceived] at after
        split at after <;> exact (before after).elim
      case done h found =>
        simp only [doneReceived] at after
        split at after <;> exact (before after).elim
      case finished =>
        split at after
        · cases after
        · exact (before after).elim

/-- A noninitial root advance boundary has an earlier actual completion
of the immediately preceding phase. -/
theorem root_advance_has_previous_completion (run : r.IsExecution (network G root)) {k h : Nat}
    (advance : (node (r.stateAt k) root).mode = .advance (h+1)) :
    ∃ j < k, CompletedAt r root h j := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) root = start root root := run.1 (.inl root)
    simp [init,start] at advance
  | succ k ih =>
    by_cases prior : (node (r.stateAt k) root).mode = .advance (h+1)
    · obtain ⟨j,earlier,closed⟩ := ih prior
      exact ⟨j,earlier.trans (Nat.lt_succ_self k),closed⟩
    · cases hit : r.events.get? k with
      | none => exact (prior (by simpa [Path.stateAt,hit] using advance)).elim
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at advance
        by_cases here : actor G a = root
        · have rootMove := actor_step move
          rw [here] at rootMove
          obtain ⟨rfl,active⟩ := local_advance_origin rootMove prior advance
          exact ⟨k,Nat.lt_succ_self k,active,t,hit⟩
        · rw [other_endpoint move here] at advance
          exact (prior advance).elim

/-- Every actual root completion, in an arbitrary stop-free execution of
the initialized protocol, certifies the full exact next layer and reciprocal
parent registration. This proves the phase invariant for any number of
rounds, without assuming a schedule or a graph diameter. -/
theorem every_root_completion_exact (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h : Nat} (closed : CompletedAt r root h b) :
    ExactThrough (G := G) (root := root) (r.stateAt b) (h+1) ∧ Reciprocal G (r.stateAt b) := by
  induction b using Nat.strong_induction_on generalizing h with
  | ind b ih =>
    obtain ⟨a,before,ready⟩ := root_active_has_advance run closed.1
    apply root_completion_preserves_layer_invariant run live before.le ready _ closed
    cases h with
    | zero =>
      exact layer_invariant_carries_to_advance run (Nat.zero_le a) (initial_layer_invariant run) ready
    | succ h =>
      obtain ⟨j,earlier,previous⟩ := root_advance_has_previous_completion run ready
      exact layer_invariant_carries_to_advance run earlier.le (ih j (earlier.trans before) previous) ready

theorem every_root_advance_invariant (run : r.IsExecution (network G root)) (live : NoStops r)
    {a h : Nat} (ready : (node (r.stateAt a) root).mode = .advance h) :
    ExactThrough (G := G) (root := root) (r.stateAt a) h ∧ Reciprocal G (r.stateAt a) := by
  cases h with
  | zero => exact layer_invariant_carries_to_advance run (Nat.zero_le a) (initial_layer_invariant run) ready
  | succ h =>
    obtain ⟨j,earlier,closed⟩ := root_advance_has_previous_completion run ready
    exact layer_invariant_carries_to_advance run earlier.le (every_root_completion_exact run live closed) ready

end DistributedAlgorithms.LayeredBFS
