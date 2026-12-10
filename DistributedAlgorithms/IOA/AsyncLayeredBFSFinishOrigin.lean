import DistributedAlgorithms.IOA.AsyncLayeredBFSFairInterior

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem done_absorbing {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (done : s.mode = .done) : t.mode = .done := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact done
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact done
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact done
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,ready,_⟩ := move
      rw [done] at ready
      cases ready
    | complete =>
      obtain ⟨_,_,_,_,active,_⟩ := move
      rw [done] at active
      cases active
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact done
    · cases m <;> simp only [handleFrame]
      case phase h => simp [phaseReceived,done]
      case search h => unfold searchReceived; split <;> exact done
      case answer h found => simp [answerReceived,done]
      case done h found => simp [doneReceived,done]
      case finished => simp [done]

theorem done_persists (run : r.IsExecution (network G root))
    {a b : Nat} (span : a ≤ b) {i : Node} (done : (node (r.stateAt a) i).mode = .done) :
    (node (r.stateAt b) i).mode = .done := by
  induction span with
  | refl => exact done
  | @step k _ ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact done_absorbing (actor_step move) ih
      · rwa [other_endpoint move here]

private theorem no_append_finished {s : Local Edge} {d e : Edge} {m : Frame}
    (absent : Frame.finished ∉ s.pending e) (other : Frame.finished ≠ m) :
    Frame.finished ∉ (appendOn s d m).pending e := by
  by_cases same : e = d
  · subst d
    simp [appendOn,absent,other]
  · simpa [appendOn,Function.update_of_ne same] using absent

private theorem start_no_finished {s : Local Edge} {e : Edge} {h : Nat} (i : Node)
    (absent : Frame.finished ∉ s.pending e) :
    Frame.finished ∉ (startLayer G i h s).pending e := by
  unfold startLayer
  split <;> dsimp <;> split <;> simp [absent]

private theorem new_finished_requires_done {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) {e : Edge}
    (absent : Frame.finished ∉ s.pending e) (queued : Frame.finished ∈ t.pending e) :
    t.mode = .done := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (absent queued).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (absent queued).elim
  | send d m =>
    obtain ⟨_,_,tail,old,rfl⟩ := move
    by_cases same : e = d
    · subst d
      exact (absent (by
        rw [old]
        exact List.mem_cons_of_mem _ (by simpa using queued))).elim
    · exact (absent (by simpa [Function.update_of_ne same] using queued)).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,rfl⟩ := move
      exact (start_no_finished i absent queued).elim
    | complete =>
      obtain ⟨_,_,_,h,_,closed⟩ := move
      unfold closeLayer at closed
      split at closed
      · split at closed
        · subst t
          exact (absent queued).elim
        · subst t
          rfl
      · obtain ⟨d,_,rfl⟩ := closed
        exact (no_append_finished (s := {s with mode := .idle}) absent (by intro equal; cases equal) queued).elim
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at queued ⊢
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at queued
      exact (absent queued).elim
    · rw [ite_eq_right stopped] at queued ⊢
      cases m <;> simp only [handleFrame] at queued ⊢
      case phase h =>
        unfold phaseReceived at queued
        split at queued
        · exact (start_no_finished i absent queued).elim
        · exact (absent queued).elim
      case search h =>
        unfold searchReceived at queued
        split at queued
        · exact (no_append_finished (s := {s with depth := some (h+1),parent := some d})
            absent (by intro eq; cases eq) queued).elim
        · exact (no_append_finished absent (by intro eq; cases eq) queued).elim
      case answer h found => simp only [answerReceived] at queued; split at queued <;> exact (absent queued).elim
      case done h found => simp only [doneReceived] at queued; split at queued <;> exact (absent queued).elim
      case finished =>
        by_cases valid : s.mode = .idle ∧ s.parent = some d ∧ (!s.notified) = true
        · rw [ite_eq_left valid]
          rfl
        · rw [ite_eq_right valid] at queued
          exact (absent queued).elim

private theorem queued_finished_requires_done (run : r.IsExecution (network G root))
    (k : Nat) (i : Node) (e : Edge)
    (queued : Frame.finished ∈ (node (r.stateAt k) i).pending e) :
    (node (r.stateAt k) i).mode = .done := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start] at queued
  | succ k ih =>
    by_cases prior : Frame.finished ∈ (node (r.stateAt k) i).pending e
    · exact done_persists run (Nat.le_succ _) (ih prior)
    · cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
        rw [same] at queued
        contradiction
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at queued ⊢
        by_cases here : actor G a = i
        · subst i
          exact new_finished_requires_done (actor_step move) prior queued
        · rw [other_endpoint move here] at queued
          contradiction

private theorem nonroot_finishes_only_on_receive {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t)
    (nonroot : i ≠ root) (before : s.mode ≠ .done) (after : t.mode = .done) :
    ∃ e, a = .receive e .finished := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (before after).elim
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (before after).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,atRoot,_,_,_,_⟩ := move
      exact (nonroot atRoot).elim
    | complete =>
      obtain ⟨_,_,_,_,_,closed⟩ := move
      unfold closeLayer at closed
      rw [ite_eq_right nonroot] at closed
      obtain ⟨_,_,rfl⟩ := closed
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
      case search h => unfold searchReceived at after; split at after <;> exact (before after).elim
      case answer h found => simp only [answerReceived] at after; split at after <;> exact (before after).elim
      case done h found => simp only [doneReceived] at after; split at after <;> exact (before after).elim
      case finished => exact ⟨e,rfl⟩

/-- Every actual terminal endpoint has the root's terminal state in its
causal past, through actual finish-message sends and deliveries. -/
theorem terminal_node_implies_root_terminal (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} (done : (node (r.stateAt k) i).mode = .done) :
    (node (r.stateAt k) root).mode = .done := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    by_cases atRoot : i = root
    · simpa [atRoot] using done
    · cases k with
      | zero =>
        have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
        simp [init,start,atRoot] at done
      | succ k =>
        have carry {j : Nat} {v : Node} (before : j < k+1) (finished : (node (r.stateAt j) v).mode = .done) :
            (node (r.stateAt (k+1)) root).mode = .done :=
          done_persists run before.le (ih j before finished)
        by_cases prior : (node (r.stateAt k) i).mode = .done
        · exact carry (Nat.lt_succ_self _) prior
        · cases hit : r.events.get? k with
          | none => exact (prior (by simpa [Path.stateAt,hit] using done)).elim
          | some event =>
            obtain ⟨a,t⟩ := event
            have move := run.2 _ _ _ hit
            rw [Path.poststate hit] at done
            by_cases here : actor G a = i
            · subst i
              obtain ⟨e,rfl⟩ := nonroot_finishes_only_on_receive (actor_step move) atRoot prior done
              obtain ⟨j,earlier,u,sent,_⟩ :=
                PointToPoint.network_receive_has_earlier_send (endpoints G root) r e run hit
              obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
              change (node (r.stateAt j) (G.source e)).pending e = .finished :: tail at head
              have loaded : Frame.finished ∈ (node (r.stateAt j) (G.source e)).pending e := by
                rw [head]
                exact List.mem_cons_self
              exact carry (earlier.trans (Nat.lt_succ_self _)) (queued_finished_requires_done run j (G.source e) e loaded)
            · exact (prior (by rwa [other_endpoint move here] at done)).elim

private theorem local_notified_is_done {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (prior : s.notified = true → s.mode = .done)
    (next : t.notified = true) : t.mode = .done := by
  by_cases was : s.notified = true
  · exact done_absorbing move (prior was)
  · cases a with
    | invoke _ x => exact x.elim
    | stop _ =>
      obtain ⟨_,rfl⟩ := move
      exact (was next).elim
    | respond _ _ =>
      obtain ⟨_,_,_,_,_,rfl⟩ := move
      exact (was next).elim
    | send _ _ =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact (was next).elim
    | internal _ cmd =>
      cases cmd with
      | begin =>
        obtain ⟨_,_,_,h,_,rfl⟩ := move
        unfold startLayer at next
        split at next <;> exact (was next).elim
      | complete =>
        obtain ⟨_,_,_,h,_,close⟩ := move
        unfold closeLayer at close
        split at close
        · split at close
          · subst t
            exact (was next).elim
          · subst t
            rfl
        · obtain ⟨_,_,rfl⟩ := close
          exact (was next).elim
    | receive e frame =>
      obtain ⟨_,rfl⟩ := move
      unfold receiveFrame at next ⊢
      by_cases stopped : s.stopped = true
      · rw [ite_eq_left stopped] at next
        exact (was next).elim
      · rw [ite_eq_right stopped] at next ⊢
        cases frame <;> simp only [handleFrame] at next ⊢
        case phase h =>
          unfold phaseReceived at next
          split at next
          · unfold startLayer at next
            split at next <;> exact (was next).elim
          · exact (was next).elim
        case search h => unfold searchReceived at next; split at next <;> exact (was next).elim
        case answer h f => simp only [answerReceived] at next; split at next <;> exact (was next).elim
        case done h f => simp only [doneReceived] at next; split at next <;> exact (was next).elim
        case finished =>
          by_cases valid : s.mode = .idle ∧ s.parent = some e ∧ (!s.notified) = true
          · rw [ite_eq_left valid]
            rfl
          · rw [ite_eq_right valid] at next
            exact (was next).elim

theorem notified_implies_done (run : r.IsExecution (network G root))
    (k : Nat) (i : Node) (notified : (node (r.stateAt k) i).notified = true) :
    (node (r.stateAt k) i).mode = .done := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start] at notified
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      rw [same] at notified ⊢
      exact ih notified
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at notified ⊢
      by_cases here : actor G a = i
      · subst i
        exact local_notified_is_done (actor_step move) ih notified
      · rw [other_endpoint move here] at notified ⊢
        exact ih notified

private theorem first_child_finish_enters {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (nonroot : i ≠ root)
    (before : s.mode ≠ .done) (after : t.mode = .done) :
    t = finishNotify G i s ∧ ∃ e, s.parent = some e := by
  obtain ⟨e,rfl⟩ := nonroot_finishes_only_on_receive move nonroot before after
  obtain ⟨_,rfl⟩ := move
  unfold receiveFrame at after ⊢
  by_cases stopped : s.stopped = true
  · rw [ite_eq_left stopped] at after
    exact (before after).elim
  · rw [ite_eq_right stopped] at after ⊢
    simp only [handleFrame] at after ⊢
    by_cases valid : s.mode = .idle ∧ s.parent = some e ∧ (!s.notified) = true
    · rw [ite_eq_left valid]
      exact ⟨rfl,e,valid.2.1⟩
    · rw [ite_eq_right valid] at after
      exact (before after).elim

/-- A terminal nonroot has an earlier entry that enqueued its child
notifications. -/
theorem nonroot_done_has_finish_entry (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} (nonroot : i ≠ root) (done : (node (r.stateAt k) i).mode = .done) :
    ∃ j < k, node (r.stateAt (j+1)) i = finishNotify G i (node (r.stateAt j) i) ∧
      ∃ e, (node (r.stateAt j) i).parent = some e := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start,nonroot] at done
  | succ k ih =>
    by_cases prior : (node (r.stateAt k) i).mode = .done
    · obtain ⟨j,earlier,entry⟩ := ih prior
      exact ⟨j,earlier.trans (Nat.lt_succ_self _),entry⟩
    · cases hit : r.events.get? k with
      | none => exact (prior (by simpa [Path.stateAt,hit] using done)).elim
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        have post := Path.poststate hit
        rw [post] at done
        by_cases here : actor G a = i
        · subst i
          refine ⟨k,Nat.lt_succ_self _,?_⟩
          rw [post]
          exact first_child_finish_enters (actor_step move) nonroot prior done
        · exact (prior (by rwa [other_endpoint move here] at done)).elim

theorem nonroot_done_has_parent (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} (nonroot : i ≠ root) (done : (node (r.stateAt k) i).mode = .done) :
    ∃ e, (node (r.stateAt k) i).parent = some e := by
  obtain ⟨j,earlier,_,e,parent⟩ := nonroot_done_has_finish_entry run nonroot done
  exact ⟨e,parent_persists run earlier.le parent⟩

end DistributedAlgorithms.LayeredBFS
