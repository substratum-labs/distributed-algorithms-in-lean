import DistributedAlgorithms.IOA.AsyncLayeredBFSFinalTree

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def flowsDown : Frame → Bool
  | .phase _ | .finished => true
  | _ => false

private theorem append_other {s : Local Edge} {d e : Edge} {m f : Frame}
    (absent : m ∉ s.pending e) (other : m ≠ f) :
    m ∉ (appendOn s d f).pending e := by
  by_cases same : e = d
  · subst d
    simp [appendOn,absent,other]
  · simpa [appendOn,Function.update_of_ne same] using absent

private theorem down_at_start {s : Local Edge} {e : Edge} {m : Frame} {h : Nat}
    (i : Node) (down : flowsDown m = true) (absent : m ∉ s.pending e)
    (loaded : m ∈ (startLayer G i h s).pending e) :
    childPort G i (startLayer G i h s) e := by
  unfold startLayer at loaded ⊢
  split
  · rename_i field
    rw [ite_eq_left field] at loaded
    change m ∈ (if searchEligible G i s e then s.pending e ++ [.search h] else s.pending e) at loaded
    split at loaded
    · rw [List.mem_append,List.mem_singleton] at loaded
      rcases loaded with prior | rfl
      · exact (absent prior).elim
      · cases down
    · exact (absent loaded).elim
  · rename_i field
    rw [ite_eq_right field] at loaded
    change m ∈ (if childPort G i s e then s.pending e ++ [.phase h] else s.pending e) at loaded
    split at loaded
    · rename_i registered
      exact registered
    · exact (absent loaded).elim

omit [DecidableEq Edge] in
private theorem down_at_finish {s : Local Edge} {e : Edge} {m : Frame}
    (i : Node) (absent : m ∉ s.pending e)
    (loaded : m ∈ (finishNotify G i s).pending e) :
    childPort G i (finishNotify G i s) e := by
  change m ∈ (if childPort G i s e then s.pending e ++ [.finished] else s.pending e) at loaded
  split at loaded
  · rename_i registered
    exact registered
  · exact (absent loaded).elim

private theorem newly_queued_control_is_child {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) {e : Edge} {m : Frame} (down : flowsDown m = true)
    (absent : m ∉ s.pending e) (loaded : m ∈ t.pending e) : childPort G i t e := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (absent loaded).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (absent loaded).elim
  | send d frame =>
    obtain ⟨_,_,tail,old,rfl⟩ := move
    by_cases same : e = d
    · subst d
      exact (absent (by rw [old]; exact List.mem_cons_of_mem _ (by simpa using loaded))).elim
    · exact (absent (by simpa [Function.update_of_ne same] using loaded)).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,_,rfl⟩ := move
      exact down_at_start i down absent loaded
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := move
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          exact (absent loaded).elim
        · subst t
          exact down_at_finish i absent loaded
      · obtain ⟨d,_,rfl⟩ := close
        exact (append_other (s := {s with mode := .idle}) absent (by rintro rfl; cases down) loaded).elim
  | receive d frame =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at loaded ⊢
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at loaded
      exact (absent loaded).elim
    · rw [ite_eq_right stopped] at loaded ⊢
      cases frame <;> simp only [handleFrame] at loaded ⊢
      case phase j =>
        unfold phaseReceived at loaded ⊢
        split at loaded
        · rename_i guard
          rw [ite_eq_left guard]
          exact down_at_start i down absent loaded
        · exact (absent loaded).elim
      case search h =>
        unfold searchReceived at loaded
        split at loaded
        · exact (append_other (s := {s with depth := some (h+1),parent := some d}) absent
            (by rintro rfl; cases down) loaded).elim
        · exact (append_other absent (by rintro rfl; cases down) loaded).elim
      case answer j found => simp only [answerReceived] at loaded; split at loaded <;> exact (absent loaded).elim
      case done j found => simp only [doneReceived] at loaded; split at loaded <;> exact (absent loaded).elim
      case finished =>
        by_cases valid : s.mode = .idle ∧ s.parent = some d ∧ (!s.notified) = true
        · rw [ite_eq_left valid] at loaded ⊢
          exact down_at_finish i absent loaded
        · rw [ite_eq_right valid] at loaded
          exact (absent loaded).elim

private theorem queued_down_control_is_child (run : r.IsExecution (network G root)) {i : Node} {e : Edge}
    (k : Nat) {m : Frame} (down : flowsDown m = true)
    (loaded : m ∈ (node (r.stateAt k) i).pending e) :
    childPort G i (node (r.stateAt k) i) e := by
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [initial,start] at loaded
  | succ k ih =>
    by_cases prior : m ∈ (node (r.stateAt k) i).pending e
    · obtain ⟨source,flag⟩ := ih prior
      exact ⟨source,child_registration_persists run (Nat.le_succ k) flag⟩
    · cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
        rw [same] at loaded
        contradiction
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at loaded ⊢
        by_cases here : actor G a = i
        · subst i
          exact newly_queued_control_is_child (actor_step move) down prior loaded
        · rw [other_endpoint move here] at loaded
          contradiction

/-- Downward control traffic always uses actual final-tree child ports. -/
theorem downward_send_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h j : Nat} {e : Edge} {m : Frame} {t : Config Node Edge}
    (finish : RootFinishesAt r root b h) (hit : r.events.get? j = some (.send e m,t))
    (down : flowsDown m = true) :
    (node (r.stateAt b) (G.target e)).parent = some e := by
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt j) (G.source e)).pending e = m :: tail at head
  have loaded : m ∈ (node (r.stateAt j) (G.source e)).pending e := by rw [head]; exact List.mem_cons_self
  have child := queued_down_control_is_child run j down loaded
  have parent := (registered_child_has_parent run live j (G.source e) e child.2).2
  exact every_installed_parent_in_final_tree run live finish parent

/-- Upward returns only traverse the reverse ports of final-tree edges. -/
theorem upward_send_in_final_tree (run : r.IsExecution (network G root)) (live : NoStops r)
    {b h j tag : Nat} {e : Edge} {found : Bool} {t : Config Node Edge}
    (finish : RootFinishesAt r root b h) (hit : r.events.get? j = some (.send e (.done tag found),t)) :
    (node (r.stateAt b) (G.target (G.reverse e))).parent = some (G.reverse e) := by
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ hit)
  change (node (r.stateAt j) (G.source e)).pending e = .done tag found :: tail at head
  have loaded : reply .child tag found ∈ (node (r.stateAt j) (G.source e)).pending e := by
    rw [head]
    exact List.mem_cons_self
  obtain ⟨p,_,_,_,_,origin⟩ := pending_reply_origin run .child loaded
  have parent := origin.2.2.1
  have onReverse : (node (r.stateAt p) (G.target (G.reverse e))).parent = some (G.reverse e) := by
    rw [G.target_reverse]
    exact parent
  exact every_installed_parent_in_final_tree run live finish onReverse

end DistributedAlgorithms.LayeredBFS
