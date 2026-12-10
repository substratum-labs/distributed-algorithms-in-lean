import DistributedAlgorithms.IOA.AsyncLayeredBFSFrontier

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem close_children {i : Node} {h : Nat} {s t : Local Edge}
    (close : closeLayer G root i h s t) : t.children = s.children := by
  unfold closeLayer at close
  split at close
  · split at close <;> subst t <;> rfl
  · obtain ⟨_,_,rfl⟩ := close
    rfl

/-- A child registration is monotone. Its only possible addition is the
reverse port of an actual positive reply accepted in the matching phase. -/
theorem local_children_change {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) :
    t.children = s.children ∨
      ∃ e h, a = .receive e (.answer h true) ∧
        s.mode = .active h ∧ s.waitAnswer (G.reverse e) = true ∧
        t.children = Function.update s.children (G.reverse e) true := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact Or.inl rfl
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    exact Or.inl rfl
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact Or.inl rfl
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,_,rfl⟩ := move
      apply Or.inl
      unfold startLayer
      split <;> rfl
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := move
      exact Or.inl (close_children closes)
  | receive e m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame
    split
    · exact Or.inl rfl
    · cases m <;> simp only [handleFrame]
      case phase h =>
        apply Or.inl
        unfold phaseReceived
        split
        · unfold startLayer
          split <;> rfl
        · rfl
      case search h =>
        apply Or.inl
        unfold searchReceived
        split <;> rfl
      case answer h found =>
        simp only [answerReceived]
        split
        · rename_i guard
          cases found
          · exact Or.inl rfl
          · exact Or.inr ⟨e,h,rfl,guard.1,guard.2,rfl⟩
        · exact Or.inl rfl
      case done h found =>
        apply Or.inl
        simp only [doneReceived]
        split <;> rfl
      case finished =>
        apply Or.inl
        split <;> rfl

theorem child_registration_persists (run : r.IsExecution (network G root))
    {a b : Nat} (later : a ≤ b) {i : Node} {e : Edge}
    (registered : (node (r.stateAt a) i).children e = true) :
    (node (r.stateAt b) i).children e = true := by
  induction later with
  | refl => exact registered
  | @step k _ ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        rcases local_children_change (actor_step step) with unchanged | ⟨d,_,_,_,_,post⟩
        · rwa [unchanged]
        · rw [post]
          by_cases same : e = G.reverse d
          · simp [same]
          · rwa [Function.update_of_ne same]
      · rwa [other_endpoint step here]

theorem parent_persists (run : r.IsExecution (network G root))
    {a b : Nat} (later : a ≤ b) {i : Node} {e : Edge}
    (parent : (node (r.stateAt a) i).parent = some e) :
    (node (r.stateAt b) i).parent = some e := by
  obtain ⟨_,h,_,depth⟩ := actual_parent_depth run a parent
  induction later with
  | refl => exact parent
  | @step k span ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · have localMove := actor_step step
        rw [here] at localMove
        rcases local_memory_change localMove with unchanged | ⟨_,_,_,_,fresh,_,_⟩
        · exact (congrArg Prod.snd unchanged).trans ih
        · have stays := depth_persists run span depth
          rw [fresh] at stays
          contradiction
      · rwa [other_endpoint step here]

private theorem search_installs_parent (run : r.IsExecution (network G root)) (live : NoStops r)
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (delivery : r.events.get? k = some (.receive e (.search h),t))
    (unseen : (node (r.stateAt k) (G.target e)).depth = none) :
    (node (r.stateAt (k+1)) (G.target e)).parent = some e := by
  obtain ⟨_,post⟩ := actor_step (run.2 _ _ _ delivery)
  change node t (G.target e) =
    receiveFrame G (G.target e) e (.search h) (node (r.stateAt k) (G.target e)) at post
  rw [Path.poststate delivery,post]
  simp [receiveFrame,actual_running run live k (G.target e),handleFrame,searchReceived,unseen,appendOn]

/-- Every child flag in an actual stop-free run has a genuine, persistent
reverse-parent witness. The witness follows the positive answer back to the
search reception that installed the child's parent. -/
theorem registered_child_has_parent (run : r.IsExecution (network G root)) (live : NoStops r)
    (k : Nat) (i : Node) (e : Edge) (child : (node (r.stateAt k) i).children e = true) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).parent = some e := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start] at child
  | succ k ih =>
    have prior (already : (node (r.stateAt k) i).children e = true) :
        G.source e = i ∧ (node (r.stateAt (k+1)) (G.target e)).parent = some e := by
      obtain ⟨edge,parent⟩ := ih already
      exact ⟨edge,parent_persists run (Nat.le_succ k) parent⟩
    cases hit : r.events.get? k with
    | none => exact prior (by simpa [Path.stateAt,hit] using child)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at child
      by_cases here : actor G a = i
      · subst i
        rcases local_children_change (actor_step move) with unchanged | ⟨d,h,rfl,_,_,post⟩
        · exact prior (by rwa [unchanged] at child)
        · by_cases same : e = G.reverse d
          · subst e
            have answer : r.events.get? k = some (.receive d (reply .search h true),t) := hit
            obtain ⟨j,l,gen,sent,action,u,v,produced,_,origin⟩ :=
              received_reply_origin run .search answer
            have first : action = .receive (G.reverse d) (.search h) ∧
                (node (r.stateAt j) (G.source d)).depth = none := by
              simpa [ReplyOrigin] using origin
            have found : r.events.get? j = some (.receive (G.reverse d) (.search h),u) :=
              first.1 ▸ produced
            have unseen : (node (r.stateAt j) (G.target (G.reverse d))).depth = none := by
              rw [G.target_reverse]
              exact first.2
            have installed := search_installs_parent run live found unseen
            exact ⟨G.source_reverse d,
              parent_persists run (Nat.succ_le_succ (gen.trans sent).le) installed⟩
          · exact prior (by rwa [post,Function.update_of_ne same] at child)
      · exact prior (by rwa [other_endpoint move here] at child)

/-- Closing an interior phase waits for a completed phase of the same layer
at every child present when that node entered the phase. -/
theorem interior_children_completed {i : Node} {h a b : Nat}
    {s : Local Edge} {t : Config Node Edge}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (began : node (r.stateAt a) i = startLayer G i h s)
    (interior : s.depth ≠ some h)
    (closed : r.events.get? b = some (.internal i .complete,t))
    (last : (node (r.stateAt b) i).mode = .active h)
    {e : Edge} (child : childPort G i s e) :
    ∃ j < b, ∃ u, r.events.get? j = some (.internal (G.target e) .complete,u) ∧
      (node (r.stateAt j) (G.target e)).mode = .active h ∧
      (node (r.stateAt j) (G.target e)).parent = some e := by
  have first : (node (r.stateAt a) i).mode = .active h := by
    rw [began]
    simp [startLayer,interior]
  have waits : waiting .child (node (r.stateAt a) i) e = true := by
    rw [began]
    exact (start_layer_waiting h s i e).2.mpr ⟨interior,child⟩
  obtain ⟨_,_,ready,_,_,_⟩ := actor_step (run.2 _ _ _ closed)
  obtain ⟨j,l,k,gen,send,_,upper,found,event,u,_,_,produced,_,_,origin⟩ :=
    phase_barrier_reply_origins run span first last ready .child e child.1 waits
  rcases origin with ⟨eventEq,active,parent,_,_⟩
  refine ⟨j,gen.trans (send.trans upper),u,eventEq ▸ produced,active,?_⟩
  simpa only [G.reverse_reverse] using parent

end DistributedAlgorithms.LayeredBFS
