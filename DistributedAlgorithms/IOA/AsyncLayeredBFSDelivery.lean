import DistributedAlgorithms.IOA.AsyncLayeredBFSRootProgress

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem append_keeps_prefix (s : Local Edge) (e d : Edge) (m : Frame) :
    s.pending e <+: (appendOn s d m).pending e := by
  by_cases same : e = d
  · subst d
    simp [appendOn]
  · simp [appendOn,Function.update_of_ne same]

private theorem start_keeps_prefix (s : Local Edge) (i : Node) (h : Nat) (e : Edge) :
    s.pending e <+: (startLayer G i h s).pending e := by
  unfold startLayer
  split <;> dsimp <;> split <;> simp

omit [DecidableEq Edge] in
private theorem finish_keeps_prefix (s : Local Edge) (i : Node) (e : Edge) :
    s.pending e <+: (finishNotify G i s).pending e := by
  unfold finishNotify
  dsimp
  split <;> simp

private theorem local_pending_prefix {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root i s a t) (e : Edge) (other : ∀ m, a ≠ .send e m) :
    s.pending e <+: t.pending e := by
  cases a with
  | invoke _ x => exact x.elim
  | send d m =>
    obtain ⟨_,_,tail,_,rfl⟩ := step
    have ne : e ≠ d := fun same => other m (by rw [same])
    simp [Function.update_of_ne ne]
  | stop _ =>
    obtain ⟨_,rfl⟩ := step
    rfl
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    rfl
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,rfl⟩ := step
      exact start_keeps_prefix s i h e
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := step
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          rfl
        · subst t
          exact finish_keeps_prefix s i e
      · obtain ⟨d,_,rfl⟩ := close
        exact append_keeps_prefix _ e (G.reverse d) _
  | receive d m =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveFrame
    split
    · rfl
    · cases m <;> simp only [handleFrame]
      case phase j =>
        unfold phaseReceived
        split
        · exact start_keeps_prefix s i j e
        · rfl
      case search j =>
        unfold searchReceived
        split <;> exact append_keeps_prefix _ e (G.reverse d) _
      case answer j found => simp only [answerReceived]; split <;> rfl
      case done j found => simp only [doneReceived]; split <;> rfl
      case finished =>
        split
        · exact finish_keeps_prefix s i e
        · rfl

theorem pending_prefix {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) (e : Edge) (other : ∀ m, a ≠ .send e m) :
    (node s (G.source e)).pending e <+: (node t (G.source e)).pending e := by
  by_cases here : actor G a = G.source e
  · have localMove := actor_step move
    rw [here] at localMove
    exact local_pending_prefix localMove e other
  · rw [other_endpoint move here]

abbrev SendAt (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) (k : Nat) : Prop :=
  ∃ m t, r.events.get? k = some (.send e m,t)

theorem pending_until_send (run : r.IsExecution (network G root)) {e : Edge}
    {a b : Nat} (later : a ≤ b) (noSend : ∀ k, a ≤ k → k < b → ¬ SendAt r e k) :
    (node (r.stateAt a) (G.source e)).pending e <+: (node (r.stateAt b) (G.source e)).pending e := by
  induction later with
  | refl => rfl
  | @step k later ih =>
    have earlier := ih (fun j after before => noSend j after (by omega))
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using earlier
    | some event =>
      obtain ⟨label,t⟩ := event
      rw [Path.poststate hit]
      refine earlier.trans (pending_prefix (run.2 _ _ _ hit) e ?_)
      rintro m rfl
      exact noSend k later (Nat.lt_succ_self _) ⟨m,t,hit⟩

section Fair
variable [Countable Node] [Countable Edge]

def sendTask (e : Edge) : (tasks G root).Task :=
  ⟨.inl (G.source e), .inl ⟨e,rfl⟩⟩

theorem send_enabled {s : Config Node Edge} {e : Edge}
    (waiting : (node s (G.source e)).pending e ≠ []) (active : (node s (G.source e)).stopped = false) :
    (tasks G root).Enabled (sendTask (G := G) (root := root) e) s := by
  cases head : (node s (G.source e)).pending e with
  | nil => exact (waiting head).elim
  | cons m tail =>
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root))
      (PointToPoint.localTasks (endpoints G root) (processTasks G root))
      s (.inl (G.source e)) (.inl ⟨e,rfl⟩)).2
    refine ⟨.send e m, {node s (G.source e) with pending := Function.update (node s (G.source e)).pending e tail},
      ?_,rfl,active,tail,head,rfl⟩
    change taskOf G (G.source e) (.send e m : Act Node Edge) = some (.inl ⟨e,rfl⟩)
    simp [taskOf]

private theorem first_send_after (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {e : Edge} {a : Nat} (waiting : (node (r.stateAt a) (G.source e)).pending e ≠ []) :
    ∃ j ≥ a, SendAt r e j ∧ ∀ k, a ≤ k → k < j → ¬ SendAt r e k := by
  classical
  have someSend : ∃ j, a ≤ j ∧ SendAt r e j := by
    rcases fair.2 (sendTask (G := G) (root := root) e) with acts | off
    · obtain ⟨j,later,label,t,hit,member⟩ := acts a
      change taskOf G (G.source e) label = some (.inl ⟨e,rfl⟩) at member
      cases label with
      | invoke _ x => exact x.elim
      | send d m =>
        by_cases owns : G.source d = G.source e
        · have same : d = e := by simpa [taskOf,owns] using member
          subst d
          exact ⟨j,later,m,t,hit⟩
        · simp [taskOf,owns] at member
      | internal i cmd => by_cases here : i = G.source e <;> simp [taskOf,here] at member
      | respond i x => by_cases here : i = G.source e <;> simp [taskOf,here] at member
      | stop | receive => simp [taskOf] at member
    · by_contra! absent
      obtain ⟨j,later,disabled⟩ := off a
      obtain ⟨extra,extended⟩ := pending_until_send fair.1 later
        (fun k after _ ⟨m,t,hit⟩ => absent k after m t hit)
      have nonempty : (node (r.stateAt j) (G.source e)).pending e ≠ [] := by
        intro empty
        rw [empty,List.append_eq_nil_iff] at extended
        exact waiting extended.1
      exact disabled (send_enabled nonempty (actual_running fair.1 live j (G.source e)))
  obtain ⟨after,occurs⟩ := Nat.find_spec someSend
  exact ⟨Nat.find someSend,after,occurs,fun _ after earlier hit => Nat.find_min someSend earlier ⟨after,hit⟩⟩

private theorem pending_eventually_sent (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {e : Edge} {a p : Nat} {packet : Frame}
    (waiting : ((node (r.stateAt a) (G.source e)).pending e)[p]? = some packet) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.send e packet,t) := by
  induction p generalizing a with
  | zero =>
    have nonempty : (node (r.stateAt a) (G.source e)).pending e ≠ [] := by
      intro empty
      rw [empty] at waiting
      simp only [List.getElem?_nil, reduceCtorEq] at waiting
    obtain ⟨j,later,⟨m,t,send⟩,quiet⟩ := first_send_after fair live nonempty
    obtain ⟨extra,extension⟩ := pending_until_send fair.1 later quiet
    obtain ⟨_,_,tail,head,_⟩ := actor_step (fair.1.2 _ _ _ send)
    have entry := congrArg (fun (xs : List Frame) => xs[0]?) (extension.trans head)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting] at entry
    exact ⟨j,later,t,(Option.some.inj entry) ▸ send⟩
  | succ p ih =>
    have nonempty : (node (r.stateAt a) (G.source e)).pending e ≠ [] := by
      intro empty
      rw [empty] at waiting
      simp only [List.getElem?_nil, reduceCtorEq] at waiting
    obtain ⟨j,later,⟨m,t,send⟩,quiet⟩ := first_send_after fair live nonempty
    obtain ⟨extra,extension⟩ := pending_until_send fair.1 later quiet
    obtain ⟨_,_,tail,head,post⟩ := actor_step (fair.1.2 _ _ _ send)
    have next : ((node (r.stateAt (j+1)) (G.source e)).pending e)[p]? = some packet := by
      simp only [actor] at post
      rw [Path.poststate send,post]
      change (Function.update (node (r.stateAt j) (G.source e)).pending e tail e)[p]? = some packet
      rw [Function.update_self]
      have entry := congrArg (fun (xs : List Frame) => xs[p+1]?) (extension.trans head)
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting] at entry
      exact entry.symm
    obtain ⟨k,larger,u,hit⟩ := ih next
    exact ⟨k,by omega,u,hit⟩

/-- Every actual pending frame is sent and delivered on its port. -/
theorem pending_eventually_delivered (fair : r.IsFairExecution (tasks G root)) (live : NoStops r)
    {e : Edge} {a : Nat} {packet : Frame} (waiting : packet ∈ (node (r.stateAt a) (G.source e)).pending e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet,t) := by
  obtain ⟨p,index⟩ := List.mem_iff_getElem?.mp waiting
  obtain ⟨j,later,t,send⟩ := pending_eventually_sent fair live (e := e) index
  obtain ⟨k,after,s,received,_⟩ := PointToPoint.network_send_eventually_received
    (endpoints G root) (processTasks G root) r e fair send
  exact ⟨k,later.trans after.le,s,received⟩

end Fair

end DistributedAlgorithms.LayeredBFS
