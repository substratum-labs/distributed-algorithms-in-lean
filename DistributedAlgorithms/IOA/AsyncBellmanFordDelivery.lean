import DistributedAlgorithms.IOA.AsyncBellmanFordHistory

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

/-- Execution assumption for the liveness theorem. Stops remain in the model. -/
def NoStops (r : Path (Config Node Edge) (Act Node Edge)) : Prop :=
  ∀ k i t, r.events.get? k ≠ some (.stop i,t)

theorem running (run : r.IsExecution (network G root w)) (live : NoStops r) (k : Nat) (i : Node) :
    (node (r.stateAt k) i).stopped = false := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = initial G root i := run.1 (.inl i)
    rw [init]
    rfl
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : owner G a = i
      · subst i
        have localMove := owner_step move
        cases a with
        | invoke _ x | internal _ x | respond _ x => exact x.elim
        | stop i => exact (live k i t hit).elim
        | send e m =>
          obtain ⟨_,_,tail,queued,post⟩ := localMove
          rw [post]
          exact ih
        | receive e m =>
          rw [localMove.2]
          simp only [relax]
          split <;> exact ih
      · rw [other_node move here]
        exact ih

private theorem pending_prefix {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root w).step s a t) (e : Edge) (other : ∀ m, a ≠ .send e m) :
    (node s (G.source e)).pending e <+: (node t (G.source e)).pending e := by
  by_cases here : owner G a = G.source e
  · have localMove := owner_step move
    cases a with
    | invoke _ x | internal _ x | respond _ x => exact x.elim
    | stop _ =>
      rw [← here, localMove.2]
    | send d m =>
      obtain ⟨_,_,tail,_,post⟩ := localMove
      have different : e ≠ d := fun eq => other m (by rw [eq])
      rw [← here,post]
      simp [Function.update_of_ne different]
    | receive d m =>
      rw [← here,localMove.2]
      simp only [relax]
      split
      · simp only
        split
        · exact List.prefix_append _ _
        · rfl
      · rfl
  · rw [other_node move here]

private abbrev SendAt (r : Path (Config Node Edge) (Act Node Edge)) (e : Edge) (k : Nat) : Prop :=
  ∃ m t, r.events.get? k = some (.send e m,t)

private theorem pending_until_send (run : r.IsExecution (network G root w)) {e : Edge}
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

def sendTask (e : Edge) : (tasks G root w).Task :=
  ⟨.inl (G.source e), ⟨e,rfl⟩⟩

private theorem send_enabled {s : Config Node Edge} {e : Edge}
    (waiting : (node s (G.source e)).pending e ≠ []) (active : (node s (G.source e)).stopped = false) :
    (tasks G root w).Enabled (sendTask (G := G) (root := root) (w := w) e) s := by
  cases head : (node s (G.source e)).pending e with
  | nil => exact (waiting head).elim
  | cons m tail =>
    apply (family_task_enabled_iff (PointToPoint.compatible (endpoints G root w))
      (PointToPoint.localTasks (endpoints G root w) (processTasks G root w))
      s (.inl (G.source e)) ⟨e,rfl⟩).2
    exact ⟨.send e m, {node s (G.source e) with pending := Function.update (node s (G.source e)).pending e tail},
      rfl,rfl,active,tail,head,rfl⟩

private theorem first_send_after (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {e : Edge} {a : Nat} (waiting : (node (r.stateAt a) (G.source e)).pending e ≠ []) :
    ∃ j ≥ a, SendAt r e j ∧ ∀ k, a ≤ k → k < j → ¬ SendAt r e k := by
  classical
  have someSend : ∃ j, a ≤ j ∧ SendAt r e j := by
    rcases fair.2 (sendTask (G := G) (root := root) (w := w) e) with acts | off
    · obtain ⟨j,later,label,t,hit,member⟩ := acts a
      change (processTasks G root w (G.source e)).member ⟨e,rfl⟩ label at member
      cases label <;> simp only [processTasks] at member
      next d m =>
        subst d
        exact ⟨j,later,m,t,hit⟩
    · by_contra! absent
      obtain ⟨j,later,disabled⟩ := off a
      obtain ⟨extra,extended⟩ := pending_until_send fair.1 later
        (fun k after _ ⟨m,t,hit⟩ => absent k after m t hit)
      have nonempty : (node (r.stateAt j) (G.source e)).pending e ≠ [] := by
        intro empty
        rw [empty,List.append_eq_nil_iff] at extended
        exact waiting extended.1
      exact disabled (send_enabled nonempty (running fair.1 live j (G.source e)))
  obtain ⟨after,occurs⟩ := Nat.find_spec someSend
  exact ⟨Nat.find someSend,after,occurs,fun _ after earlier hit => Nat.find_min someSend earlier ⟨after,hit⟩⟩

private theorem pending_eventually_sent (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {e : Edge} {a p : Nat} {packet : ℝ≥0}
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
    obtain ⟨_,_,tail,head,_⟩ := owner_step (fair.1.2 _ _ _ send)
    have entry := congrArg (fun (xs : List ℝ≥0) => xs[0]?) (extension.trans head)
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting] at entry
    exact ⟨j,later,t,(Option.some.inj entry) ▸ send⟩
  | succ p ih =>
    have nonempty : (node (r.stateAt a) (G.source e)).pending e ≠ [] := by
      intro empty
      rw [empty] at waiting
      simp only [List.getElem?_nil, reduceCtorEq] at waiting
    obtain ⟨j,later,⟨m,t,send⟩,quiet⟩ := first_send_after fair live nonempty
    obtain ⟨extra,extension⟩ := pending_until_send fair.1 later quiet
    obtain ⟨_,_,tail,head,post⟩ := owner_step (fair.1.2 _ _ _ send)
    have next : ((node (r.stateAt (j+1)) (G.source e)).pending e)[p]? = some packet := by
      simp only [owner] at post
      rw [Path.poststate send,post]
      change (Function.update (node (r.stateAt j) (G.source e)).pending e tail e)[p]? = some packet
      rw [Function.update_self]
      have entry := congrArg (fun (xs : List ℝ≥0) => xs[p+1]?) (extension.trans head)
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp waiting).1,waiting] at entry
      exact entry.symm
    obtain ⟨k,larger,u,hit⟩ := ih next
    exact ⟨k,by omega,u,hit⟩

/-- Every actual pending advertisement is sent and delivered on its port. -/
theorem pending_eventually_delivered (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    {e : Edge} {a : Nat} {packet : ℝ≥0} (waiting : packet ∈ (node (r.stateAt a) (G.source e)).pending e) :
    ∃ k ≥ a, ∃ t, r.events.get? k = some (.receive e packet,t) := by
  obtain ⟨p,index⟩ := List.mem_iff_getElem?.mp waiting
  obtain ⟨j,later,t,send⟩ := pending_eventually_sent fair live (e := e) index
  obtain ⟨k,after,s,received,_⟩ := PointToPoint.network_send_eventually_received
    (endpoints G root w) (processTasks G root w) r e fair send
  exact ⟨k,later.trans after.le,s,received⟩

end Fair

section Timed
variable [Countable Node] [Countable Edge]
variable {time : Nat → ℝ≥0} {bound : (tasks G root w).Task → Option Duration}

private theorem send_member_iff (e : Edge) (a : Act Node Edge) :
    (tasks G root w).member (sendTask (G := G) (root := root) (w := w) e) a ↔ ∃ m, a = .send e m := by
  change (processTasks G root w (G.source e)).member ⟨e,rfl⟩ a ↔ _
  cases a <;> simp [processTasks]

private theorem first_send_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    {start : Nat} {m : ℝ≥0} {tail : List ℝ≥0}
    (queued : (node (r.stateAt start) (G.source e)).pending e = m::tail) :
    ∃ j ≥ start, ∃ t extra, r.events.get? j = some (.send e m,t) ∧ time (j+1) ≤ time start+ell.val ∧
      (node t (G.source e)).pending e = tail++extra := by
  obtain ⟨j,later,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (send_enabled (by simp [queued]) (running run live start (G.source e)))
  obtain ⟨extra,holds⟩ := pending_until_send run later (by
    rintro k after earlier ⟨message,s,sends⟩
    exact first k after earlier ⟨_,s,sends,Or.inl ((send_member_iff e _).mpr ⟨message,rfl⟩)⟩)
  have belongs : (tasks G root w).member (sendTask (G := G) (root := root) (w := w) e) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra noSend
      have same : (node (r.stateAt start) (G.source e)).pending e <+: (node t (G.source e)).pending e :=
        (show (node (r.stateAt start) (G.source e)).pending e <+:
          (node (r.stateAt j) (G.source e)).pending e from ⟨extra,holds⟩).trans
          (pending_prefix (run.2 _ _ _ hit) e (fun m eq => noSend ((send_member_iff e _).mpr ⟨m,eq⟩)))
      obtain ⟨tail',before⟩ := same
      have still : (node t (G.source e)).pending e ≠ [] := by
        rw [← before,queued]
        simp
      have active := running run live (j+1) (G.source e)
      rw [Path.poststate hit] at active
      exact disabled (send_enabled still active)
  obtain ⟨packet,rfl⟩ := (send_member_iff e _).mp belongs
  obtain ⟨_,_,rest,head,post⟩ := owner_step (run.2 _ _ _ hit)
  simp only [owner] at head post
  rw [queued,head] at holds
  have parts := List.cons.inj holds
  exact ⟨j,later,t,extra,parts.1.symm ▸ hit,due,by rw [post]; simpa using parts.2.symm⟩

/-- An advertisement already in the local FIFO is sent within one task
deadline per preceding entry, including the advertisement itself. -/
theorem pending_sent_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (clock : r.Admissible (tasks G root w) bound time) (e : Edge) {ell : Duration}
    (cap : bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (ahead : List ℝ≥0) {start : Nat} {m : ℝ≥0} {tail : List ℝ≥0}
    (queued : (node (r.stateAt start) (G.source e)).pending e = ahead++m::tail) :
    ∃ j ≥ start, ∃ t, r.events.get? j = some (.send e m,t) ∧
      time (j+1) ≤ time start+(↑(ahead.length+1) : ℝ≥0)*ell.val := by
  induction ahead generalizing start tail with
  | nil =>
    obtain ⟨j,later,t,_,hit,due,_⟩ := first_send_by run live clock e cap queued
    exact ⟨j,later,t,hit,by simpa using due⟩
  | cons first rest ih =>
    have head : (node (r.stateAt start) (G.source e)).pending e = first::(rest++m::tail) := queued
    obtain ⟨j,later,t,extra,hit,due,remaining⟩ := first_send_by run live clock e cap head
    have still : (node (r.stateAt (j+1)) (G.source e)).pending e = rest++m::(tail++extra) := by
      rw [Path.poststate hit,remaining,List.append_assoc]
      rfl
    obtain ⟨k,after,u,send,deadline⟩ := ih still
    have sum : time (k+1) ≤ time start+(↑(rest.length+1) : ℝ≥0)*ell.val+ell.val := by
      have next := add_le_add_left due ((↑(rest.length+1) : ℝ≥0)*ell.val)
      exact deadline.trans (by simpa [add_assoc,add_comm,add_left_comm] using next)
    exact ⟨k,by omega,u,send,by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc] using sum⟩

end Timed

end DistributedAlgorithms.AsyncBellmanFord
