import DistributedAlgorithms.IOA.AsyncBroadcastAckModel
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)

def owner (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .invoke i _ | .internal i _ | .stop i | .respond i _ => i

theorem owner_step {s t : Config Node Edge} {a : Act Node Edge}
    (taken : (network G root value input).step s a t) :
    localStep G root (input (owner G a)) (owner G a) (node s (owner G a)) a (node t (owner G a)) := by
  have part : Participates (process G root value (input (owner G a)) (owner G a))
      (node s (owner G a)) a (node t (owner G a)) := taken.2 (.inl (owner G a))
  cases a <;>
    simpa [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]
      using part

theorem other_node {s t : Config Node Edge} {a : Act Node Edge}
    (taken : (network G root value input).step s a t) {i : Node} (other : owner G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G root value (input i) i) (node s i) a (node t i) := taken.2 (.inl i)
  cases a <;>
    simp_all [owner,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

omit [DecidableEq Node] [Fintype Edge] in
private theorem answer_keeps {s : Local Edge} (e : Edge) (reply : Reply) :
    (answerReceived G e reply s).payload = s.payload ∧
      (answerReceived G e reply s).parent = s.parent := by
  by_cases permit : s.stopped = false ∧ s.sent (G.reverse e) = true ∧ s.replies (G.reverse e) = none
  · simp [answerReceived,permit]
  · simp [answerReceived,permit]

private theorem local_payload_source {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (input i) i s a t) {heardValue : Nat} (payload : t.payload = some heardValue) :
    s.payload = some heardValue ∨ ∃ e, a = .receive e (.search heardValue) := by
  cases a with
  | invoke _ u | internal _ u => exact u.elim
  | stop => rw [step.2] at payload; exact Or.inl payload
  | respond => rw [step.2.2.2.2.2.2] at payload; exact Or.inl payload
  | send e m =>
    apply Or.inl
    cases m with
    | search _ => rw [step.2.2.2.2] at payload; exact payload
    | answer response =>
      cases response with
      | nonChild => rw [step.2.2.2] at payload; exact payload
      | childComplete _ => rw [step.2.2.2.2.2.2.2] at payload; exact payload
  | receive e m =>
    cases m with
    | answer response =>
      rw [step.2,(answer_keeps e response).1] at payload
      exact Or.inl payload
    | search incoming =>
      rw [step.2,searchReceived] at payload
      split at payload
      · exact Or.inl payload
      · split at payload
        · have same : incoming = heardValue := Option.some.inj payload
          subst incoming
          exact Or.inr ⟨e,rfl⟩
        · exact Or.inl payload

/-- The payload obtained at any discovered process is the initialized
root broadcast. A first search is linked to its actual earlier send. -/
theorem payload_is_root_value (run : r.IsExecution (network G root value input)) (k : Nat) :
    ∀ i m, (node (r.stateAt k) i).payload = some m → m = value := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    cases k with
    | zero =>
      intro i m stored
      have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
      rw [start] at stored
      simp only [initial] at stored
      split at stored
      · exact (Option.some.inj stored).symm
      · contradiction
    | succ k =>
      intro i m stored
      cases event : r.events.get? k with
      | none =>
        exact ih k (by omega) i m (by simpa [Path.stateAt,event] using stored)
      | some pair =>
        obtain ⟨a,t⟩ := pair
        rw [Path.poststate event] at stored
        have taken := run.2 _ _ _ event
        by_cases here : owner G a = i
        · subst i
          rcases local_payload_source (owner_step taken) stored with old | ⟨e,new⟩
          · exact ih k (by omega) _ _ old
          · subst a
            obtain ⟨j,earlier,s,hit,_⟩ :=
              PointToPoint.network_receive_has_earlier_send (endpoints G root value input) r e run event
            have carries : (node (r.stateAt j) (G.source e)).payload = some m :=
              (owner_step (run.2 _ _ _ hit)).2.2.1
            exact ih j (by omega) _ _ carries
        · rw [other_node taken here] at stored
          exact ih k (by omega) _ _ stored

private theorem local_joined_stable {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (input i) i s a t)
    (received : s.payload.isSome) :
    t.parent = s.parent ∧ t.payload = s.payload := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2]; exact ⟨rfl,rfl⟩
  | respond => rw [step.2.2.2.2.2.2]; exact ⟨rfl,rfl⟩
  | send wire m =>
    cases m with
    | search _ => rw [step.2.2.2.2]; exact ⟨rfl,rfl⟩
    | answer response =>
      cases response with
      | nonChild => rw [step.2.2.2]; exact ⟨rfl,rfl⟩
      | childComplete _ => rw [step.2.2.2.2.2.2.2]; exact ⟨rfl,rfl⟩
  | receive wire m =>
    cases m with
    | answer response =>
      rw [step.2]
      exact ⟨(answer_keeps wire response).2,(answer_keeps wire response).1⟩
    | search message =>
      rw [step.2,searchReceived]
      split
      · exact ⟨rfl,rfl⟩
      · split
        · rename_i accept
          rw [accept.2] at received
          contradiction
        · exact ⟨rfl,rfl⟩

/-- A delivered positive reply came from a node that committed to the
reverse port as its incoming parent, at the actual earlier reply send. -/
theorem child_reply_provenance (run : r.IsExecution (network G root value input))
    {k : Nat} {e : Edge} {m : Nat} {post : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.answer (.childComplete m)),post)) :
    ∃ j < k, ∃ s, r.events.get? j = some (.send e (.answer (.childComplete m)),s) ∧
      (node (r.stateAt j) (G.source e)).parent = some (G.reverse e) ∧
      ready G (G.source e) (node (r.stateAt j) (G.source e)) ∧
      m = aggregate G (input (G.source e)) (G.source e) (node (r.stateAt j) (G.source e)) := by
  obtain ⟨j,earlier,s,send,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root value input) r e run hit
  have taken := owner_step (run.2 _ _ _ send)
  have parent : (node (r.stateAt j) (G.source e)).parent.map G.reverse = some e :=
    taken.2.2.2.2.1
  have exactEdge : (node (r.stateAt j) (G.source e)).parent = some (G.reverse e) := by
    cases old : (node (r.stateAt j) (G.source e)).parent with
    | none => simp [old] at parent
    | some p =>
      rw [old] at parent
      have forward : G.reverse p = e := Option.some.inj parent
      rw [← forward,G.reverse_reverse]
  exact ⟨j,earlier,s,send,exactEdge,taken.2.2.2.2.2.1,taken.2.2.2.2.2.2.1⟩

private def ReplyStateOK (i : Node) (s : Local Edge) : Prop :=
  (i = root → s.payload = some value) ∧
    (∀ e, s.parent = some e → s.payload.isSome ∧ s.heard e = true) ∧
    (∀ e, s.refusals e = true → s.payload.isSome ∧ s.parent ≠ some (G.reverse e))

private theorem local_reply_state {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (ok : ReplyStateOK (G := G) (root := root) (value := value) i s)
    (step : localStep G root (input i) i s a t) :
    ReplyStateOK (G := G) (root := root) (value := value) i t := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2]; exact ok
  | respond => rw [step.2.2.2.2.2.2]; exact ok
  | send e m =>
    cases m with
    | search _ => rw [step.2.2.2.2]; exact ok
    | answer response =>
      cases response with
      | childComplete _ => rw [step.2.2.2.2.2.2.2]; exact ok
      | nonChild =>
        rw [step.2.2.2]
        refine ⟨ok.1,ok.2.1,?_⟩
        intro d pending
        have different : d ≠ e := by
          intro eq
          subst d
          simp at pending
        exact ok.2.2 d (by simpa [Function.update_of_ne different] using pending)
  | receive e m =>
    cases m with
    | answer reply =>
      rw [step.2]
      by_cases permit : s.stopped = false ∧ s.sent (G.reverse e) = true ∧ s.replies (G.reverse e) = none
      · simpa [ReplyStateOK,answerReceived,permit] using ok
      · simpa [ReplyStateOK,answerReceived,permit] using ok
    | search payload =>
      rw [step.2,searchReceived]
      split
      · exact ok
      · rename_i blocked
        dsimp only
        split
        · rename_i adopt
          refine ⟨fun isRoot => (adopt.1 isRoot).elim,?_,?_⟩
          · intro port chosen
            have same : e = port := Option.some.inj chosen
            subst port
            simp
          · intro port pending
            have impossible := (ok.2.2 port pending).1
            rw [adopt.2] at impossible
            contradiction
        · rename_i adopt
          have payloadKnown : s.payload.isSome := by
            by_cases atRoot : i = root
            · simp [ok.1 atRoot]
            · cases existing : s.payload with
              | none => exact (adopt ⟨atRoot,existing⟩).elim
              | some x => simp
          have fresh : s.parent ≠ some e := by
            intro atParent
            have seen := (ok.2.1 e atParent).2
            exact blocked (by simp [seen])
          refine ⟨ok.1,?_,?_⟩
          · intro d parent
            refine ⟨(ok.2.1 d parent).1,?_⟩
            by_cases same : d = e
            · subst d
              simp
            · simpa [Function.update_of_ne same] using (ok.2.1 d parent).2
          · intro d pending
            by_cases same : d = G.reverse e
            · subst d
              rw [G.reverse_reverse]
              exact ⟨payloadKnown,fresh⟩
            · exact ok.2.2 d (by simpa [Function.update_of_ne same] using pending)

private theorem reply_state_ok (run : r.IsExecution (network G root value input)) (k : Nat) :
    ∀ i, ReplyStateOK (G := G) (root := root) (value := value) i (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    intro i
    have atStart : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    rw [atStart]
    simp [ReplyStateOK,initial]
  | succ k ih =>
    intro i
    cases event : r.events.get? k with
    | none => simpa [Path.stateAt,event] using ih i
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have taken := run.2 _ _ _ event
      rw [Path.poststate event]
      by_cases here : owner G a = i
      · subst i
        exact local_reply_state (ih _) (owner_step taken)
      · rw [other_node taken here]
        exact ih i

theorem parent_has_payload (run : r.IsExecution (network G root value input))
    (k : Nat) (i : Node) (e : Edge) (parent : (node (r.stateAt k) i).parent = some e) :
    (node (r.stateAt k) i).payload.isSome :=
  ((reply_state_ok run k i).2.1 e parent).1

theorem parent_has_heard (run : r.IsExecution (network G root value input))
    (k : Nat) (i : Node) (e : Edge) (parent : (node (r.stateAt k) i).parent = some e) :
    (node (r.stateAt k) i).heard e = true :=
  ((reply_state_ok run k i).2.1 e parent).2

/-- Negative receipts also have a real earlier response. At that send,
the responder has already accepted a payload and its parent is not the
search edge to which the response is sent. -/
theorem nonchild_reply_provenance (run : r.IsExecution (network G root value input))
    {k : Nat} {e : Edge} {post : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.answer .nonChild),post)) :
    ∃ j < k, ∃ s, r.events.get? j = some (.send e (.answer .nonChild),s) ∧
      (node (r.stateAt j) (G.source e)).payload = some value ∧
      (node (r.stateAt j) (G.source e)).parent ≠ some (G.reverse e) := by
  obtain ⟨j,earlier,s,send,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G root value input) r e run hit
  have taken := owner_step (run.2 _ _ _ send)
  obtain ⟨known,parent⟩ := (reply_state_ok run j (G.source e)).2.2 e taken.2.2.1
  obtain ⟨packet,present⟩ := Option.isSome_iff_exists.mp known
  have eq := payload_is_root_value run j (G.source e) packet present
  exact ⟨j,earlier,s,send,eq ▸ present,parent⟩

/-- Once a node has the broadcast, neither the payload nor the chosen
parent changes. This includes the root, whose parent remains absent. -/
theorem joined_node_stable (run : r.IsExecution (network G root value input))
    {i : Node} {j k : Nat} (later : j ≤ k)
    (joined : (node (r.stateAt j) i).payload.isSome) :
    (node (r.stateAt k) i).parent = (node (r.stateAt j) i).parent ∧
      (node (r.stateAt k) i).payload = (node (r.stateAt j) i).payload := by
  induction later with
  | refl => exact ⟨rfl,rfl⟩
  | @step cut _ before =>
    cases hit : r.events.get? cut with
    | none => simpa [Path.stateAt,hit] using before
    | some event =>
      obtain ⟨a,t⟩ := event
      have taken := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases same : owner G a = i
      · subst i
        have stays := local_joined_stable (owner_step taken) (by rw [before.2]; exact joined)
        exact ⟨stays.1.trans before.1,stays.2.trans before.2⟩
      · rw [other_node taken same]
        exact before

theorem parent_persists (run : r.IsExecution (network G root value input))
    {i : Node} {e : Edge} {j k : Nat} (later : j ≤ k)
    (parent : (node (r.stateAt j) i).parent = some e) :
    (node (r.stateAt k) i).parent = some e :=
  (joined_node_stable run later ((reply_state_ok run j i).2.1 e parent).1).1.trans parent

private theorem new_reply_from_receive {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (input i) i s a t) {e : Edge} {reply : Reply}
    (after : t.replies e = some reply) :
    s.replies e = some reply ∨ a = .receive (G.reverse e) (.answer reply) := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2] at after; exact Or.inl after
  | respond => rw [step.2.2.2.2.2.2] at after; exact Or.inl after
  | send d m =>
    cases m with
    | search _ => rw [step.2.2.2.2] at after; exact Or.inl after
    | answer response =>
      cases response with
      | nonChild => rw [step.2.2.2] at after; exact Or.inl after
      | childComplete _ => rw [step.2.2.2.2.2.2.2] at after; exact Or.inl after
  | receive d m =>
    cases m with
    | search payload =>
      rw [step.2,searchReceived] at after
      split at after
      · exact Or.inl after
      · split at after <;> exact Or.inl after
    | answer response =>
      rw [step.2] at after
      by_cases permit : s.stopped = false ∧ s.sent (G.reverse d) = true ∧ s.replies (G.reverse d) = none
      · by_cases same : e = G.reverse d
        · subst e
          have equal : response = reply := by simpa [answerReceived,permit] using after
          subst response
          exact Or.inr (by rw [G.reverse_reverse])
        · exact Or.inl (by simpa [answerReceived,permit,Function.update_of_ne same] using after)
      · exact Or.inl (by simpa [answerReceived,permit] using after)

/-- Any reply consulted by the aggregation rule was actually delivered
on the reverse link before that state. -/
theorem stored_reply_has_receive (run : r.IsExecution (network G root value input)) (k : Nat)
    (i : Node) (e : Edge) {reply : Reply}
    (stored : (node (r.stateAt k) i).replies e = some reply) :
    ∃ j < k, ∃ t, r.events.get? j = some (.receive (G.reverse e) (.answer reply),t) ∧
      G.target (G.reverse e) = i := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = initial root value i := run.1 (.inl i)
    rw [start] at stored
    contradiction
  | succ k ih =>
    cases event : r.events.get? k with
    | none =>
      obtain ⟨j,earlier,t,hit,target⟩ := ih (by simpa [Path.stateAt,event] using stored)
      exact ⟨j,by omega,t,hit,target⟩
    | some pair =>
      obtain ⟨a,t⟩ := pair
      have taken := run.2 _ _ _ event
      rw [Path.poststate event] at stored
      by_cases here : owner G a = i
      · subst i
        rcases new_reply_from_receive (owner_step taken) stored with old | new
        · obtain ⟨j,earlier,t,hit,target⟩ := ih old
          exact ⟨j,by omega,t,hit,target⟩
        · subst a
          exact ⟨k,by omega,t,event,rfl⟩
      · rw [other_node taken here] at stored
        obtain ⟨j,earlier,t,hit,target⟩ := ih stored
        exact ⟨j,by omega,t,hit,target⟩

/-- A stored positive reply identifies a real child at the current
boundary, and contains the result it computed at its earlier send. -/
theorem stored_child_reply (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge} {answer : Nat}
    (stored : (node (r.stateAt k) i).replies e = some (.childComplete answer)) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).parent = some e ∧
      ∃ j < k, ∃ s, r.events.get? j = some (.send (G.reverse e) (.answer (.childComplete answer)),s) ∧
        ready G (G.target e) (node (r.stateAt j) (G.target e)) ∧
        answer = aggregate G (input (G.target e)) (G.target e) (node (r.stateAt j) (G.target e)) := by
  obtain ⟨arrival,prior,t,received,target⟩ := stored_reply_has_receive run k i e stored
  obtain ⟨j,early,s,sent,parent,wasReady,result⟩ := child_reply_provenance run received
  rw [G.target_reverse] at target
  rw [G.source_reverse] at parent wasReady result
  rw [G.reverse_reverse] at parent
  exact ⟨target,parent_persists run (Nat.le_of_lt (early.trans prior)) parent,
    j,early.trans prior,s,sent,wasReady,result⟩

/-- A negative stored reply refers to a reached process that never chose
this search as its parent. -/
theorem stored_nonchild_reply (run : r.IsExecution (network G root value input))
    {k : Nat} {i : Node} {e : Edge}
    (stored : (node (r.stateAt k) i).replies e = some .nonChild) :
    G.source e = i ∧ (node (r.stateAt k) (G.target e)).payload = some value ∧
      (node (r.stateAt k) (G.target e)).parent ≠ some e := by
  obtain ⟨arrival,prior,t,received,target⟩ := stored_reply_has_receive run k i e stored
  obtain ⟨j,early,s,sent,data,notParent⟩ := nonchild_reply_provenance run received
  rw [G.target_reverse] at target
  rw [G.source_reverse] at data notParent
  rw [G.reverse_reverse] at notParent
  have stable := joined_node_stable run (Nat.le_of_lt (early.trans prior)) (by rw [data]; rfl)
  exact ⟨target,stable.2.trans data,fun parent => notParent (stable.1.symm.trans parent)⟩

private theorem local_reply_persists {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (input i) i s a t) {e : Edge} {reply : Reply}
    (set : s.replies e = some reply) : t.replies e = some reply := by
  cases a with
  | invoke _ x | internal _ x => exact x.elim
  | stop => rw [step.2]; exact set
  | respond => rw [step.2.2.2.2.2.2]; exact set
  | send port m =>
    cases m with
    | search _ => rw [step.2.2.2.2]; exact set
    | answer response =>
      cases response with
      | nonChild => rw [step.2.2.2]; exact set
      | childComplete _ => rw [step.2.2.2.2.2.2.2]; exact set
  | receive port m =>
    cases m with
    | search new =>
      rw [step.2,searchReceived]
      split
      · exact set
      · split <;> exact set
    | answer response =>
      rw [step.2,answerReceived]
      split
      · rename_i permit
        have different : e ≠ G.reverse port := by
          intro same
          subst e
          rw [set] at permit
          have impossible := permit.2.2
          contradiction
        simpa [Function.update_of_ne different] using set
      · exact set

theorem reply_persists (run : r.IsExecution (network G root value input))
    {i : Node} {e : Edge} {j k : Nat} {reply : Reply} (later : j ≤ k)
    (set : (node (r.stateAt j) i).replies e = some reply) :
    (node (r.stateAt k) i).replies e = some reply := by
  induction later with
  | refl => exact set
  | @step cut _ before =>
    cases hit : r.events.get? cut with
    | none => simpa [Path.stateAt,hit] using before
    | some event =>
      obtain ⟨a,t⟩ := event
      have taken := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases same : owner G a = i
      · subst i
        exact local_reply_persists (owner_step taken) before
      · rw [other_node taken same]
        exact before

/-- Once a node can finish, its outgoing port set and relevant replies
stay fixed. Its computed aggregate does not depend on when it reports. -/
theorem ready_result_persists (run : r.IsExecution (network G root value input))
    {i : Node} {j k : Nat} (later : j ≤ k) (allReplies : ready G i (node (r.stateAt j) i)) :
    ready G i (node (r.stateAt k) i) ∧
      aggregate G (input i) i (node (r.stateAt k) i) =
        aggregate G (input i) i (node (r.stateAt j) i) := by
  obtain ⟨parent,payload⟩ := joined_node_stable run later allReplies.1
  have samePorts : outgoing G i (node (r.stateAt k) i) = outgoing G i (node (r.stateAt j) i) := by
    unfold outgoing
    rw [parent]
  have sameReplies (e : Edge) (port : e ∈ outgoing G i (node (r.stateAt j) i)) :
      (node (r.stateAt k) i).replies e = (node (r.stateAt j) i).replies e := by
    obtain ⟨reply,present⟩ := Option.isSome_iff_exists.mp (allReplies.2 e port)
    exact (reply_persists run later present).trans present.symm
  refine ⟨⟨by rw [payload]; exact allReplies.1,?_⟩,?_⟩
  · intro e port
    rw [samePorts] at port
    rw [sameReplies e port]
    exact allReplies.2 e port
  · unfold aggregate
    rw [samePorts]
    congr 1
    exact Finset.sup_congr rfl (fun e port => congrArg childValue (sameReplies e port))

end DistributedAlgorithms.AsyncBroadcastAck
