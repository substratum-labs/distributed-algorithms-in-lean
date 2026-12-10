import DistributedAlgorithms.IOA.AsyncLayeredBFSBarrier

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def ReplyOrigin (kind : ReplyKind) (h : Nat) (found : Bool) (e : Edge) (i : Node)
    (s : Local Edge) (a : Act Node Edge) : Prop :=
  match kind with
  | .search =>
    a = .receive (G.reverse e) (.search h) ∧ (found = true ↔ s.depth = none)
  | .child =>
    a = .internal i .complete ∧ s.mode = .active h ∧
      s.parent = some (G.reverse e) ∧ found = s.found ∧ i ≠ root

private theorem new_append {s : Local Edge} {d e : Edge} {m n : Frame}
    (absent : m ∉ s.pending e) (present : m ∈ (appendOn s d n).pending e) :
    e = d ∧ m = n := by
  by_cases same : e = d
  · subst d
    exact ⟨rfl,by simpa [appendOn,absent] using present⟩
  · exact False.elim (absent (by simpa [appendOn,Function.update_of_ne same] using present))

private theorem not_from_start (kind : ReplyKind) {s : Local Edge} {e : Edge} {h j : Nat}
    {found : Bool} (i : Node)
    (absent : reply kind h found ∉ s.pending e) :
    reply kind h found ∉ (startLayer G i j s).pending e := by
  unfold startLayer
  split <;> dsimp <;> split <;> cases kind <;> simpa [reply,absent]

omit [DecidableEq Edge] in
private theorem not_from_notify (kind : ReplyKind) {s : Local Edge} {e : Edge} {h : Nat}
    {found : Bool} (i : Node)
    (absent : reply kind h found ∉ s.pending e) :
    reply kind h found ∉ (finishNotify G i s).pending e := by
  unfold finishNotify
  dsimp
  split <;> cases kind <;> simpa [reply,absent]

omit [DecidableEq Node] in
private theorem origin_at_search (kind : ReplyKind) {h j : Nat} {found : Bool} {d e : Edge}
    {i : Node} {s : Local Edge}
    (absent : reply kind h found ∉ s.pending e)
    (present : reply kind h found ∈ (searchReceived G d j s).pending e) :
    ReplyOrigin (G := G) (root := root) kind h found e i s (.receive d (.search j)) := by
  unfold searchReceived at present
  split at present
  · rename_i fresh
    have append := new_append (d := G.reverse d) (n := .answer j true)
      (s := {s with depth := some (j+1),parent := some d}) absent present
    obtain ⟨rfl,eq⟩ := append
    cases kind with
    | child => cases eq
    | search =>
      cases eq
      simp [ReplyOrigin,G.reverse_reverse,fresh]
  · rename_i visited
    obtain ⟨rfl,eq⟩ := new_append absent present
    cases kind with
    | child => cases eq
    | search =>
      cases eq
      simp [ReplyOrigin,G.reverse_reverse,visited]

private theorem reply_added (kind : ReplyKind) {i : Node} {s t : Local Edge}
    {a : Act Node Edge} {h : Nat} {found : Bool} {e : Edge}
    (move : localStep G root i s a t)
    (absent : reply kind h found ∉ s.pending e)
    (present : reply kind h found ∈ t.pending e) :
    ReplyOrigin (G := G) (root := root) kind h found e i s a := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    rcases move with ⟨_,rfl⟩
    contradiction
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    contradiction
  | send d m =>
    obtain ⟨_,_,tail,old,rfl⟩ := move
    by_cases same : e = d
    · subst d
      exact False.elim (absent (by
        rw [old]
        exact List.mem_cons_of_mem _ (by simpa using present)))
    · exact False.elim (absent (by simpa [Function.update_of_ne same] using present))
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,_,rfl⟩ := move
      exact False.elim (not_from_start kind i absent present)
    | complete =>
      obtain ⟨rfl,_,_,j,active,close⟩ := move
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          contradiction
        · subst t
          exact False.elim (not_from_notify kind _ absent present)
      · rename_i nonroot
        obtain ⟨d,parent,rfl⟩ := close
        obtain ⟨rfl,eq⟩ := new_append (s := {s with mode := .idle}) absent present
        cases kind with
        | search => cases eq
        | child =>
          cases eq
          exact ⟨rfl,active,by rwa [G.reverse_reverse],rfl,nonroot⟩
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at present
    split at present
    · contradiction
    · cases m <;> simp only [handleFrame] at present
      case phase j =>
        unfold phaseReceived at present
        split at present
        · exact False.elim (not_from_start kind i absent present)
        · contradiction
      case search j => exact origin_at_search kind absent present
      case answer j positive =>
        simp only [answerReceived] at present
        split at present <;> contradiction
      case done j positive =>
        simp only [doneReceived] at present
        split at present <;> contradiction
      case finished =>
        split at present
        · exact False.elim (not_from_notify kind i absent present)
        · contradiction

theorem pending_reply_origin (run : r.IsExecution (network G root)) (kind : ReplyKind)
    {k : Nat} {e : Edge} {h : Nat} {found : Bool}
    (queued : reply kind h found ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j < k, ∃ a t, r.events.get? j = some (a,t) ∧
      ReplyOrigin (G := G) (root := root) kind h found e (G.source e) (node (r.stateAt j) (G.source e)) a := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    rw [init] at queued
    cases queued
  | succ k ih =>
    by_cases present : reply kind h found ∈ (node (r.stateAt k) (G.source e)).pending e
    · obtain ⟨j,earlier,a,t,hit,origin⟩ := ih present
      exact ⟨j,earlier.trans (Nat.lt_succ_self _),a,t,hit,origin⟩
    · cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
        rw [same] at queued
        contradiction
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at queued
        by_cases here : actor G a = G.source e
        · have localMove := actor_step move
          rw [here] at localMove
          exact ⟨k,Nat.lt_succ_self _,a,t,hit,reply_added kind localMove present queued⟩
        · rw [other_endpoint move here] at queued
          contradiction

/-- A reply on an actual FIFO comes from an earlier local generation event:
a search reception, or a nonroot child's phase-completion step. -/
theorem received_reply_origin (run : r.IsExecution (network G root)) (kind : ReplyKind)
    {k : Nat} {e : Edge} {h : Nat} {found : Bool} {s : Config Node Edge}
    (received : r.events.get? k = some (.receive e (reply kind h found),s)) :
    ∃ j l, j < l ∧ l < k ∧ ∃ a t u, r.events.get? j = some (a,t) ∧
      r.events.get? l = some (.send e (reply kind h found),u) ∧
      ReplyOrigin (G := G) (root := root) kind h found e (G.source e) (node (r.stateAt j) (G.source e)) a := by
  obtain ⟨l,earlier,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run received
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt l) (G.source e)).pending e = reply kind h found :: tail at head
  obtain ⟨j,before,a,t,hit,origin⟩ := pending_reply_origin run kind (by rw [head]; exact List.mem_cons_self)
  exact ⟨j,l,before,earlier,a,t,u,hit,sent,origin⟩

/-- Every obligation discharged at a local phase barrier has a FIFO
receive, a preceding matching send, and an earlier local action of the
required kind that generated an equal reply. -/
theorem complete_requires_reply_origins {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ j l k, j < l ∧ l < k ∧ a ≤ k ∧ k < b ∧ ∃ found generation t u v,
      r.events.get? j = some (generation,t) ∧
      r.events.get? l = some (.send (G.reverse e) (reply kind h found),u) ∧
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),v) ∧
      ReplyOrigin (G := G) (root := root) kind h found (G.reverse e) (G.target e)
        (node (r.stateAt j) (G.target e)) generation := by
  obtain ⟨k,lower,upper,found,v,received⟩ :=
    complete_requires_replies run span active ready kind e port initialWait
  obtain ⟨j,l,generated,sentBefore,generation,t,u,produced,sent,origin⟩ :=
    received_reply_origin run kind received
  rw [G.source_reverse] at origin
  exact ⟨j,l,k,generated,sentBefore,lower,upper,found,generation,t,u,v,produced,sent,received,origin⟩

end DistributedAlgorithms.LayeredBFS
