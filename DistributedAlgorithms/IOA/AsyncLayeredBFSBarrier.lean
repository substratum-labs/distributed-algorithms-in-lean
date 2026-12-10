import DistributedAlgorithms.IOA.AsyncLayeredBFSHistory

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

inductive ReplyKind where
  | search
  | child

def waiting : ReplyKind → Local Edge → Edge → Bool
  | .search,s,e => s.waitAnswer e
  | .child,s,e => s.waitDone e

def reply : ReplyKind → Nat → Bool → Frame
  | .search => .answer
  | .child => .done

/-- The obligations set by a phase start are exactly the outgoing frontier
searches or the phase announcements to the existing children. -/
theorem start_layer_waiting (h : Nat) (s : Local Edge) (i : Node) (e : Edge) :
    (waiting .search (startLayer G i h s) e = true ↔
      s.depth = some h ∧ searchEligible G i s e) ∧
    (waiting .child (startLayer G i h s) e = true ↔
      s.depth ≠ some h ∧ childPort G i s e) := by
  by_cases frontier : s.depth = some h <;> simp [startLayer, waiting, frontier]

private theorem closed_not_active {i : Node} {h j : Nat} {s t : Local Edge}
    (close : closeLayer G root i h s t) : t.mode ≠ .active j := by
  unfold closeLayer at close
  split at close
  · split at close
    · simp [close]
    · simp [close, finishNotify]
  · obtain ⟨_,_,rfl⟩ := close
    simp [appendOn]

/-- At a node that stays active in the same phase, clearing an outstanding
obligation requires receiving the reply of the matching kind and layer on the
reverse port. -/
theorem local_wait_cleared {i : Node} {a : Act Node Edge} {s t : Local Edge}
    {h : Nat} {e : Edge} (kind : ReplyKind)
    (move : localStep G root i s a t) (active : s.mode = .active h)
    (nextActive : t.mode = .active h)
    (pending : waiting kind s e = true) (cleared : waiting kind t e = false) :
    ∃ found, a = .receive (G.reverse e) (reply kind h found) := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | send _ _ =>
    obtain ⟨_,_,_,_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    cases kind <;> simp_all [waiting]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,ready,_⟩ := move
      rw [active] at ready
      cases ready
    | complete =>
      obtain ⟨_,_,_,_,_,close⟩ := move
      exact False.elim (closed_not_active close nextActive)
  | receive d m =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at cleared
    by_cases stopped : s.stopped = true
    · simp [stopped,pending] at cleared
    · rw [ite_eq_right stopped] at cleared
      cases m <;> simp only [handleFrame] at cleared
      case phase j =>
        simp [phaseReceived,active,pending] at cleared
      case search j =>
        cases kind <;> simp only [waiting,searchReceived] at pending cleared <;>
          split at cleared <;> simp_all [appendOn]
      case answer j found =>
        simp only [answerReceived] at cleared
        split at cleared
        · rename_i matchAnswer
          have same : j = h := by simpa [active] using matchAnswer.1.symm
          subst j
          cases kind with
          | child => exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
          | search =>
            by_cases port : G.reverse d = e
            · have rev : d = G.reverse e := by rw [← port,G.reverse_reverse]
              exact ⟨found,by simp [reply, rev]⟩
            · have ne : e ≠ G.reverse d := Ne.symm port
              simp [waiting,Function.update_of_ne ne,waiting] at cleared
              exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
        · exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
      case done j found =>
        simp only [doneReceived] at cleared
        split at cleared
        · rename_i matchDone
          have same : j = h := by simpa [active] using matchDone.1.symm
          subst j
          cases kind with
          | search => exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
          | child =>
            by_cases port : G.reverse d = e
            · have rev : d = G.reverse e := by rw [← port,G.reverse_reverse]
              exact ⟨found,by simp [reply, rev]⟩
            · have ne : e ≠ G.reverse d := Ne.symm port
              simp [waiting,Function.update_of_ne ne,waiting] at cleared
              exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
        · exact False.elim (Bool.noConfusion (pending.symm.trans cleared))
      case finished =>
        simp [active,pending] at cleared

private theorem active_interval_reply {i : Node} {h : Nat} {e : Edge}
    (run : r.IsExecution (network G root)) (kind : ReplyKind)
    {a b : Nat} (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true)
    (endWait : waiting kind (node (r.stateAt b) i) e = false) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ found t,
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t) ∧
      waiting kind (node (r.stateAt k) i) e = true := by
  induction span with
  | refl => exact False.elim (Bool.noConfusion (initialWait.symm.trans endWait))
  | @step k span ih =>
    cases prev : waiting kind (node (r.stateAt k) i) e with
    | false =>
      obtain ⟨j,lo,hi,found,t,event,wasWaiting⟩ := ih (fun j lo hi => active j lo (by omega)) prev
      exact ⟨j,lo,by omega,found,t,event,wasWaiting⟩
    | true =>
      cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
        rw [same] at endWait
        exact False.elim (Bool.noConfusion (prev.symm.trans endWait))
      | some event =>
        obtain ⟨action,t⟩ := event
        have move := run.2 _ _ _ hit
        have post := Path.poststate hit
        rw [post] at endWait
        by_cases here : actor G action = i
        · subst i
          have cur := active k span (Nat.le_succ _)
          have next := active (k+1) (Nat.le_trans span (Nat.le_succ k)) (Nat.le_refl _)
          rw [post] at next
          obtain ⟨found,eq⟩ := local_wait_cleared kind (actor_step move) cur next prev endWait
          exact ⟨k,span,Nat.lt_succ_self _,found,t,eq ▸ hit,prev⟩
        · rw [other_endpoint move here] at endWait
          exact False.elim (Bool.noConfusion (prev.symm.trans endWait))

/-- At the boundary where a node can complete a continuously active phase,
every obligation raised at the starting boundary has a corresponding actual
receive event within that phase. -/
theorem complete_requires_reply_while_waiting {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ found t,
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t) ∧
      waiting kind (node (r.stateAt k) i) e = true := by
  apply active_interval_reply run kind span active initialWait
  obtain ⟨search,child⟩ := ready e port
  cases kind
  · exact search
  · exact child

/-- A required reply occurred before the actual completion boundary. -/
theorem complete_requires_replies {i : Node} {h a b : Nat}
    (run : r.IsExecution (network G root)) (span : a ≤ b)
    (active : ∀ k, a ≤ k → k ≤ b → (node (r.stateAt k) i).mode = .active h)
    (ready : localDone G i (node (r.stateAt b) i))
    (kind : ReplyKind) (e : Edge) (port : G.source e = i)
    (initialWait : waiting kind (node (r.stateAt a) i) e = true) :
    ∃ k, a ≤ k ∧ k < b ∧ ∃ found t,
      r.events.get? k = some (.receive (G.reverse e) (reply kind h found),t) := by
  obtain ⟨k,lo,hi,found,t,hit,_⟩ :=
    complete_requires_reply_while_waiting run span active ready kind e port initialWait
  exact ⟨k,lo,hi,found,t,hit⟩

end DistributedAlgorithms.LayeredBFS
