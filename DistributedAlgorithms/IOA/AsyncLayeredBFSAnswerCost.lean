import DistributedAlgorithms.IOA.AsyncLayeredBFSSearchCost

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def queuedAnswers (e : Edge) (s : Local Edge) : Nat :=
  (s.pending e).countP isAnswer

private theorem append_answer_balance (s : Local Edge) (e d : Edge) (m : Frame) :
    queuedAnswers e (appendOn s d m) =
    queuedAnswers e s + (if d = e ∧ isAnswer m = true then 1 else 0) := by
  by_cases here : e = d
  · subst d
    cases ans : isAnswer m <;> simp [queuedAnswers,appendOn,List.countP_append,ans]
  · simp [queuedAnswers,appendOn,Function.update_of_ne here,Ne.symm here]

private theorem start_keeps_answer_count (s : Local Edge) (i : Node) (h : Nat) (e : Edge) :
    queuedAnswers e (startLayer G i h s) = queuedAnswers e s := by
  unfold startLayer
  split <;> simp only [queuedAnswers] <;> split <;> simp [isAnswer,List.countP_append]

omit [DecidableEq Edge] in
private theorem finish_keeps_answer_count (s : Local Edge) (i : Node) (e : Edge) :
    queuedAnswers e (finishNotify G i s) = queuedAnswers e s := by
  unfold finishNotify
  simp only [queuedAnswers]
  split <;> simp [isAnswer,List.countP_append]

private theorem answer_step {s t : Local Edge} {i : Node} {a : Act Node Edge}
    (step : localStep G root i s a t) (e : Edge) :
    queuedAnswers e t + sentOn e isAnswer a ≤
      queuedAnswers e s + deliveredOn (G.reverse e) isSearch a := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := step
    exact Nat.le_refl _
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    exact Nat.le_refl _
  | send d frame =>
    obtain ⟨_,_,tail,pending,rfl⟩ := step
    by_cases same : e = d
    · subst d
      cases ans : isAnswer frame <;> simp [queuedAnswers,sentOn,deliveredOn,pending,ans]
    · simp [queuedAnswers,sentOn,deliveredOn,Function.update_of_ne same,Ne.symm same]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,rfl⟩ := step
      rw [start_keeps_answer_count]
      exact Nat.le_refl _
    | complete =>
      obtain ⟨_,_,_,_,_,closes⟩ := step
      unfold closeLayer at closes
      split at closes
      · split at closes
        · subst t
          exact Nat.le_refl _
        · subst t
          rw [finish_keeps_answer_count]
          exact Nat.le_refl _
      · obtain ⟨d,_,rfl⟩ := closes
        rw [append_answer_balance]
        simp [isAnswer,queuedAnswers,sentOn,deliveredOn]
  | receive d frame =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveFrame
    split
    · exact Nat.le_add_right _ _
    · cases frame <;> simp only [handleFrame,sentOn,Nat.add_zero]
      case phase h =>
        unfold phaseReceived
        split
        · rw [start_keeps_answer_count]
          exact Nat.le_add_right _ _
        · exact Nat.le_add_right _ _
      case search h =>
        have reversed : G.reverse d = e ↔ d = G.reverse e := by
          constructor
          · intro eq
            rw [← eq,G.reverse_reverse]
          · intro eq
            rw [eq,G.reverse_reverse]
        unfold searchReceived
        split <;> rw [append_answer_balance] <;> simp [queuedAnswers,isAnswer,deliveredOn,isSearch,reversed]
      case answer h found =>
        simp only [answerReceived]
        split <;> exact Nat.le_add_right _ _
      case done h found =>
        simp only [doneReceived]
        split <;> exact Nat.le_add_right _ _
      case finished =>
        split
        · rw [finish_keeps_answer_count]
          exact Nat.le_add_right _ _
        · exact Nat.le_add_right _ _

/-- All queued and sent search answers on a port can be charged one-for-one
to actual search deliveries on its paired reverse port. -/
theorem answer_credit_balance (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    queuedAnswers e (node (r.stateAt k) (G.source e)) + occurrences r (sentOn e isAnswer) k ≤
      occurrences r (deliveredOn (G.reverse e) isSearch) k := by
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [initial,start,queuedAnswers,occurrences]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none =>
      have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
      simpa [same,occurrences,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      simp only [occurrences,hit]
      by_cases here : actor G a = G.source e
      · have localMove := actor_step step
        rw [here] at localMove
        have accounted := answer_step localMove e
        omega
      · have noSend : sentOn e isAnswer a = 0 := by
          cases a <;> simp [sentOn]
          case send d m => intro eq; exact (here (congrArg G.source eq)).elim
        rw [other_endpoint step here,noSend,Nat.add_zero]
        omega

theorem answer_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isAnswer) k ≤ 1 := by
  have accounted := answer_credit_balance run e k
  have unique := search_receive_count_le_one run (G.reverse e) k
  omega

end DistributedAlgorithms.LayeredBFS
