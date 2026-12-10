import DistributedAlgorithms.IOA.AsyncLayeredBFSReturnCost

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

def isFinish : Frame → Bool
  | .finished => true
  | _ => false

private def queuedFinishes (e : Edge) (s : Local Edge) : Nat :=
  (s.pending e).countP isFinish

private def finishCredit (s : Local Edge) : Nat :=
  if s.mode = .done then 1 else 0

private theorem append_not_finish (s : Local Edge) (e d : Edge) (m : Frame) (mark : isFinish m = false) :
    queuedFinishes e (appendOn s d m) = queuedFinishes e s := by
  by_cases same : e = d
  · subst d
    simp [queuedFinishes,appendOn,List.countP_append,mark]
  · simp [queuedFinishes,appendOn,Function.update_of_ne same]

private theorem start_preserves_finishes (s : Local Edge) (i : Node) (e : Edge) (h : Nat) :
    queuedFinishes e (startLayer G i h s) = queuedFinishes e s := by
  unfold startLayer
  split <;> simp only [queuedFinishes] <;> split <;> simp [isFinish,List.countP_append]

omit [DecidableEq Edge] in
private theorem new_finish_budget (s : Local Edge) (i : Node) (e : Edge) (old : s.mode ≠ .done) :
    queuedFinishes e (finishNotify G i s) + finishCredit s ≤
      queuedFinishes e s + finishCredit (finishNotify G i s) := by
  simp only [finishNotify,finishCredit,old,ite_false,ite_true,Nat.add_zero,queuedFinishes]
  split <;> simp [isFinish,List.countP_append]

private theorem local_finish_budget {s t : Local Edge} {a : Act Node Edge}
    (step : localStep G root (G.source e) s a t) :
    queuedFinishes e t + sentOn e isFinish a + finishCredit s ≤ queuedFinishes e s + finishCredit t := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := step
    exact Nat.le_refl _
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := step
    exact Nat.le_refl _
  | send d m =>
    obtain ⟨_,_,tail,pending,rfl⟩ := step
    by_cases same : e = d
    · subst d
      cases mark : isFinish m <;> simp [queuedFinishes,sentOn,pending,mark,finishCredit]
    · simp [queuedFinishes,sentOn,Function.update_of_ne same,Ne.symm same,finishCredit]
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,ready,rfl⟩ := step
      rw [start_preserves_finishes]
      have was : finishCredit s = 0 := by simp [finishCredit,ready]
      rw [was]
      simp [sentOn]
    | complete =>
      obtain ⟨_,_,_,j,active,close⟩ := step
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          simp [sentOn,finishCredit,active,queuedFinishes]
        · subst t
          exact new_finish_budget s (G.source e) e (by simp [active])
      · obtain ⟨d,_,rfl⟩ := close
        rw [append_not_finish _ _ _ _ rfl]
        simp [sentOn,finishCredit,active,queuedFinishes]
  | receive d m =>
    obtain ⟨_,rfl⟩ := step
    unfold receiveFrame
    split
    · exact Nat.le_refl _
    · cases m <;> simp only [handleFrame]
      case phase j =>
        unfold phaseReceived
        split
        · rename_i guard
          rw [start_preserves_finishes]
          have was : finishCredit s = 0 := by simp [finishCredit,guard.1]
          simp [sentOn,was]
        · exact Nat.le_refl _
      case search j =>
        unfold searchReceived
        split <;> rw [append_not_finish _ _ _ _ rfl] <;> exact Nat.le_refl _
      case answer j found => simp only [answerReceived]; split <;> exact Nat.le_refl _
      case done j found => simp only [doneReceived]; split <;> exact Nat.le_refl _
      case finished =>
        split
        · rename_i guard
          exact new_finish_budget s (G.source e) e (by simp [guard.1])
        · exact Nat.le_refl _

theorem finish_credit_bound (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    queuedFinishes e (node (r.stateAt k) (G.source e)) + occurrences r (sentOn e isFinish) k ≤
      finishCredit (node (r.stateAt k) (G.source e)) := by
  induction k with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    simp [initial,start,queuedFinishes,occurrences]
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
      · have localStep := actor_step step
        rw [here] at localStep
        have accounting := local_finish_budget localStep
        omega
      · have noSend : sentOn e isFinish a = 0 := by
          cases a <;> simp [sentOn]
          case send d m => intro eq; exact (here (congrArg G.source eq)).elim
        rw [other_endpoint step here,noSend,Nat.add_zero]
        exact ih

theorem finish_send_count_le_one (run : r.IsExecution (network G root)) (e : Edge) (k : Nat) :
    occurrences r (sentOn e isFinish) k ≤ 1 := by
  have bound := finish_credit_bound run e k
  unfold finishCredit at bound
  split at bound <;> omega

end DistributedAlgorithms.LayeredBFS
