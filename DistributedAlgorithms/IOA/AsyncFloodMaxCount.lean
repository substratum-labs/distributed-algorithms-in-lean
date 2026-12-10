import DistributedAlgorithms.IOA.AsyncFloodMaxModel
import DistributedAlgorithms.IOA.TaskDeadlines
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace DistributedAlgorithms.AsyncFloodMax

open IOA
open IOA.PointToPoint (Topology)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Topology Node Edge} {diameter : Nat} {uid : Node → Nat}

def cursor (G : Topology Node Edge) (s : Config Node Edge) (e : Edge) : Nat :=
  (s (.inl (G.source e))).sent e

private def sendCredit (a : Act Node Edge) (e : Edge) : Nat :=
  match a with
  | .send d _ => if e = d then 1 else 0
  | _ => 0

private theorem cursor_step {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G diameter uid).step s a t) (e : Edge) :
    cursor G t e = cursor G s e + sendCredit a e ∧
      (cursor G s e ≤ diameter → cursor G t e ≤ diameter) := by
  set i := G.source e
  have h : Participates (process G diameter (uid i) i) (s (.inl i)) a (t (.inl i)) :=
    step.2 (.inl i)
  have done (eq : (t (.inl i)).sent e = (s (.inl i)).sent e) (quiet : sendCredit a e = 0) :
      cursor G t e = cursor G s e + sendCredit a e ∧
      (cursor G s e ≤ diameter → cursor G t e ≤ diameter) := by
    change (t (.inl i)).sent e = (s (.inl i)).sent e + sendCredit a e ∧
      ((s (.inl i)).sent e ≤ diameter → (t (.inl i)).sent e ≤ diameter)
    simp [eq,quiet]
  cases a with
  | invoke _ x => exact x.elim
  | send d packet =>
    by_cases same : e = d
    · subst d
      have move : localStep G diameter (uid i) i (s (.inl i)) (.send e packet) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using h
      obtain ⟨_,_,fits,rank,_,eq⟩ := move
      have cursorEq : (t (.inl i)).sent e = (s (.inl i)).sent e+1 := by
        rw [eq]
        simp [rank]
      change (t (.inl i)).sent e = (s (.inl i)).sent e + sendCredit (.send e packet) e ∧
        ((s (.inl i)).sent e ≤ diameter → (t (.inl i)).sent e ≤ diameter)
      simp [cursorEq,sendCredit,Nat.succ_le_of_lt fits]
    · apply done _ (by simp [sendCredit,same])
      by_cases here : G.source d = i
      · have move : localStep G diameter (uid i) i (s (.inl i)) (.send d packet) (t (.inl i)) := by
          simpa [Participates,process,PointToPoint.role,PointToPoint.control,here] using h
        rw [move.2.2.2.2.2]
        simp [Function.update_of_ne same]
      · have eq : (t (.inl i) : Local Edge) = (s (.inl i) : Local Edge) := by
          change @Eq (Local Edge) (t (.inl i)) (s (.inl i))
          simpa [Participates,process,PointToPoint.role,PointToPoint.control,
            PointToPoint.listener,here] using h
        rw [eq]
  | receive d packet =>
    apply done _ rfl
    by_cases here : G.target d = i
    · have move : localStep G diameter (uid i) i (s (.inl i)) (.receive d packet) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here] using h
      rw [move.2]
      by_cases dead : (s (.inl i)).stopped = true <;> simp [store,dead]
    · have eq : (t (.inl i) : Local Edge) = (s (.inl i) : Local Edge) := by
        change @Eq (Local Edge) (t (.inl i)) (s (.inl i))
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
          using h
      rw [eq]
  | internal j detail =>
    apply done _ rfl
    by_cases here : j = i
    · have move : localStep G diameter (uid i) i (s (.inl i)) (.internal j detail) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,here] using h
      rw [move.2.2.2.2]
    · have eq : (t (.inl i) : Local Edge) = (s (.inl i) : Local Edge) := by
        change @Eq (Local Edge) (t (.inl i)) (s (.inl i))
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
          using h
      rw [eq]
  | respond j result =>
    apply done _ rfl
    by_cases here : j = i
    · have move : localStep G diameter (uid i) i (s (.inl i)) (.respond j result) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,here] using h
      rw [move.2.2.2.2.2]
    · have eq : (t (.inl i) : Local Edge) = (s (.inl i) : Local Edge) := by
        change @Eq (Local Edge) (t (.inl i)) (s (.inl i))
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
          using h
      rw [eq]
  | stop j =>
    apply done _ rfl
    by_cases here : j = i
    · have move : localStep G diameter (uid i) i (s (.inl i)) (.stop j) (t (.inl i)) := by
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
          using h
      rw [move.2]
    · have eq : (t (.inl i) : Local Edge) = (s (.inl i) : Local Edge) := by
        change @Eq (Local Edge) (t (.inl i)) (s (.inl i))
        simpa [Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here]
          using h
      rw [eq]

theorem send_cursor_accounting {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (k : Nat) :
    PointToPoint.sendCount r k = ∑ e, cursor G (r.stateAt k) e ∧
      ∀ e, cursor G (r.stateAt k) e ≤ diameter := by
  induction k with
  | zero =>
    have initialCursor (e : Edge) : cursor G (r.stateAt 0) e = 0 := by
      have atOrigin : process G diameter (uid (G.source e)) (G.source e) |>.initial
          (r.start (.inl (G.source e))) := run.1 (.inl (G.source e))
      change r.start (.inl (G.source e)) = initial (uid (G.source e)) at atOrigin
      change (r.start (.inl (G.source e))).sent e = 0
      rw [atOrigin]
      rfl
    simp [PointToPoint.sendCount,Word.count,Word.rank,initialCursor]
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [PointToPoint.sendCount,Word.count_succ,Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      have after := Path.poststate hit
      rw [after]
      refine ⟨?_, fun e => (cursor_step move e).2 (ih.2 e)⟩
      have total :
          (∑ e, cursor G t e) = (∑ e, cursor G (r.stateAt k) e) + (∑ e, sendCredit a e) := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun e _ => (cursor_step move e).1)
      rw [total,← ih.1]
      cases a <;> simp [PointToPoint.sendCount,Word.count_succ,hit,sendCredit]
      case send e packet =>
        rw [Finset.sum_eq_single e]
        · simp
        · intro other _ diff
          simp [diff]
        · simp

/-- There is at most one send per directed link and tagged round.
This counts every actual send, including sends left behind a fast receiver. -/
theorem send_bound {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G diameter uid)) (k : Nat) :
    PointToPoint.sendCount r k ≤ Fintype.card Edge * diameter := by
  obtain ⟨count,capped⟩ := send_cursor_accounting run k
  rw [count]
  exact Finset.sum_le_card_nsmul _ _ _ (fun e _ => capped e)

end DistributedAlgorithms.AsyncFloodMax
