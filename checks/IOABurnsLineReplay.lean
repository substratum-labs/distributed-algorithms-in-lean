import DistributedAlgorithms.IOA.BurnsLowerBound

namespace DistributedAlgorithms.Burns

open IOA

private def tiny : Protocol Bool Nat Empty where
  initial _ s := s = false
  initialized _ := ⟨false,rfl⟩
  send s _ msg t := s = false ∧ msg = 7 ∧ t = true
  receive s _ _ t := t = s
  inputEnabled s _ _ := ⟨s,rfl⟩
  internal _ event _ := event.elim
  announce _ _ := False

private def singleton (id : Nat) (_ : Fin 1) := id

private def before : Config (Fin 1) Bool Nat
  | .inl _ => false
  | .inr _ => []

private def after : Config (Fin 1) Bool Nat
  | .inl _ => true
  | .inr (_, .left) => []
  | .inr (_, .right) => [7]

private def sendRight : Act (Fin 1) Nat Empty := .send (0,.right) 7

private theorem one_send (id : Nat) : LineCost tiny (singleton id) 1 := by
  refine ⟨before,after,[sendRight],?_,.cons ?_ (.nil after),?_,by decide⟩
  · intro c
    cases c <;> rfl
  · refine ⟨?_,?_⟩
    · have atNode : (PointToPoint.family (endpoints tiny ringTarget (singleton id)) (.inl 0)).role
          sendRight ≠ .absent := by
        change Role.output ≠ Role.absent
        decide
      exact fun absent =>
        atNode ((familyRole_absent_iff (PointToPoint.family (endpoints tiny ringTarget (singleton id)))
          sendRight).1 absent (.inl 0))
    · intro c
      rcases c with i | ⟨i,d⟩
      · rw [Fin.eq_zero i]
        exact ⟨rfl,rfl,rfl,rfl⟩
      · rw [Fin.eq_zero i]
        cases d with
        | left => rfl
        | right => exact ⟨(.send,7),rfl,rfl⟩
  · intro action present
    simp only [List.mem_singleton] at present
    subst action
    trivial

/-- Each singleton sends to its cut. Both sends survive when the same local
histories are run on a two-node ring, with both deliveries postponed. -/
example : LineCost tiny (joinedIDs (singleton 3) (singleton 7)) 2 :=
  join_line_costs (one_send 3) (one_send 7)

/-- Padding a two-node witness to three nodes retains both sends and
assigns a third, distinct identifier to the idle node. -/
example :
    ∃ (ids : Fin 3 → Nat) (s t : Config (Fin 3) Bool Nat) (a : List (Act (Fin 3) Nat Empty)),
      Function.Injective ids ∧ (network tiny ringTarget ids).initial s ∧
      Execution (network tiny ringTarget ids) s a t ∧ NoStopsIn a ∧ 2 ≤ sends a := by
  let ids : Fin 2 → Nat := joinedIDs (singleton 3) (singleton 7)
  have unique : Function.Injective ids := by
    have positions (i : Fin 2) : i = 0 ∨ i = 1 := by
      have bound := i.isLt
      by_cases zero : i.val = 0
      · exact Or.inl (Fin.ext zero)
      · exact Or.inr (Fin.ext (by change i.val = 1; omega))
    intro i j eq
    rcases positions i with rfl | rfl <;> rcases positions j with rfl | rfl
    · rfl
    · exact (by decide : ids 0 ≠ ids 1) eq |>.elim
    · exact (by decide : ids 1 ≠ ids 0) eq |>.elim
    · rfl
  exact pad_open_line (P := tiny) (by decide) unique (join_line_costs (one_send 3) (one_send 7))

#print axioms replay_step
#print axioms replay_execution
#print axioms replay_disjoint_lines
#print axioms close_two_lines
#print axioms join_line_costs

end DistributedAlgorithms.Burns
