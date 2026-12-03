import DistributedAlgorithms.SharedMemory.ExecutionCertificate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace DistributedAlgorithms.SharedMemory.AtomicHistory

section RegisterControls

private inductive RegisterOp where
  | read
  | write (value : Nat)
  deriving DecidableEq

private def registerStep (state : Nat) (input : RegisterOp) (output next : Nat) : Prop :=
  match input with
  | .read => output = state ∧ next = state
  | .write value => output = 0 ∧ next = value

private local instance (history : History RegisterOp Nat) (a : Chosen history) :
    Decidable a.Valid := by
  unfold Chosen.Valid ObservedResponse
  split <;> infer_instance

private def selectionDecidable (history : History RegisterOp Nat) (ops : List (Chosen history)) :
    Decidable (Selection history ops) := by
  letI : Decidable (∀ a ∈ ops, a.Valid) := List.decidableBAll Chosen.Valid ops
  unfold Selection WellFormed ObservedResponse
  infer_instance

private def reader : Key := ⟨0, 0⟩
private def writer : Key := ⟨1, 0⟩

private def overlap : History RegisterOp Nat :=
  [.invoke reader .read, .invoke writer (.write 1), .respond writer 0, .respond reader 1]

private def overlapRead : Chosen overlap :=
  ⟨reader, .read, 1, ⟨0, by decide⟩, some ⟨3, by decide⟩⟩
private def overlapWrite : Chosen overlap :=
  ⟨writer, .write 1, 0, ⟨1, by decide⟩, some ⟨2, by decide⟩⟩

private theorem overlapWitness :
    IntervalWitness registerStep 0 overlap [(overlapWrite, 2), (overlapRead, 2)] := by
  refine ⟨?_, ⟨1, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, trivial⟩, ?_⟩
  · exact @of_decide_eq_true _ (selectionDecidable _ _) rfl
  · refine ⟨?_, ?_⟩
    · intro p hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> exact ⟨by decide, by decide⟩
    · simp [List.pairwise_cons]

example : Linearization registerStep 0 overlap [overlapWrite, overlapRead] :=
  interval_sound overlapWitness

example : placeFrom 0 [overlapWrite, overlapRead] = [(overlapWrite, 2), (overlapRead, 2)] :=
  rfl

private def pending : History RegisterOp Nat :=
  [.invoke reader .read, .invoke writer (.write 1), .respond reader 1]

private def pendingRead : Chosen pending :=
  ⟨reader, .read, 1, ⟨0, by decide⟩, some ⟨2, by decide⟩⟩
private def pendingWrite : Chosen pending :=
  ⟨writer, .write 1, 0, ⟨1, by decide⟩, none⟩

example : IntervalWitness registerStep 0 pending (placeFrom 0 [pendingWrite, pendingRead]) := by
  apply interval_complete
  refine ⟨?_, ⟨1, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, trivial⟩, ?_⟩
  · exact @of_decide_eq_true _ (selectionDecidable _ _) rfl
  · refine List.pairwise_cons.mpr ⟨?_, List.pairwise_singleton _ _⟩
    intro b hb
    have eq : b = pendingRead := by simpa using hb
    subst b
    unfold RealTime ObservedResponse
    decide

-- Dropping the pending write preserves selection but loses the observable effect.
example : Selection pending [pendingRead] ∧ ¬ Replay registerStep 0 [pendingRead] := by
  constructor
  · exact @of_decide_eq_true _ (selectionDecidable _ _) rfl
  · intro replay
    obtain ⟨_, readStep, _⟩ := replay
    exact Nat.noConfusion readStep.1

-- One silent transition, followed by a pending write and a completed read
-- at the same observed history cut.
private def historyClock : Fin 3 → Nat := ![1, 2, 2]
private def registerStates : Fin 4 → Nat := ![0, 0, 1, 1]
private def registerMarks : Fin 3 → Option (Chosen pending) :=
  ![none, some pendingWrite, some pendingRead]

private def pendingCertificate : ExecutionCertificate registerStep 0 pending where
  steps := 3
  state := registerStates
  clock := historyClock
  mark := registerMarks
  wellFormed := (@of_decide_eq_true _ (selectionDecidable pending [pendingWrite, pendingRead])
    rfl).1
  init := rfl
  clock_mono := by decide
  clock_le_length := by decide
  stutter i hm := by
    fin_cases i
    · rfl
    · cases hm
    · cases hm
  marked_step i a hm := by
    fin_cases i
    · cases hm
    · obtain rfl := Option.some.inj hm
      exact ⟨rfl, rfl⟩
    · obtain rfl := Option.some.inj hm
      exact ⟨rfl, rfl⟩
  marked_valid i a hm := by
    have selected := @of_decide_eq_true _ (selectionDecidable pending [pendingWrite, pendingRead])
      rfl
    apply selected.2.1 a
    fin_cases i
    · cases hm
    · obtain rfl := Option.some.inj hm
      exact List.mem_cons_self
    · obtain rfl := Option.some.inj hm
      exact List.mem_cons_of_mem _ List.mem_cons_self
  marked_after_invoke i a hm := by
    fin_cases i
    · cases hm
    · obtain rfl := Option.some.inj hm
      decide
    · obtain rfl := Option.some.inj hm
      decide
  marked_before_respond i a r hm hr := by
    fin_cases i
    · cases hm
    · obtain rfl := Option.some.inj hm
      cases hr
    · obtain rfl := Option.some.inj hm
      have eq : (⟨2, by decide⟩ : Fin pending.length) = r := Option.some.inj hr
      subst r
      decide
  unique_mark i j a b hma hmb hinv := by
    fin_cases i <;> fin_cases j <;> first
    | rfl
    | (cases hma; done)
    | (cases hmb; done)
    | obtain rfl := Option.some.inj hma
      obtain rfl := Option.some.inj hmb
      exact (by decide : pendingRead.invocation ≠ pendingWrite.invocation) (hinv.symm) |>.elim
    | obtain rfl := Option.some.inj hma
      obtain rfl := Option.some.inj hmb
      exact (by decide : pendingRead.invocation ≠ pendingWrite.invocation) hinv |>.elim
  completed_marked r hr := by
    fin_cases r
    · cases hr
    · cases hr
    · exact ⟨2, pendingRead, rfl, rfl⟩

example : pendingCertificate.markedPoints = [(pendingWrite, 2), (pendingRead, 2)] := rfl

example : Linearization registerStep 0 pending [pendingWrite, pendingRead] :=
  (atomic_of_executionCertificate pendingCertificate).2

private def nonoverlap : History RegisterOp Nat :=
  [.invoke writer (.write 1), .respond writer 0, .invoke reader .read, .respond reader 0]

private def laterRead : Chosen nonoverlap :=
  ⟨reader, .read, 0, ⟨2, by decide⟩, some ⟨3, by decide⟩⟩
private def earlierWrite : Chosen nonoverlap :=
  ⟨writer, .write 1, 0, ⟨0, by decide⟩, some ⟨1, by decide⟩⟩

example :
    Selection nonoverlap [laterRead, earlierWrite] ∧
    Replay registerStep 0 [laterRead, earlierWrite] ∧
    ¬ Linearization registerStep 0 nonoverlap [laterRead, earlierWrite] := by
  refine ⟨?_, ⟨0, ⟨rfl, rfl⟩, 1, ⟨rfl, rfl⟩, trivial⟩, ?_⟩
  · exact @of_decide_eq_true _ (selectionDecidable _ _) rfl
  · intro linear
    have ordered := (List.pairwise_cons.mp linear.2.2).1 earlierWrite (by simp)
    exact ordered ⟨⟨1, by decide⟩, ⟨rfl, rfl⟩, by decide⟩

end RegisterControls

#print axioms linearization_iff_interval
#print axioms atomic_of_executionCertificate
#print axioms infiniteAtomic_of_executionCertificates

end DistributedAlgorithms.SharedMemory.AtomicHistory
