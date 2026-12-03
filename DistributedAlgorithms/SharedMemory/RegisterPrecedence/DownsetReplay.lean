import DistributedAlgorithms.SharedMemory.RegisterPrecedence.RegisterReplay
import DistributedAlgorithms.SharedMemory.AtomicHistorySafety

namespace DistributedAlgorithms.SharedMemory.RegisterPrecedence

open AtomicHistory

variable {Op Val : Type} [DecidableEq Op] {op : Op → Interval}

/-- The history criterion requires each write to be comparable with any
other selected operation in the source partial order. -/
def WriteComparable (t : Timing op) (input : Op → Input Val) : Prop :=
  ∀ {w a v}, writtenValue (input w) = some v → w ≠ a → t.before w a ∨ t.before a w

private theorem writes_before_exactly_in_prefix (t : Timing op) (input : Op → Input Val)
    (comparable : WriteComparable t input) {past tail : List Op} {a : Op}
    (ordered : (past ++ a :: tail).Pairwise t.linearBefore)
    (covers : ∀ w, t.before w a → w ∈ past ++ a :: tail)
    {w : Op} {v : Val} (writes : writtenValue (input w) = some v) :
    w ∈ past ↔ t.before w a := by
  have split := List.pairwise_append.mp ordered
  constructor
  · intro member
    have earlier := split.2.2 w member a List.mem_cons_self
    have distinct : w ≠ a := fun eq => by
      subst w
      exact t.extension_irrefl a earlier
    exact (t.comparable_predecessors (comparable writes distinct)).mp earlier
  · intro prior
    rcases List.mem_append.mp (covers w prior) with listed | notYet
    · exact listed
    · rcases List.mem_cons.mp notYet with equal | later
      · subst w
        exact (t.irrefl a prior).elim
      · have laterInOrder := (List.pairwise_cons.mp split.2.1).1 w later
        exact (t.extension_irrefl a (t.extension_trans laterInOrder (t.extension_extends prior))).elim

omit [DecidableEq Op] in
private theorem stateAfter_snoc (initial : Val) (input : Op → Input Val) (past : List Op) (a : Op) :
    stateAfter initial input (past ++ [a]) =
      (writtenValue (input a)).getD (stateAfter initial input past) := by
  simp [stateAfter, List.foldl_append]

/-- Replay the register on a finite ordered selection closed under
predecessors. Such selections include whole finite histories and the
operations whose physical cuts are inside a finite stream prefix. -/
theorem replay_downset (t : Timing op) (input : Op → Input Val) (output : Op → Output Val)
    (initial : Val) (comparable : WriteComparable t input)
    (writeReply : ∀ a v, input a = .write v → output a = .ack)
    (readReply : ∀ a, input a = .read →
      ∃ v, output a = .value v ∧ LatestWrite t input a initial v)
    {h : History (Input Val) (Output Val)} (selected : Op → Chosen h)
    (selectedInput : ∀ a, (selected a).input = input a)
    (selectedOutput : ∀ a, (selected a).output = output a)
    {ops : List Op} (ordered : ops.Pairwise t.linearBefore)
    (closed : ∀ a ∈ ops, ∀ w, t.before w a → w ∈ ops) :
    Replay (DeterministicStep transition) initial (ops.map selected) := by
  have replay :
      ∀ rest past : List Op, ops = past ++ rest →
        Replay (DeterministicStep transition) (stateAfter initial input past) (rest.map selected) := by
    intro rest
    induction rest with
    | nil => intro _ _; trivial
    | cons a tail ih =>
      intro past together
      have allOrdered : List.Pairwise t.linearBefore (past ++ a :: tail) := together ▸ ordered
      have contains : ∀ w, t.before w a → w ∈ past ++ a :: tail := by
        intro w prior
        have includesA : a ∈ ops := together.symm ▸ List.mem_append_right _ List.mem_cons_self
        exact together ▸ closed a includesA w prior
      have nextList : ops = (past ++ [a]) ++ tail := by simpa [List.append_assoc] using together
      refine ⟨stateAfter initial input (past ++ [a]), ?_, ih (past ++ [a]) nextList⟩
      rw [selectedInput, selectedOutput, stateAfter_snoc]
      cases arg : input a with
      | write value =>
        rw [writeReply a value arg]
        rfl
      | read =>
        obtain ⟨value, returns, latest⟩ := readReply a arg
        rw [returns]
        have preceding : ∀ w v, writtenValue (input w) = some v → (w ∈ past ↔ t.before w a) :=
          fun _ _ written => writes_before_exactly_in_prefix t input comparable allOrdered contains written
        have stateValue := stateAfter_eq_latest t input a initial value past (List.pairwise_append.mp allOrdered).1 preceding latest
        rw [stateValue]
        rfl
  exact replay ops [] rfl

end DistributedAlgorithms.SharedMemory.RegisterPrecedence
