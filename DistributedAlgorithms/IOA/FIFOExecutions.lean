import DistributedAlgorithms.IOA.SerialFIFO
import DistributedAlgorithms.IOA.FairProjection

/-! One fixed FIFO link in Lynch, *Distributed Algorithms*, Examples 8.1.1,
8.1.3 and 8.3.1 (printed pp. 204–206 and 213). -/

namespace DistributedAlgorithms.IOA.FIFOExecutions

open SerialFIFO
open Port

/-- The two distinct message symbols 1 and 2. -/
inductive Message where
  | one | two
  deriving DecidableEq

open Message

/-- The single locally controlled task contains every receive on this link. -/
def receiveTask : TaskPartition (single Message) where
  Task := Unit
  member _ a := a.1 = receive
  nonempty _ := ⟨(receive, one), rfl⟩
  covers := by
    rintro ⟨p, m⟩
    cases p <;> simp [LocallyControlled, single, SerialFIFO.channel]
  disjoint := fun _ _ => Subsingleton.elim _ _

/-- A task witness supplies a matching head. Conversely any head can be received. -/
theorem enabled_iff (q : List Message) : receiveTask.Enabled () q ↔ q ≠ [] := by
  constructor
  · rintro ⟨⟨p, m⟩, t, (rfl : p = receive), step⟩ rfl
    cases (show [] = m :: t from step.2)
  · intro pending
    cases q with
    | nil => exact (pending rfl).elim
    | cons m t => exact ⟨(receive, m), t, rfl, rfl, rfl⟩

/-- Send 1, receive 1, send 2, receive 2, recording each resulting queue. -/
def drained : Path (List Message) (Port × Message) :=
  Path.ofList [] [((send, one), [one]), ((receive, one), []),
                  ((send, two), [two]), ((receive, two), [])]

/-- The same execution stopped just after the send of 2. -/
def pending : Path (List Message) (Port × Message) :=
  Path.ofList [] [((send, one), [one]), ((receive, one), []), ((send, two), [two])]

theorem drained_execution : drained.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | _ | n <;> cases hit <;> repeat constructor

theorem pending_execution : pending.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  rcases n with _ | _ | _ | n <;> cases hit <;> repeat constructor

/-- At position n a send of 1 leaves n+1 copies in the queue. -/
def sends : Path (List Message) (Port × Message) :=
  ⟨[], Word.ofStream fun n => ((send, one), List.replicate (n+1) one)⟩

theorem sends_stateAt (n : Nat) : sends.stateAt n = List.replicate n one := by
  cases n <;> rfl

theorem sends_execution : sends.IsExecution (single Message) := by
  refine ⟨rfl, ?_⟩
  intro n a t hit
  cases hit
  change List.replicate (n+1) one = sends.stateAt n ++ [one]
  rw [sends_stateAt, List.replicate_succ']

/-- At the fourth boundary the queue is empty, disabling the sole task. -/
theorem drained_fair : drained.Fair receiveTask := by
  apply (drained.fair_iff_of_finite receiveTask rfl).2
  intro () enabled
  exact (enabled_iff _).1 enabled rfl

/-- At the third boundary the head 2 still enables a receive. -/
theorem pending_unfair : ¬ pending.Fair receiveTask := by
  intro fair
  have disabled := (pending.fair_iff_of_finite receiveTask rfl).1 fair ()
  exact disabled ((enabled_iff _).2 (by decide))

theorem sends_enabled (n : Nat) : receiveTask.Enabled () (sends.stateAt (n+1)) := by
  rw [enabled_iff, sends_stateAt, List.replicate_succ]
  exact List.cons_ne_nil _ _

theorem sends_no_receive (n : Nat) : ¬ sends.TaskOccurs receiveTask () n := by
  rintro ⟨a, t, hit, member⟩
  cases hit
  cases (show send = receive from member)

/-- No task occurrence witnesses horizon zero, and no disabled boundary
witnesses horizon one. Both alternatives in path fairness therefore fail. -/
theorem sends_unfair : ¬ sends.Fair receiveTask := by
  intro fair
  rcases fair () with occurs | disabled
  · obtain ⟨n, _, hit⟩ := occurs 0
    exact sends_no_receive n hit
  · obtain ⟨n, hn, off⟩ := disabled 1
    cases n with
    | zero => cases hn
    | succ k => exact off (sends_enabled k)

end DistributedAlgorithms.IOA.FIFOExecutions
