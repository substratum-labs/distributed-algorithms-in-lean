import DistributedAlgorithms.SharedMemory.SplitRegisterAgreement

/-! Lynch, *Distributed Algorithms* (1996), §9.4, p. 249, Example 9.4.4.
A type execution retains the state after each invocation. Its trace retains
only the successive invocation/response pairs. -/
namespace DistributedAlgorithms.SharedMemory.LegalRegisterTraces

open SplitRegisterAgreement (VariableType register)
open IOA (Path Word)

abbrev Event (T : VariableType) := T.Invocation × T.Response

/-- Label the transition with the invocation and the response from this prestate. -/
def step (T : VariableType) (s : T.Value) (i : T.Invocation) : Event T × T.Value :=
  let (r, t) := T.apply i s
  ((i, r), t)

/-- Replay a finite suffix, carrying the poststate into the next invocation. -/
def replay (T : VariableType) (s : T.Value) : List T.Invocation → List (Event T × T.Value)
  | [] => []
  | i :: is =>
    let e := step T s i
    e :: replay T e.2 is

def finiteExecution (T : VariableType) (calls : List T.Invocation) : Path T.Value (Event T) :=
  Path.ofList T.initial (replay T T.initial calls)

/-- A finite trace is the projection of an initialized execution. -/
def LegalFiniteTrace (T : VariableType) (w : List (Event T)) : Prop :=
  ∃ calls, (finiteExecution T calls).actions = Word.ofList w

theorem replay_invocations (T : VariableType) (s : T.Value) (calls : List T.Invocation) :
    ((replay T s calls).map Prod.fst).map Prod.fst = calls := by
  induction calls generalizing s with
  | nil => rfl
  | cons i is ih => exact congrArg (i :: ·) (ih (step T s i).2)

/-- The observed invocations determine the only candidate execution. -/
theorem legalFiniteTrace_iff_replay (T : VariableType) (w : List (Event T)) :
    LegalFiniteTrace T w ↔ (replay T T.initial (w.map Prod.fst)).map Prod.fst = w := by
  have project calls := Path.actions_of_finite (finiteExecution T calls)
    (xs := replay T T.initial calls) rfl
  constructor
  · rintro ⟨calls, h⟩
    have eq := IOA.Word.ofList_injective ((project calls).symm.trans h)
    rw [← eq, replay_invocations]
  · exact fun h => ⟨_, (project _).trans (congrArg Word.ofList h)⟩

/-- The state just before call n of an infinite invocation stream. -/
def streamState (T : VariableType) (calls : Nat → T.Invocation) : Nat → T.Value
  | 0 => T.initial
  | n + 1 => (step T (streamState T calls n) (calls n)).2

def infiniteExecution (T : VariableType) (calls : Nat → T.Invocation) : Path T.Value (Event T) :=
  ⟨T.initial, Word.ofStream fun n => step T (streamState T calls n) (calls n)⟩

theorem infiniteExecution_stateAt (T : VariableType) (calls : Nat → T.Invocation) (n : Nat) :
    (infiniteExecution T calls).stateAt n = streamState T calls n := by
  cases n <;> rfl

theorem infiniteExecution_trace (T : VariableType) (calls : Nat → T.Invocation) :
    (infiniteExecution T calls).actions =
      Word.ofStream fun n => (calls n, (T.apply (calls n) (streamState T calls n)).1) :=
  IOA.Word.filterMap_ofStream _ _ _ (fun _ => rfl)

/-- A read on either side of a write observes the corresponding register value. -/
theorem read_write_read_iff {V : Type} (initial written first last : V) :
    LegalFiniteTrace (register V initial)
      [(.read, .value first), (.write written, .ack), (.read, .value last)] ↔
      first = initial ∧ last = written := by
  rw [legalFiniteTrace_iff_replay]
  simp [replay, step, register, eq_comm]

theorem printed_trace :
    LegalFiniteTrace (register Nat 0)
      [(.read, .value 0), (.write 8, .ack), (.read, .value 8)] :=
  (read_write_read_iff ..).2 ⟨rfl, rfl⟩

theorem stale_read_illegal :
    ¬ LegalFiniteTrace (register Nat 0)
      [(.read, .value 0), (.write 8, .ack), (.read, .value 0)] := by
  intro h
  exact (by decide : (0 : Nat) ≠ 8) ((read_write_read_iff ..).1 h).2

end DistributedAlgorithms.SharedMemory.LegalRegisterTraces
