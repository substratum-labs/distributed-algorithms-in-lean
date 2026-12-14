import DistributedAlgorithms.IOA.GeneralTimedFIFO
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA.GeneralTimedFIFO
open DistributedAlgorithms.IOA.GeneralTimed (Execution FiniteRun)

private def packet (m : Nat) (deadline : Real) : Packet Nat := ⟨m, deadline⟩

private def state (t : Real) (queue : List (Packet Nat)) : State Nat := ⟨t, queue⟩

/-- The exact deadlines of two overlapping sends, including legal boundary receives. -/
example : FiniteRun (automaton Nat 2) (state 0 [])
    [.act (.send 10), .wait 1, .act (.send 20), .wait 1, .act (.receive 10),
      .wait 1, .act (.receive 20)] (state 3 []) := by
  have sendFirst : Discrete 2 (state 0 []) (.send 10) (state 0 [packet 10 2]) := by
    norm_num [Discrete, state, packet]
  have waitFirst : Delay (state 0 [packet 10 2]) 1 (state 1 [packet 10 2]) := by
    norm_num [Delay, state, packet]
  have sendSecond : Discrete 2 (state 1 [packet 10 2]) (.send 20)
      (state 1 [packet 10 2, packet 20 3]) := by
    norm_num [Discrete, state, packet]
  have waitBoth : Delay (state 1 [packet 10 2, packet 20 3]) 1
      (state 2 [packet 10 2, packet 20 3]) := by
    norm_num [Delay, state, packet]
  have receiveFirst : Discrete 2 (state 2 [packet 10 2, packet 20 3]) (.receive 10)
      (state 2 [packet 20 3]) := ⟨2, _, rfl, rfl⟩
  have waitSecond : Delay (state 2 [packet 20 3]) 1 (state 3 [packet 20 3]) := by
    norm_num [Delay, state, packet]
  have receiveSecond : Discrete 2 (state 3 [packet 20 3]) (.receive 20) (state 3 []) :=
    ⟨3, _, rfl, rfl⟩
  refine ⟨⟨rfl, rfl⟩, .cons sendFirst (.cons waitFirst (.cons sendSecond ?_))⟩
  exact .cons waitBoth (.cons receiveFirst (.cons waitSecond (.cons receiveSecond (.nil _))))

-- Waiting past a queued deadline fails even when the target is otherwise arbitrary.
example (t : State Nat) : ¬ Delay (state 1 [packet 10 2, packet 20 3]) (3 / 2) t := by
  intro h
  have bound := h.2.1 (packet 10 2) (by simp [state])
  norm_num [state, packet] at bound

-- After the first receipt the next packet's deadline still comes from its send.
example (t : State Nat) : ¬ Delay (state 2 [packet 20 3]) 2 t := by
  intro h
  have bound := h.2.1 (packet 20 3) (by simp [state])
  norm_num [state, packet] at bound

-- A later payload cannot overtake the head.
example (t : State Nat) : ¬ Discrete 2 (state 1 [packet 10 2, packet 20 3]) (.receive 20) t := by
  rintro ⟨deadline, rest, h, _⟩
  simp [state, packet] at h

-- A zero bound permits a same-time receipt and prevents any positive wait before it.
example : FiniteRun (automaton Nat 0) (state 0 [])
    [.act (.send 10), .act (.receive 10)] (state 0 []) := by
  have send : Discrete 0 (state 0 []) (.send 10) (state 0 [packet 10 0]) := by
    norm_num [Discrete, state, packet]
  have receive : Discrete 0 (state 0 [packet 10 0]) (.receive 10) (state 0 []) :=
    ⟨0, [], rfl, rfl⟩
  exact ⟨⟨rfl, rfl⟩, .cons send (.cons receive (.nil _))⟩

example (δ : Real) (t : State Nat) : ¬ Delay (state 0 [packet 10 0]) δ t := by
  intro h
  have bound := h.2.1 (packet 10 0) (by simp [state])
  have nonpos : δ ≤ 0 := by simpa [state, packet] using bound
  exact (not_lt_of_ge nonpos) h.1

#print axioms delay_add
#print axioms delay_split
#print axioms send_enabled
#print axioms Reachable.deadlinesValid
#print axioms clock_eq_elapsed
#print axioms Tracked.unique
#print axioms send_delivered
#print axioms send_delivered_unique
