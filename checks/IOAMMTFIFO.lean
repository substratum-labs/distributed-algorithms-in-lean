import DistributedAlgorithms.IOA.MMTFIFO
import Mathlib.Tactic.NormNum

/-! Concrete timed FIFO runs, including controls for the receive deadline. -/

namespace MMTFIFOChecks

open DistributedAlgorithms.IOA
open MMT SerialFIFO

private abbrev bound : Real := 2
private theorem bound_pos : 0 < bound := by norm_num [bound]

private abbrev fifo := MMTFIFO.channel Nat bound bound_pos

private def cfg (q : List Nat) (t start : Real) : Config (List Nat) 1 :=
  ⟨q, t, fun _ => start⟩

private def send (m : Nat) (t : Real) : TimedAction (Port × Nat) :=
  ⟨(.send, m), t⟩

private def receive (m : Nat) (t : Real) : TimedAction (Port × Nat) :=
  ⟨(.receive, m), t⟩

private theorem send_step {q : List Nat} {m : Nat} {t s atTime nextStart : Real}
    (monotone : t ≤ atTime)
    (deadline : q ≠ [] → atTime ≤ s + bound)
    (start : nextStart = if q = [] then atTime else s) :
    Step fifo (cfg q t s) (send m atTime) (cfg (q ++ [m]) atTime nextStart) := by
  refine ⟨rfl, monotone, rfl, ?_, ?_, ?_, ?_⟩
  · intro c h
    change (none : Option (Fin 1)) = some c at h
    cases h
  · intro c u hen hu
    change some bound = some u at hu
    cases hu
    exact deadline ((MMTFIFO.taskEnabled_iff_nonempty _ c).mp hen)
  · intro c _ reset
    rcases reset with hd | hown
    · have empty : q = [] := by
        by_contra hn
        exact hd ((MMTFIFO.taskEnabled_iff_nonempty _ c).mpr hn)
      simpa [cfg, send, empty] using start
    · change (none : Option (Fin 1)) = some c at hown
      cases hown
  · intro c hen _ _
    have nonempty : q ≠ [] := (MMTFIFO.taskEnabled_iff_nonempty _ c).mp hen
    simpa [cfg, nonempty] using start

private theorem receive_step {q : List Nat} {m : Nat} {t s atTime : Real}
    (monotone : t ≤ atTime) (ready : s ≤ atTime) (deadline : atTime ≤ s + bound) :
    Step fifo (cfg (m :: q) t s) (receive m atTime) (cfg q atTime atTime) := by
  refine ⟨?_, monotone, rfl, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, rfl⟩
  · intro c _
    simpa [fifo, MMTFIFO.channel, cfg, receive] using ready
  · intro c u _ hu
    change some bound = some u at hu
    cases hu
    exact deadline
  · intros
    rfl
  · intro c _ _ hnot
    have hc : c = 0 := Subsingleton.elim _ _
    subst c
    exact (hnot rfl).elim

private theorem first_send :
    Step fifo (cfg [] 0 0) (send 10 1) (cfg [10] 1 1) :=
  send_step (by norm_num) (fun h => (h rfl).elim) rfl

private theorem second_send :
    Step fifo (cfg [10] 1 1) (send 20 2) (cfg [10, 20] 2 1) :=
  send_step (by norm_num) (fun _ => by norm_num) rfl

private theorem first_receive :
    Step fifo (cfg [10, 20] 2 1) (receive 10 3) (cfg [20] 3 3) :=
  receive_step (by norm_num) (by norm_num) (by norm_num)

private theorem second_receive :
    Step fifo (cfg [20] 3 3) (receive 20 5) (cfg [] 5 5) :=
  receive_step (by norm_num) (by norm_num) (by norm_num)

-- Both exact deadlines are attainable, including the new interval after a receive.
example : FiniteAdmissible fifo (cfg [] 0 0)
    [send 10 1, send 20 2, receive 10 3, receive 20 5] (cfg [] 5 5) := by
  refine ⟨⟨⟨rfl, rfl, fun _ _ => rfl⟩,
    .cons first_send (.cons second_send (.cons first_receive
      (TimedExecution.single second_receive)))⟩, ?_⟩
  rintro ⟨c, _, hen, _⟩
  exact ((MMTFIFO.taskEnabled_iff_nonempty _ c).mp hen) rfl

-- A later send did not give the first head a fresh interval.
example : ¬ Step fifo (cfg [10, 20] 2 1) (receive 10 4) (cfg [20] 4 4) := by
  intro st
  have hen : taskEnabled fifo [10, 20] 0 := (MMTFIFO.taskEnabled_iff_nonempty _ 0).mpr (by decide)
  have late := st.upper_bound 0 bound hen rfl
  norm_num [receive, cfg] at late

-- A timely receive cannot bypass a different head.
example : ¬ Step fifo (cfg [10, 20] 2 1) (receive 20 3) (cfg [10] 3 3) := by
  intro st
  have head : [10, 20] = [20, 10] := ReliableFIFO.step_receive st.base_step
  contradiction

-- This legal prefix cannot stop admissibly while the head is still queued.
example : ¬ FiniteAdmissible fifo (cfg [] 0 0) [send 10 1, send 20 2]
    (cfg [10, 20] 2 1) := by
  intro run
  apply run.2
  exact ⟨0, bound, (MMTFIFO.taskEnabled_iff_nonempty _ 0).mpr (by decide), rfl⟩

end MMTFIFOChecks

open DistributedAlgorithms.IOA
#print axioms MMTFIFO.taskEnabled_iff_nonempty
#print axioms MMTFIFO.finiteAdmissible_queue_empty
#print axioms MMTFIFO.step_send_empty_starts_deadline
#print axioms MMTFIFO.step_send_preserves_head
#print axioms MMTFIFO.step_receive_head
#print axioms MMTFIFO.step_receive_next_head_starts_deadline
#print axioms MMTFIFO.step_time_le_deadline
#print axioms MMTFIFO.infinite_head_deadline
#print axioms MMTFIFO.timedExecution_head_deadline
#print axioms MMTFIFO.finiteAdmissible_head_deadline
