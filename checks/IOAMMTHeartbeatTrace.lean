import DistributedAlgorithms.IOA.MMTHeartbeatTrace
import Mathlib.Tactic.NormNum

namespace MMTHeartbeatTraceChecks

open DistributedAlgorithms.IOA
open MMT MMTHeartbeat

private def params : Params := ⟨1, 3, 4, 1, 1, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

-- Sending, receiving and decrementing contribute no visible events.
example : timedTrace (observedSystem Unit params)
    [⟨.send (), 0⟩, ⟨.receive (), 1⟩, ⟨.decrement, 3⟩, ⟨.timeout, 4⟩] =
      [⟨.timeout, 4⟩] := by
  simp [timedTrace_observedSystem, isTimeoutBool]

-- A dead sender's admissible trace cannot omit or duplicate timeout,
-- and cannot exhibit it before 3 or after 5.
example {s t : Config (SystemState Unit) 4} {events}
    (run : FiniteAdmissible (observedSystem Unit params) s events t)
    (dead : aliveOf s.state = false) :
    timedTrace (observedSystem Unit params) events ≠ [] ∧
    (timedTrace (observedSystem Unit params) events).length = 1 ∧
    (⟨.timeout, 2⟩ : TimedAction (Action Unit)) ∉
      timedTrace (observedSystem Unit params) events ∧
    (⟨.timeout, 6⟩ : TimedAction (Action Unit)) ∉
      timedTrace (observedSystem Unit params) events := by
  obtain ⟨e, htrace, _, _, hlo, hhi⟩ := finiteAdmissible_observedTrace_dead run dead
  norm_num [params] at hlo hhi
  have noEarly : (⟨.timeout, 2⟩ : TimedAction (Action Unit)) ≠ e := by
    intro h
    rw [← h] at hlo
    norm_num at hlo
  have noLate : (⟨.timeout, 6⟩ : TimedAction (Action Unit)) ≠ e := by
    intro h
    rw [← h] at hhi
    norm_num at hhi
  simp [htrace, noEarly, noLate]

-- A live finite prefix is silent, and a finite admissible run cannot start alive.
example {s t : Config (SystemState Unit) 4} {events}
    (run : FiniteRun (observedSystem Unit params) s events t)
    (alive : aliveOf s.state = true) :
    timedTrace (observedSystem Unit params) events = [] ∧
    ¬ FiniteAdmissible (observedSystem Unit params) s events t := by
  refine ⟨finiteRun_observedTrace_alive (by norm_num [Policy, params]) run alive, ?_⟩
  intro adm
  have dead := finiteAdmissible_observed_initially_dead adm
  simp [alive] at dead

#print axioms timedTrace_observedSystem
#print axioms length_timedTrace_observedSystem
#print axioms observed_alive_before_receive_no_timeout
#print axioms finiteRun_observedTrace_alive
#print axioms finiteAdmissible_observed_initially_dead
#print axioms finiteAdmissible_observedTrace_dead
#print axioms infiniteAdmissible_observed_initially_alive
#print axioms infiniteAdmissible_observedTrace_empty

end MMTHeartbeatTraceChecks
