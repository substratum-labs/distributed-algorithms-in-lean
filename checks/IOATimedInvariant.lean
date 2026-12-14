import DistributedAlgorithms.IOA.TimedInvariant
import DistributedAlgorithms.IOA.GeneralTimedZeno
import Mathlib.Tactic.NormNum

open DistributedAlgorithms.IOA
open GeneralTimedZeno (State zenoSender)

private def state (now deadline : Real) : State := ⟨now, deadline⟩

-- Sends preserve current time, but a legal positive wait changes it.
example : ¬ GeneralTimed.InductiveInvariant zenoSender (fun s => s.now = 0) := by
  intro cert
  have send : GeneralTimedZeno.Discrete (state 0 0) () (state 0 (1 / 2)) := by
    norm_num [GeneralTimedZeno.Discrete, state]
  have wait : GeneralTimedZeno.Delay (state 0 (1 / 2)) (1 / 2)
      (state (1 / 2) (1 / 2)) := by
    norm_num [GeneralTimedZeno.Delay, state]
  have run : GeneralTimed.FiniteRun zenoSender (state 0 0)
      [.act (), .wait (1 / 2)] (state (1 / 2) (1 / 2)) :=
    ⟨⟨rfl, rfl⟩, .cons send (.cons wait (.nil _))⟩
  have impossible := cert.finiteRun run
  norm_num [state] at impossible

-- Waiting preserves the deadline, but the first send changes it.
example : ¬ GeneralTimed.InductiveInvariant zenoSender (fun s => s.deadline = 0) := by
  intro cert
  have send : GeneralTimedZeno.Discrete (state 0 0) () (state 0 (1 / 2)) := by
    norm_num [GeneralTimedZeno.Discrete, state]
  have run : GeneralTimed.FiniteRun zenoSender (state 0 0) [.act ()]
      (state 0 (1 / 2)) :=
    ⟨⟨rfl, rfl⟩, .cons send (.nil _)⟩
  have impossible := cert.finiteRun run
  norm_num [state] at impossible

#print axioms GeneralTimed.InductiveInvariant.step
#print axioms GeneralTimed.InductiveInvariant.execution
#print axioms GeneralTimed.InductiveInvariant.finiteRun
#print axioms GeneralTimed.InductiveInvariant.infiniteRun
#print axioms MMT.InductiveInvariant.execution
#print axioms MMT.InductiveInvariant.finiteRun
#print axioms MMT.InductiveInvariant.infiniteRun
#print axioms MMTRace.prefixInductiveInvariant
#print axioms MMTRace.inductiveRaceReportBound
