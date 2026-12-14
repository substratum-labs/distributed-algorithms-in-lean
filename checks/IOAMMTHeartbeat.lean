import DistributedAlgorithms.IOA.MMTHeartbeat
import Mathlib.Tactic.NormNum

/-! Concrete controls for the composed MMT heartbeat system. -/
namespace MMTHeartbeatChecks

open DistributedAlgorithms.IOA
open MMT MMTHeartbeat

private def params : Params := ⟨1, 2, 3, 1, 1, by norm_num, by norm_num,
  by norm_num, by norm_num⟩

private def initial (alive : Bool) : Config (SystemState Unit) 4 :=
  Config.mkInitial ((alive, []), MMT.Timeout.initState params.toTimeout) 4

private def waiting : Config (SystemState Unit) 4 :=
  ⟨((false, []), ⟨0, .active⟩), 3, fun c => if c = timeoutTask then 3 else 0⟩

private def finished : Config (SystemState Unit) 4 :=
  ⟨((false, []), ⟨0, .done⟩), 4, fun _ => 0⟩

private theorem no_sender {s : SystemState Unit} (h : s.1.1 = false) :
    ¬ taskEnabled (system Unit params) s senderTask := by
  simp [system_taskEnabled_sender_iff, h]

private theorem no_fifo {s : SystemState Unit} (h : s.1.2 = []) :
    ¬ taskEnabled (system Unit params) s fifoTask := by
  simp [system_taskEnabled_fifo_iff, h]

private theorem no_dec {s : SystemState Unit} (h : s.2.count = 0) :
    ¬ taskEnabled (system Unit params) s decTask := by
  rw [system_taskEnabled_dec_iff]
  rintro ⟨c, hc⟩
  have he := congrArg MMT.Timeout.State.count hc
  simp [h] at he

private theorem no_timeout_done {s : SystemState Unit} (h : s.2.status = .done) :
    ¬ taskEnabled (system Unit params) s timeoutTask := by
  rw [system_taskEnabled_timeout_iff]
  intro hc
  have he := congrArg MMT.Timeout.State.status hc
  simp [h] at he

private theorem task_cases (c : Fin 4) :
    c = senderTask ∨ c = fifoTask ∨ c = decTask ∨ c = timeoutTask := by
  have h : c.val = 0 ∨ c.val = 1 ∨ c.val = 2 ∨ c.val = 3 := by omega
  rcases h with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private theorem no_finished_task (c : Fin 4) :
    ¬ taskEnabled (system Unit params) finished.state c := by
  rcases task_cases c with rfl | rfl | rfl | rfl
  · exact no_sender rfl
  · exact no_fifo rfl
  · exact no_dec rfl
  · exact no_timeout_done rfl

private theorem decrement_at_upper : Step (system Unit params) (initial false)
    ⟨.decrement, 3⟩ waiting := by
  refine ⟨system_step_decrement_iff.mpr ⟨rfl, rfl, MMT.Timeout.Trans.decrement 0⟩,
    by norm_num [initial, Config.mkInitial], rfl, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h : decTask = c := Option.some.inj hc
    subst c
    change (0 : Real) + 2 ≤ 3
    norm_num
  · intro c u hen hu
    rcases task_cases c with rfl | rfl | rfl | rfl
    · exact (no_sender rfl hen).elim
    · exact (no_fifo rfl hen).elim
    · have h : (3 : Real) = u := Option.some.inj hu
      subst u
      change (3 : Real) ≤ 0 + 3
      norm_num
    · have h := (system_taskEnabled_timeout_iff _).mp hen
      cases h
  · intro c hen _
    rcases task_cases c with rfl | rfl | rfl | rfl
    · exact (no_sender rfl hen).elim
    · exact (no_fifo rfl hen).elim
    · exact (no_dec rfl hen).elim
    · rfl
  · intro c hen hen' _
    rcases task_cases c with rfl | rfl | rfl | rfl
    · exact (no_sender rfl hen).elim
    · exact (no_fifo rfl hen).elim
    · exact (no_dec rfl hen').elim
    · have h := (system_taskEnabled_timeout_iff _).mp hen
      cases h

private theorem timeout_at_upper :
    Step (system Unit params) waiting ⟨.timeout, 4⟩ finished := by
  refine ⟨system_step_timeout_iff.mpr ⟨rfl, rfl, MMT.Timeout.Trans.timeout⟩,
    by norm_num [waiting], rfl, ?_, ?_, ?_, ?_⟩
  · intro c hc
    have h : timeoutTask = c := Option.some.inj hc
    subst c
    change (3 : Real) + 0 ≤ 4
    norm_num
  · intro c u hen hu
    rcases task_cases c with rfl | rfl | rfl | rfl
    · exact (no_sender rfl hen).elim
    · exact (no_fifo rfl hen).elim
    · exact (no_dec rfl hen).elim
    · have h : (1 : Real) = u := Option.some.inj hu
      subst u
      change (4 : Real) ≤ 3 + 1
      norm_num
  · intro c hen _
    exact (no_finished_task c hen).elim
  · intro c _ hen _
    exact (no_finished_task c hen).elim

-- The dead sender can reach the exact upper deadline with a legal timeout.
example : FiniteAdmissible (system Unit params) (initial false)
    [⟨.decrement, 3⟩, ⟨.timeout, 4⟩] finished := by
  refine ⟨⟨system_mkInitial_ok Unit params false,
    .cons decrement_at_upper (TimedExecution.single timeout_at_upper)⟩, ?_⟩
  rintro ⟨c, _, hen, _⟩
  exact no_finished_task c hen

-- The live initial sender cannot stop or delay its first send past the deadline.
example : ¬ FiniteAdmissible (system Unit params) (initial true) [] (initial true) := by
  intro h
  exact h.2 ⟨senderTask, 1, (system_taskEnabled_sender_iff _).mpr rfl, rfl⟩

example (next : Config (SystemState Unit) 4) :
    ¬ Step (system Unit params) (initial true) ⟨.send (), 2⟩ next := by
  intro step
  have h := step.upper_bound_self (c := senderTask) (u := 1) rfl rfl
  change (2 : Real) ≤ 0 + 1 at h
  norm_num at h

-- A fresh queue cannot deliver before any send. The receiver cannot skip a decrement.
example (next : Config (SystemState Unit) 4) :
    ¬ Step (system Unit params) (initial true) ⟨.receive (), 0⟩ next := by
  intro step
  have h := (system_step_receive_iff.mp step.base_step).2.1
  cases h

example (next : Config (SystemState Unit) 4) :
    ¬ Step (system Unit params) (initial false) ⟨.timeout, 0⟩ next := by
  intro step
  have h := (system_taskEnabled_timeout_iff _).mp
    ⟨.timeout, next.state, rfl, step.base_step⟩
  cases h

-- Endpoint equality does not satisfy the strict policy.
example : ¬ Policy params := by norm_num [Policy, params]

#print axioms finiteRun_timeout_bounds_and_unique
#print axioms finiteRun_alive_no_timeout
#print axioms finiteAdmissible_timeout_iff_dead
#print axioms infiniteRun_timeout_iff_dead
#print axioms admissibleInfiniteRun_receives_by_bound
#print axioms admissibleRun_timeout_iff_dead

end MMTHeartbeatChecks
