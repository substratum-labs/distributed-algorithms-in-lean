import DistributedAlgorithms.MutualExclusion.Burns
import DistributedAlgorithms.MutualExclusion.ReturningUsers

open DistributedAlgorithms.IOA
open DistributedAlgorithms.MutualExclusion
open DistributedAlgorithms.MutualExclusion.Burns

example (n : Nat) : Solves (machine n) := theorem_10_23

-- The singleton does both writes but has no peer to scan.
example : (Access.writeFalse (i := (0 : Fin 1))).result (.setFalse false) false =
      (.setTrue, false) ∧
    (Access.writeTrue (i := (0 : Fin 1))).result .setTrue false = (.grant, true) :=
  ⟨rfl, rfl⟩

example : ¬ ∃ a : Access (0 : Fin 2) 1, a.writes = true :=
  fun h => (by decide : (0 : Fin 2) ≠ 1) ((flag_write_iff 0 1).mp h)

namespace BurnsChecks

private abbrev users := returning (signature 2)
private abbrev State := Config users

local instance : DecidableEq (ports (signature 2)).Var :=
  inferInstanceAs (DecidableEq (Fin 2))

private structure Boundary where
  state : State
  reach : Reachable (machine 2) users state

private def Boundary.append (b : Boundary) (a : Label (signature 2)) (s : State)
    (step : (closed (machine 2) users).step b.state a s) : Boundary :=
  ⟨s, by obtain ⟨z, as, init, run⟩ := b.reach; exact ⟨z, as ++ [a], init, run.snoc step⟩⟩

private def initial : Boundary :=
  let s : State := (⟨fun _ => .rem, fun _ => false⟩, fun _ => (.remainder, true))
  ⟨s, ⟨s, [], ⟨⟨fun _ => rfl, fun _ => rfl⟩, fun _ => rfl⟩, .nil _⟩⟩

private def Boundary.enter (b : Boundary) (i : Fin 2)
    (src : b.state.2 i = (.remainder, true)) : Boundary :=
  let s := b.state
  let t : State := (⟨Function.update s.1.proc i (.setFalse false), s.1.heap⟩,
    Function.update s.2 i (.trying, true))
  b.append ⟨i, .port .input .tryEntry⟩ t (by
    refine ⟨⟨⟨Function.update_self .., rfl⟩, fun _ ne => Function.update_of_ne ne ..⟩,
      ?_, fun _ ne => Function.update_of_ne ne ..⟩
    change (s.2 i).1 = _ ∧ (t.2 i).1 = _ ∧
      (_ → (s.2 i).2 = true) ∧ (_ → (t.2 i).2 = false)
    change s.2 i = _ at src
    simp [s, t, src, Request.source, Request.target] at *)

private def Boundary.act (b : Boundary) (i : Fin 2) {x : Fin 2} (a : Access i x)
    (ready : a.ready (localPC b.state i)) : Boundary :=
  let s := b.state
  let result := a.result (localPC s i) (flagAt s x)
  let t : State := (⟨Function.update s.1.proc i result.1, Function.update s.1.heap x result.2⟩, s.2)
  b.append ⟨i, .access x a⟩ t ((access_step_iff a).mpr
    ⟨⟨ready, Prod.ext (Function.update_self ..) (Function.update_self ..),
        fun _ ne => Function.update_of_ne ne ..⟩,
      (fun _ ne => Function.update_of_ne ne ..), rfl, fun _ _ => rfl⟩)

-- Process 1 samples process 0 low before either raises a flag.
private def oneClear := (initial.enter 1 rfl).act 1 .writeFalse ⟨false, rfl⟩
private def oneSample := oneClear.act 1 (.readLow1 0 (by decide)) (by rfl)
private def onePublished := oneSample.act 1 .writeTrue rfl

private def zeroClear := (onePublished.enter 0 rfl).act 0 .writeFalse ⟨false, rfl⟩
private def bothPublished := zeroClear.act 0 .writeTrue rfl

-- A high read in the upper scan restarts that scan with both flags high.
private def upperRetry := bothPublished.act 0 (.readHigh 1 (by decide)) (by rfl)
example : Reachable (machine 2) users upperRetry.state ∧
    localPC upperRetry.state 0 = .scanHigh 1 ∧ flagAt upperRetry.state 0 = true :=
  ⟨upperRetry.reach, rfl, rfl⟩

-- The second lower scan detects the stale first sample. Its failed read
-- leaves the flag high until the separate clear step executes.
private def lowerRetry := upperRetry.act 1 (.readLow2 0 (by decide)) (by rfl)
private def cleared := lowerRetry.act 1 .writeFalse ⟨true, rfl⟩
private def grantReady := cleared.act 0 (.readHigh 1 (by decide)) (by rfl)

example : Reachable (machine 2) users lowerRetry.state ∧
    localPC lowerRetry.state 1 = .setFalse true ∧ flagAt lowerRetry.state 1 = true ∧
    Reachable (machine 2) users grantReady.state ∧
    flagAt grantReady.state 1 = false ∧ localPC grantReady.state 0 = .grant :=
  ⟨lowerRetry.reach, rfl, rfl, grantReady.reach, rfl, rfl⟩

end BurnsChecks

#print axioms flag_write_iff
#print axioms flag_read_iff
#print axioms lemma_10_21
#print axioms lemma_10_22
#print axioms theorem_10_23
