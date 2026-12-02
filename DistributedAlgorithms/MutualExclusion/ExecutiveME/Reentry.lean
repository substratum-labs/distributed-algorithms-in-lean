import DistributedAlgorithms.MutualExclusion.ExecutiveME.AfterSweep

/-! An executive reentering after its sweep must join the main cohort before grant. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

def BeforeMain (pc : PC) : Prop :=
  pc = .enter ∨ pc = .buf ∨ ∃ m, pc = .restore m

private theorem BeforeMain.trying {pc : PC} (h : BeforeMain pc) : pc.region = .trying := by
  rcases h with rfl | rfl | ⟨m,rfl⟩ <;> rfl

theorem BeforeMain.ne_emitCrit {pc : PC} (h : BeforeMain pc) : pc ≠ .emitCrit := by
  rcases h with rfl | rfl | ⟨m,rfl⟩ <;> (intro impossible; cases impossible)

private theorem beforeMain_rmw {p : ProcState} {c : CellVal n}
    (before : BeforeMain p.pc) (sleepers : 0 < p.sleepers)
    (noIdle : c ≠ .idle) (noPromote : c ≠ .msg .enterMain) :
    BeforeMain (rmwStep p c).1.pc := by
  rcases p with ⟨pc,buf,main,debt,sleep,held⟩
  have nonzero : sleep ≠ 0 := by
    change 0 < sleep at sleepers
    omega
  change BeforeMain pc at before
  rcases before with rfl | rfl | ⟨restore,rfl⟩ <;>
    cases c with
    | idle => exact (noIdle rfl).elim
    | count count =>
      simp only [rmwStep, nonzero, false_and, ite_false]
      try split
      all_goals simp [BeforeMain]
    | msg msg =>
      cases msg <;> first
      | exact (noPromote rfl).elim
      | simp [rmwStep, nonzero, BeforeMain]

theorem beforeMain_until {k stop : Nat} {e : Fin n}
    (run : r.IsExecution (closed (machine n) U))
    (initial : BeforeMain (pcAt (r.stateAt k) e))
    (past : ∀ l ≥ k, l ≤ stop → PastSweep (procAt (r.stateAt l) e))
    (noIdle : ∀ l ≥ k, l < stop → (snapshot (r.stateAt l)).cell ≠ .idle)
    (noPromote : ∀ l ≥ k, l < stop → (snapshot (r.stateAt l)).cell ≠ .msg .enterMain) :
    ∀ l ≥ k, l ≤ stop → BeforeMain (pcAt (r.stateAt l) e) := by
  intro l kl
  induction kl with
  | refl => exact fun _ => initial
  | @step m km ih =>
    intro bound
    have h := ih (Nat.le_of_succ_le bound)
    cases event : r.events.get? m with
    | none => simpa [Path.stateAt, event] using h
    | some p =>
      obtain ⟨a,t⟩ := p
      rw [show r.stateAt (m+1) = t by simp [Path.stateAt,event]]
      rcases pending_try_step h.trying h.ne_emitCrit (run.2 m a t event) with unchanged | rmw
      · have unchangedPC : pcAt t e = pcAt (r.stateAt m) e := congrArg ProcState.pc unchanged
        rwa [unchangedPC]
      · have result := congrArg (fun x : ProcState × CellVal n => x.1.pc) rmw
        change pcAt t e = _ at result
        rw [result]
        exact beforeMain_rmw h (past m km (by omega)).2.2.2.2
          (noIdle m km (by omega)) (noPromote m km (by omega))

end DistributedAlgorithms.MutualExclusion.ExecutiveME
