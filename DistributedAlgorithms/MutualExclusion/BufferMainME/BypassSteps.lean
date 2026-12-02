import DistributedAlgorithms.MutualExclusion.BufferMainME.Invariant

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-- A registered request moves from the buffer into the main cohort and then
receives ownership. This rank is used within a single trying episode. -/
def PC.tryStage : PC → Nat
  | .restore _ | .buf => 1
  | .main => 2
  | .recvState | .emitCrit => 3
  | _ => 0

theorem RMWEffect.stage_mono {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (e : RMWEffect s t i) :
    (pcAt s i).tryStage ≤ (pcAt t i).tryStage := by
  cases e
  case spin d => rw [d.pcEq]
  all_goals
    rename_i d
    rw [d.pcPreEq, d.pcPostEq]
    try simp [PC.tryStage]

theorem step_stage_mono {U : Collection (signature n)} {s t : Config U}
    {j i : Fin n} {op : Op (ports (signature n)) j}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (htry : regionAt U t i = .trying) :
    (pcAt s i).tryStage ≤ (pcAt t i).tryStage := by
  by_cases heq : i = j
  · subst j
    have eff := step_effect (hinv.regionSync i) st
    cases eff with
    | tryEntry h hf _ _ _ =>
      have hp : pcAt t i = .enter := congrArg ProcState.pc hf
      rw [h, hp]
      decide
    | release _ _ _ h _ => rw [h] at htry; cases htry
    | grant _ _ h _ => rw [h] at htry; cases htry
    | done _ _ h _ => rw [h] at htry; cases htry
    | rmw ready raw _ => exact (rmw_effect ready raw).stage_mono
  · rw [step_pc_ne st heq]

theorem stage_mono_on_interval {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {a b : Nat} {i : Fin n}
    (hab : a ≤ b) (htry : ∀ m, a < m → m ≤ b → At r m i = .trying) :
    (pcAt (r.stateAt a) i).tryStage ≤ (pcAt (r.stateAt b) i).tryStage := by
  induction hab with
  | refl => exact Nat.le_refl _
  | @step m hm ih =>
    apply Nat.le_trans (ih fun x hx hx' => htry x hx (by omega))
    cases he : r.events.get? m with
    | none => simp [Path.stateAt, he]
    | some e =>
      obtain ⟨⟨j, op⟩, t⟩ := e
      have hp : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      rw [hp]
      apply step_stage_mono (path_inv run m) (run.2 m ⟨j, op⟩ t he)
      simpa only [At, hp] using htry (m + 1) (Nat.lt_succ_of_le hm) (Nat.le_refl _)

theorem positive_stage_after_tryingStep {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {s : Nat} {i : Fin n}
    (htry : TryingStep r s i) (hnext : At r (s + 1) i = .trying) :
    0 < (pcAt (r.stateAt (s + 1)) i).tryStage := by
  obtain ⟨hat, ⟨j, op⟩, t, he, hji, hown⟩ := htry
  change j = i at hji
  subst j
  have hp : r.stateAt (s + 1) = t := by simp [Path.stateAt, he]
  have hreg : (pcAt (r.stateAt s) i).region = .trying :=
    ((path_inv run s).regionSync i).symm.trans hat
  rw [hp]
  cases step_effect ((path_inv run s).regionSync i) (run.2 s ⟨i, op⟩ t he) with
  | tryEntry _ _ _ _ _ | release _ _ _ _ _ => simp [processOp] at hown
  | grant _ _ h _ => rw [At, hp, h] at hnext; cases hnext
  | done h _ _ _ => simp [h, PC.region] at hreg
  | rmw ready raw _ =>
    cases rmw_effect ready raw with
    | spin h =>
      rw [h.pcEq]
      have hne : pcAt (r.stateAt s) i ≠ .enter := by
        intro henter
        have hpair : (procAt t i, cellAt t) = (procAt (r.stateAt s) i, cellAt (r.stateAt s)) :=
          Prod.ext h.procEq h.cellEq
        rw [hpair] at raw
        have hpc := congrArg (fun p : ProcState × CellVal n => p.1.pc) raw
        change pcAt (r.stateAt s) i = (rmwStep (procAt (r.stateAt s) i)
          (cellAt (r.stateAt s))).1.pc at hpc
        cases hc : cellAt (r.stateAt s) <;> simp [rmwStep, ← show (procAt (r.stateAt s) i).pc =
          pcAt (r.stateAt s) i from rfl, henter, hc] at hpc
      cases heq : pcAt (r.stateAt s) i <;>
        simp_all [PC.region, PC.tryStage, PC.rmwReady]
    | absorb pc _ ha _ d =>
      rw [d.pcPreEq] at hreg
      rw [d.pcPostEq]
      cases pc <;> simp_all [PC.region, PC.tryStage, PC.canAbsorb]
    | _ =>
      rename_i d
      rw [d.pcPreEq] at hreg
      rw [d.pcPostEq]
      first | decide | contradiction | simp_all [PC.region, PC.tryStage]

/-- Only the actor of a real RMW event can cross a positive trying threshold. -/
theorem rmw_of_stage_crossing {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k bound : Nat} {i : Fin n}
    (before : (pcAt (r.stateAt k) i).tryStage ≤ bound)
    (after : bound < (pcAt (r.stateAt (k + 1)) i).tryStage) :
    RMWEffect (r.stateAt k) (r.stateAt (k + 1)) i := by
  cases he : r.events.get? k with
  | none =>
    simp only [Path.stateAt, he] at after
    exact (Nat.not_lt_of_ge before after).elim
  | some event =>
    obtain ⟨⟨j, op⟩, t⟩ := event
    have ht : r.stateAt (k + 1) = t := by simp [Path.stateAt, he]
    have st := run.2 k ⟨j, op⟩ t he
    have hij : i = j := by
      by_contra hne
      rw [ht, step_pc_ne st hne] at after
      exact Nat.not_lt_of_ge before after
    subst j
    rw [ht] at after ⊢
    cases step_effect ((path_inv run k).regionSync i) st with
    | tryEntry _ h _ _ _ | release _ h _ _ _ | grant _ h _ _ | done _ h _ _ =>
      have hp := congrArg ProcState.pc h
      change pcAt t i = _ at hp
      simp [hp, PC.tryStage] at after
    | rmw ready raw _ => exact rmw_effect ready raw

theorem RMWEffect.cross_main {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (e : RMWEffect s t i) (live : cellAt s ≠ .idle)
    (before : (pcAt s i).tryStage ≤ 1) (after : 1 < (pcAt t i).tryStage) :
    cellAt s = .msg .enterMain ∧ pcAt t i = .main := by
  cases e
  case spin d => rw [d.pcEq] at after; omega
  case absorb _ _ _ _ d => rw [d.pcPreEq] at before; rw [d.pcPostEq] at after; omega
  case enterIdle d => exact (live d.cellPreEq).elim
  case bufEnterMain d => exact ⟨d.cellPreEq, d.pcPostEq⟩
  all_goals
    rename_i d
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    simp [PC.tryStage] at before after

theorem RMWEffect.cross_recv {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} (e : RMWEffect s t i) (live : cellAt s ≠ .idle)
    (before : (pcAt s i).tryStage ≤ 2) (after : 2 < (pcAt t i).tryStage) :
    cellAt s = .msg .enterCrit := by
  cases e
  case spin d => rw [d.pcEq] at after; omega
  case absorb _ _ _ _ d => rw [d.pcPreEq] at before; rw [d.pcPostEq] at after; omega
  case enterIdle d => exact (live d.cellPreEq).elim
  case mainEnterCrit d => exact d.cellPreEq
  all_goals
    rename_i d
    rw [d.pcPreEq] at before
    rw [d.pcPostEq] at after
    simp [PC.tryStage] at before after

end DistributedAlgorithms.MutualExclusion.BufferMainME
