import DistributedAlgorithms.MutualExclusion.ExecutiveME.Waiting

/-! Executive service in populations with at most one process. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

private abbrev cellAt (s : Config U) : CellVal n := s.1.heap .cell

private def soloProc (pc : PC) : ProcState := ⟨pc, 0, 0, 0, 0, none⟩

private inductive SoloState (n : Nat) : ProcState → CellVal n → Prop
  | rem : SoloState n (soloProc .rem) .idle
  | enter : SoloState n (soloProc .enter) .idle
  | emitCrit : SoloState n (soloProc .emitCrit) (.count (finZero n))
  | inCrit : SoloState n (soloProc .inCrit) (.count (finZero n))
  | supCheck : SoloState n (soloProc .supCheck) (.count (finZero n))
  | emitRem : SoloState n (soloProc .emitRem) .idle

private theorem solo_index_eq (small : n ≤ 1) (i j : Fin n) : i = j :=
  Fin.ext (by have hi := i.isLt; have hj := j.isLt; omega)

private theorem solo_port {p q : ProcState} {c : CellVal n} {d : Direction}
    {b : match d with | .input => Request | .output => Reply}
    (pre : SoloState n p c) (port : portStep (d := d) b p q) : SoloState n q c := by
  cases d <;> cases b <;> cases pre <;>
    simp [portStep, soloProc] at port <;> subst q <;> constructor

private theorem solo_access {p q : ProcState} {old new : CellVal n}
    (pre : SoloState n p old) (step : accessOutcome .step p old q new) :
    SoloState n q new := by
  rcases step with ⟨ready, outcome⟩
  cases pre <;> simp [soloProc, PC.rmwReady] at ready
  all_goals simp [soloProc, rmwStep] at outcome
  all_goals obtain ⟨rfl, rfl⟩ := outcome; constructor

private theorem solo_reachable (small : n ≤ 1) {s : LocalConfig n}
    (run : LocalSteps (initLocalConfig n) s) (i : Fin n) : SoloState n (s.proc i) s.cell := by
  induction run with
  | refl => exact .rem
  | tail _ st ih =>
    cases st with
    | port j d b s q port =>
      rw [solo_index_eq small i j] at ih ⊢
      simpa [updateProc] using solo_port ih port
    | rmw j s q new step =>
      rw [solo_index_eq small i j] at ih ⊢
      simpa [updateProc] using solo_access ih step

private theorem event_at_of_enabled (run : r.IsExecution (closed (machine n) U))
    (fair : ProcessFair r) {k : Nat} {i : Fin n}
    (enabled : Enabled (machine n) U (r.stateAt k) i) :
    ∃ a t, r.events.get? k = some (a,t) := by
  cases event : r.events.get? k with
  | some e =>
    obtain ⟨a,t⟩ := e
    exact ⟨a,t,rfl⟩
  | none =>
    have stable : ∀ l ≥ k, r.stateAt l = r.stateAt k := by
      apply closedRun_persists (P := fun s => s = r.stateAt k) run rfl
      intro l le _ a t he _
      rw [r.events.none_of_le event le] at he
      cases he
    have stays : ∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i := by
      intro l le
      rw [stable l le]
      exact enabled
    obtain ⟨l, le, op, t, _, he⟩ := fair i k stays
    rw [r.events.none_of_le event le] at he
    cases he

private theorem solo_control_of_active (small : n ≤ 1)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} {pc : PC}
    (pcIs : pc = .enter ∨ pc = .supCheck) (hp : procAt (r.stateAt k) i = soloProc pc)
    (cell : cellAt (r.stateAt k) = if pc = .enter then .idle else .count (finZero n)) :
    pcAt (r.stateAt (k + 1)) i = if pc = .enter then .emitCrit else .emitRem := by
  have before : pcAt (r.stateAt k) i = pc := congrArg ProcState.pc hp
  have enabled : Enabled (machine n) U (r.stateAt k) i := by
    apply enabled_iff_active.mpr
    rw [before]
    rcases pcIs with rfl | rfl <;> simp [PC.region, Active]
  obtain ⟨⟨j,op⟩, t, event⟩ := event_at_of_enabled run fair enabled
  obtain rfl : j = i := solo_index_eq small j i
  have st := run.2 k ⟨j,op⟩ t event
  have aligned := regionAligned_reachable (run.reachable_at k) j
  have after : r.stateAt (k + 1) = t := by simp [Path.stateAt, event]
  rw [after]
  cases op with
  | port d b =>
      cases d with
      | input =>
        have user : regionAt U (r.stateAt k) j = b.source := (U.sends st.2.1).1
        have reg : regionAt U (r.stateAt k) j = pc.region := aligned.trans (congrArg PC.region before)
        rw [reg] at user
        rcases pcIs with rfl | rfl <;> cases b <;> cases user
      | output =>
        have ready := wellFormed (run.reachable_at k) st
        have port : portStep (d := .output) b (procAt (r.stateAt k) j) (procAt t j) := st.1.1.1
        rw [hp] at port
        rcases pcIs with rfl | rfl <;> cases b <;> simp [portStep, soloProc] at port
  | access x a =>
      cases x
      cases a
      have effect : accessOutcome .step (procAt (r.stateAt k) j) (cellAt (r.stateAt k))
          (procAt t j) (cellAt t) := st.1.1.2.1
      rw [hp, cell] at effect
      have outcome := congrArg (fun p : ProcState × CellVal n => p.1.pc) effect.2
      rcases pcIs with rfl | rfl <;> simpa [soloProc, rmwStep] using outcome
  | internal a => exact nomatch a
  | user a => exact nomatch a

theorem entryService_small (small : n ≤ 1)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) :
    IndividualService r .grant := by
  intro k i trying
  have pre := solo_reachable small (snapshot_path run k) i
  have active : (pcAt (r.stateAt k) i).region = .trying :=
    (regionAligned_reachable (run.reachable_at k) i).symm.trans trying
  change SoloState n (procAt (r.stateAt k) i) (cellAt (r.stateAt k)) at pre
  change (procAt (r.stateAt k) i).pc.region = _ at active
  generalize hp : procAt (r.stateAt k) i = p at pre active
  generalize hc : cellAt (r.stateAt k) = c at pre
  cases pre with
  | rem | inCrit | supCheck | emitRem => simp [soloProc, PC.region] at active
  | enter =>
    have ready : pcAt (r.stateAt (k + 1)) i = .emitCrit :=
      solo_control_of_active small run fair (Or.inl rfl) hp hc
    obtain ⟨l, le, reply⟩ := eventually_reply_from_ready run fair (b := .grant) ready
    exact ⟨l, (Nat.le_succ k).trans le, reply⟩
  | emitCrit =>
    exact eventually_reply_from_ready run fair (b := .grant) (congrArg ProcState.pc hp)

theorem exitService_small (small : n ≤ 1)
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) :
    IndividualService r .done := by
  intro k i exiting
  have pre := solo_reachable small (snapshot_path run k) i
  have active : (pcAt (r.stateAt k) i).region = .exit :=
    (regionAligned_reachable (run.reachable_at k) i).symm.trans exiting
  change SoloState n (procAt (r.stateAt k) i) (cellAt (r.stateAt k)) at pre
  change (procAt (r.stateAt k) i).pc.region = _ at active
  generalize hp : procAt (r.stateAt k) i = p at pre active
  generalize hc : cellAt (r.stateAt k) = c at pre
  cases pre with
  | rem | enter | emitCrit | inCrit => simp [soloProc, PC.region] at active
  | supCheck =>
    have ready : pcAt (r.stateAt (k + 1)) i = .emitRem :=
      solo_control_of_active small run fair (Or.inr rfl) hp hc
    obtain ⟨l, le, reply⟩ := eventually_reply_from_ready run fair (b := .done) ready
    exact ⟨l, (Nat.le_succ k).trans le, reply⟩
  | emitRem =>
    exact eventually_reply_from_ready run fair (b := .done) (congrArg ProcState.pc hp)

end DistributedAlgorithms.MutualExclusion.ExecutiveME
