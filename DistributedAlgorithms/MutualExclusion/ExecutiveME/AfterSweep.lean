import DistributedAlgorithms.MutualExclusion.ExecutiveME.Registration

/-! Between the end of its sweep and its grant, an executive protects its sleepers. -/
namespace DistributedAlgorithms.MutualExclusion.ExecutiveME

open IOA SharedMemory.LocalReplay

variable {n : Nat} {U : Collection (signature n)} {r : ClosedRun U}

def PastSweep (p : ProcState) : Prop :=
  p.pc.region = .trying ∧ p.pc ≠ .execWork ∧ p.pc ≠ .execWaitStop ∧
  p.pc ≠ .execOwnFree ∧ 0 < p.sleepers

private theorem rmw_preserves_pastSweep {p : ProcState} {c : CellVal n}
    (h : PastSweep p) : PastSweep (rmwStep p c).1 := by
  rcases p with ⟨pc,buf,main,debt,sleepers,held⟩
  cases pc <;> simp [PastSweep, PC.region] at h
  all_goals
    have hs : sleepers ≠ 0 := by omega
    cases c with
    | idle => simp [rmwStep, PastSweep, PC.region, h]
    | count count =>
      simp only [rmwStep, hs, false_and, ite_false]
      try split
      all_goals simp [PastSweep, PC.region, h]
    | msg m => cases m <;> simp [rmwStep, PastSweep, PC.region, h, hs]

theorem pastSweep_step {s t : Config U} {a : Label (signature n)} {i : Fin n}
    (past : PastSweep (procAt s i)) (noGrant : a ≠ ⟨i, .port .output .grant⟩)
    (st : (closed (machine n) U).step s a t) : PastSweep (procAt t i) := by
  obtain ⟨j,op⟩ := a
  by_cases actor : j = i
  · subst j
    cases op with
    | port d b =>
      have effect := st.1.1.1
      have notRem : pcAt s i ≠ .rem := fun h => by
        have region := past.1
        change (pcAt s i).region = .trying at region
        rw [h] at region
        cases region
      have notCrit : pcAt s i ≠ .inCrit := fun h => by
        have region := past.1
        change (pcAt s i).region = .trying at region
        rw [h] at region
        cases region
      cases d with
      | input =>
        change portStep (d := .input) b (procAt s i) (procAt t i) at effect
        cases b <;> simp [portStep, notRem, notCrit] at effect <;> rwa [effect]
      | output =>
        cases b with
        | grant => exact (noGrant rfl).elim
        | done =>
          have pc : pcAt s i = .emitRem := st.1.1.1.1
          have region := past.1
          change (pcAt s i).region = .trying at region
          rw [pc] at region
          cases region
    | access x a =>
      cases x
      cases a
      have effect : accessOutcome .step (procAt s i) (snapshot s).cell (procAt t i) (snapshot t).cell :=
        st.1.1.2.1
      have eq := congrArg Prod.fst effect.2
      change procAt t i = _ at eq
      rw [eq]
      exact rmw_preserves_pastSweep past
    | internal a => exact nomatch a
    | user a => exact nomatch a
  · have eq : procAt t i = procAt s i := st.1.2 i (Ne.symm actor)
    rwa [eq]

theorem pastSweep_persists (run : r.IsExecution (closed (machine n) U)) {k : Nat} {i : Fin n}
    (initial : PastSweep (procAt (r.stateAt k) i))
    (unserved : ∀ l ≥ k, ¬ ReplyAt r l i .grant) :
    ∀ l ≥ k, PastSweep (procAt (r.stateAt l) i) := by
  apply closedRun_persists (P := fun s => PastSweep (procAt s i)) run initial
  intro l le prior a t event step
  apply pastSweep_step prior _ step
  intro eq
  subst a
  exact unserved l le ⟨t, event⟩

theorem pastSweep_until (run : r.IsExecution (closed (machine n) U)) {k stop : Nat}
    {i : Fin n} (initial : PastSweep (procAt (r.stateAt k) i))
    (unserved : ∀ l ≥ k, l < stop → ¬ ReplyAt r l i .grant) :
    ∀ l ≥ k, l ≤ stop → PastSweep (procAt (r.stateAt l) i) := by
  intro l kl
  induction kl with
  | refl => exact fun _ => initial
  | @step m km ih =>
    intro limit
    have active := ih (Nat.le_of_succ_le limit)
    cases he : r.events.get? m with
    | none => simpa [Path.stateAt, he] using active
    | some e =>
      obtain ⟨a,t⟩ := e
      rw [show r.stateAt (m+1) = t by simp [Path.stateAt, he]]
      apply pastSweep_step active _ (run.2 m a t he)
      intro ha
      subst a
      exact unserved m km (by omega) ⟨t,he⟩

theorem no_sweep_while_pastSweep (hn : 2 ≤ n) {s : Config U}
    (reached : Reachable (machine n) U s) {i : Fin n} (past : PastSweep (procAt s i))
    (j : Fin n) : pcAt s j ≠ .execWork ∧ pcAt s j ≠ .execWaitStop ∧ pcAt s j ≠ .execOwnFree := by
  have exec := execInv_localSteps_of_phase hn (fun _ => phase_localSteps) (snapshot_reachable reached)
  have own : isActiveExec ((snapshot s).proc i) := .inr (.inr (.inr (.inr past.2.2.2.2)))
  refine ⟨?_, ?_, ?_⟩
  · intro p
    have same := exec.unique j i (.inl p) own
    exact past.2.1 (same ▸ p)
  · intro p
    have same := exec.unique j i (.inr (.inl p)) own
    exact past.2.2.1 (same ▸ p)
  · intro p
    have same := exec.unique j i (.inr (.inr (.inl p))) own
    exact past.2.2.2.1 (same ▸ p)

end DistributedAlgorithms.MutualExclusion.ExecutiveME
