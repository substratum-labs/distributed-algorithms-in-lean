import DistributedAlgorithms.MutualExclusion.BufferMainME.Invariant

namespace DistributedAlgorithms.MutualExclusion.BufferMainME

open IOA SharedMemory.LocalReplay

variable {n : Nat}

/-- Induct over actual events and terminal stuttering on an indexed suffix. -/
theorem on_suffix {U : Collection (signature n)} {r : ClosedRun U}
    {k : Nat} {P : Config U → Prop} (start : P (r.stateAt k))
    (next : ∀ l ≥ k, ∀ a t, r.events.get? l = some (a, t) → P (r.stateAt l) → P t) :
    ∀ l ≥ k, P (r.stateAt l) := by
  intro l le
  induction le with
  | refl => exact start
  | @step m hm ih =>
    rw [Path.stateAt]
    cases he : r.events.get? m with
    | none => exact ih
    | some e => exact next m hm e.1 e.2 he ih

theorem trying_on_no_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat} {i : Fin n}
    (trying : At r k i = .trying) (none : ∀ l ≥ k, ¬ ReplyAt r l i .grant) :
    ∀ l ≥ k, At r l i = .trying := by
  apply on_suffix (P := fun s => regionAt U s i = .trying) trying
  rintro m hm ⟨j, op⟩ t he waiting
  have st := run.2 m _ t he
  by_cases hij : i = j
  · subst j
    have reg := (path_inv run m).regionSync i
    cases step_effect reg st with
    | tryEntry _ _ h _ _ | release _ _ h _ _ => rw [h] at waiting; cases waiting
    | grant _ _ _ _ => exact (none m hm ⟨t, he⟩).elim
    | done hp _ _ _ => simp [hp, PC.region, waiting] at reg
    | rmw _ _ h => exact h.trans waiting
  · exact (step_region_ne st hij).trans waiting

theorem exiting_on_no_done {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat} {i : Fin n}
    (exiting : At r k i = .exit) (none : ∀ l ≥ k, ¬ ReplyAt r l i .done) :
    ∀ l ≥ k, At r l i = .exit := by
  apply on_suffix (P := fun s => regionAt U s i = .exit) exiting
  rintro m hm ⟨j, op⟩ t he waiting
  have st := run.2 m _ t he
  by_cases hij : i = j
  · subst j
    have reg := (path_inv run m).regionSync i
    cases step_effect reg st with
    | tryEntry _ _ h _ _ | release _ _ h _ _ => rw [h] at waiting; cases waiting
    | grant hp _ _ _ => simp [hp, PC.region, waiting] at reg
    | done _ _ _ _ => exact (none m hm ⟨t, he⟩).elim
    | rmw _ _ h => exact h.trans waiting
  · exact (step_region_ne st hij).trans waiting

theorem no_critical_on_no_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat}
    (clear : ∀ i, At r k i ≠ .critical) (none : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, ∀ i, At r l i ≠ .critical := by
  apply on_suffix (P := fun s => ∀ i, regionAt U s i ≠ .critical) clear
  rintro m hm ⟨j, op⟩ t he clear' i
  have st := run.2 m _ t he
  by_cases hij : i = j
  · subst j
    cases step_effect ((path_inv run m).regionSync i) st with
    | tryEntry _ _ _ h _ | release _ _ _ h _ | done _ _ h _ => simp [h]
    | grant _ _ _ _ => exact (none m hm ⟨i, t, he⟩).elim
    | rmw _ _ h => rw [h]; exact clear' i
  · rw [step_region_ne st hij]; exact clear' i

theorem pc_is_exit_supervisor {pc : PC} (h : pc.region = .exit) (hn : pc ≠ .emitRem) :
    pc.isSup = true ∧ pc.canAbsorb = true := by
  cases pc <;> simp_all [PC.region, PC.isSup, PC.canAbsorb]

theorem grant_pre_pc {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {l : Nat} {i : Fin n}
    (grant : ReplyAt r l i .grant) : pcAt (r.stateAt l) i = .emitCrit := by
  obtain ⟨t, he⟩ := grant
  cases step_effect ((path_inv run l).regionSync i) (run.2 l _ t he) with
  | grant hp _ _ _ => exact hp

theorem count_bounds {U : Collection (signature n)} {s : Config U}
    (inv : Inv s) (i : Fin n) : bufAt s i ≤ n ∧ mainAt s i ≤ n := by
  classical
  let B := (Finset.univ : Finset (Fin n)).filter fun j => pcAt s j = .buf
  let R := (Finset.univ : Finset (Fin n)).filter fun j => (pcAt s j).isRestore = true
  have hdisj : Disjoint B R := by
    apply Finset.disjoint_left.mpr
    intro j hb hr
    have hb' := (Finset.mem_filter.mp hb).2
    have hr' := (Finset.mem_filter.mp hr).2
    simp [hb', PC.isRestore] at hr'
  have hbR : cntBuf s + cntRestore s ≤ n := by
    change B.card + R.card ≤ n
    rw [← Finset.card_union_of_disjoint hdisj]
    simpa using Finset.card_le_card (Finset.subset_univ (B ∪ R))
  have hm : cntMain s ≤ n := by
    unfold cntMain
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hbuf : bufAt s i ≤ sumBuf s := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (bufAt s j)) (Finset.mem_univ i)
  have hmain : mainAt s i ≤ sumMain s := by
    exact Finset.single_le_sum (fun j _ => Nat.zero_le (mainAt s j)) (Finset.mem_univ i)
  have hc := inv.bufCons
  have hd := inv.mainCons
  constructor <;> omega

end DistributedAlgorithms.MutualExclusion.BufferMainME
