import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentTagDrop

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [Countable Node] [Countable Port] in
private theorem level_change_has_initiate_service'
    (run : r.IsExecution (network W.toLinks)) {i k}
    (changed : (r.stateAt (k + 1) (.inl i)).level ≠ (r.stateAt k (.inl i)).level) :
    ∃ p f mode after tail,
      r.events.get? k = some (.internal i (), after) ∧
      (r.stateAt k (.inl i)).inbox =
        (p, .initiate (r.stateAt (k + 1) (.inl i)).level f mode) :: tail := by
  by_contra hno
  have noInst : NoInstallation r i k (k + 1) := by
    intro j hk1 hk2 after p l f mode tail evJ headJ
    have jEq : j = k := by omega
    subst j
    have postK : r.stateAt (k + 1) = after := by simp only [Path.stateAt, evJ]
    have levEq : (r.stateAt (k + 1) (.inl i)).level = l := by
      rw [postK, service_head_effect run.2 evJ headJ]
      exact dispatch_initiate_sets_level ..
    exact hno ⟨p, f, mode, after, tail, evJ, levEq ▸ headJ⟩
  have pres := (metadata_preserved_without_installation run (Nat.le_succ k) noInst).2.1
  exact changed pres

/-- Symmetric forward-join counterpart to the preceding GHS lemma: if `W.source e` eventually
reaches level `≥ L` (`0 < L`) under `noDropSrc`, `W.target e` remains strictly
below `L` forever (`∀ k, level < L`), and `W.target e` completes a forward join
on `e` at `comp` (`JoinCompletedAt W.toLinks r e comp`), then at the earliest
crossing `t0` (`level(t0) < L ≤ level(t0 + 1)`), either:
1. `W.source e` already sent `(e, .connect tag)` at `cSend ≤ t0`, forcing
   `status e = .branch` at `t0` and therefore forcing `W.source e`'s
   level-raising `Initiate` at `t0` to arrive on port `e` itself; or
2. `t0 < cSend < comp`, so `W.source e` sent `(e, .connect tag)` with `L ≤ tag`
   while `W.target e` had `level < L ≤ tag` at `comp`, forcing `W.target e` to
   service a strictly higher-tag `CompletedConnect` (`woken.level < tag` and
   `woken.status (W.reverse e) ≠ .basic`) at `comp`. -/
theorem fair_completed_forward_join_below_level_cases
    (fair : r.IsFairExecution (tasks W.toLinks))
    {e L comp}
    (posL : 0 < L)
    (liveSrc : ∀ m, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m, (r.stateAt m (.inl (W.target e))).phase ≠ .halted)
    (noDropSrc : ∀ k, (r.stateAt k (.inl (W.source e))).level ≤
      (r.stateAt (k + 1) (.inl (W.source e))).level)
    (reachesL : ∃ t, L ≤ (r.stateAt t (.inl (W.source e))).level)
    (belowForever : ∀ k, (r.stateAt k (.inl (W.target e))).level < L)
    (joined : JoinCompletedAt W.toLinks r e comp) :
    ∃ t0 L', L ≤ L' ∧
      (r.stateAt t0 (.inl (W.source e))).level < L ∧
      (r.stateAt (t0 + 1) (.inl (W.source e))).level = L' ∧
      ((∃ f mode after tail,
          r.events.get? t0 = some (.internal (W.source e) (), after) ∧
          (r.stateAt t0 (.inl (W.source e))).inbox = (e, .initiate L' f mode) :: tail) ∨
       (∃ cSend tag afterC tailC,
          t0 < cSend ∧ cSend < comp ∧ L ≤ tag ∧
          r.events.get? comp = some (.internal (W.target e) (), afterC) ∧
          (r.stateAt comp (.inl (W.target e))).inbox = (W.reverse e, .connect tag) :: tailC ∧
          (wake (W.incident (W.target e)) W.weight
            {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).level < tag ∧
          (wake (W.incident (W.target e)) W.weight
            {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).status (W.reverse e) ≠ .basic)) := by
  classical
  have levMono : ∀ {a b}, a ≤ b →
      (r.stateAt a (.inl (W.source e))).level ≤ (r.stateAt b (.inl (W.source e))).level := by
    intro a b ab
    induction b, ab using Nat.le_induction with
    | base => exact le_rfl
    | succ m _ ih => exact ih.trans (noDropSrc m)
  have lev0 : (r.stateAt 0 (.inl (W.source e))).level = 0 := by
    have init : r.start (.inl (W.source e)) = initial := fair.1.1 (.inl (W.source e))
    simp [Path.stateAt, init, initial]
  have exSucc : ∃ k, L ≤ (r.stateAt (k + 1) (.inl (W.source e))).level := by
    obtain ⟨t, ht⟩ := reachesL
    cases t with
    | zero => omega
    | succ k => exact ⟨k, ht⟩
  let t0 := Nat.find exSucc
  have geSucc : L ≤ (r.stateAt (t0 + 1) (.inl (W.source e))).level := Nat.find_spec exSucc
  have ltBefore : (r.stateAt t0 (.inl (W.source e))).level < L := by
    cases h0 : t0 with
    | zero => omega
    | succ m =>
      have hmin := Nat.find_min exSucc (show m < t0 by omega)
      exact Nat.lt_of_not_ge hmin
  have changed : (r.stateAt (t0 + 1) (.inl (W.source e))).level ≠
      (r.stateAt t0 (.inl (W.source e))).level := by omega
  obtain ⟨p_par, f, mode, after, tail, ev0, head0⟩ :=
    level_change_has_initiate_service' fair.1 changed
  obtain ⟨tag, afterC, tailC, evC, headC, completeC⟩ := joined
  have memC : (W.reverse e, .connect tag) ∈ (r.stateAt comp (.inl (W.target e))).inbox := by
    rw [headC]; exact List.mem_cons_self ..
  obtain ⟨_, cSend, cLtComp, _, _, cLev, cBr⟩ := inbox_connect_has_level_witness fair.1 memC
  rw [W.reverse_reverse] at cBr
  rw [W.target_reverse] at cLev cBr
  refine ⟨t0, (r.stateAt (t0 + 1) (.inl (W.source e))).level, geSucc, ltBefore, rfl, ?_⟩
  rcases le_or_gt cSend t0 with hle | hgt
  · have brT0 : (r.stateAt t0 (.inl (W.source e))).status e = .branch :=
      branch_persists fair.1.2 hle cBr
    have exclInit := (fair_forever_below_level_excludes_branch_initiate_and_connect fair
      liveSrc liveTgt wokenTgt notHaltedTgt
      (L := (r.stateAt (t0 + 1) (.inl (W.source e))).level)
      (fun k => (belowForever k).trans_le geSucc)).1
    have pEq : p_par = e := by
      rcases exclInit t0 p_par f mode after tail ev0 head0 with hnb | heq
      · exact (hnb brT0).elim
      · exact heq
    subst p_par
    exact Or.inl ⟨f, mode, after, tail, ev0, head0⟩
  · have tagGeL : L ≤ tag := by
      have h1 := levMono (Nat.succ_le_of_lt hgt)
      rw [Nat.succ_eq_add_one] at h1
      omega
    have wakeLevEq :
        (wake (W.incident (W.target e)) W.weight
          {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).level =
        (r.stateAt comp (.inl (W.target e))).level :=
      wake_keeps_level_of_sleep_zero
        (s := {r.stateAt comp (.inl (W.target e)) with inbox := tailC})
        (fun asleep => coreless_level_invariant.stateAt fair.1 comp (W.target e)
          (sleeping_core_invariant.stateAt fair.1 comp (W.target e) asleep))
    have wakeLtTag :
        (wake (W.incident (W.target e)) W.weight
          {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).level < tag := by
      have hlt := belowForever comp
      omega
    have notBasic :
        (wake (W.incident (W.target e)) W.weight
          {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).status (W.reverse e) ≠ .basic := by
      rcases completeC with hlt | hnb
      · omega
      · exact hnb
    exact Or.inr ⟨cSend, tag, afterC, tailC, hgt, cLtComp, tagGeL, evC, headC, wakeLtTag, notBasic⟩


end DistributedAlgorithms.GHS.Protocol

