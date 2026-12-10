import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentPropagation
import DistributedAlgorithms.IOA.AsyncGHSConnectProbeSafety

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [Countable Node] [Countable Port] in
private theorem level_change_has_initiate_service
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

/-- If `W.source e` eventually reaches level `≥ L` (`0 < L`) under monotone
non-decreasing installed levels (`noDropSrc`), `W.target e` remains strictly
below `L` forever (`∀ k, level < L`), and `W.source e` completes a join on
`W.reverse e` at some step `comp` (`JoinCompletedAt W.toLinks r (W.reverse e)
comp`), then under fairness, liveness, eventual wakefulness, non-halting,
acyclic branch forests, and completed-link `Initiate`s:
1. `comp` must occur strictly before the earliest step `t0` at which
   `W.source e` reaches level `≥ L` (`comp < t0`), and
2. `W.source e`'s level-raising `Initiate` at `t0` MUST arrive on port `e`
   itself (`inbox = (e, .initiate L' f mode) :: tail` with `L ≤ L'`). -/
theorem fair_completed_reverse_join_below_level_forces_parent_edge
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e L comp}
    (posL : 0 < L)
    (liveSrc : ∀ m, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m, (r.stateAt m (.inl (W.target e))).phase ≠ .halted)
    (noDropSrc : ∀ k, (r.stateAt k (.inl (W.source e))).level ≤
      (r.stateAt (k + 1) (.inl (W.source e))).level)
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : ∀ k, InitiatesUseCompletedLinks W r k)
    (reachesL : ∃ t, L ≤ (r.stateAt t (.inl (W.source e))).level)
    (belowForever : ∀ k, (r.stateAt k (.inl (W.target e))).level < L)
    (joined : JoinCompletedAt W.toLinks r (W.reverse e) comp) :
    ∃ t0 L' f mode after tail,
      comp < t0 ∧ L ≤ L' ∧
      (r.stateAt t0 (.inl (W.source e))).level < L ∧
      (r.stateAt (t0 + 1) (.inl (W.source e))).level = L' ∧
      r.events.get? t0 = some (.internal (W.source e) (), after) ∧
      (r.stateAt t0 (.inl (W.source e))).inbox = (e, .initiate L' f mode) :: tail := by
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
    level_change_has_initiate_service fair.1 changed
  have joinedCopy := joined
  obtain ⟨tag, afterC, tailC, evC, headC, _⟩ := joined
  rw [W.target_reverse] at evC headC
  rw [W.reverse_reverse] at headC
  have ⟨exclInit, exclConn⟩ :=
    fair_forever_below_level_excludes_branch_initiate_and_connect fair
      liveSrc liveTgt wokenTgt notHaltedTgt
      (L := (r.stateAt (t0 + 1) (.inl (W.source e))).level)
      (fun k => (belowForever k).trans_le geSucc)
  rcases lt_trichotomy comp t0 with compLt | compEq | t0LtComp
  · have adjAtT0 : (CompletedJoinGraph W r t0).Adj (W.source e) (W.target e) :=
      Or.inr ⟨W.reverse e, W.source_reverse e, W.target_reverse e, comp, compLt, joinedCopy⟩
    have markedT0 : (r.stateAt t0 (.inl (W.source e))).status e = .branch :=
      (completed_link_marks_both_ends fair.1 distinct onePort adjAtT0
        (forest t0) (linked t0)).1
    have pEq : p_par = e := by
      rcases exclInit t0 p_par f mode after tail ev0 head0 with hnb | heq
      · exact (hnb markedT0).elim
      · exact heq
    subst p_par
    exact ⟨t0, (r.stateAt (t0 + 1) (.inl (W.source e))).level, f, mode, after, tail,
      compLt, geSucc, ltBefore, rfl, ev0, head0⟩
  · subst compEq
    rw [head0] at headC
    cases headC
  · exact (exclConn comp tag afterC tailC (levMono (Nat.succ_le_of_lt t0LtComp)) evC headC).elim


end DistributedAlgorithms.GHS.Protocol

