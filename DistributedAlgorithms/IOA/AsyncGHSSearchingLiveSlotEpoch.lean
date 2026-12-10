import DistributedAlgorithms.IOA.AsyncGHSActiveSearchWindow
import DistributedAlgorithms.IOA.AsyncGHSFirstLogicalLead
import DistributedAlgorithms.IOA.AsyncGHSBoundaryGrowth
import DistributedAlgorithms.IOA.AsyncGHSSettledAncestry
import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A live probe slot `(r.stateAt k (.inl i)).testing ≠ none` under prefix
`ProbeMessageInvariant` traces to the latest searching `Initiate` installation
`s < k` at `i`, across whose suffix `(s, k]` the probe slot stays continuously
nonempty (`testing ≠ none`) and no further `SearchingInstallationAt` occurs. -/
theorem live_slot_has_latest_searching_epoch
    (run : r.IsExecution (network W.toLinks)) {i k}
    (live : (r.stateAt k (.inl i)).testing ≠ none)
    (counts : ∀ m < k, ProbeMessageInvariant W.toLinks (r.stateAt m)) :
    ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
      r.events.get? s = some (.internal i (), t_s) ∧
      (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
      (∀ h, s < h → h < k → ¬ SearchingInstallationAt r i h) ∧
      (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).testing ≠ none) := by
  classical
  have hStart : (r.stateAt 0 (.inl i)).testing = none := by
    have initI : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, initI, initial]
  let atSearch := SearchingInstallationAt r i
  have hFound : ∃ h < k, atSearch h := by
    by_contra hNone
    have hEmpty := probe_slot_stays_empty_until_searching_installation run (Nat.zero_le k) hStart
      (fun j _ jk => counts j jk)
      (fun j _ jk t p l f tail ev head => hNone ⟨j, jk, t, p, l, f, tail, ev, head⟩)
    exact live hEmpty
  obtain ⟨h0, hh0k, hOcc0⟩ := hFound
  let s := Nat.findGreatest atSearch (k - 1)
  have hsk : s < k := by
    have hle := Nat.findGreatest_le (P := atSearch) (k - 1)
    omega
  have hLatest : ∀ h, s < h → h < k → ¬ SearchingInstallationAt r i h := by
    intro h hsh hhk hAct
    exact (Nat.not_le_of_gt hsh) (Nat.le_findGreatest (Nat.le_sub_one_of_lt hhk) hAct)
  obtain ⟨t_s, p_s, l_s, f_s, tail_s, evS, headS⟩ :=
    Nat.findGreatest_spec (Nat.le_sub_one_of_lt hh0k) hOcc0
  have hNonempty : ∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).testing ≠ none := by
    intro h hsh hhk hEmpty
    have hEmptyK := probe_slot_stays_empty_until_searching_installation run hhk hEmpty
      (fun j _ jk => counts j jk)
      (fun j hjh jlt t p l f tail ev head =>
        hLatest j (Nat.lt_of_lt_of_le hsh hjh) jlt ⟨t, p, l, f, tail, ev, head⟩)
    exact live hEmptyK
  exact ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hLatest, hNonempty⟩

/-- Sharpens Disjunct 7 (`searchLag`) of `first_joint_boundary_failure_classified_drop`
: if `(r.stateAt k (.inl i)).testing ≠ none` and
`(r.stateAt k (.inl i)).level < completedLevels W r k i` under prefix
`BoundaryCertificate` (`∀ m < k + 1, BoundaryCertificate W r m`), then the
latest searching `Initiate` installation `s < k` at `i` yields either:
1. a `SettledAbsorption` strictly before `k` (via an intervening `.settled`
   `Initiate` in `(s, k)`),
2. a stale searching `Initiate` start (`l_s < completedLevels W r s i`) with
   `NoInstallation r i (s + 1) k` and continuous `testing ≠ none` on `(s, k]`, or
3. a mid-search fresh completed join `j` (`s < j < k`) touching `i`'s
   `CompletedJoinGraph W r j` component and strictly raising
   `completedLevels W r _ i` from `l_s` while `NoInstallation r i (s + 1) k`
   and `(r.stateAt h (.inl i)).testing ≠ none` for all `h ∈ (s, k]`. -/
theorem live_slot_lag_reduces_to_settled_stale_or_mid_search_join
    (run : r.IsExecution (network W.toLinks)) {i k}
    (live : (r.stateAt k (.inl i)).testing ≠ none)
    (lag : (r.stateAt k (.inl i)).level < completedLevels W r k i)
    (earlier : ∀ m < k + 1, BoundaryCertificate W r m) :
    (∃ root absorbed l f, absorbed < k ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed l f)) ∨
    (∃ s < k, ∃ t_s p_s l_s f_s tail_s,
      r.events.get? s = some (.internal i (), t_s) ∧
      (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
      NoInstallation r i (s + 1) k ∧
      (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
      (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).testing ≠ none) ∧
      (l_s < completedLevels W r s i ∨
       ∃ j e, s < j ∧ j < k ∧
         JoinCompletedAt W.toLinks r e j ∧
         ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
         completedLevels W r j i = l_s ∧
         l_s < completedLevels W r (j + 1) i ∧
         ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
          (CompletedJoinGraph W r j).Reachable (W.target e) i))) := by
  classical
  have counts : ∀ m < k, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
    fun m hm => (earlier m (Nat.lt_trans hm (Nat.lt_succ_self k))).counts
  obtain ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hLatest, hNonempty⟩ :=
    live_slot_has_latest_searching_epoch run live counts
  by_cases hNoInst : NoInstallation r i (s + 1) k
  · right
    have hPostS : (r.stateAt (s + 1) (.inl i)).level = l_s := by
      have post : r.stateAt (s + 1) = t_s := by simp only [Path.stateAt, evS]
      rw [post, service_head_effect run.2 evS headS]
      exact dispatch_initiate_sets_level ..
    have hLevConst : ∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s := by
      intro h hsh hhk
      have hMeta := (metadata_preserved_without_installation run (Nat.succ_le_of_lt hsh)
        (fun m hlo hhi t p l f mode tail ev head =>
          hNoInst m hlo (Nat.lt_of_lt_of_le hhi hhk) t p l f mode tail ev head)).2.1
      rw [hMeta, hPostS]
    have hGraphS : CompletedJoinGraph W r (s + 1) = CompletedJoinGraph W r s := by
      rcases completed_join_graph_step W (r := r) (n := s) with same | ⟨e, done, _, _⟩
      · exact same
      · obtain ⟨tag, afterC, tailC, evC, headC, _⟩ := done
        have hEq := Option.some.inj (evS.symm.trans evC)
        have hNode : i = W.target e := by
          have := PointToPoint.Action.internal.inj (Prod.mk.inj hEq).1
          exact this.1
        subst hNode
        rw [headS] at headC
        cases headC
    have hRankS : completedLevels W r (s + 1) i = completedLevels W r s i :=
      congrFun (completedLevels_at_unchanged_graph W hGraphS) i
    have hUpperS : l_s ≤ completedLevels W r s i := by
      have hu := (earlier (s + 1) (Nat.succ_lt_succ hsk)).upper i
      rw [hPostS, hRankS] at hu
      exact hu
    refine ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hLevConst, hNonempty, ?_⟩
    by_cases hStale : l_s < completedLevels W r s i
    · exact Or.inl hStale
    · right
      have hEqS : completedLevels W r (s + 1) i = l_s := by omega
      have hLevK : (r.stateAt k (.inl i)).level = l_s := hLevConst k hsk le_rfl
      rw [hLevK] at lag
      -- Find the earliest `m ∈ [s + 1, k]` with `l_s < completedLevels W r m i`.
      let jumped := fun m => s + 1 ≤ m ∧ l_s < completedLevels W r m i
      have hExJump : ∃ m, jumped m := ⟨k, Nat.succ_le_of_lt hsk, lag⟩
      let m0 := Nat.find hExJump
      have hm0Spec : jumped m0 := Nat.find_spec hExJump
      have hm0Le : m0 ≤ k := Nat.find_min' hExJump ⟨Nat.succ_le_of_lt hsk, lag⟩
      have hm0Gt : s + 1 < m0 := by
        by_contra hle
        have hEq : m0 = s + 1 := by omega
        have hbad := hm0Spec.2
        rw [hEq, hEqS] at hbad
        exact Nat.lt_irrefl _ hbad
      let j := m0 - 1
      have hjEq : j + 1 = m0 := by omega
      have hsj : s < j := by omega
      have hjk : j < k := by omega
      have hPrevLe : completedLevels W r j i ≤ l_s := by
        by_contra hGt
        have hLt : l_s < completedLevels W r j i := Nat.lt_of_not_ge hGt
        exact Nat.find_min hExJump (by omega : j < m0) ⟨by omega, hLt⟩
      have hPrevGe : l_s ≤ completedLevels W r j i := by
        rw [← hEqS]
        exact completedLevels_mono W (by omega : s + 1 ≤ j) i
      have hPrevEq : completedLevels W r j i = l_s := le_antisymm hPrevLe hPrevGe
      have hGrowth : l_s < completedLevels W r (j + 1) i := by
        simpa only [hjEq] using hm0Spec.2
      rcases completed_join_graph_step W (r := r) (n := j) with same | ⟨e, done, fresh, _⟩
      · rw [completedLevels_at_unchanged_graph W same, hPrevEq] at hGrowth
        exact (Nat.lt_irrefl _ hGrowth).elim
      · refine ⟨j, e, hsj, hjk, done, fresh, hPrevEq, hGrowth, ?_⟩
        by_contra hDetached
        rw [completedLevels_at_fresh_join W done fresh, joinedLevels,
            ite_eq_right hDetached, hPrevEq] at hGrowth
        exact Nat.lt_irrefl _ hGrowth
  · left
    -- Unpack `¬ NoInstallation r i (s + 1) k` to an intervening `.settled` Initiate at `m ∈ (s, k)`.
    unfold NoInstallation at hNoInst
    have hEx : ∃ m, s + 1 ≤ m ∧ m < k ∧
        ∃ u_m p_m l_m f_m mode_m tail_m,
          r.events.get? m = some (.internal i (), u_m) ∧
          (r.stateAt m (.inl i)).inbox = (p_m, .initiate l_m f_m mode_m) :: tail_m := by
      by_contra hNone
      apply hNoInst
      intro m hlo hhi u_m p_m l_m f_m mode_m tail_m evM headM
      exact hNone ⟨m, hlo, hhi, u_m, p_m, l_m, f_m, mode_m, tail_m, evM, headM⟩
    obtain ⟨m, hlo, hhi, u_m, p_m, l_m, f_m, mode_m, tail_m, evM, headM⟩ := hEx
    cases mode_m with
    | searching =>
      exact (hLatest m (by omega) hhi ⟨u_m, p_m, l_m, f_m, tail_m, evM, headM⟩).elim
    | settled =>
      obtain ⟨d, hdLt, _, _, _, hDeliv⟩ := inbox_head_occurrence_has_delivery W.toLinks run headM
      obtain ⟨aS, haSLt, _, hSent, _⟩ := receive_has_wire_occurrence run hDeliv
      have chain := sent_settled_initiate_has_chain run aS hSent rfl
      have hAbs : ∀ {e n}, SettledInitiateChain W.toLinks r l_m f_m e n →
          ∃ root absorbed, absorbed < n ∧ Nonempty (SettledAbsorption W.toLinks r root absorbed l_m f_m) := by
        intro e n ch
        induction ch with
        | absorb earlier source _ => exact ⟨_, _, earlier, ⟨source⟩⟩
        | relay _ beforeReceive beforeService beforeSend _ _ _ _ _ _ ih =>
          obtain ⟨root, absorbed, hlt, hsrc⟩ := ih
          exact ⟨root, absorbed, Nat.lt_trans hlt (Nat.lt_trans beforeReceive (Nat.lt_trans beforeService beforeSend)), hsrc⟩
      obtain ⟨root, absorbed, hAbsLt, hSrc⟩ := hAbs chain
      exact ⟨root, absorbed, l_m, f_m,
        Nat.lt_trans hAbsLt (Nat.lt_trans haSLt (Nat.lt_trans hdLt hhi)), hSrc⟩

end DistributedAlgorithms.GHS.Protocol

