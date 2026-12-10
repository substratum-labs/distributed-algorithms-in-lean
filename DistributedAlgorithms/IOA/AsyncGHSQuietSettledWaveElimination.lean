import DistributedAlgorithms.IOA.AsyncGHSFirstNonQuietSettledWave
import DistributedAlgorithms.IOA.AsyncGHSReadyTestReduction
import DistributedAlgorithms.IOA.AsyncGHSInheritedSettledReport

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- A `SettledProbeCoreEntry` requires servicing a `.settled` `Initiate` while
`testing = some entry.probe`, which directly contradicts `QuietSettledWaveAt r k`. -/
theorem settled_probe_core_entry_impossible_of_quiet_settled_wave
    {G : Links Node Port} {i k core}
    (entry : SettledProbeCoreEntry G r i k core)
    (quiet : QuietSettledWaveAt r k) : False := by
  have hq := quiet i entry.input entry.level core entry.afterInstallation entry.tail
    entry.installation entry.head
  rw [entry.liveAtInstallation] at hq
  exact absurd hq.1 (by simp)

/-- Under `∀ m < n, QuietSettledWaveAt r m`, no ready `Test` service at step `n`
can violate `ProbeMessageInvariant` (eliminating 100% of the ready-`Test` branch
of Component 4 `counts` without bailing out to `SettledAbsorption`). -/
theorem ready_probe_failure_impossible_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (), t))
    (head : (r.stateAt n (.inl i)).inbox = (p, .test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (counts : ∀ k ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (linked : InitiatesUseCompletedLinks W r n)
    (quietBefore : ∀ m < n, QuietSettledWaveAt r m) :
    ProbeMessageInvariant W.toLinks t := by
  by_contra hFail
  obtain ⟨k, hkn, node, core, entry, _, _, _, _, _, _⟩ :=
    ready_probe_failure_has_completed_absorption run distinct event head awake ready counts linked hFail
  exact settled_probe_core_entry_impossible_of_quiet_settled_wave entry (quietBefore k hkn)

/-- Under `QuietSettledWaveAt r epoch.installation`, a settled `DebitRequestEpoch`
cannot inherit a nonzero `reportsDue` counter or live `testing` slot (eliminating
the settled `InheritedPhysicalObligation` branch of Component 5 `origins`). -/
theorem settled_debit_inherited_obligation_impossible_of_quiet_settled_wave
    {G : Links Node Port} (run : r.IsExecution (network G)) {i n} {debit : ReportDebitOccurrence G r i n}
    (epoch : DebitRequestEpoch debit)
    (settled : epoch.mode = .settled)
    (quiet : QuietSettledWaveAt r epoch.installation)
    (inherited :
      (r.stateAt epoch.installation (.inl (G.target debit.port))).reportsDue ≠ 0 ∨
        (r.stateAt epoch.installation (.inl (G.target debit.port))).testing ≠ none) : False := by
  have hErase := (inbox_occurrences_erase G run (G.target debit.port) epoch.installation).symm
  rw [epoch.installationHead, settled, List.map_cons] at hErase
  have hq := quiet (G.target debit.port) (G.reverse debit.port) epoch.level epoch.core
    epoch.installedState (epoch.installationLabels.map Prod.snd) epoch.installationEvent hErase
  rcases inherited with hDue | hTest
  · exact hDue hq.2
  · exact hTest hq.1

/-- Under `∀ m < k, QuietSettledWaveAt r m` and prefix `BoundaryCertificate`,
a live probe slot (`testing ≠ none`) with `level(k, i) < completedLevels W r k i`
(Disjunct 7 of Joint Safety) has NO intervening `.settled` `Initiate` and reduces
purely (with zero `SettledAbsorption` bailout) to a latest searching epoch `s < k`
with `NoInstallation r i (s + 1) k`, constant `level = l_s`, continuous
`testing ≠ none ∧ phase = .searching` on `(s, k]`, and either a stale search start
(`l_s < completedLevels W r s i`) or a mid-search fresh completed join `j ∈ (s, k)`. -/
theorem live_slot_lag_reduces_cleanly_of_quiet_settled_wave
    (run : r.IsExecution (network W.toLinks)) {i k}
    (live : (r.stateAt k (.inl i)).testing ≠ none)
    (lag : (r.stateAt k (.inl i)).level < completedLevels W r k i)
    (earlier : ∀ m < k + 1, BoundaryCertificate W r m)
    (quietBefore : ∀ m < k, QuietSettledWaveAt r m) :
    ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
      r.events.get? s = some (.internal i (), t_s) ∧
      (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
      NoInstallation r i (s + 1) k ∧
      (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
      (∀ h, s < h → h ≤ k →
        (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching) ∧
      (l_s < completedLevels W r s i ∨
       ∃ j e, s < j ∧ j < k ∧
         JoinCompletedAt W.toLinks r e j ∧
         ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
         completedLevels W r j i = l_s ∧
         l_s < completedLevels W r (j + 1) i ∧
         ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
          (CompletedJoinGraph W r j).Reachable (W.target e) i)) := by
  classical
  have counts : ∀ m < k, ProbeMessageInvariant W.toLinks (r.stateAt m) :=
    fun m hm => (earlier m (Nat.lt_trans hm (Nat.lt_succ_self k))).counts
  obtain ⟨_, hEpochFn⟩ :=
    nonquiet_before_first_interruption_is_searching run quietBefore counts (Or.inl live)
  obtain ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hInt⟩ := hEpochFn live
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
      have hNode : i = W.target e := (PointToPoint.Action.internal.inj (Prod.mk.inj hEq).1).1
      subst hNode
      rw [headS] at headC
      cases headC
  have hRankS : completedLevels W r (s + 1) i = completedLevels W r s i :=
    congrFun (completedLevels_at_unchanged_graph W hGraphS) i
  have hUpperS : l_s ≤ completedLevels W r s i := by
    have hu := (earlier (s + 1) (Nat.succ_lt_succ hsk)).upper i
    rw [hPostS, hRankS] at hu
    exact hu
  refine ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hLevConst, hInt, ?_⟩
  by_cases hStale : l_s < completedLevels W r s i
  · exact Or.inl hStale
  · right
    have hEqS : completedLevels W r (s + 1) i = l_s := by omega
    have hLevK : (r.stateAt k (.inl i)).level = l_s := hLevConst k hsk le_rfl
    rw [hLevK] at lag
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
      exact Nat.find_min hExJump (by omega : j < m0) ⟨by omega, Nat.lt_of_not_ge hGt⟩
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

end DistributedAlgorithms.GHS.Protocol

