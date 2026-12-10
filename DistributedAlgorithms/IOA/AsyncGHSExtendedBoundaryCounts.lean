import DistributedAlgorithms.IOA.AsyncGHSExtendedBoundaryCertificate

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- Under `∀ m < a, ExtendedBoundaryCertificate W r m`, any Component 4
(`counts`) failure at `a = k + 1` (already narrowed by the preceding GHS lemma to a searching
`Initiate` service at `k` with `testing ≠ none`) reduces — with ZERO
`SettledAbsorption` bailouts — to one of:
1. an installed-level drop at `k` (`(r.stateAt (k + 1) (.inl i)).level < (r.stateAt k (.inl i)).level`),
2. a Component 1 (`upper`) violation at `a = k + 1` (`completedLevels W r a i < (r.stateAt a (.inl i)).level`), or
3. a latest searching epoch `s < k` at `i` with `NoInstallation r i (s + 1) k`,
   constant positive level `0 < l_s` and continuous `testing ≠ none ∧ phase = .searching`
   on `(s, k]`, together with either:
   - an aligned same-level `.searching` reinstallation (`l = l_s = completedLevels W r k i`),
   - a stale searching start (`l_s < completedLevels W r s i`), or
   - a mid-search fresh completed join `j ∈ (s, k)` touching `i`'s component and
     raising `completedLevels W r _ i` strictly above `l_s`. -/
theorem extended_boundary_counts_failure_classified
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {e q}, W.source e = W.source q → W.target e = W.target q → e = q)
    {a} (forests : ∀ m < a, (BranchGraph W (r.stateAt m)).IsAcyclic)
    (earlier : ∀ m < a, ExtendedBoundaryCertificate W r m)
    (fails : ¬ ProbeMessageInvariant W.toLinks (r.stateAt a)) :
    (∃ k, k + 1 = a ∧ ∃ i, (r.stateAt (k + 1) (.inl i)).level < (r.stateAt k (.inl i)).level) ∨
    (∃ i, completedLevels W r a i < (r.stateAt a (.inl i)).level) ∨
    (∃ k, k + 1 = a ∧ ∃ i p l f u tail,
      r.events.get? k = some (.internal i (), u) ∧
      (r.stateAt k (.inl i)).inbox = (p, .initiate l f .searching) :: tail ∧
      ∃ s < k, ∃ t_s p_s l_s f_s tail_s,
        0 < l_s ∧
        r.events.get? s = some (.internal i (), t_s) ∧
        (r.stateAt s (.inl i)).inbox = (p_s, .initiate l_s f_s .searching) :: tail_s ∧
        NoInstallation r i (s + 1) k ∧
        (∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s) ∧
        (∀ h, s < h → h ≤ k →
          (r.stateAt h (.inl i)).testing ≠ none ∧ (r.stateAt h (.inl i)).phase = .searching) ∧
        ((l = l_s ∧ l_s = completedLevels W r k i) ∨
         l_s < completedLevels W r s i ∨
         ∃ j e, s < j ∧ j < k ∧
           JoinCompletedAt W.toLinks r e j ∧
           ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
           completedLevels W r j i = l_s ∧
           l_s < completedLevels W r (j + 1) i ∧
           ((CompletedJoinGraph W r j).Reachable (W.source e) i ∨
            (CompletedJoinGraph W r j).Reachable (W.target e) i))) := by
  have hEarlierBnd : ∀ m < a, BoundaryCertificate W r m := fun m hm => (earlier m hm).boundary
  have hEarlierQuiet : ∀ m < a, QuietSettledWaveAt r m := fun m hm => (earlier m hm).quietWave
  obtain ⟨k, hka, i, p, l, f, u, tail, evK, headK, liveK⟩ :=
    first_probe_count_failure_is_searching_live_slot_of_quiet_settled_wave
      run distinct onePort forests hEarlierBnd hEarlierQuiet fails
  have hPostK : (r.stateAt (k + 1) (.inl i)).level = l := by
    have post : r.stateAt (k + 1) = u := by simp only [Path.stateAt, evK]
    rw [post, service_head_effect run.2 evK headK]
    exact dispatch_initiate_sets_level ..
  have hGraphK : CompletedJoinGraph W r (k + 1) = CompletedJoinGraph W r k := by
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e, done, _, _⟩
    · exact same
    · obtain ⟨tag, afterC, tailC, evC, headC, _⟩ := done
      have hEq := Option.some.inj (evK.symm.trans evC)
      have hNode : i = W.target e := (PointToPoint.Action.internal.inj (Prod.mk.inj hEq).1).1
      subst hNode
      rw [headK] at headC
      cases headC
  have hRankK : completedLevels W r (k + 1) i = completedLevels W r k i :=
    congrFun (completedLevels_at_unchanged_graph W hGraphK) i
  by_cases hDrop : l < (r.stateAt k (.inl i)).level
  · exact Or.inl ⟨k, hka, i, hPostK ▸ hDrop⟩
  by_cases hHigh : completedLevels W r k i < l
  · refine Or.inr (Or.inl ⟨i, ?_⟩)
    rw [← hka, hRankK, hPostK]
    exact hHigh
  have hUpperK : (r.stateAt k (.inl i)).level ≤ completedLevels W r k i :=
    (hEarlierBnd k (by omega)).upper i
  have hEarlierK : ∀ m < k + 1, BoundaryCertificate W r m :=
    fun m hm => hEarlierBnd m (by omega)
  have hQuietK : ∀ m < k, QuietSettledWaveAt r m :=
    fun m hm => hEarlierQuiet m (by omega)
  have hPosK : 0 < (r.stateAt k (.inl i)).level := by
    by_contra hZero
    have hLev0 : (r.stateAt k (.inl i)).level = 0 := by omega
    exact liveK (level_zero_quiet_at run k i hLev0).2.1
  by_cases hLag : (r.stateAt k (.inl i)).level < completedLevels W r k i
  · obtain ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hLevConst, hInt, hStaleOrJoin⟩ :=
      live_slot_lag_reduces_cleanly_of_quiet_settled_wave run liveK hLag hEarlierK hQuietK
    have hPosLs : 0 < l_s := by
      have hEq := hLevConst k hsk le_rfl
      omega
    refine Or.inr (Or.inr ⟨k, hka, i, p, l, f, u, tail, evK, headK,
      s, hsk, t_s, p_s, l_s, f_s, tail_s, hPosLs, evS, headS, hNoInst, hLevConst, hInt, ?_⟩)
    rcases hStaleOrJoin with hStale | hJoin
    · exact Or.inr (Or.inl hStale)
    · exact Or.inr (Or.inr hJoin)
  · -- Aligned same-level searching reinstallation: `l = level(k, i) = completedLevels W r k i`.
    have hAlignedK : (r.stateAt k (.inl i)).level = completedLevels W r k i := by omega
    have hEqL : l = (r.stateAt k (.inl i)).level := by omega
    obtain ⟨_, hEpochFn⟩ :=
      nonquiet_before_first_interruption_is_searching run hQuietK
        (fun m hm => (hEarlierBnd m (by omega)).counts) (Or.inl liveK)
    obtain ⟨s, hsk, t_s, p_s, l_s, f_s, tail_s, evS, headS, hNoInst, hInt⟩ := hEpochFn liveK
    have hPostS : (r.stateAt (s + 1) (.inl i)).level = l_s := by
      have post : r.stateAt (s + 1) = t_s := by simp only [Path.stateAt, evS]
      rw [post, service_head_effect run.2 evS headS]
      exact dispatch_initiate_sets_level ..
    have hLevConst : ∀ h, s < h → h ≤ k → (r.stateAt h (.inl i)).level = l_s := by
      intro h hsh hhk
      have hMeta := (metadata_preserved_without_installation run (Nat.succ_le_of_lt hsh)
        (fun m hlo hhi t' p' l' f' mode' tail' ev' head' =>
          hNoInst m hlo (Nat.lt_of_lt_of_le hhi hhk) t' p' l' f' mode' tail' ev' head')).2.1
      rw [hMeta, hPostS]
    have hLsEq : l_s = (r.stateAt k (.inl i)).level := (hLevConst k hsk le_rfl).symm
    have hPosLs : 0 < l_s := by omega
    exact Or.inr (Or.inr ⟨k, hka, i, p, l, f, u, tail, evK, headK,
      s, hsk, t_s, p_s, l_s, f_s, tail_s, hPosLs, evS, headS, hNoInst, hLevConst, hInt,
      Or.inl ⟨by omega, by omega⟩⟩)

end DistributedAlgorithms.GHS.Protocol

