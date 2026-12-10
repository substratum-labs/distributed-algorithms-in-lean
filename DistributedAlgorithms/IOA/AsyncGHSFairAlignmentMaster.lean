import DistributedAlgorithms.IOA.AsyncGHSCompletedRankStabilizes
import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentForwardEdge
import DistributedAlgorithms.IOA.AsyncGHSCompletedRankOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [Countable Node] [Countable Port] in
/-- Along any walk in `CompletedJoinGraph W r stab` from a node `u` that
eventually reaches installed `level ≥ L` to a node `v` whose installed `level`
stays `< L` forever, there is a boundary edge `(a, b)` in
`CompletedJoinGraph W r stab` where `a` eventually reaches `≥ L` and `b` stays
`< L` forever. -/
theorem completed_join_walk_level_boundary
    {stab L : Nat} {u v : Node}
    (walk : (CompletedJoinGraph W r stab).Walk u v)
    (reachesU : ∃ t, L ≤ (r.stateAt t (.inl u)).level)
    (belowV : ∀ t, (r.stateAt t (.inl v)).level < L) :
    ∃ a b,
      (∃ t, L ≤ (r.stateAt t (.inl a)).level) ∧
      (∀ t, (r.stateAt t (.inl b)).level < L) ∧
      (CompletedJoinGraph W r stab).Adj a b := by
  induction walk with
  | nil =>
    obtain ⟨t, ht⟩ := reachesU
    exact (Nat.not_lt_of_ge ht (belowV t)).elim
  | @cons a b c adj rest ih =>
    by_cases hReachB : ∃ t, L ≤ (r.stateAt t (.inl b)).level
    · exact ih hReachB belowV
    · exact ⟨a, b, reachesU, fun t => Nat.lt_of_not_ge (fun h => hReachB ⟨t, h⟩), adj⟩

/-- Unified component-wide `alignedEventually` reduction: on a finite fair
execution with `distinct`, `onePort`, `live`, `woken`, `forest`, `linked`,
`upper`, and `noDrop`, either:
1. `alignedEventually` holds (`∃ a, ∀ k ≥ a, ∀ x, level(k, x) = completedLevels(k, x)`),
2. some node halts (`∃ k x, phase(k, x) = .halted`),
3. some `CompletedRankOrigin W r core stage L` (`1 < L`) completes with a
   low-level receiver (`(tag < u.level ∧ u.level < L) ∨ (u.level ≤ tag ∧ u.level + 1 < L)`),
4. a reverse completed-join boundary obstruction occurs, or
5. a forward completed-join boundary obstruction occurs. -/
theorem fair_alignment_or_halt_or_obstruction [Fintype Node]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (live : ∀ j x, (r.stateAt j (.inl x)).stopped = false)
    (woken : ∀ x, ∃ wk, (r.stateAt wk (.inl x)).phase ≠ .asleep)
    (forest : ∀ k, (BranchGraph W (r.stateAt k)).IsAcyclic)
    (linked : ∀ k, InitiatesUseCompletedLinks W r k)
    (upper : ∀ k x, (r.stateAt k (.inl x)).level ≤ completedLevels W r k x)
    (noDrop : ∀ k x, (r.stateAt k (.inl x)).level ≤ (r.stateAt (k + 1) (.inl x)).level) :
    (∃ a, ∀ k ≥ a, ∀ x, (r.stateAt k (.inl x)).level = completedLevels W r k x) ∨
    (∃ k x, (r.stateAt k (.inl x)).phase = .halted) ∨
    (∃ core stage L tag after tail,
      1 < L ∧
      CompletedRankOrigin W r core stage L ∧
      r.events.get? stage = some (.internal (W.target core) (), after) ∧
      (r.stateAt stage (.inl (W.target core))).inbox = (W.reverse core, .connect tag) :: tail ∧
      let u := wake (W.incident (W.target core)) W.weight
        {r.stateAt stage (.inl (W.target core)) with inbox := tail}
      ((tag < u.level ∧ u.level < L) ∨ (u.level ≤ tag ∧ u.level + 1 < L))) ∨
    (∃ e L comp t0 sendAt j cSend,
      0 < L ∧
      comp < t0 ∧ cSend < j ∧ j < sendAt ∧ sendAt < t0 ∧
      (r.stateAt cSend (.inl (W.source e))).level = L - 1 ∧
      HasBranch (r.stateAt cSend) (W.source e) e ∧
      (comp < cSend ∨
        (cSend ≤ comp ∧ (r.stateAt comp (.inl (W.source e))).level = L - 1 ∧
          (r.stateAt comp (.inl (W.source e))).status e = .branch ∧
          ∃ tag afterC tailC,
            r.events.get? comp = some (.internal (W.source e) (), afterC) ∧
            (r.stateAt comp (.inl (W.source e))).inbox = (e, .connect tag) :: tailC ∧
            tag < L - 1))) ∨
    (∃ e L comp t0 L',
      0 < L ∧ L ≤ L' ∧
      JoinCompletedAt W.toLinks r e comp ∧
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
            {r.stateAt comp (.inl (W.target e)) with inbox := tailC}).status (W.reverse e) ≠ .basic))) := by
  by_cases hAligned : ∃ a, ∀ k ≥ a, ∀ x, (r.stateAt k (.inl x)).level = completedLevels W r k x
  · exact Or.inl hAligned
  by_cases hHalted : ∃ k x, (r.stateAt k (.inl x)).phase = .halted
  · exact Or.inr (Or.inl hHalted)
  have notHalted : ∀ m x, (r.stateAt m (.inl x)).phase ≠ .halted := by
    intro m x hx
    exact hHalted ⟨m, x, hx⟩
  obtain ⟨stab1, hStab1⟩ := completed_levels_and_graph_eventually_stabilize fair.1 forest
  obtain ⟨stab2, hStab2⟩ := installed_levels_eventually_stabilize fair.1 forest upper noDrop
  let stab := max stab1 stab2
  have hStabComp : ∀ k ≥ stab, ∀ x, completedLevels W r k x = completedLevels W r stab x := by
    intro k hk x
    have h1 := (hStab1 k (le_trans (le_max_left _ _) hk)).1 x
    have h2 := (hStab1 stab (le_max_left _ _)).1 x
    omega
  have hStabInst : ∀ k ≥ stab, ∀ x, (r.stateAt k (.inl x)).level = (r.stateAt stab (.inl x)).level := by
    intro k hk x
    have h1 := hStab2 k (le_trans (le_max_right _ _) hk) x
    have h2 := hStab2 stab (le_max_right _ _) x
    omega
  have hNoDropMono : ∀ {m n} x, m ≤ n →
      (r.stateAt m (.inl x)).level ≤ (r.stateAt n (.inl x)).level := by
    intro m n x hmn
    induction hmn with
    | refl => exact le_rfl
    | @step k _ ih => exact le_trans ih (noDrop k x)
  have hLagExists : ∃ i, (r.stateAt stab (.inl i)).level < completedLevels W r stab i := by
    by_contra hAllEq
    apply hAligned
    refine ⟨stab, fun k hk x => ?_⟩
    rw [hStabInst k hk x, hStabComp k hk x]
    have hGe : completedLevels W r stab x ≤ (r.stateAt stab (.inl x)).level :=
      Nat.le_of_not_lt (fun h => hAllEq ⟨x, h⟩)
    exact le_antisymm (upper stab x) hGe
  obtain ⟨i, hiLag⟩ := hLagExists
  let L := completedLevels W r stab i
  have posL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hiLag
  have hBelowI : ∀ t, (r.stateAt t (.inl i)).level < L := by
    intro t
    by_cases ht : t ≤ stab
    · exact Nat.lt_of_le_of_lt (hNoDropMono i ht) hiLag
    · have hge : stab ≤ t := Nat.le_of_not_ge ht
      rw [hStabInst t hge i]
      exact hiLag
  obtain ⟨core, stage, stageLt, origin, reachI⟩ :=
    positive_completed_rank_has_origin stab i posL
  by_cases hReachCore : ∃ t, L ≤ (r.stateAt t (.inl (W.source core))).level
  · -- Walk in `CompletedJoinGraph W r stab` from `W.source core` to `i`.
    obtain ⟨walkCoreI⟩ := reachI.symm
    obtain ⟨a, b, hReachA, hBelowB, hAdjAB⟩ :=
      completed_join_walk_level_boundary walkCoreI hReachCore hBelowI
    rcases hAdjAB with ⟨e, hsrc, htgt, comp, _, joined⟩ | ⟨e, hsrc, htgt, comp, _, joined⟩
    · -- Forward edge: `W.source e = a`, `W.target e = b`, `JoinCompletedAt W.toLinks r e comp`.
      subst hsrc; subst htgt
      obtain ⟨t0, L', hLL', hlt0, hlev1, hcases⟩ :=
        fair_completed_forward_join_below_level_cases fair posL
          (fun m => live m (W.source e)) (fun m => live m (W.target e))
          (woken (W.target e)) (fun m => notHalted m (W.target e))
          (fun k => noDrop k (W.source e)) hReachA hBelowB joined
      exact Or.inr (Or.inr (Or.inr (Or.inr
        ⟨e, L, comp, t0, L', posL, hLL', joined, hlt0, hlev1, hcases⟩)))
    · -- Reverse edge: `W.source e = b`, `W.target e = a`, `JoinCompletedAt W.toLinks r e comp`.
      -- Set `e' := W.reverse e` so `W.source e' = a`, `W.target e' = b`.
      obtain ⟨tag, afterC, tailC, evC, headC, completeC⟩ := joined
      let e' := W.reverse e
      have hsrc' : W.source e' = a := by
        simpa only [e', W.source_reverse] using htgt
      have htgt' : W.target e' = b := by
        simpa only [e', W.target_reverse] using hsrc
      have hsrcT : W.target e = W.source e' := by
        simpa only [e'] using (W.source_reverse e).symm
      rw [hsrcT] at evC headC completeC
      have hRevE : W.toLinks.reverse e = e' := rfl
      rw [hRevE] at headC completeC
      rw [← hsrc'] at hReachA
      rw [← htgt'] at hBelowB
      obtain ⟨t0, sendAt, j, cSend, h1, h2, h3, h4, h5, h6, h7⟩ :=
        fair_completed_reverse_join_below_level_forces_early_or_strict_absorption
          fair distinct onePort posL
          (fun m => live m (W.source e')) (fun m => live m (W.target e'))
          (woken (W.target e')) (fun m => notHalted m (W.target e'))
          (fun k => noDrop k (W.source e')) forest linked hReachA hBelowB evC headC completeC
      refine Or.inr (Or.inr (Or.inr (Or.inl
        ⟨e', L, comp, t0, sendAt, j, cSend, posL, h1, h2, h3, h4, h5, h6, ?_⟩)))
      rcases h7 with hEarly | ⟨hle, hlevC, hbrC, htagLt⟩
      · exact Or.inl hEarly
      · exact Or.inr ⟨hle, hlevC, hbrC, tag, afterC, tailC, evC, headC, htagLt⟩
  · -- `W.source core` never reaches `L`, so `origin.completed` at `stage`
    -- cannot have queued an `Initiate` of level `≥ L` to `W.source core`.
    have hReachCoreLt : ∀ t, (r.stateAt t (.inl (W.source core))).level < L :=
      fun t => Nat.lt_of_not_ge (fun h => hReachCore ⟨t, h⟩)
    obtain ⟨tag, after, tail, ev, head, complete⟩ := origin.completed
    let u := wake (W.incident (W.target core)) W.weight
      {r.stateAt stage (.inl (W.target core)) with inbox := tail}
    have postS : r.stateAt (stage + 1) = after := by simp only [Path.stateAt, ev]
    have hEff := service_head_effect fair.1.2 ev head
    by_cases hLt : tag < u.level
    · -- Strict absorption at `stage`: queues `(W.reverse core, .initiate u.level (u.core.getD 0) ...)`.
      have hULt : u.level < L := by
        by_contra hGe
        have hLleU : L ≤ u.level := Nat.le_of_not_lt hGe
        have hCoreSome : ∃ f, u.core = some f := by
          cases hc : u.core with
          | some f => exact ⟨f, rfl⟩
          | none =>
            have hWakeLev : u.level = (r.stateAt stage (.inl (W.target core))).level :=
              wake_keeps_level_of_sleep_zero
                (s := {r.stateAt stage (.inl (W.target core)) with inbox := tail})
                (fun asleep => coreless_level_invariant.stateAt fair.1 stage (W.target core)
                  (sleeping_core_invariant.stateAt fair.1 stage (W.target core) asleep))
            have hWakeCore : u.core = (r.stateAt stage (.inl (W.target core))).core := by
              dsimp only [u]; unfold wake; split
              · split <;> rfl
              · rfl
            have hlev0 := coreless_level_invariant.stateAt fair.1 stage (W.target core)
              (hWakeCore.symm.trans hc)
            omega
        obtain ⟨f, hfCore⟩ := hCoreSome
        have queued : ∃ mode, (W.reverse core, Packet.initiate u.level f mode) ∈
            (r.stateAt (stage + 1) (.inl (W.target core))).outbox := by
          rw [postS, hEff]
          unfold dispatch receiveConnect
          dsimp only
          rw [ite_eq_left hLt]
          change ∃ mode, (W.reverse core, Packet.initiate u.level f mode) ∈
            (match u.core with
             | none => select u (W.reverse core)
             | some f' =>
               if u.phase = Phase.searching then
                 let s' := emit (select u (W.reverse core)) (W.reverse core)
                   (.initiate u.level f' .searching)
                 {s' with reportsDue := s'.reportsDue + 1}
               else
                 emit (select u (W.reverse core)) (W.reverse core)
                   (.initiate u.level f' .settled)).outbox
          rw [hfCore]
          dsimp only
          by_cases hSearch : u.phase = Phase.searching
          · rw [ite_eq_left hSearch]
            exact ⟨.searching, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
          · rw [ite_eq_right hSearch]
            exact ⟨.settled, List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
        obtain ⟨mode, hq⟩ := queued
        have hSrcRev : W.source (W.reverse core) = W.target core := W.source_reverse core
        have hTgtRev : W.target (W.reverse core) = W.source core := W.target_reverse core
        have queued' : (W.reverse core, Packet.initiate u.level f mode) ∈
            (r.stateAt (stage + 1) (.inl (W.source (W.reverse core)))).outbox := by
          rw [hSrcRev]; exact hq
        obtain ⟨j, _, hjLev⟩ := fair_outbox_initiate_reaches_level_of_woken fair queued'
          (fun m _ => live m (W.source (W.reverse core)))
          (fun m _ => live m (W.target (W.reverse core)))
          (woken (W.target (W.reverse core)))
          (fun m _ => notHalted m (W.target (W.reverse core)))
        rw [hTgtRev] at hjLev
        have hbad := hReachCoreLt (j + 1)
        omega
      have hLgt1 : 1 < L := by omega
      exact Or.inr (Or.inr (Or.inl
        ⟨core, stage, L, tag, after, tail, hLgt1, origin, ev, head, Or.inl ⟨hLt, hULt⟩⟩))
    · -- Announcement branch at `stage`: queues `(W.reverse core, .initiate (u.level + 1) (W.weight (W.reverse core)) .searching)`.
      have hNonBasic : u.status (W.reverse core) ≠ .basic := by
        rcases complete with hAbs | hNb
        · exact (hLt hAbs).elim
        · exact hNb
      have hUSuccLt : u.level + 1 < L := by
        by_contra hGe
        have hLleU : L ≤ u.level + 1 := Nat.le_of_not_lt hGe
        have queued : (W.reverse core, Packet.initiate (u.level + 1) (W.weight (W.reverse core)) .searching) ∈
            (r.stateAt (stage + 1) (.inl (W.target core))).outbox := by
          rw [postS, hEff]
          unfold dispatch receiveConnect
          dsimp only
          rw [ite_eq_right hLt, ite_eq_right hNonBasic]
          exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
        have hSrcRev : W.source (W.reverse core) = W.target core := W.source_reverse core
        have hTgtRev : W.target (W.reverse core) = W.source core := W.target_reverse core
        have queued' : (W.reverse core, Packet.initiate (u.level + 1) (W.weight (W.reverse core)) .searching) ∈
            (r.stateAt (stage + 1) (.inl (W.source (W.reverse core)))).outbox := by
          rw [hSrcRev]; exact queued
        obtain ⟨j, _, hjLev⟩ := fair_outbox_initiate_reaches_level_of_woken fair queued'
          (fun m _ => live m (W.source (W.reverse core)))
          (fun m _ => live m (W.target (W.reverse core)))
          (woken (W.target (W.reverse core)))
          (fun m _ => notHalted m (W.target (W.reverse core)))
        rw [hTgtRev] at hjLev
        have hbad := hReachCoreLt (j + 1)
        omega
      have hLgt1 : 1 < L := by omega
      exact Or.inr (Or.inr (Or.inl
        ⟨core, stage, L, tag, after, tail, hLgt1, origin, ev, head, Or.inr ⟨Nat.le_of_not_lt hLt, hUSuccLt⟩⟩))

end DistributedAlgorithms.GHS.Protocol

