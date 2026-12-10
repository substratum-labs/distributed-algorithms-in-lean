import DistributedAlgorithms.IOA.AsyncGHSFairAlignmentCorePin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port] [Countable Node] [Countable Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- If `W.source e` services `(e, .connect tag)` at `comp` while
`status e = .branch` and `level = tag`, `receiveConnect` queues
`(e, .initiate (tag + 1) (W.weight e) .searching)` into `W.source e`'s outbox,
so under fairness, liveness, eventual wakefulness, and non-halting, `W.target e`
reaches installed `level = tag + 1` at some `j + 1 > comp + 1`. -/
theorem fair_equal_branch_connect_propagates_successor_level
    (fair : r.IsFairExecution (tasks W.toLinks))
    {comp e tag after tail}
    (ev : r.events.get? comp = some (.internal (W.source e) (), after))
    (head : (r.stateAt comp (.inl (W.source e))).inbox = (e, .connect tag) :: tail)
    (branch : (r.stateAt comp (.inl (W.source e))).status e = .branch)
    (eqLev : (r.stateAt comp (.inl (W.source e))).level = tag)
    (liveSrc : ∀ m ≥ comp + 1, (r.stateAt m (.inl (W.source e))).stopped = false)
    (liveTgt : ∀ m ≥ comp + 1, (r.stateAt m (.inl (W.target e))).stopped = false)
    (wokenTgt : ∃ wk, (r.stateAt wk (.inl (W.target e))).phase ≠ .asleep)
    (notHaltedTgt : ∀ m ≥ comp + 1, (r.stateAt m (.inl (W.target e))).phase ≠ .halted) :
    ∃ j > comp + 1, (r.stateAt (j + 1) (.inl (W.target e))).level = tag + 1 := by
  have wakeLevEq :
      (wake (W.incident (W.source e)) W.weight
        {r.stateAt comp (.inl (W.source e)) with inbox := tail}).level = tag := by
    rw [← eqLev]
    exact wake_keeps_level_of_sleep_zero
      (s := {r.stateAt comp (.inl (W.source e)) with inbox := tail})
      (fun asleep => coreless_level_invariant.stateAt fair.1 comp (W.source e)
        (sleeping_core_invariant.stateAt fair.1 comp (W.source e) asleep))
  have wakeBranch :
      (wake (W.incident (W.source e)) W.weight
        {r.stateAt comp (.inl (W.source e)) with inbox := tail}).status e ≠ .basic := by
    unfold wake
    split
    · split
      · simp [branch]
      · simp [emit, select, Function.update_apply]
        split <;> simp [branch]
    · simp [branch]
  have queued : (e, Packet.initiate (tag + 1) (W.weight e) .searching) ∈
      (r.stateAt (comp + 1) (.inl (W.source e))).outbox := by
    have postC : r.stateAt (comp + 1) = after := by simp only [Path.stateAt, ev]
    rw [postC, service_head_effect fair.1.2 ev head]
    unfold dispatch receiveConnect
    dsimp only
    rw [ite_eq_right (by omega : ¬ tag < (wake (W.incident (W.source e)) W.weight
        {r.stateAt comp (.inl (W.source e)) with inbox := tail}).level),
      ite_eq_right wakeBranch, wakeLevEq]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)
  exact fair_outbox_initiate_reaches_level_of_woken fair queued liveSrc liveTgt wokenTgt notHaltedTgt

/-- Sharpens `fair_completed_reverse_join_below_level_forces_exact_core_announcement`
: if `cSend ≤ comp`, then at `comp`, `W.source e` already holds
`level = L - 1` and `status e = .branch`, so the incoming connect tag `tag`
serviced at `comp` MUST satisfy `tag < L - 1` (strict absorption at `comp`,
since `tag = L - 1` would propagate `level = L` to `W.target e` via
`fair_equal_branch_connect_propagates_successor_level`, contradicting
`belowForever`). -/
theorem fair_completed_reverse_join_below_level_forces_early_or_strict_absorption
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e L comp tag afterC tailC}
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
    (evC : r.events.get? comp = some (.internal (W.source e) (), afterC))
    (headC : (r.stateAt comp (.inl (W.source e))).inbox = (e, .connect tag) :: tailC)
    (completeC : CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt comp (.inl (W.source e)) with inbox := tailC} e tag) :
    ∃ t0 sendAt j cSend,
      comp < t0 ∧ cSend < j ∧ j < sendAt ∧ sendAt < t0 ∧
      (r.stateAt cSend (.inl (W.source e))).level = L - 1 ∧
      HasBranch (r.stateAt cSend) (W.source e) e ∧
      (comp < cSend ∨
        (cSend ≤ comp ∧ (r.stateAt comp (.inl (W.source e))).level = L - 1 ∧
          (r.stateAt comp (.inl (W.source e))).status e = .branch ∧ tag < L - 1)) := by
  have joined : JoinCompletedAt W.toLinks r (W.reverse e) comp := by
    refine ⟨tag, afterC, tailC, ?_, ?_, ?_⟩
    · rwa [W.target_reverse]
    · rwa [W.target_reverse, W.reverse_reverse]
    · rwa [W.target_reverse, W.reverse_reverse]
  obtain ⟨t0, sendAt, j, cSend, _, _, _, compLt, cLtJ, jLtSend, sendLtT0,
      _, _, _, cLev, cBr, _, _⟩ :=
    fair_completed_reverse_join_below_level_forces_exact_core_announcement fair distinct onePort posL
      liveSrc liveTgt wokenTgt notHaltedTgt noDropSrc forest linked reachesL belowForever joined
  refine ⟨t0, sendAt, j, cSend, compLt, cLtJ, jLtSend, sendLtT0, cLev, cBr, ?_⟩
  rcases lt_or_ge comp cSend with hlt | hge
  · exact Or.inl hlt
  · have levMono : ∀ {a b}, a ≤ b →
        (r.stateAt a (.inl (W.source e))).level ≤ (r.stateAt b (.inl (W.source e))).level := by
      intro a b ab
      induction b, ab using Nat.le_induction with
      | base => exact le_rfl
      | succ m _ ih => exact ih.trans (noDropSrc m)
    -- Also get ltBefore at comp from comp < t0? Wait: we have levMono cSend ≤ comp, and we need level(comp) < L:
    -- If L ≤ level(comp), then exclConn from the preceding GHS lemma contradicts evC + headC!
    have levCompLtL : (r.stateAt comp (.inl (W.source e))).level < L := by
      by_contra hgeL
      have hL : L ≤ (r.stateAt comp (.inl (W.source e))).level := Nat.le_of_not_gt hgeL
      have excl := (fair_forever_below_level_excludes_branch_initiate_and_connect fair
        liveSrc liveTgt wokenTgt notHaltedTgt belowForever).2
      exact excl comp tag afterC tailC hL evC headC
    have levCompEq : (r.stateAt comp (.inl (W.source e))).level = L - 1 := by
      have h1 := levMono hge
      omega
    have brComp : (r.stateAt comp (.inl (W.source e))).status e = .branch :=
      branch_persists fair.1.2 hge cBr
    have memC : (e, .connect tag) ∈ (r.stateAt comp (.inl (W.source e))).inbox := by
      rw [headC]; exact List.mem_cons_self ..
    obtain ⟨_, cSendT, _, _, _, cLevT, _⟩ := inbox_connect_has_level_witness fair.1 memC
    have tagLtL : tag < L := by have := belowForever cSendT; omega
    have tagLt : tag < L - 1 := by
      by_contra hge1
      have tagEq : tag = L - 1 := by omega
      obtain ⟨j', _, hlev'⟩ := fair_equal_branch_connect_propagates_successor_level fair
        evC headC brComp (levCompEq.trans tagEq.symm)
        (fun m _ => liveSrc m) (fun m _ => liveTgt m) wokenTgt (fun m _ => notHaltedTgt m)
      have hlt' := belowForever (j' + 1)
      omega
    exact Or.inr ⟨hge, levCompEq, brComp, tagLt⟩


end DistributedAlgorithms.GHS.Protocol

