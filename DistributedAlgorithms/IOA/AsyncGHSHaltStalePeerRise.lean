import DistributedAlgorithms.IOA.AsyncGHSHaltStaleSuccessorElimination

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] [DecidableEq Port] in
private theorem first_threshold_crossing {i : Node} {a b target : Nat} (ordered : a ≤ b)
    (below : (r.stateAt a (.inl i)).level < target)
    (reached : target ≤ (r.stateAt b (.inl i)).level) :
    ∃ m, a ≤ m ∧ m < b ∧
      (r.stateAt m (.inl i)).level < target ∧
      target ≤ (r.stateAt (m+1) (.inl i)).level := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      omega
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · omega
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases prev : (r.stateAt b (.inl i)).level < target
        · exact ⟨b,le,Nat.lt_succ_self b,prev,reached⟩
        · obtain ⟨m,am,mb,lo,hi⟩ := ih le (Nat.le_of_not_lt prev)
          exact ⟨m,am,mb.trans (Nat.lt_succ_self b),lo,hi⟩

/-- When a stale lagged peer Report is followed by a peer level rise to
at least the halted node's aligned level by `trace.localInstall.sentAt`,
the first crossing step strictly between `trace.sendAt` and
`trace.localInstall.sentAt` is an actual `Initiate` installation at the
peer whose advertised level and post-installation completed rank both
equal the halted node's exact level. -/
theorem HaltReportTrace.stale_report_peer_rise_has_exact_installation
    (run : r.IsExecution (network W.toLinks))
    {i h} (trace : HaltReportTrace W r i h)
    (older : trace.sendAt < trace.localInstall.sentAt)
    (lower : (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
      (r.stateAt h (.inl i)).level)
    (reached : (r.stateAt h (.inl i)).level ≤
      (r.stateAt trace.localInstall.sentAt (.inl (W.target trace.parent))).level)
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ m, trace.sendAt < m ∧ m < trace.localInstall.sentAt ∧
      ∃ q f mode u tail,
        r.events.get? m = some (.internal (W.target trace.parent) (),u) ∧
        (r.stateAt m (.inl (W.target trace.parent))).inbox =
          (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail ∧
        (r.stateAt m (.inl (W.target trace.parent))).level < (r.stateAt h (.inl i)).level ∧
        (u (.inl (W.target trace.parent))).level = (r.stateAt h (.inl i)).level ∧
        completedLevels W r m (W.target trace.parent) = (r.stateAt h (.inl i)).level := by
  let peer := W.target trace.parent
  let hi := (r.stateAt h (.inl i)).level
  obtain ⟨m,sendLeM,mLtLocal,mBelow,mNextGe⟩ :=
    first_threshold_crossing older.le lower reached
  have mBelow' : (r.stateAt m (.inl peer)).level < hi := mBelow
  have mNextGe' : hi ≤ (r.stateAt (m+1) (.inl peer)).level := mNextGe
  have stepNe : (r.stateAt (m+1) (.inl peer)).level ≠ (r.stateAt m (.inl peer)).level := by omega
  have notNoInst : ¬ NoInstallation r peer m (m+1) := by
    intro noInst
    have eq := (metadata_preserved_without_installation run (Nat.le_succ m) noInst).2.1
    exact stepNe eq
  unfold NoInstallation at notNoInst
  push Not at notNoInst
  obtain ⟨j,mj,jmSucc,u,q,l,f,mode,tail,jEvent,jHead⟩ := notNoInst
  have jEqM : j = m := by omega
  subst j
  have sendLtM : trace.sendAt < m := by
    rcases sendLeM.eq_or_lt with rfl | lt
    · have conflict := congrArg Prod.fst (Option.some.inj (trace.sent.symm.trans jEvent))
      cases conflict
    · exact lt
  have mNextLevel : (r.stateAt (m+1) (.inl peer)).level = l := by
    have post : r.stateAt (m+1) = u := by simp only [Path.stateAt,jEvent]
    rw [post,service_head_effect run.2 jEvent jHead]
    exact dispatch_initiate_sets_level ..
  have mSuccLtH : m + 1 < h :=
    (Nat.succ_le_of_lt mLtLocal).trans_lt
      (trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation)
  have upperNext : (r.stateAt (m+1) (.inl peer)).level ≤ completedLevels W r (m+1) peer :=
    (earlier (m+1) mSuccLtH).upper peer
  have monoNext : completedLevels W r (m+1) peer ≤ completedLevels W r h peer :=
    completedLevels_mono W (r := r) mSuccLtH.le peer
  have linkedH : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  have parentLink : (CompletedJoinGraph W r h).Adj i peer := by
    have sLtH : trace.localInstall.sentAt < h :=
      trace.localInstall.sendBeforeInstallation.trans trace.localInstall.installedBeforeObservation
    have adj := linkedH _ sLtH _ _ _ _ _ trace.localInstall.sent
    rw [W.source_reverse,W.target_reverse,trace.owner] at adj
    exact completed_join_graph_mono W sLtH.le adj.symm
  have sameRankH : completedLevels W r h peer = hi := by
    rw [← completedLevels_eq_of_reachable W parentLink.reachable]
    exact aligned.symm
  have lEqHi : l = hi := by omega
  rw [lEqHi] at jHead mNextLevel
  have uLevel : (u (.inl peer)).level = hi := by
    have post : r.stateAt (m+1) = u := by simp only [Path.stateAt,jEvent]
    rw [← post]
    exact mNextLevel
  have unchanged := completedLevels_at_unchanged_graph W
    (completed_graph_unchanged_at_initiate_installation jEvent jHead)
  have rankSame : completedLevels W r m peer = hi := by
    have eqComp : completedLevels W r (m+1) peer = completedLevels W r m peer :=
      congrFun unchanged peer
    omega
  exact ⟨m,sendLtM,mLtLocal,q,f,mode,u,tail,jEvent,jHead,mBelow,uLevel,rankSame⟩


end DistributedAlgorithms.GHS.Protocol

