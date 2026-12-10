import DistributedAlgorithms.IOA.AsyncGHSHaltStaleOffCore

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- Whenever two vertices are disconnected in `CompletedJoinGraph` at `a`
and connected at `b ≥ a`, the first connecting step `j ∈ [a, b)` is a
fresh `JoinCompletedAt` whose edge bridges `x`'s and `y`'s components. -/
theorem first_fresh_join_connecting_nodes {a b x y}
    (ordered : a ≤ b)
    (apart : ¬ (CompletedJoinGraph W r a).Reachable x y)
    (joined : (CompletedJoinGraph W r b).Reachable x y) :
    ∃ j, a ≤ j ∧ j < b ∧ ∃ e,
      JoinCompletedAt W.toLinks r e j ∧
      ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
      ¬ (CompletedJoinGraph W r j).Reachable x y ∧
      (CompletedJoinGraph W r (j+1)).Reachable x y ∧
      (((CompletedJoinGraph W r j).Reachable x (W.source e) ∧
          (CompletedJoinGraph W r j).Reachable (W.target e) y) ∨
        ((CompletedJoinGraph W r j).Reachable x (W.target e) ∧
          (CompletedJoinGraph W r j).Reachable (W.source e) y)) := by
  induction b with
  | zero =>
      have : a = 0 := Nat.eq_zero_of_le_zero ordered
      subst this
      exact (apart joined).elim
  | succ b ih =>
      rcases Nat.eq_or_lt_of_le ordered with rfl | lt
      · exact (apart joined).elim
      · have le : a ≤ b := Nat.lt_succ_iff.mp lt
        by_cases prev : (CompletedJoinGraph W r b).Reachable x y
        · obtain ⟨j,aj,jb,e,done,fresh,noJ,yesJ,bridge⟩ := ih le prev
          exact ⟨j,aj,jb.trans (Nat.lt_succ_self b),e,done,fresh,noJ,yesJ,bridge⟩
        · rcases completed_join_graph_step W (r := r) (n := b) with unchanged | ⟨e,done,fresh,step⟩
          · rw [unchanged] at joined
            exact (prev joined).elim
          · rw [step] at joined
            have bridge := across_single_edge joined prev
            rw [← step] at joined
            exact ⟨b,le,Nat.lt_succ_self b,e,done,fresh,prev,joined,bridge⟩

/-- Unifies the two post-`sendAt` completion arms of
`stale_off_core_forces_local_searching_and_child` via
`first_fresh_join_connecting_nodes`: under `canonical`, `aligned`,
Branch forestness at `h`, and certified prefix `earlier`, in the
off-core stale peer-rise residual either there is an earlier
`SettledAbsorption` before `h`, or `trace.localInstall.mode = .searching`
yields `logicalCoreChild ... peer i`, `i`'s own `.report none` send in
`(trace.localInstall.installation, h)`, and either:
- `birth < trace.sendAt` with `peer` already attached to `W.source core`
  at `trace.sendAt` and `completedLevels W r trace.sendAt peer = hi`, or
- a fresh `JoinCompletedAt` at `j ∈ [trace.sendAt, m)` inside `peer`'s
  completed component at `m` that is either `core` completing at `birth`
  or the first bridging edge connecting `peer` to `W.source core`. -/
theorem HaltReportTrace.stale_off_core_has_settled_lag_or_fresh_join
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h m q f mode u tail core birth} (trace : HaltReportTrace W r i h)
    (sendLtM : trace.sendAt < m)
    (mLtLocal : m < trace.localInstall.sentAt)
    (qNe : q ≠ W.reverse trace.parent)
    (mEvent : r.events.get? m = some (.internal (W.target trace.parent) (),u))
    (mHead : (r.stateAt m (.inl (W.target trace.parent))).inbox =
      (q,.initiate (r.stateAt h (.inl i)).level f mode) :: tail)
    (logical : LogicalParticipationCore W r m (W.target trace.parent) core birth)
    (offCore : s(i,W.target trace.parent) ≠ s(W.source core,W.target core))
    (canonical : logicalCoreChild (CompletedJoinGraph W r m) (W.source core) (W.target core)
        (W.target q) (W.target trace.parent) ∨
      s(W.target q,W.target trace.parent) = s(W.source core,W.target core))
    (aligned : (r.stateAt h (.inl i)).level = completedLevels W r h i)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    (∃ root absorbed, absorbed < h ∧
      Nonempty (SettledAbsorption W.toLinks r root absorbed
        (r.stateAt h (.inl i)).level trace.localInstall.core)) ∨
    (trace.localInstall.mode = .searching ∧
      logicalCoreChild (CompletedJoinGraph W r h) (W.source core) (W.target core)
        (W.target trace.parent) i ∧
      (∃ b < h, trace.localInstall.installation < b ∧ ∃ t,
        r.events.get? b = some (.send trace.parent (.report none),t)) ∧
      ((birth < trace.sendAt ∧
          (CompletedJoinGraph W r trace.sendAt).Reachable (W.target trace.parent) (W.source core) ∧
          completedLevels W r trace.sendAt (W.target trace.parent) = (r.stateAt h (.inl i)).level) ∨
        (∃ j, trace.sendAt ≤ j ∧ j < m ∧ ∃ e,
          JoinCompletedAt W.toLinks r e j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
          (CompletedJoinGraph W r m).Reachable (W.target trace.parent) (W.source e) ∧
          ((e = core ∧ j = birth) ∨
            (¬ (CompletedJoinGraph W r j).Reachable (W.target trace.parent) (W.source core) ∧
              (CompletedJoinGraph W r (j+1)).Reachable (W.target trace.parent) (W.source core)))))) := by
  rcases trace.stale_off_core_forces_local_searching_and_child run onePort sendLtM mLtLocal qNe
      mEvent mHead logical offCore canonical aligned forest earlier with
    settled | ⟨hMode,childH,ownReport,⟨bLt,attSend,rankSend⟩ | ⟨sendLeB,bLtM,_⟩ | ⟨_,notAttached⟩⟩
  · exact Or.inl settled
  · exact Or.inr ⟨hMode,childH,ownReport,Or.inl ⟨bLt,attSend,rankSend⟩⟩
  · exact Or.inr ⟨hMode,childH,ownReport,Or.inr
      ⟨birth,sendLeB,bLtM,core,logical.origin.completed,logical.origin.fresh,
        logical.attached,Or.inl ⟨rfl,rfl⟩⟩⟩
  · obtain ⟨j,sendLeJ,jLtM,e,done,fresh,noJ,yesJ,bridge⟩ :=
      first_fresh_join_connecting_nodes sendLtM.le notAttached logical.attached
    have reachSrc : (CompletedJoinGraph W r m).Reachable (W.target trace.parent) (W.source e) := by
      rcases bridge with ⟨h1,_⟩ | ⟨h1,_⟩
      · exact h1.mono (completed_join_graph_mono W jLtM.le)
      · have adjE : (CompletedJoinGraph W r m).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e,rfl,rfl,j,jLtM,done⟩
        exact (h1.mono (completed_join_graph_mono W jLtM.le)).trans adjE.symm.reachable
    exact Or.inr ⟨hMode,childH,ownReport,Or.inr
      ⟨j,sendLeJ,jLtM,e,done,fresh,reachSrc,Or.inr ⟨noJ,yesJ⟩⟩⟩


end DistributedAlgorithms.GHS.Protocol

