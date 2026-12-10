import DistributedAlgorithms.IOA.AsyncGHSHaltReportCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The result of a covered child search reaches a snapshot with no
saved candidate only if its still-crossing exit already has a pending
Connect. The child may have joined after the comparison's first
common cut, provided its actual Report reached the snapshot. -/
theorem ReportReturnPath.searching_exit_to_empty_snapshot_requires_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {a p q value state i k m}
    (path : ReportReturnPath W.toLinks r (W.source p) a i k)
    (sent : r.events.get? a = some (.send p (.report value),state))
    (installed : ParentInstallation W.toLinks r a p) (searching : installed.mode = .searching)
    (owner : W.source q = W.source p) (observed : k ≤ m)
    (empty : (r.stateAt k (.inl i)).bestWeight = none)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt m) q := by
  rcases path.searching_report_covers_completed_exit run distinct sent installed searching owner
    observed linked crossing with pending | ⟨b,ba,e,exchange,weight,contribution⟩
  · exact pending
  · have bound := contribution.minimum_le run
    rw [empty] at bound
    simp [candidateWeight] at bound

/-- The same exclusion applies to a covered settled child whose
installation inherited the live probe recorded by the debit epoch. -/
theorem ReportReturnPath.inherited_exit_to_empty_snapshot_requires_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {i d} {debit : ReportDebitOccurrence W.toLinks r i d}
    (epoch : DebitRequestEpoch debit) {q p root k m}
    (path : ReportReturnPath W.toLinks r (W.target debit.port) debit.sentAt root k)
    (settled : epoch.mode = .settled)
    (inherited : (r.stateAt epoch.installation (.inl (W.target debit.port))).testing = some p)
    (owner : W.source q = W.target debit.port) (observed : k ≤ m)
    (empty : (r.stateAt k (.inl root)).bestWeight = none)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt m) q := by
  rcases path.inherited_report_covers_completed_exit run distinct epoch settled inherited
    owner observed linked crossing with pending | ⟨b,ba,e,exchange,weight,contribution⟩
  · exact pending
  · have bound := contribution.minimum_le run
    rw [empty] at bound
    simp [candidateWeight] at bound

/-- A halted component in an observation with no outgoing marks is
spanning if both halting report epochs were searching and every
current member was already in their common anchor component. -/
theorem HaltReportTrace.unmarked_component_without_late_members_spans
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h n i} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (hn : h ≤ n)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (noLateMembers : ∀ x, (CompletedJoinGraph W r n).Reachable i x →
      (CompletedJoinGraph W r (min trace.localInstall.installation trace.peerInstall.installation)).Reachable i x)
    (unmarked : ∀ q, (CompletedJoinGraph W r n).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r n).Reachable i (W.target q) →
      ¬ HasBranch (r.stateAt n) (W.source q) q) :
    (CompletedJoinGraph W r n).Preconnected := by
  classical
  let H := CompletedJoinGraph W r n
  let cut := {x | H.Reachable i x}
  have coversAll x : H.Reachable i x := by
    by_contra outside
    obtain ⟨u,v,inside,absent,edge,_⟩ := GHS.exists_lightest_outgoing networkConnected
      W.edgeWeight cut (show i ∈ cut from Reachable.refl _) (show x ∉ cut from outside)
    obtain ⟨q,source,target⟩ := (W.adjacent_iff u v).mp edge
    have within : H.Reachable i (W.source q) := by rwa [source]
    have without : ¬ H.Reachable i (W.target q) := by rwa [target]
    have crossing : ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) :=
      fun path => without (within.trans (path.mono (completed_join_graph_mono W hn)))
    have pending := trace.crossing_old_component_exit_is_pending run distinct onePort
      leftSearching rightSearching forest earlier q (noLateMembers _ within) crossing
    exact (unmarked q within without) (branch_persists run.2 hn (pending.sender_branch run))
  exact fun x y => (coversAll x).symm.trans (coversAll y)


end DistributedAlgorithms.GHS.Protocol

