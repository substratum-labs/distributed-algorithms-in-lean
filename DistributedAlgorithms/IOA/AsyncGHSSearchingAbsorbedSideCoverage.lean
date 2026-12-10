import DistributedAlgorithms.IOA.AsyncGHSInitialCompletedSideCoverage

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
/-- An edge absent at the earlier boundary cannot occur on an old
path, so all old paths survive deleting that edge at a later boundary. -/
theorem completed_graph_le_delete_later_link
    {a b e} (before : a ≤ b)
    (absent : ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e)) :
    CompletedJoinGraph W r a ≤
      (CompletedJoinGraph W r b).deleteEdges {s(W.source e,W.target e)} := by
  intro x y adjacent
  refine SimpleGraph.deleteEdges_adj.mpr ⟨completed_join_graph_mono W before adjacent,?_⟩
  intro removed
  have same : s(x,y) = s(W.source e,W.target e) := Set.mem_singleton_iff.mp removed
  exact absent ((SimpleGraph.mem_edgeSet _).1 (same ▸ (SimpleGraph.mem_edgeSet _).2 adjacent))

/-- A counted response to a strict searching absorption covers the
previously completed donor side even if the other endpoint completed
the link first. The anchor must precede the child's installation. -/
theorem ReportReturnPath.absorbed_anchored_side_exit_has_contribution_or_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    {p e q n root m j value t h tag core u tail anchor}
    (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (owner : W.source e = W.source p)
    (event : r.events.get? h = some (.internal (W.source p) (),u))
    (head : (r.stateAt h (.inl (W.source p))).inbox = (e,.connect tag) :: tail)
    (searching : (r.stateAt h (.inl (W.source p))).phase = .searching)
    (named : (r.stateAt h (.inl (W.source p))).core = some core)
    (lower : tag < (r.stateAt h (.inl (W.source p))).level)
    (before : h < n) (steady : NoInstallation r (W.source p) (h+1) n)
    (anchorBefore : anchor ≤ h+1)
    (joined : (CompletedJoinGraph W r anchor).Adj
      (W.source (W.reverse e)) (W.target (W.reverse e)))
    (donorSide : ((CompletedJoinGraph W r anchor).deleteEdges
      {s(W.source (W.reverse e),W.target (W.reverse e))}).Reachable
        (W.source (W.reverse e)) (W.source q))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r j)
    (observed : m ≤ j)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k))
    (exit : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      ∃ a < n, ∃ g, ∃ _probe : AcceptExchange W.toLinks r a (W.source q) g,
        W.weight g ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight g) root m := by
  obtain ⟨a,ha,_,d,dn,origin,request,port,_,returned⟩ :=
    path.searching_report_absorbed_child_returns run sent owner event head searching named
      lower before steady counts origins
  obtain ⟨child,install,childMode⟩ := origin.searching_child_report_installation run
  have childN : origin.debit.sentAt < n :=
    (origin.debit.sendBeforeDelivery.trans origin.debit.deliveryBeforeService).trans dn
  have parentLink := joined
  have parentSide := donorSide
  rw [← port] at parentLink parentSide
  have childPath : ReportReturnPath W.toLinks r (W.source (W.reverse origin.debit.port))
      origin.debit.sentAt root m := by
    simpa only [W.source_reverse,port] using returned
  have childAfter : h+1 ≤ child.installation := by
    rw [install]
    have ordered := origin.epoch.beforeDelivery.trans origin.epoch.beforeInstallation
    rw [request] at ordered
    exact ha.trans ordered
  rcases childPath.initial_completed_side_exit_has_contribution_or_pending run distinct onePort
    origin.debit.sendEvent child childMode (anchorBefore.trans childAfter) parentLink parentSide
    (forest.anti (branch_graph_mono W run.2 childN.le)) linked observed
    (fun k earlier => counts k (earlier.trans childN))
    (fun actor k earlier => origins actor k (earlier.trans childN)) exit with
    pending | ⟨k,kn,g,probe,bound,contribution⟩
  · exact Or.inl pending
  · exact Or.inr ⟨k,kn.trans childN,g,probe,bound,contribution⟩

/-- The fragment absorbed during an uninterrupted search returns through
the counted child request on the completing link. -/
theorem ReportReturnPath.absorbed_side_exit_has_contribution_or_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {s t}, W.source s = W.source t → W.target s = W.target t → s = t)
    {p e q n root m j value t h tag core u tail}
    (path : ReportReturnPath W.toLinks r (W.source p) n root m)
    (sent : r.events.get? n = some (.send p (.report value),t))
    (owner : W.source e = W.source p)
    (event : r.events.get? h = some (.internal (W.source p) (),u))
    (head : (r.stateAt h (.inl (W.source p))).inbox = (e,.connect tag) :: tail)
    (searching : (r.stateAt h (.inl (W.source p))).phase = .searching)
    (named : (r.stateAt h (.inl (W.source p))).core = some core)
    (lower : tag < (r.stateAt h (.inl (W.source p))).level)
    (before : h < n) (steady : NoInstallation r (W.source p) (h+1) n)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (donor : (CompletedJoinGraph W r h).Reachable (W.target e) (W.source q))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r j)
    (observed : m ≤ j)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < n → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k))
    (exit : ¬ (CompletedJoinGraph W r j).Reachable (W.source q) (W.target q)) :
    PendingJoin W.toLinks (r.stateAt j) q ∨
      ∃ a < n, ∃ g, ∃ _probe : AcceptExchange W.toLinks r a (W.source q) g,
        W.weight g ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight g) root m := by
  have service : ConnectCompletedAt W.toLinks r (W.source e) e tag h := by
    refine ⟨u,tail,?_,?_,Or.inl ?_⟩
    · simpa only [owner] using event
    · rw [owner]
      exact head
    · rw [owner]
      let s : State Port := {r.stateAt h (.inl (W.source p)) with inbox := tail}
      have awake : s.phase ≠ .asleep := by
        change (r.stateAt h (.inl (W.source p))).phase ≠ .asleep
        rw [searching]
        decide
      change tag < (wake (W.incident (W.source p)) W.weight s).level
      unfold wake
      rw [ite_eq_right awake]
      exact lower
  have completion : JoinCompletedAt W.toLinks r (W.reverse e) h :=
    ⟨tag,by simpa only [W.target_reverse,W.reverse_reverse] using service⟩
  have joined : (CompletedJoinGraph W r (h+1)).Adj
      (W.source (W.reverse e)) (W.target (W.reverse e)) :=
    Or.inl ⟨W.reverse e,rfl,rfl,h,Nat.lt_succ_self _,completion⟩
  have missing : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun reverse => fresh reverse.symm
  rw [← W.source_reverse e] at donor
  have donorSide := donor.mono (completed_graph_le_delete_later_link (Nat.le_succ h) missing)
  exact path.absorbed_anchored_side_exit_has_contribution_or_pending run distinct onePort sent
    owner event head searching named lower before steady le_rfl joined donorSide forest linked observed
    counts origins exit


end DistributedAlgorithms.GHS.Protocol

