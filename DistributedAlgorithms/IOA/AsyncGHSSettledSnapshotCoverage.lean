import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchingReports

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- Coverage from a live inherited probe also applies to a parent
Report snapshot. It does not require the Report to be a nonparent
debit at a different process. -/
theorem ParentInstallation.settled_with_inherited_probe_covers_basic
    (run : r.IsExecution (network W.toLinks)) {n p q oldProbe}
    (installed : ParentInstallation W.toLinks r n p) (settled : installed.mode = .settled)
    (inherited : (r.stateAt installed.installation (.inl (W.source p))).testing = some oldProbe)
    (ready : (r.stateAt n (.inl (W.source p))).testing = none)
    (owner : W.source q = W.source p)
    (basic : (r.stateAt n (.inl (W.source p))).status q = .basic) :
    ∃ b < n, ∃ e, ∃ _exchange : AcceptExchange W.toLinks r b (W.source p) e,
      W.weight e ≤ W.weight q ∧ ReportContribution W.toLinks r (W.weight e) (W.source p) n := by
  obtain ⟨u,_,_,_,_,event,_⟩ := installed.actual
  have head := (inbox_occurrences_erase W.toLinks run (W.source p) installed.installation).symm
  rw [installed.installedHead,List.map_cons,settled] at head
  have post : r.stateAt (installed.installation+1) = u := by simp only [Path.stateAt,event]
  have live : (r.stateAt (installed.installation+1) (.inl (W.source p))).testing ≠ none := by
    rw [post,service_head_effect run.2 event head]
    change (r.stateAt installed.installation (.inl (W.source p))).testing ≠ none
    rw [inherited]
    exact Option.some_ne_none _
  obtain ⟨b,e,_,bn,probe,bound,contribution⟩ :=
    live_slot_empty_later_covers_basic run installed.installedBeforeObservation
      installed.epoch live ready owner basic
  exact ⟨b,bn,e,probe,bound,contribution⟩

/-- A numerical bound from a settled snapshot with an inherited
probe controls a nonpending local completed exit once testing has
cleared. A lighter exit therefore requires a pending Connect. -/
theorem ParentInstallation.lighter_exit_is_pending_of_settled_inherited_probe
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n m p q e oldProbe}
    (installed : ParentInstallation W.toLinks r n p) (settled : installed.mode = .settled)
    (inherited : (r.stateAt installed.installation (.inl (W.source p))).testing = some oldProbe)
    (ready : (r.stateAt n (.inl (W.source p))).testing = none)
    (owner : W.source q = W.source p) (observed : n ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (candidate : candidateWeight (some (W.weight e)) ≤
      candidateWeight (r.stateAt n (.inl (W.source p))).bestWeight)
    (lighter : W.weight q < W.weight e) :
    PendingJoin W.toLinks (r.stateAt m) q := by
  rcases outgoing_completed_port_basic_or_pending W run distinct linked crossing with basic | pending
  · have earlier : (r.stateAt n (.inl (W.source p))).status q = .basic := by
      rw [owner] at basic
      by_contra old
      exact nonbasic_persists run.2 observed old basic
    obtain ⟨_,_,probe,_,bound,contribution⟩ :=
      installed.settled_with_inherited_probe_covers_basic run settled inherited ready owner earlier
    have selected := WithTop.coe_le_coe.mp (candidate.trans (contribution.minimum_le run))
    exact (Nat.not_le_of_gt lighter (selected.trans bound)).elim
  · exact pending

/-- A lighter local exit at a physical Report in a settled epoch
either still has a pending Connect, or the epoch began without a
live inherited probe. The ready prestate is the actual Report send. -/
theorem settled_report_lighter_local_exit_is_pending_or_no_inherited_probe
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    {n m p q e v t} (sent : r.events.get? n = some (.send p (.report v),t))
    (installed : ParentInstallation W.toLinks r n p) (settled : installed.mode = .settled)
    (owner : W.source q = W.source p) (observed : n ≤ m)
    (linked : InitiatesUseCompletedLinks W r m)
    (crossing : ¬ (CompletedJoinGraph W r m).Reachable (W.source q) (W.target q))
    (candidate : candidateWeight (some (W.weight e)) ≤ candidateWeight v)
    (lighter : W.weight q < W.weight e) :
    PendingJoin W.toLinks (r.stateAt m) q ∨
      (r.stateAt installed.installation (.inl (W.source p))).testing = none := by
  obtain ⟨same,_,ready,_,_⟩ := sent_report_has_ready_minimum run sent
  cases probe : (r.stateAt installed.installation (.inl (W.source p))).testing with
  | none => exact Or.inr rfl
  | some old =>
    exact Or.inl (installed.lighter_exit_is_pending_of_settled_inherited_probe run distinct
      settled probe ready owner observed linked crossing
      (by rw [same]; exact candidate) lighter)

/-- An actual settled wave traces back to the absorbing endpoint
through completed links, provided physical Initiates use completed
links in the observed prefix. -/
theorem SettledInitiateChain.completed_absorption_origin
    (run : r.IsExecution (network W.toLinks)) {level core e a}
    (chain : SettledInitiateChain W.toLinks r level core e a) {n}
    (before : a < n) (linked : InitiatesUseCompletedLinks W r n) :
    ∃ root stage, stage < n ∧ Nonempty (SettledAbsorption W.toLinks r root stage level core) ∧
      (CompletedJoinGraph W r n).Reachable (W.source root) (W.target e) := by
  induction chain with
  | absorb earlier origin sent =>
    have edge := completed_join_graph_mono W before.le (linked _ before _ _ _ _ _ sent)
    exact ⟨_,_,earlier.trans before,⟨origin⟩,edge.reachable⟩
  | @relay e p a b d k tail u v t previous beforeReceive beforeService beforeSend _ _ _ _ head sent ih =>
    have earlier := beforeReceive.trans (beforeService.trans (beforeSend.trans before))
    obtain ⟨root,stage,prior,origin,reaches⟩ := ih earlier
    have edge := completed_join_graph_mono W before.le (linked a before _ _ _ _ _ sent)
    have owner := (inbox_packet_has_receive run b (head ▸ List.mem_cons_self ..)).1
    rw [W.target_reverse,owner] at reaches
    exact ⟨root,stage,prior,origin,reaches.trans edge.reachable⟩

/-- A latest settled installation has an actual earlier strict
absorption as its origin, and the absorbing endpoint is connected
to the installed node in the observed completed graph. -/
theorem ParentInstallation.settled_absorption_in_completed_component
    (run : r.IsExecution (network W.toLinks)) {n p}
    (installed : ParentInstallation W.toLinks r n p) (settled : installed.mode = .settled)
    (linked : InitiatesUseCompletedLinks W r n) :
    ∃ e stage, stage < installed.installation ∧
      Nonempty (SettledAbsorption W.toLinks r e stage
        (r.stateAt n (.inl (W.source p))).level installed.core) ∧
      (CompletedJoinGraph W r n).Reachable (W.source e) (W.source p) := by
  have prior : InitiatesUseCompletedLinks W r installed.installation :=
    fun a before => linked a (before.trans installed.installedBeforeObservation)
  have chain := sent_settled_initiate_has_chain run installed.sentAt installed.sent settled
  obtain ⟨e,stage,earlier,origin,connected⟩ :=
    chain.completed_absorption_origin run installed.sendBeforeInstallation prior
  rw [W.target_reverse] at connected
  exact ⟨e,stage,earlier,origin,connected.mono
    (completed_join_graph_mono W installed.installedBeforeObservation.le)⟩


end DistributedAlgorithms.GHS.Protocol

