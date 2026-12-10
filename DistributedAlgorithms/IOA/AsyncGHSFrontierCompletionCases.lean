import DistributedAlgorithms.IOA.AsyncGHSSearchFrontierComponent

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A first Connect completed at the lower-ranked endpoint retains
the supported sender minimum. The service must announce a successor,
whose advertised level is at most the sender's logical rank. -/
theorem JoinCompletedAt.lower_receiver_announces_bounded_successor
    (run : r.IsExecution (network W.toLinks)) {e h}
    (completion : JoinCompletedAt W.toLinks r e h)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (lower : completedLevels W r h (W.target e) < completedLevels W r h (W.source e))
    (receiverUpper : (r.stateAt h (.inl (W.target e))).level ≤ completedLevels W r h (W.target e))
    (supported : ∀ a < h, ∀ tag t, r.events.get? a = some (.send e (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.source e) (W.target e) ∧ tag = completedLevels W r a (W.source e))
    (previous : ∀ k < h, ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h) (W.source e) (W.target e) ∧
      ∃ level ≤ completedLevels W r h (W.source e),
        CoreAnnouncementAt W.toLinks r (W.reverse e) h level := by
  obtain ⟨tag,t,tail,event,head,completed⟩ := completion
  obtain ⟨_,a,ah,u,sent,_,_⟩ := inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  rw [W.reverse_reverse] at sent
  obtain ⟨selected,sendRank⟩ := supported a ah tag u sent
  have agrees := (sent_connect_advertises_level run sent).symm.trans sendRank
  obtain ⟨minimum,retained⟩ := pending_connect_retains_certified_exit_and_tag run sent ah.le distinct
    selected agrees fresh (fun k _ kh => previous k kh)
  let woken := wake (W.incident (W.target e)) W.weight {r.stateAt h (.inl (W.target e)) with inbox := tail}
  have wakeLevel : woken.level = (r.stateAt h (.inl (W.target e))).level :=
    wake_keeps_level_of_sleep_zero fun asleep =>
      coreless_level_invariant.stateAt run h _ (sleeping_core_invariant.stateAt run h _ asleep)
  have strictly : woken.level < tag := by rw [wakeLevel,← retained]; exact receiverUpper.trans_lt lower
  change tag < woken.level ∨ woken.status (W.reverse e) ≠ .basic at completed
  have marked := completed.resolve_left (Nat.not_lt_of_ge strictly.le)
  refine ⟨minimum,woken.level+1,?_,?_⟩
  · exact retained ▸ strictly
  · unfold CoreAnnouncementAt
    rw [W.source_reverse]
    exact ⟨tag,tail,t,event,head,marked,strictly.le,rfl⟩

/-- A search frontier with a retained original component reduces to
an accounted late crossing, a bounded successor at the lower
endpoint, or an exact rank lag at the local receiver. -/
theorem SearchReportFrontier.retained_component_cases
    {anchor leaf root m start} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (retained : completedLevels W r (front.completedAt+1) start =
      completedLevels W r front.completedAt start)
    (forest : (BranchGraph W (r.stateAt anchor)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r front.reportAt)
    (counts : ∀ k < front.reportAt, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < front.reportAt → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k))
    (bounded : (r.stateAt front.completedAt (.inl (W.target front.nextPort))).level ≤
      completedLevels W r front.completedAt (W.target front.nextPort))
    (supported : ∀ a < front.completedAt, ∀ e tag t,
      r.events.get? a = some (.send e (.connect tag),t) →
      ¬ (CompletedJoinGraph W r a).Adj (W.source e) (W.target e) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.source e) (W.target e) ∧
        tag = completedLevels W r a (W.source e))
    (previous : ∀ k < front.completedAt, ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e) :
    (front.reportAt < front.completedAt ∧
      (PendingJoin W.toLinks (r.stateAt front.reportAt) front.nextPort ∨
        ∃ a < front.reportAt, ∃ g,
          ∃ _accepted : AcceptExchange W.toLinks r a (W.source front.nextPort) g,
            W.weight g ≤ W.weight front.nextPort ∧
            ReportContribution W.toLinks r (W.weight g) root m)) ∨
    (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r front.completedAt)
      (W.source front.nextPort) (W.target front.nextPort) ∧
      ∃ level ≤ completedLevels W r front.completedAt (W.source front.nextPort),
        CoreAnnouncementAt W.toLinks r (W.reverse front.nextPort) front.completedAt level) ∨
    ((r.stateAt front.completedAt (.inl (W.source front.nextPort))).level <
      completedLevels W r front.completedAt (W.source front.nextPort) ∧
      ∃ level, CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level) := by
  let e := front.nextPort
  let h := front.completedAt
  have lower := front.retained_component_has_higher_rank ancestry retained
  have supportedReverse (a) (ah : a < h) (tag t) (sent : r.events.get? a =
      some (.send (W.reverse e) (.connect tag),t)) :
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) (W.target e) (W.source e) ∧
        tag = completedLevels W r a (W.target e) := by
    have absent : ¬ (CompletedJoinGraph W r a).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
      rw [W.source_reverse,W.target_reverse]
      exact fun edge => front.fresh ((completed_join_graph_mono W ah.le edge).symm)
    simpa only [W.source_reverse,W.target_reverse] using supported a ah _ tag t sent absent
  rcases front.completion_cases_of_accounted_search run counts origins with
    late | remote | ⟨level,announcement⟩
  · exact Or.inl ⟨late,front.late_link_was_pending_or_reported run distinct late forest linked⟩
  · have supportedForward (a) (ah : a < h) (tag t)
        (sent : r.events.get? a = some (.send e (.connect tag),t)) :=
      supported a ah e tag t sent
        (fun edge => front.fresh (completed_join_graph_mono W ah.le edge))
    exact Or.inr (Or.inl (remote.lower_receiver_announces_bounded_successor run distinct
      front.fresh lower bounded supportedForward previous))
  · exact Or.inr (Or.inr ⟨announcement.from_lower_fragment_requires_rank_lag run distinct
      front.fresh lower supportedReverse previous,level,announcement⟩)

/-- A successor at the last covered reporter cannot be the first
uncovered completion if its counted path kept the original reporter's
correct level and that component has retained its rank. -/
theorem SearchReportFrontier.local_successor_impossible_of_correct_report_level
    {anchor leaf root m start level} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks)) (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (ancestry : (CompletedJoinGraph W r front.snapshot.installed.installation).Reachable
      start (W.source front.parent))
    (retained : completedLevels W r (front.completedAt+1) start =
      completedLevels W r front.completedAt start)
    (correct : (r.stateAt front.reportAt (.inl (W.source front.parent))).level =
      completedLevels W r front.completedAt start)
    (byReport : front.completedAt ≤ front.reportAt)
    (announcement : CoreAnnouncementAt W.toLinks r front.nextPort front.completedAt level)
    (supported : ∀ a < front.completedAt, ∀ tag t,
      r.events.get? a = some (.send (W.reverse front.nextPort) (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.target front.nextPort) (W.source front.nextPort) ∧
        tag = completedLevels W r a (W.target front.nextPort))
    (previous : ∀ k < front.completedAt, ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      CompletedJoinCertificate W r k e) : False := by
  have lower := front.retained_component_has_higher_rank ancestry retained
  have lag := announcement.from_lower_fragment_requires_rank_lag run distinct front.fresh lower supported previous
  obtain ⟨_,_,_,_,head,_,_,_⟩ := announcement
  rw [front.owner] at head lag
  have after := front.installation_before_local_service head
  have preserved := (metadata_preserved_without_installation run byReport
    (fun j hj jn => front.snapshot.installed.epoch j (after.trans_le hj) jn)).2.1
  have connected := ancestry.mono (completed_join_graph_mono W front.notInInitialCut)
  have rank := completedLevels_eq_of_reachable W connected
  rw [← preserved,correct,← rank] at lag
  exact (Nat.lt_irrefl _ lag)


end DistributedAlgorithms.GHS.Protocol

