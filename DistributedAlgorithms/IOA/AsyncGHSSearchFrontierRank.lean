import DistributedAlgorithms.IOA.AsyncGHSReportEpochUniqueness
import DistributedAlgorithms.IOA.AsyncGHSCertifiedCompletedJoins

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- An actual successor announcement on a fresh link whose incoming
Connect has a supported send from the strictly lower logical fragment
requires the receiver's installed level to lag its logical rank. -/
theorem CoreAnnouncementAt.from_lower_fragment_requires_rank_lag
    (run : r.IsExecution (network W.toLinks)) {e j level}
    (announcement : CoreAnnouncementAt W.toLinks r e j level)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (lower : completedLevels W r j (W.target e) < completedLevels W r j (W.source e))
    (supported : ∀ a < j, ∀ tag t, r.events.get? a = some (.send (W.reverse e) (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.target e) (W.source e) ∧ tag = completedLevels W r a (W.target e))
    (previous : ∀ k < j, ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p) :
    (r.stateAt j (.inl (W.source e))).level < completedLevels W r j (W.source e) := by
  obtain ⟨tag,tail,_,_,head,_,announced,_⟩ := announcement
  obtain ⟨_,a,aj,t,sent,_,_⟩ :=
    inbox_connect_has_level_witness run (head ▸ List.mem_cons_self ..)
  obtain ⟨exit,rank⟩ := supported a aj tag t sent
  have fromSend := (sent_connect_advertises_level run sent).symm.trans
    (show tag = completedLevels W r a (W.source (W.reverse e)) by rwa [W.source_reverse])
  have selected : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
      (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    simpa only [W.source_reverse,W.target_reverse] using exit
  have freshReverse : ¬ (CompletedJoinGraph W r j).Adj (W.source (W.reverse e)) (W.target (W.reverse e)) := by
    simpa only [W.source_reverse,W.target_reverse] using fun edge => fresh edge.symm
  obtain ⟨_,agrees⟩ := pending_connect_retains_certified_exit_and_tag run sent aj.le distinct
    selected fromSend freshReverse (fun k _ kj => previous k kj)
  rw [W.source_reverse] at agrees
  have wakeLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source e)) (w := W.weight)
    (s := {r.stateAt j (.inl (W.source e)) with inbox := tail}) (fun asleep =>
      coreless_level_invariant.stateAt run j _ (sleeping_core_invariant.stateAt run j _ asleep))
  rw [wakeLevel,← agrees] at announced
  exact announced.trans_lt lower

/-- Under prior cut certificates and the strict retained-rank
orientation, the unresolved local successor requires rank lag. -/
theorem SearchReportFrontier.late_remote_or_rank_lag
    {anchor leaf root m} (front : SearchReportFrontier W r anchor leaf root m)
    (run : r.IsExecution (network W.toLinks))
    (counts : ∀ k < front.reportAt, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (origins : ∀ actor k, k < front.reportAt → ChildReportDebit r actor k →
      Nonempty (CountedDebitOrigin W.toLinks r actor k))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (lower : completedLevels W r front.completedAt (W.target front.nextPort) <
      completedLevels W r front.completedAt (W.source front.nextPort))
    (supported : ∀ a < front.completedAt, ∀ tag t,
      r.events.get? a = some (.send (W.reverse front.nextPort) (.connect tag),t) →
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a)
        (W.target front.nextPort) (W.source front.nextPort) ∧
        tag = completedLevels W r a (W.target front.nextPort))
    (previous : ∀ k < front.completedAt, ∀ p, JoinCompletedAt W.toLinks r p k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r k p) :
    front.reportAt < front.completedAt ∨
      JoinCompletedAt W.toLinks r front.nextPort front.completedAt ∨
      (r.stateAt front.completedAt (.inl (W.source front.nextPort))).level <
        completedLevels W r front.completedAt (W.source front.nextPort) := by
  rcases front.completion_cases_of_accounted_search run counts origins with late | remote | ⟨_,announcement⟩
  · exact Or.inl late
  · exact Or.inr (Or.inl remote)
  · exact Or.inr (Or.inr (announcement.from_lower_fragment_requires_rank_lag run distinct
      front.fresh lower supported previous))


end DistributedAlgorithms.GHS.Protocol

