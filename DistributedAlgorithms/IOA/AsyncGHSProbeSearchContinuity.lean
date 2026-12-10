import DistributedAlgorithms.IOA.AsyncGHSActiveProbeReportCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The local slot may change ports during one search, but it never
became empty between the last searching installation and a physical
Test from that search. -/
theorem TestSearchOrigin.slot_nonempty_through_test_send
    (run : r.IsExecution (network G)) {e a level core t}
    (origin : TestSearchOrigin G r (G.source e) a)
    (test : r.events.get? a = some (.send e (.test level core),t))
    (counts : ∀ j < a, ProbeMessageInvariant G (r.stateAt j))
    {h} (afterInstall : origin.installation < h) (beforeSend : h ≤ a) :
    (r.stateAt h (.inl (G.source e))).testing ≠ none := by
  intro empty
  have stillEmpty := probe_slot_stays_empty_until_searching_installation run beforeSend empty
    (fun j _ ja => counts j ja) (fun j hj ja t' p l f tail event head =>
      origin.latest j (afterInstall.trans_le hj) ja ⟨t',p,l,f,tail,event,head⟩)
  have live := sent_test_matches_slot run test
  rw [stillEmpty] at live
  cases live

/-- Combining the search history with an actual continuously live
physical Test witnesses an unbroken active-slot interval from search
installation to the end of the observed probe window. -/
theorem LiveProbeBefore.slot_nonempty_since_search
    (run : r.IsExecution (network G)) {e finish}
    (probe : LiveProbeBefore G r e finish)
    (counts : ∀ j < probe.sendAt, ProbeMessageInvariant G (r.stateAt j))
    {h} (afterInstall : probe.origin.installation < h) (beforeFinish : h < finish) :
    (r.stateAt h (.inl (G.source e))).testing ≠ none := by
  rcases le_total h probe.sendAt with beforeSend | afterSend
  · exact probe.origin.slot_nonempty_through_test_send run probe.sent counts afterInstall beforeSend
  · rw [probe.live h afterSend beforeFinish]
    exact fun equal => by cases equal


end DistributedAlgorithms.GHS.Protocol

