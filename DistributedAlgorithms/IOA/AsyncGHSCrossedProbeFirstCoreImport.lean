import DistributedAlgorithms.IOA.AsyncGHSFirstCompletedCoreImport

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- If a core advertised on the opposite side of an open boundary
is later installed on the source side, its first entry crosses
that exact edge after the boundary. -/
private theorem sent_test_core_first_import_after_cut
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e p a h n i l core state}
    (test : r.events.get? a = some (.send p (.test l (some core)),state))
    (before : a ≤ h) (anchorAfter : h ≤ n)
    (opposite : (CompletedJoinGraph W r h).Reachable (W.target e) (W.source p))
    (receiver : (CompletedJoinGraph W r h).Reachable (W.source e) i)
    (named : (r.stateAt n (.inl i)).core = some core)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e))
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r n) :
    ∃ entry : FirstCoreEntryAcrossCut W r e n n core, h < entry.sendAt := by
  obtain ⟨attachment⟩ := completed_core_attachment_of_stored run before
    (fun j jh => linked j (jh.trans_le anchorAfter))
    (sent_test_has_current_metadata run test).2
  let across : CompletedCoreAttachment W r h (W.target e) core :=
    ⟨attachment.port,attachment.weight,attachment.edge,opposite.trans attachment.reaches⟩
  have side := receiver.mono (completed_graph_le_delete_later_link anchorAfter fresh)
  exact across.first_import_after_open_boundary run distinct onePort le_rfl joined fresh forest linked
    ⟨i,side,named⟩

/-- In an actual matching-ready probe failure, either the matching
physical Test was sent once the cut was already joined or the Test's
core first enters the requester’s opposite cut by an exact
ordinary Initiate strictly after the first connecting service. -/
theorem matching_ready_probe_failure_has_first_core_import_with_exact_occurrences
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ h < n, ∃ q, W.weight q < W.weight p ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target p)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p) ∧
      ∃ join : CertifiedOverlapConnect W r q h,
        ∃ cutoff < n, ∃ forward : LiveProbeBefore W.toLinks r (W.reverse p) cutoff,
          ∃ backward : LiveProbeBefore W.toLinks r p n,
          forward.level = l ∧ forward.core = f ∧
          (∃ first : ReadyTestOccurrence W.toLinks r n,
            ∃ second : ReadyTestOccurrence W.toLinks r cutoff,
              first.wire = W.reverse p ∧ first.sentAt = forward.sendAt ∧
              first.level = forward.level ∧ first.core = forward.core ∧
              second.wire = p ∧ second.sentAt = backward.sendAt ∧
              second.level = backward.level ∧ second.core = backward.core) ∧
          (h < forward.sendAt ∨
            forward.sendAt < h ∧ ∃ e, (e = q ∨ e = W.reverse q) ∧
              (CompletedJoinGraph W r h).Reachable (W.source e) i ∧
              (CompletedJoinGraph W r h).Reachable (W.target e) (W.target p) ∧
              ∃ core, f = some core ∧
                ∃ entry : FirstCoreEntryAcrossCut W r e n n core, join.sendAt < entry.sendAt ∧ h < entry.sendAt ∧
                  (W.source e = i → backward.sendAt ≤ h → entry.mode = .settled)) := by
  obtain ⟨h,hn,q,lighter,separate,together,done,fresh,⟨join⟩⟩ :=
    matching_ready_probe_failure_has_lighter_first_connection run distinct onePort event head awake ready
      same counts linked forest earlier failure
  obtain ⟨cutoff,cn,forward,backward,level,core,_,_,occurrences⟩ :=
    matching_ready_probe_failure_has_both_exact_search_windows run distinct event head awake ready same counts linked failure
  refine ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,occurrences,?_⟩
  by_cases late : h < forward.sendAt
  · exact Or.inl late
  · have early : forward.sendAt < h := by
      apply lt_of_le_of_ne (Nat.le_of_not_gt late)
      intro equal
      have sent := forward.sent
      rw [equal] at sent
      have actions := congrArg Prod.fst (Option.some.inj (sent.symm.trans join.service))
      cases actions
    have joinBefore := join.beforeDelivery.trans join.beforeService
    have owner : W.source p = i := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
    have named : ∃ name, f = some name := by
      cases value : f with
      | none =>
        have stored := (sent_test_has_current_metadata run forward.sent).2.trans (core.trans value)
        have empty := coreless_slot_empty run forward.sendAt _ stored
        have live := sent_test_matches_slot run forward.sent
        rw [empty] at live
        cases live
      | some name => exact ⟨name,rfl⟩
    obtain ⟨name,nameEq⟩ := named
    have carried := forward.sent
    rw [core,nameEq] at carried
    have settled : (r.stateAt n (.inl i)).core = some name := same.symm.trans nameEq
    have edge : (CompletedJoinGraph W r n).Adj (W.source q) (W.target q) :=
      Or.inl ⟨q,rfl,rfl,h,hn,done⟩
    have importFrom {e : Port}
        (receiver : (CompletedJoinGraph W r h).Reachable (W.source e) i)
        (sender : (CompletedJoinGraph W r h).Reachable (W.target e) (W.target p))
        (openLink : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
        (joined : (CompletedJoinGraph W r n).Adj (W.source e) (W.target e)) :
        ∃ entry : FirstCoreEntryAcrossCut W r e n n name, join.sendAt < entry.sendAt ∧ h < entry.sendAt ∧
            (W.source e = i → backward.sendAt ≤ h → entry.mode = .settled) := by
      have opposite : (CompletedJoinGraph W r h).Reachable (W.target e) (W.source (W.reverse p)) := by
        rwa [W.source_reverse]
      obtain ⟨entry,after⟩ := sent_test_core_first_import_after_cut run distinct onePort carried early.le hn.le
        opposite receiver settled openLink joined forest linked
      refine ⟨entry,joinBefore.trans after,after,?_⟩
      intro atRequester startsBefore
      cases mode : entry.mode with
      | settled => rfl
      | searching =>
        have handled := entry.handled
        have input := entry.head
        rw [atRequester] at handled input
        rw [mode] at input
        have post : r.stateAt (entry.service+1) = entry.afterService := by
          simp only [Path.stateAt,entry.handled]
        have next := post ▸ counts (entry.service+1) entry.beforeObservation
        have active := backward.live entry.service
          (startsBefore.trans (after.trans (entry.sendBeforeDelivery.trans entry.deliveryBeforeService)).le)
          entry.beforeObservation
        rw [owner] at active
        exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run handled input
          (counts entry.service entry.beforeObservation.le)).1 next) p owner active).elim
    rcases completed_join_graph_step W (r := r) (n := h) with unchanged | ⟨other,actual,_,step⟩
    · exact (separate h le_rfl (unchanged ▸ together)).elim
    · rw [completed_join_event_unique actual done] at step
      rcases across_single_edge (step ▸ together) (separate h le_rfl) with side | side
      · have receiver : (CompletedJoinGraph W r h).Reachable (W.source q) i := owner ▸ side.1.symm
        exact Or.inr ⟨early,q,Or.inl rfl,receiver,side.2,name,nameEq,importFrom receiver side.2 fresh edge⟩
      · have receiver : (CompletedJoinGraph W r h).Reachable (W.source (W.reverse q)) i := by
          rw [W.source_reverse,← owner]
          exact side.1.symm
        have sender : (CompletedJoinGraph W r h).Reachable (W.target (W.reverse q)) (W.target p) := by
          rw [W.target_reverse]
          exact side.2
        have otherFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
          rw [W.source_reverse,W.target_reverse]
          exact fun arrived => fresh arrived.symm
        have otherEdge : (CompletedJoinGraph W r n).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
          rwa [W.source_reverse,W.target_reverse,adj_comm]
        exact Or.inr ⟨early,W.reverse q,Or.inr rfl,receiver,sender,name,nameEq,
          importFrom receiver sender otherFresh otherEdge⟩

theorem matching_ready_probe_failure_has_first_core_import_or_early_connection
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i p l f tail t}
    (event : r.events.get? n = some (.internal i (),t))
    (head : (r.stateAt n (.inl i)).inbox = (p,.test l f) :: tail)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (ready : l ≤ (r.stateAt n (.inl i)).level)
    (same : f = (r.stateAt n (.inl i)).core)
    (counts : ∀ h ≤ n, ProbeMessageInvariant W.toLinks (r.stateAt h))
    (linked : InitiatesUseCompletedLinks W r n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (earlier : ∀ h < n, BoundaryCertificate W r h)
    (failure : ¬ ProbeMessageInvariant W.toLinks t) :
    ∃ h < n, ∃ q, W.weight q < W.weight p ∧
      (∀ j ≤ h, ¬ (CompletedJoinGraph W r j).Reachable (W.source p) (W.target p)) ∧
      (CompletedJoinGraph W r (h+1)).Reachable (W.source p) (W.target p) ∧
      ∃ join : CertifiedOverlapConnect W r q h,
        ∃ cutoff < n, ∃ forward : LiveProbeBefore W.toLinks r (W.reverse p) cutoff,
          ∃ backward : LiveProbeBefore W.toLinks r p n,
          forward.level = l ∧ forward.core = f ∧
          (h < forward.sendAt ∨
            forward.sendAt < h ∧ ∃ e, (e = q ∨ e = W.reverse q) ∧
              (CompletedJoinGraph W r h).Reachable (W.source e) i ∧
              (CompletedJoinGraph W r h).Reachable (W.target e) (W.target p) ∧
              ∃ core, f = some core ∧
                ∃ entry : FirstCoreEntryAcrossCut W r e n n core, join.sendAt < entry.sendAt ∧ h < entry.sendAt ∧
                  (W.source e = i → backward.sendAt ≤ h → entry.mode = .settled)) := by
  obtain ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,_,cases⟩ :=
    matching_ready_probe_failure_has_first_core_import_with_exact_occurrences run distinct onePort
      event head awake ready same counts linked forest earlier failure
  exact ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,cases⟩



end DistributedAlgorithms.GHS.Protocol

