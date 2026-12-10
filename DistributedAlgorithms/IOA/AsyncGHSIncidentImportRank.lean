import DistributedAlgorithms.IOA.AsyncGHSForwardImportRankWindow
import DistributedAlgorithms.IOA.AsyncGHSCrossedProbeFirstCoreImport
import DistributedAlgorithms.IOA.AsyncGHSIncidentProbeJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The incident Test and the relay both carry the cut's fixed rank
unless the sender actually drops its installed level. At that rank,
an intervening core replacement requires a prior origin exception. -/
theorem incident_preconnection_relay_retains_test_core_or_exception
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e h stage anchor observed core p cutoff}
    (entry : FirstCoreEntryAcrossCut W r e anchor observed core)
    (join : CertifiedOverlapConnect W r (W.reverse e) h)
    (probe : LiveProbeBefore W.toLinks r p cutoff)
    (owner : W.source p = W.target e)
    (advertised : probe.core = some core)
    (afterConnect : join.sendAt < probe.sendAt)
    (beforeRelay : probe.sendAt < stage)
    (beforeCut : stage < h)
    {state input tail}
    (handled : r.events.get? stage = some (.internal (W.target e) (),state))
    (head : (r.stateAt stage (.inl (W.target e))).inbox =
      (input,.initiate entry.level core entry.mode) :: tail)
    (upper : ∀ k ≤ h,
      (r.stateAt k (.inl (W.target e))).level ≤ completedLevels W r k (W.target e))
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (earlier : ∀ k < stage, BoundaryCertificate W r k) :
    (∃ k, join.sendAt ≤ k ∧ k ≤ stage ∧
        (r.stateAt (k+1) (.inl (W.target e))).level < (r.stateAt k (.inl (W.target e))).level) ∨
    (probe.level = join.tag ∧ entry.level = join.tag ∧
      ((r.stateAt stage (.inl (W.target e))).core = some core ∨
        ∃ old, (r.stateAt stage (.inl (W.target e))).core = some old ∧ old ≠ core ∧
          (CoreRankOriginException W r stage old join.tag ∨
            CoreRankOriginException W r stage core join.tag))) := by
  have stagedAfter := afterConnect.trans beforeRelay
  obtain ⟨rank,_,levels | drop⟩ :=
    preconnection_relay_has_constant_rank_or_installed_drop run entry join handled head
      stagedAfter beforeCut upper
  · have physical := sent_test_has_current_metadata run probe.sent
    rw [owner] at physical
    have currentLevel := levels.2 probe.sendAt afterConnect.le (beforeRelay.le.trans (Nat.le_succ _))
    have testCore := physical.2.trans advertised
    refine Or.inr ⟨physical.1.symm.trans currentLevel,levels.1,?_⟩
    by_cases same : (r.stateAt stage (.inl (W.target e))).core = some core
    · exact Or.inl same
    · have present := core_present_persists run beforeRelay.le
        (show (r.stateAt probe.sendAt (.inl (W.target e))).core ≠ none by simp [testCore])
      cases old : (r.stateAt stage (.inl (W.target e))).core with
      | none => exact (present old).elim
      | some previous =>
        have different : previous ≠ core := fun eq => same (old.trans (congrArg some eq))
        refine Or.inr ⟨previous,rfl,different,?_⟩
        exact different_stored_cores_at_one_completed_rank_require_prior_exception run distinct onePort
          le_rfl beforeRelay.le old testCore (levels.2 stage stagedAfter.le (Nat.le_succ _))
          currentLevel different (Reachable.refl _) (rank stage stagedAfter.le beforeCut.le) forest earlier
  · exact Or.inl drop

omit [DecidableEq Node] in
/-- A certified Connect whose service changes completed connectivity
is the actual first completion in its directed orientation. -/
private theorem CertifiedOverlapConnect.first_completion_of_changed_components
    {e h x y} (join : CertifiedOverlapConnect W r e h)
    (separate : ∀ k ≤ h, ¬ (CompletedJoinGraph W r k).Reachable x y)
    (together : (CompletedJoinGraph W r (h+1)).Reachable x y) :
    JoinCompletedAt W.toLinks r e h ∧
      ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
  rcases completed_join_graph_step W (r := r) (n := h) with same | ⟨q,done,fresh,_⟩
  · exact (separate h le_rfl (same ▸ together)).elim
  · obtain ⟨tag,state,tail,event,head,guard⟩ := done
    have action := congrArg Prod.fst (Option.some.inj (event.symm.trans join.service))
    have sameNode := (PointToPoint.Action.internal.inj action).1
    have otherHead := join.head
    rw [← sameNode] at otherHead
    have ports := congrArg Prod.fst (List.cons.inj (head.symm.trans otherHead)).1
    have samePort : q = e := by
      simpa only [W.reverse_reverse] using congrArg W.reverse ports
    subst q
    exact ⟨⟨tag,state,tail,event,head,guard⟩,fresh⟩

/-- The matching-ready failure keeps both exact Test occurrences.
An early incident relay has a physically prior selecting Connect and
Test, with a local level drop, same-core reinstall, or origin exception. -/
theorem matching_ready_probe_failure_has_classified_incident_import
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
                  (W.source e = i → backward.sendAt ≤ h → entry.mode = .settled) ∧
                  ∃ stage < entry.sendAt, ∃ state,
                    r.events.get? stage = some (.internal (W.target e) (),state) ∧
                    (h ≤ stage ∨
                      (stage < h ∧ q = W.reverse e ∧ join.sendAt < stage ∧
                        (W.target e = W.target p →
                          join.sendAt < forward.sendAt ∧ forward.sendAt < stage ∧
                          (h ≤ cutoff → entry.mode = .settled) ∧
                          ((∃ k, join.sendAt ≤ k ∧ k ≤ stage ∧
                              (r.stateAt (k+1) (.inl (W.target e))).level <
                                (r.stateAt k (.inl (W.target e))).level) ∨
                            (forward.level = join.tag ∧ entry.level = join.tag ∧
                              ((r.stateAt stage (.inl (W.target e))).core = some core ∨
                                ∃ old, (r.stateAt stage (.inl (W.target e))).core = some old ∧
                                  old ≠ core ∧ (CoreRankOriginException W r stage old join.tag ∨
                                    CoreRankOriginException W r stage core join.tag)))))))) := by
  obtain ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,
    occurrences,late | early⟩ :=
    matching_ready_probe_failure_has_first_core_import_with_exact_occurrences run distinct onePort
      event head awake ready same counts linked forest earlier failure
  · exact ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,
      occurrences,Or.inl late⟩
  · obtain ⟨testBefore,e,orientation,receiver,sender,name,named,entry,afterJoin,afterCut,settled⟩ := early
    have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
    have fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
      intro edge
      exact separate h le_rfl ((owner ▸ receiver).symm.trans (edge.reachable.trans sender))
    have wire : q = e ∨ q = W.reverse e := by
      rcases orientation with direct | reversed
      · exact Or.inl direct.symm
      · exact Or.inr (by rw [reversed,W.reverse_reverse])
    have linkedAtCut : InitiatesUseCompletedLinks W r h := fun a ah => linked a (ah.trans hn)
    obtain ⟨stage,stageBefore,state,handled,window,ordered⟩ :=
      entry.staging_at_or_after_cut_or_earlier_request run wire join fresh linkedAtCut afterCut
    refine ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,occurrences,
      Or.inr ⟨testBefore,e,orientation,receiver,sender,name,named,entry,afterJoin,afterCut,settled,
        stage,stageBefore,state,handled,?_⟩⟩
    rcases ordered with later | ⟨early,direction,request,input,inputTail,_,atHead,_⟩
    · exact Or.inl later
    · refine Or.inr ⟨early,direction,request,?_⟩
      intro incident
      subst q
      have testOwner : W.source (W.reverse p) = W.target e := (W.source_reverse p).trans incident.symm
      have testFirst := probe_before_preconnection_relay run handled atHead
        (window (stage+1) (Nat.lt_succ_self stage) stageBefore)
        forward.sent testOwner testBefore fresh linkedAtCut
      obtain ⟨done,freshWire⟩ := join.first_completion_of_changed_components separate together
      have sameSource : W.source (W.reverse e) = W.source (W.reverse p) :=
        (W.source_reverse e).trans testOwner.symm
      have lighterWire : W.weight (W.reverse e) < W.weight (W.reverse p) := by
        simpa only [W.toLinks.weight_reverse p] using lighter
      obtain ⟨prior⟩ := lighter_incident_join_after_test_has_earlier_connect run distinct onePort
        forward.sent testBefore sameSource (Or.inl rfl) lighterWire done freshWire
        (forest.anti (branch_graph_mono W run.2 hn.le)) linkedAtCut
        (fun k kh => earlier k (kh.trans hn))
      have connectFirst := (prior.join_send_precedes_probe_selection run join).1.trans prior.probeBeforeSend
      refine ⟨connectFirst,testFirst,?_,?_⟩
      · intro throughCut
        cases md : entry.mode with
        | settled => rfl
        | searching =>
          have live := forward.live stage testFirst.le (early.trans_le throughCut)
          rw [testOwner] at live
          rw [md] at atHead
          have post : r.stateAt (stage+1) = state := by simp only [Path.stateAt,handled]
          have next := post ▸ counts (stage+1) (early.trans hn)
          exact (((searching_initiate_preserves_iff_no_owned_slot W.toLinks run handled atHead
            (counts stage (early.trans hn).le)).1 next) (W.reverse p) testOwner live).elim
      · exact incident_preconnection_relay_retains_test_core_or_exception run distinct onePort entry join
          forward testOwner (core.trans named) connectFirst testFirst early handled atHead
          (fun k kh => (earlier k (kh.trans_lt hn)).upper _)
          (forest.anti (branch_graph_mono W run.2 (early.trans hn).le))
          (fun k ks => earlier k (ks.trans (early.trans hn)))


end DistributedAlgorithms.GHS.Protocol

