import DistributedAlgorithms.IOA.AsyncGHSFirstCoreImportOrigin

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem service_outbox_empty (run : r.IsExecution (network W.toLinks))
    {j i t} (event : r.events.get? j = some (.internal i (),t)) :
    (r.stateAt j (.inl i)).outbox = [] := by
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := (run.2 j _ t event).2 (.inl i)
  have actual : localStep W.toLinks i (r.stateAt j (.inl i))
      (.internal i ()) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  exact actual.2.2.2.2.1

/-- A preconnection import handler has already sent a Connect on its
outgoing wire. If the first completion happened on that wire, this is
the exact Connect that completed. A first completion at the import
sender cannot occur while the import waits in that sender's outbox. -/
theorem FirstCoreEntryAcrossCut.staging_at_or_after_cut_or_earlier_request
    (run : r.IsExecution (network W.toLinks))
    {e q h anchor observed core} (entry : FirstCoreEntryAcrossCut W r e anchor observed core)
    (orientation : q = e ∨ q = W.reverse e)
    (join : CertifiedOverlapConnect W r q h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e))
    (linked : InitiatesUseCompletedLinks W r h)
    (after : h < entry.sendAt) :
    ∃ stage < entry.sendAt, ∃ state,
      r.events.get? stage = some (.internal (W.target e) (),state) ∧
      (∀ k, stage < k → k ≤ entry.sendAt →
        (W.reverse e,.initiate entry.level core entry.mode) ∈ (r.stateAt k (.inl (W.target e))).outbox) ∧
      (h ≤ stage ∨ (stage < h ∧ q = W.reverse e ∧ join.sendAt < stage ∧
        ∃ input tail, input ≠ W.reverse e ∧
          (r.stateAt stage (.inl (W.target e))).inbox =
            (input,.initiate entry.level core entry.mode) :: tail ∧
          ∃ a d, a < d ∧ d < stage ∧ ∃ u v,
            r.events.get? a = some (.send (W.reverse input) (.initiate entry.level core entry.mode),u) ∧
            r.events.get? d = some (.receive (W.reverse input) (.initiate entry.level core entry.mode),v) ∧
            WireOccurrenceMatch r (W.reverse input) a d ∧
            (CompletedJoinGraph W r stage).Adj (W.source input) (W.target input))) := by
  obtain ⟨stage,before,state,event,window,cause⟩ :=
    sent_initiate_handler_cases_with_branch run entry.sent
  rw [W.source_reverse] at event window cause
  refine ⟨stage,before,state,event,window,?_⟩
  by_cases early : stage < h
  · have direction : q = W.reverse e := by
      rcases orientation with rfl | reversed
      · have empty := service_outbox_empty run join.service
        exact (List.not_mem_nil (empty ▸ window h early after.le)).elim
      · exact reversed
    refine Or.inr ⟨early,direction,?_⟩
    rcases cause with ⟨_,marked,input,tail,other,head⟩ | ⟨tag,tail,head,complete,_⟩
    · obtain ⟨b,bs,packet,u,control,sent⟩ := forward_initiate_has_earlier_control run event marked
      have bh := bs.trans early
      cases packet with
      | connect tag =>
        have sameWire : r.events.get? b = some (.send q (.connect tag),u) := by
          simpa only [← direction] using sent
        obtain ⟨d,ds,_,v,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
        obtain ⟨a,ad,w,incoming,ordinal⟩ := receive_has_wire_occurrence run received
        have edge := completed_join_graph_mono W (ad.trans ds).le
          (linked a (ad.trans (ds.trans early)) (W.reverse input) entry.level core entry.mode w incoming)
        rw [W.source_reverse,W.target_reverse] at edge
        exact ⟨(connect_send_index_unique run join.sent sameWire) ▸ bs,input,tail,other,head,
          a,d,ad,ds,w,v,incoming,received,ordinal,edge.symm⟩
      | initiate l f m =>
        have edge := completed_join_graph_mono W bh.le (linked b bh (W.reverse e) l f m u sent)
        rw [W.source_reverse,W.target_reverse] at edge
        exact (fresh edge.symm).elim
      | test | accept | reject | report | changeRoot => exact (False.elim control)
    · exact (fresh (Or.inl ⟨e,rfl,rfl,stage,early,tag,state,tail,event,head,complete⟩)).elim
  · exact Or.inl (Nat.le_of_not_gt early)

/-- The physical core import in the actual crossed-probe failure has
an ordered staging event. A preconnection relay at the Test sender
must retain settled mode while that exact sender’s probe is live. -/
theorem matching_ready_probe_failure_has_ordered_core_import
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
                  (W.source e = i → backward.sendAt ≤ h → entry.mode = .settled) ∧
                  ∃ stage < entry.sendAt, ∃ state,
                    r.events.get? stage = some (.internal (W.target e) (),state) ∧
                    (h ≤ stage ∨ (stage < h ∧ q = W.reverse e ∧ join.sendAt < stage)) ∧
                    (W.target e = W.target p → stage < h → forward.sendAt ≤ stage → stage < cutoff →
                      entry.mode = .settled)) := by
  obtain ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,late | early⟩ :=
    matching_ready_probe_failure_has_first_core_import_or_early_connection run distinct onePort
      event head awake ready same counts linked forest earlier failure
  · exact ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,Or.inl late⟩
  · obtain ⟨testBefore,e,orientation,receiver,sender,name,named,entry,afterJoin,afterCut,settled⟩ := early
    have owner := (inbox_packet_has_receive run n (head ▸ List.mem_cons_self ..)).1
    have fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
      intro edge
      exact separate h le_rfl ((owner ▸ receiver).symm.trans (edge.reachable.trans sender))
    have wire : q = e ∨ q = W.reverse e := by
      rcases orientation with direct | reversed
      · exact Or.inl direct.symm
      · exact Or.inr (by rw [reversed,W.reverse_reverse])
    obtain ⟨stage,stageBefore,state,handled,_,ordered⟩ :=
      entry.staging_at_or_after_cut_or_earlier_request run wire join fresh
        (fun a ah => linked a (ah.trans hn)) afterCut
    have timing : h ≤ stage ∨ (stage < h ∧ q = W.reverse e ∧ join.sendAt < stage) := by
      rcases ordered with later | ⟨earlier,reverse,request,_⟩
      · exact Or.inl later
      · exact Or.inr ⟨earlier,reverse,request⟩
    refine ⟨h,hn,q,lighter,separate,together,join,cutoff,cn,forward,backward,level,core,
      Or.inr ⟨testBefore,e,orientation,receiver,sender,name,named,entry,afterJoin,afterCut,settled,
        stage,stageBefore,state,handled,timing,?_⟩⟩
    intro atProbe beforeCut fromTest untilCutoff
    rcases ordered with later | ⟨early,_,_,input,tail,_,atHead,_⟩
    · exact (Nat.not_lt_of_ge later beforeCut).elim
    · by_contra different
      have mode : entry.mode = .searching := by
        cases modeEq : entry.mode with
        | settled => exact (different modeEq).elim
        | searching => rfl
      rw [mode] at atHead
      have live := forward.live stage fromTest untilCutoff
      have location : W.source (W.reverse p) = W.target e := (W.source_reverse p).trans atProbe.symm
      rw [location] at live
      have post : r.stateAt (stage+1) = state := by simp only [Path.stateAt,handled]
      have next := post ▸ counts (stage+1) (untilCutoff.trans cn)
      exact ((searching_initiate_preserves_iff_no_owned_slot W.toLinks run handled atHead
        (counts stage (untilCutoff.trans cn).le)).1 next) (W.reverse p) location live


end DistributedAlgorithms.GHS.Protocol

