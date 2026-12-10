import DistributedAlgorithms.IOA.AsyncGHSAtomicRequestIdentity
import DistributedAlgorithms.IOA.AsyncGHSSuccessorParentChronology

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A Report lacking a counted origin points to the exact retained
posting of its answering installation. The posting is uncredited
because it is settled or advertises the successor of its sender's
level, measured at the actual staging handler. -/
theorem DebitRequestEpoch.uncounted_has_exact_uncredited_stage {i n}
    {debit : ReportDebitOccurrence G r i n} (epoch : DebitRequestEpoch debit)
    (run : r.IsExecution (network G))
    (missing : ¬ Nonempty (CountedDebitOrigin G r i n)) :
    ∃ stage : AtomicInitiateStage G r debit.port epoch.level epoch.core epoch.mode epoch.requestSend,
      let q := projectAtomic G r
      let entry := (debit.port,Packet.initiate epoch.level epoch.core epoch.mode)
      let stageLevel := ((q.stateAt (stage.atomicIndex+1)).localState i).level
      entry ∈ atomicHandlerBatch G q i stage.atomicIndex ∧
        childSearchAt stageLevel entry = false ∧
        (epoch.mode = .settled ∨ epoch.mode = .searching ∧ epoch.level = stageLevel + 1) := by
  have entry : (debit.deliveredAt,debit.port,.report debit.value) ∈ inboxOccurrences G r i n :=
    debit.head ▸ List.mem_cons_self ..
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G entry
  have source : G.source debit.port = i := (G.target_reverse _).symm.trans owner
  obtain ⟨stage,posted⟩ := physical_initiate_has_atomic_stage run epoch.sendEvent
  have projected := (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).2
    ⟨stage.physicalIndex,stage.post,stage.handled,rfl,rfl,rfl⟩
  have after : (projectAtomic G r).stateAt (stage.atomicIndex+1) = atomicHandlerView G stage.post := by
    simp only [projectAtomic,Path.stateAt, show
      (r.project (atomicHandlerNetwork G) (atomicHandlerView G)).events.get? stage.atomicIndex =
        some (.internal (G.source debit.port) (),atomicHandlerView G stage.post) from projected]
  refine ⟨stage,?_,?_⟩
  · simpa only [source] using posted
  · rw [after]
    change childSearchAt (stage.post (.inl i)).level
      (debit.port,Packet.initiate epoch.level epoch.core epoch.mode) = false ∧ _
    by_cases settled : epoch.mode = .settled
    · exact ⟨by simp only [childSearchAt,settled],Or.inl settled⟩
    · have searching : epoch.mode = .searching := by
        cases shape : epoch.mode
        · rfl
        · exact (settled shape).elim
      have sent := epoch.sendEvent
      rw [searching] at sent
      rcases sent_initiate_has_sender_level_or_successor run sent with same | successor
      · have counted : CountedSearchSend (G := G) r i epoch.requestSend :=
          ⟨_,_,_,_,sent,source,same.trans
            (congrArg (fun x => (r.stateAt epoch.requestSend (.inl x)).level) source)⟩
        have before := epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
          (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService)))
        exact (missing ⟨⟨debit,epoch,counted,before⟩⟩).elim
      · have stable := stage.stableLevel _ stage.before le_rfl
        have stageTag : epoch.level = (stage.post (.inl i)).level + 1 := by
          calc
            _ = (r.stateAt epoch.requestSend (.inl (G.source debit.port))).level + 1 := successor
            _ = (stage.post (.inl (G.source debit.port))).level + 1 := congrArg (·+1) stable
            _ = (stage.post (.inl i)).level + 1 := congrArg (fun x => (stage.post (.inl x)).level + 1) source
        refine ⟨?_,Or.inr ⟨searching,stageTag⟩⟩
        simp [childSearchAt,searching,stageTag]

/-- Without prior level drops, a successor Report debit with an
earlier replacement parent must have switched to a different core
name. The replacement after the request retains its strict order. -/
theorem ReportDebitOccurrence.successor_replacement_changes_core_or_is_late
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n i} (debit : ReportDebitOccurrence W.toLinks r i n) (epoch : DebitRequestEpoch debit)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (noDrop : ∀ h < n, ∀ v, (r.stateAt h (.inl v)).level ≤ (r.stateAt (h+1) (.inl v)).level)
    (successor : epoch.level = (r.stateAt epoch.requestSend (.inl (W.source debit.port))).level + 1) :
    let cut := (CompletedJoinGraph W r n).deleteEdges {s(W.source debit.port,W.target debit.port)}
    ∃ a < epoch.requestSend, CoreAnnouncementAt W.toLinks r debit.port a epoch.level ∧
      ∃ q, W.source q = i ∧ q ≠ debit.port ∧
        ∃ replacement : ParentInstallation W.toLinks r n q,
          cut.Adj i (W.target q) ∧ ¬ cut.Reachable (W.target debit.port) (W.target q) ∧
          ((replacement.installation < a ∧ replacement.core ≠ W.weight debit.port) ∨
            epoch.requestSend < replacement.installation) := by
  obtain ⟨a,asend,announcement,b,bi,l,f,mode,v,sent,
    d,j,t,tail,bd,dd,dj,event,head,q,owner,different,replacement,ordered,timing,adj,apart⟩ :=
    debit.successor_debit_has_parent_cut_and_chronology W run distinct onePort epoch forest good successor
  refine ⟨a,asend,announcement,q,owner,different,replacement,adj,apart,?_⟩
  rcases timing with ⟨early,level⟩ | late
  · left
    refine ⟨early,?_⟩
    intro sameCore
    have before := asend.trans (epoch.beforeDelivery.trans (epoch.beforeInstallation.trans
      (epoch.beforeReport.trans (debit.sendBeforeDelivery.trans debit.deliveryBeforeService))))
    have lower : (r.stateAt n (.inl (W.source q))).level < epoch.level := by
      calc
        _ = (r.stateAt n (.inl i)).level := congrArg (fun x => (r.stateAt n (.inl x)).level) owner
        _ < epoch.level := by omega
    obtain ⟨h,ha,node,drop⟩ :=
      earlier_replacement_shares_lower_core_only_after_level_drop W run distinct onePort
        announcement replacement early before sameCore lower forest good
    exact (Nat.not_lt_of_ge (noDrop h (ha.trans before) node)) drop
  · exact Or.inr late


end DistributedAlgorithms.GHS.Protocol

