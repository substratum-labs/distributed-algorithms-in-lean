import DistributedAlgorithms.IOA.AsyncGHSQuietMinimumCut

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

section Fair

variable [Countable Node] [Countable Port]

/-- The quiet-search obstruction only needs a minimum-level
component with a searching node. Searching outside this component
plays no part in the forest argument. -/
theorem quiet_minimum_component_search_requires_epoch_obstruction
    [Finite Node] [Finite Port]
    (fair : r.IsFairExecution (tasks W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n root}
    (noReceive : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.receive e m,t))
    (noSend : ∀ j ≥ n, ∀ e m t, r.events.get? j ≠ some (.send e m,t))
    (live : ∀ j, ∀ i, (r.stateAt j (.inl i)).stopped = false)
    (certified : ∀ k ≤ n, BoundaryCertificate W r k)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (noDrop : ∀ i, ¬ LevelDropsBetween r i 0 n)
    (aligned : ∀ i, (r.stateAt n (.inl i)).level = completedLevels W r n i)
    (deferred : ∀ i q m, (q,m) ∈ (r.stateAt n (.inl i)).inbox →
      DeferredAt (W.incident i) W.weight (r.stateAt n (.inl i)) q m)
    (minimum : ∀ i, (r.stateAt n (.inl root)).level ≤ (r.stateAt n (.inl i)).level)
    (hasSearcher : ∃ i, (CompletedJoinGraph W r n).Reachable root i ∧
      (r.stateAt n (.inl i)).phase = .searching) :
    ∃ p a d j l f t v labels,
      (CompletedJoinGraph W r n).Reachable root (W.source p) ∧
      (CompletedJoinGraph W r n).Reachable root (W.target p) ∧
      (r.stateAt n (.inl (W.source p))).phase = .searching ∧ a < d ∧ d < j ∧ j < n ∧
      r.events.get? a = some (.send p (.initiate l f .searching),t) ∧
      WireOccurrenceMatch r p a d ∧
      r.events.get? j = some (.internal (W.target p) (),v) ∧
      inboxOccurrences W.toLinks r (W.target p) j =
        (d,W.reverse p,.initiate l f .searching) :: labels ∧
      (∀ h < n, ∀ (debit : ReportDebitOccurrence W.toLinks r (W.source p) h)
        (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a) ∧
      ((r.stateAt a (.inl (W.source p))).parent = some p ∨
        (∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r (W.source p) h q) ∨
        (∃ h, j < h ∧ h < n ∧ ∃ q, InstallsOn r (W.target p) h q)) := by
  classical
  let H := CompletedJoinGraph W r n
  let view : Config Node Port := fun x =>
    match x with
    | .inl i => {r.stateAt n (.inl i) with
        phase := if H.Reachable root i then (r.stateAt n (.inl i)).phase else .settled}
    | .inr p => r.stateAt n (.inr p)
  have sameGraph : BranchGraph W view = BranchGraph W (r.stateAt n) := rfl
  have phaseIff (i) : (view (.inl i)).phase = .searching ↔
      H.Reachable root i ∧ (r.stateAt n (.inl i)).phase = .searching := by
    change (if H.Reachable root i then (r.stateAt n (.inl i)).phase else Phase.settled) =
      .searching ↔ _
    by_cases reaches : H.Reachable root i <;> simp [reaches]
  obtain ⟨i,phaseAtI,noChild⟩ := branch_forest_has_searching_node_without_searching_child W view
    (sameGraph.symm ▸ forest) onePort
    (let ⟨x,reaches,searching⟩ := hasSearcher; ⟨x,(phaseIff x).mpr ⟨reaches,searching⟩⟩)
  obtain ⟨inComponent,searching⟩ := (phaseIff i).mp phaseAtI
  have rankMin x : (r.stateAt n (.inl i)).level ≤ (r.stateAt n (.inl x)).level := by
    have same := (aligned root).trans ((completedLevels_eq_of_reachable W inComponent).trans (aligned i).symm)
    exact same.symm.trans_le (minimum x)
  obtain ⟨a,_,request,unanswered⟩ := quiet_minimum_searcher_has_undebited_request fair distinct
    noReceive noSend (fun j _ => live j) certified noDrop aligned deferred rankMin searching
  obtain ⟨p,l,f,t,sent,owner,d,ad,_,_,ordinal,j,dj,jn,v,labels,installed,head⟩ :=
    quiet_counted_search_has_exact_installation fair request noReceive (fun p _ => deferred (W.target p))
  change W.source p = i at owner
  have sourceAttached : H.Reachable root (W.source p) := by rwa [owner]
  have before := (ad.trans dj).trans jn
  have earlierLink := (certified a before.le).completedInitiate p l f .searching t sent
  have completedEdge := completed_join_graph_mono W before.le earlierLink
  have targetAttached := sourceAttached.trans completedEdge.reachable
  have uncharged : ∀ h < n, ∀ (debit : ReportDebitOccurrence W.toLinks r (W.source p) h)
      (epoch : DebitRequestEpoch debit), epoch.requestSend ≠ a := by
    rw [owner]
    exact unanswered
  have searchingSender : (r.stateAt n (.inl (W.source p))).phase = .searching := by rwa [owner]
  refine ⟨p,a,d,j,l,f,t,v,labels,sourceAttached,targetAttached,searchingSender,ad,dj,jn,sent,
    ordinal,installed,head,uncharged,?_⟩
  by_cases parent : (r.stateAt a (.inl (W.source p))).parent = some p
  · exact Or.inl parent
  have installs {x a} (notSteady : ¬ NoInstallation r x a n) :
      ∃ h, a ≤ h ∧ h < n ∧ ∃ q, InstallsOn r x h q := by
    by_contra! absent
    exact notSteady (fun h after prior t q l f mode tail event inbox =>
      absent h after prior q ⟨t,l,f,mode,tail,event,inbox⟩)
  by_cases sourceSteady : NoInstallation r (W.source p) a n
  swap
  · exact Or.inr (Or.inl (installs sourceSteady))
  by_cases targetSteady : NoInstallation r (W.target p) (j+1) n
  swap
  · exact Or.inr (Or.inr (installs targetSteady))
  have childSearching := undebited_quiet_stable_search_has_searching_peer fair sent ordinal
    installed head (ad.trans dj) jn targetSteady sourceSteady parent uncharged noReceive noSend
    (fun k _ => live k (W.target p)) (deferred (W.source p))
  have raw := inbox_occurrences_erase W.toLinks fair.1 (W.target p) j
  rw [head,List.map_cons] at raw
  have childInstalled : InstallsOn r (W.target p) j (W.reverse p) :=
    ⟨v,l,f,.searching,_,installed,raw.symm⟩
  have childParent := (metadata_preserved_without_installation fair.1 jn
    (i := W.target p) targetSteady).2.2.trans (childInstalled.parent_at_next fair.1)
  have sourceNonparent : (r.stateAt n (.inl (W.source p))).parent ≠ some p := by
    rw [(metadata_preserved_without_installation fair.1 before.le
      (i := W.source p) sourceSteady).2.2]
    exact parent
  have onBranch := completed_join_graph_le_branch W fair.1 n completedEdge
  have newChild : (view (.inl (W.target p))).phase = .searching :=
    (phaseIff _).mpr ⟨targetAttached,childSearching⟩
  have branchAtI : (BranchGraph W view).Adj i (W.target p) := by
    rwa [sameGraph,← owner]
  exact (noChild ⟨p,owner,branchAtI,newChild,childParent,owner ▸ sourceNonparent⟩).elim

end Fair


end DistributedAlgorithms.GHS.Protocol

