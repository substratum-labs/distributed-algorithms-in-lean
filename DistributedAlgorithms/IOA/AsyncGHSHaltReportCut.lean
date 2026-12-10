import DistributedAlgorithms.IOA.AsyncGHSHaltReport
import DistributedAlgorithms.IOA.AsyncGHSReciprocalSearchingReports
import DistributedAlgorithms.IOA.AsyncGHSCoreOverlapJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The two actual parent epochs observed by a physical halt. The
peer epoch ends at its exact FIFO-matched Report send. -/
structure HaltReportTrace (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (i : Node) (h : Nat) where
  parent : Port
  owner : W.source parent = i
  state : Config Node Port
  handler : r.events.get? h = some (.internal i (),state)
  notSearching : (r.stateAt h (.inl i)).phase ≠ .searching
  noCandidate : (r.stateAt h (.inl i)).bestWeight = none
  parentAtHalt : (r.stateAt h (.inl i)).parent = some parent
  localInstall : ParentInstallation W.toLinks r h parent
  sendAt : Nat
  delivery : Nat
  sendState : Config Node Port
  receiveState : Config Node Port
  sent : r.events.get? sendAt = some (.send (W.reverse parent) (.report none),sendState)
  received : r.events.get? delivery = some (.receive (W.reverse parent) (.report none),receiveState)
  sendBeforeDelivery : sendAt < delivery
  beforeHalt : delivery < h
  labeledHead : ∃ labels, inboxOccurrences W.toLinks r i h = (delivery,parent,.report none) :: labels
  ordinal : WireOccurrenceMatch r (W.reverse parent) sendAt delivery
  peerInstall : ParentInstallation W.toLinks r sendAt (W.reverse parent)

theorem physical_halt_has_report_parent_epochs
    (run : r.IsExecution (network W.toLinks))
    {h i}
    (hasPort : W.incident i ≠ [])
    (active : (r.stateAt h (.inl i)).phase ≠ .halted)
    (halts : (r.stateAt (h+1) (.inl i)).phase = .halted) :
    Nonempty (HaltReportTrace W r i h) := by
  obtain ⟨p,d,a,after,rx,tx,labels,rest,ad,dh,service,head,parent,settled,empty,labeled,received,sent,ordinal⟩ :=
    physical_halt_transition_has_parent_infinity_report run hasPort active halts
  have owner := (inbox_packet_has_receive run h (head ▸ List.mem_cons_self ..)).1
  obtain ⟨localEpoch⟩ := latest_parent_has_precise_initiate run
    (show (r.stateAt h (.inl (W.source p))).parent = some p by rwa [owner])
  obtain ⟨peerEpoch⟩ := latest_parent_has_precise_initiate run (sent_report_uses_parent run sent)
  exact ⟨⟨p,owner,after,service,settled,empty,parent,localEpoch,a,d,tx,rx,sent,received,ad,dh,
    ⟨labels,labeled⟩,ordinal,peerEpoch⟩⟩

/-- A halting endpoint in a searching installation epoch sent its own
none-valued Report in that same epoch. An earlier finite candidate
could not disappear before the halt without another installation. -/
theorem HaltReportTrace.searching_epoch_sent_own_infinity_report
    (run : r.IsExecution (network W.toLinks))
    {h i} (trace : HaltReportTrace W r i h)
    (searching : trace.localInstall.mode = .searching) :
    ∃ b < h, trace.localInstall.installation < b ∧ ∃ t,
      r.events.get? b = some (.send trace.parent (.report none),t) ∧
      ReportReturnPath W.toLinks r (W.source trace.parent) b (W.source trace.parent) h := by
  have event : r.events.get? h = some (.internal (W.source trace.parent) (),trace.state) := by
    rw [trace.owner]
    exact trace.handler
  have ready : (r.stateAt h (.inl (W.source trace.parent))).phase ≠ .searching := by
    rw [trace.owner]
    exact trace.notSearching
  obtain ⟨b,bh,after,q,value,t,owner,sent,path⟩ :=
    trace.localInstall.searching_epoch_has_prior_report_at_ready_handler run searching event ready
  have stable := fun j jb jh => trace.localInstall.epoch j (after.trans_le jb) jh
  have oldParent := (metadata_preserved_without_installation run bh.le stable).2.2
  have before := sent_report_uses_parent run sent
  rw [owner] at before
  have parent : (r.stateAt h (.inl (W.source trace.parent))).parent = some trace.parent := by
    rw [trace.owner]
    exact trace.parentAtHalt
  have samePort : q = trace.parent := Option.some.inj (before.symm.trans (oldParent.symm.trans parent))
  subst q
  have kept := local_minimum_persists_without_installation run.2 bh.le stable
  have snapshot := (sent_report_has_ready_minimum run sent).1
  have empty : (r.stateAt h (.inl (W.source trace.parent))).bestWeight = none := by
    rw [trace.owner]
    exact trace.noCandidate
  rw [snapshot,empty] at kept
  have noValue : value = none := by
    cases value with
    | none => rfl
    | some w => simp [candidateWeight] at kept
  exact ⟨b,bh,after,t,by simpa only [noValue] using sent,path⟩

/-- Under two searching epochs, a still-crossing exit that was
already inside the halt's older common cut has a pending Connect.
Both reports advertize no finite candidate, so no accepted weight can
contribute to either of the two relevant physical snapshots. -/
theorem HaltReportTrace.crossing_old_component_exit_is_pending
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h i} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    let anchor := min trace.localInstall.installation trace.peerInstall.installation
    ∀ q, (CompletedJoinGraph W r anchor).Reachable i (W.source q) →
      ¬ (CompletedJoinGraph W r h).Reachable (W.source q) (W.target q) →
      PendingJoin W.toLinks (r.stateAt h) q := by
  dsimp only
  let p := trace.parent
  let anchor := min trace.localInstall.installation trace.peerInstall.installation
  have ah := trace.sendBeforeDelivery.trans trace.beforeHalt
  have linked : InitiatesUseCompletedLinks W r h := fun k kh => (earlier k kh).completedInitiate
  have left : anchor ≤ trace.localInstall.installation := min_le_left ..
  have right : anchor ≤ trace.peerInstall.installation := min_le_right ..
  have parentEdge : (CompletedJoinGraph W r anchor).Adj (W.source p) (W.target p) := by
    rcases le_total trace.localInstall.installation trace.peerInstall.installation with ordered | ordered
    · rw [show anchor = trace.localInstall.installation from min_eq_left ordered]
      exact trace.localInstall.completed_parent_link linked
    · rw [show anchor = trace.peerInstall.installation from min_eq_right ordered]
      have reversed := trace.peerInstall.completed_parent_link (fun k ka => linked k (ka.trans ah))
      simpa only [p,W.toLinks.source_reverse,W.toLinks.target_reverse] using reversed.symm
  obtain ⟨b,bh,leftBefore,t,sent,path⟩ := trace.searching_epoch_sent_own_infinity_report run leftSearching
  have before : anchor ≤ h := left.trans trace.localInstall.installedBeforeObservation.le
  have forestAtAnchor := (forest.anti (branch_graph_mono W run.2 before)).anti
    (completed_join_graph_le_branch W run anchor)
  intro q fromOld crossing
  have atSource : (CompletedJoinGraph W r anchor).Reachable (W.source p) (W.source q) := by
    change (CompletedJoinGraph W r anchor).Reachable (W.source trace.parent) (W.source q)
    rwa [trace.owner]
  rcases completed_parent_cut_sides forestAtAnchor parentEdge atSource with leftSide | rightSide
  all_goals
    have side :
        (((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
          (W.source p) (W.source q) ∧ b ≤ h) ∨
          (((CompletedJoinGraph W r anchor).deleteEdges {s(W.source p,W.target p)}).Reachable
          (W.target p) (W.source q) ∧ trace.sendAt ≤ h) := by
      first | exact Or.inl ⟨leftSide,bh.le⟩ | exact Or.inr ⟨rightSide,ah.le⟩
    rcases reciprocal_searching_reports_cover_common_completed_cut run distinct onePort sent trace.sent
      (trace.localInstall.restrict run bh.le leftBefore) trace.peerInstall leftSearching rightSearching
      left right parentEdge path crossing side forest linked (fun j jh => (earlier j jh).counts)
      (fun actor j jh => (earlier j jh).origins actor) with pending | ⟨j,jh,e,probe,weight,localValue | peerValue⟩
    · exact pending
    · have bound := localValue.minimum_le run
      rw [trace.owner,trace.noCandidate] at bound
      simp [candidateWeight] at bound
    · have bound := peerValue.minimum_le run
      have peerNone := (sent_report_has_ready_minimum run trace.sent).1
      rw [W.source_reverse] at peerNone
      change candidateWeight (r.stateAt trace.sendAt (.inl (W.target trace.parent))).bestWeight ≤ _ at bound
      rw [peerNone] at bound
      simp [candidateWeight] at bound

/-- A halt with two searching parent epochs in an incomplete network
exhibits a concrete lightest exit. That exit either still has a
pending request or its source entered the halted component through
a later completed Connect outside the two Reports' common anchor. -/
theorem HaltReportTrace.incomplete_has_pending_or_late_attached_exit
    (run : r.IsExecution (network W.toLinks))
    (networkConnected : W.graph.Connected)
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {h i} (trace : HaltReportTrace W r i h)
    (leftSearching : trace.localInstall.mode = .searching)
    (rightSearching : trace.peerInstall.mode = .searching)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ k < h, BoundaryCertificate W r k)
    (incomplete : ¬ (CompletedJoinGraph W r h).Preconnected) :
    let anchor := min trace.localInstall.installation trace.peerInstall.installation
    ∃ q, MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h) (W.source q) (W.target q) ∧
      (CompletedJoinGraph W r h).Reachable i (W.source q) ∧
      (PendingJoin W.toLinks (r.stateAt h) q ∨
        ∃ j e, anchor ≤ j ∧ j < h ∧ JoinCompletedAt W.toLinks r e j ∧
          ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e) ∧
          (∀ k ≤ j, ¬ (CompletedJoinGraph W r k).Reachable i (W.source q)) ∧
          ((CompletedJoinGraph W r j).Reachable i (W.source e) ∧
            (CompletedJoinGraph W r j).Reachable (W.target e) (W.source q) ∨
           (CompletedJoinGraph W r j).Reachable i (W.target e) ∧
            (CompletedJoinGraph W r j).Reachable (W.source e) (W.source q))) := by
  classical
  dsimp only
  let H := CompletedJoinGraph W r h
  let cut := {x | H.Reachable i x}
  let anchor := min trace.localInstall.installation trace.peerInstall.installation
  have outside : ∃ x, ¬ H.Reachable i x := by
    by_contra! every
    exact incomplete (fun a b => (every a).symm.trans (every b))
  obtain ⟨x,notReached⟩ := outside
  obtain ⟨u,v,inside,outside,adj,minimum⟩ := GHS.exists_lightest_outgoing networkConnected W.edgeWeight cut
    (show i ∈ cut from Reachable.refl _) notReached
  obtain ⟨q,source,target⟩ := (W.adjacent_iff u v).mp adj
  have insideQ : H.Reachable i (W.source q) := by rwa [source]
  have outsideQ : ¬ H.Reachable i (W.target q) := by rwa [target]
  have across : ¬ H.Reachable (W.source q) (W.target q) :=
    fun path => outsideQ (insideQ.trans path)
  have minExit : MinimumFragmentExit W.graph W.edgeWeight H (W.source q) (W.target q) := by
    refine ⟨by rwa [source,target],across,?_⟩
    intro a b aInside bOutside edge
    rw [source,target]
    exact minimum a b (insideQ.trans aInside) (fun reaches => bOutside (insideQ.symm.trans reaches)) edge
  refine ⟨q,minExit,insideQ,?_⟩
  by_cases present : (CompletedJoinGraph W r anchor).Reachable i (W.source q)
  · exact Or.inl (trace.crossing_old_component_exit_is_pending run distinct onePort
      leftSearching rightSearching forest earlier q present across)
  · right
    let reached (k : Nat) := (CompletedJoinGraph W r k).Reachable i (W.source q)
    have existsReach : ∃ k, reached k := ⟨h,insideQ⟩
    have earliest := Nat.find_spec existsReach
    have byHalt := Nat.find_min' existsReach (show reached h from insideQ)
    have afterAnchor : anchor < Nat.find existsReach := by
      by_contra! earlier
      exact present (earliest.mono (completed_join_graph_mono W earlier))
    obtain ⟨j,succ⟩ := Nat.exists_eq_succ_of_ne_zero
      (Nat.ne_of_gt ((Nat.zero_le anchor).trans_lt afterAnchor))
    rw [succ] at earliest byHalt afterAnchor
    have absent k (kj : k ≤ j) : ¬ reached k :=
      Nat.find_min existsReach (succ.symm ▸ (kj.trans_lt (Nat.lt_succ_self j)))
    change (CompletedJoinGraph W r (j+1)).Reachable i (W.source q) at earliest
    have disconnected : ¬ (CompletedJoinGraph W r j).Reachable i (W.source q) := absent j le_rfl
    rcases completed_join_graph_step W (r := r) (n := j) with unchanged | ⟨e,completed,fresh,step⟩
    · rw [unchanged] at earliest
      exact (disconnected earliest).elim
    · rw [step] at earliest
      have crossing := across_single_edge earliest disconnected
      exact ⟨j,e,Nat.le_of_lt_succ afterAnchor,Nat.lt_of_succ_le byHalt,completed,fresh,absent,crossing⟩


end DistributedAlgorithms.GHS.Protocol

