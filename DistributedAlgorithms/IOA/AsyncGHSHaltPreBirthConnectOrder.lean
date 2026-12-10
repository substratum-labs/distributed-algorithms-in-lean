import DistributedAlgorithms.IOA.AsyncGHSHaltPostBirthRelay
import DistributedAlgorithms.IOA.AsyncGHSBranchTraffic

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- A pre-birth forwarding handler at `i` that relays onto `trace.parent`
requires `trace.parent` to be marked `Branch` already, which under
completed-link certification and freshness of the core birth forces an
actual earlier physical `Connect` send on `trace.parent` strictly before
the relay handler, advertising `i`'s installed level at that send. -/
theorem HaltReportTrace.prebirth_branch_handler_has_earlier_connect_send
    (run : r.IsExecution (network W.toLinks))
    {i h birth k u} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (kBeforeBirth : k < birth)
    (birthBeforeH : birth < h)
    (event : r.events.get? k = some (.internal i (),u))
    (branch : (r.stateAt k (.inl i)).status trace.parent = .branch)
    (linked : InitiatesUseCompletedLinks W r h) :
    ∃ c < k, ∃ cLevel v,
      r.events.get? c = some (.send trace.parent (.connect cLevel),v) ∧
      cLevel = (r.stateAt c (.inl i)).level := by
  obtain ⟨c,ck,packet,v,ctrl,sent⟩ := forward_initiate_has_earlier_control run event branch
  cases packet with
  | connect cLevel =>
      have adv := sent_connect_advertises_level run sent
      rw [trace.owner] at adv
      exact ⟨c,ck,cLevel,v,sent,adv⟩
  | initiate l f m =>
      have ch : c < h := ck.trans (kBeforeBirth.trans birthBeforeH)
      have completed := linked c ch trace.parent l f m v sent
      exact (origin.fresh (completed_join_graph_mono W (ck.trans kBeforeBirth).le completed)).elim
  | test _ _ => cases ctrl
  | accept => cases ctrl
  | reject => cases ctrl
  | report _ => cases ctrl
  | changeRoot => cases ctrl

/-- In the forward fresh-birth case, every lagged-peer history reduces
to a level drop before halt, a core-origin exception, a post-birth relay
whose neighbor already lagged or sent strictly before birth from the
halted endpoint's side, or a pre-birth relay occurring strictly after
the halted endpoint's own physical `Connect` send on `trace.parent` and
naming an older logical core strictly on the halted endpoint's side of
the birth cut. -/
theorem HaltReportTrace.fresh_birth_lagged_peer_source_side_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i h birth} (trace : HaltReportTrace W r i h)
    (origin : CompletedRankOrigin W r trace.parent birth (r.stateAt h (.inl i)).level)
    (announcement : CoreAnnouncementAt W.toLinks r (W.reverse trace.parent) birth
      (r.stateAt h (.inl i)).level)
    (successor : (r.stateAt h (.inl i)).level =
      (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level + 1)
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (earlier : ∀ m < h, BoundaryCertificate W r m) :
    (∃ d < h, ∃ x, (r.stateAt (d+1) (.inl x)).level < (r.stateAt d (.inl x)).level) ∨
    (∃ k < trace.peerInstall.sentAt,
      CoreRankOriginException W r (k+1) trace.peerInstall.core
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level) ∨
    (∃ k, birth < k ∧ k < trace.peerInstall.sentAt ∧ ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      ∃ s d, s < d ∧ d < k ∧ ∃ v w labels,
        inboxOccurrences W.toLinks r i k =
          (d,q,.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode) :: labels ∧
        r.events.get? s = some (.send (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),v) ∧
        r.events.get? d = some (.receive (W.reverse q)
          (.initiate (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
            trace.peerInstall.core trace.peerInstall.mode),w) ∧
        WireOccurrenceMatch r (W.reverse q) s d ∧
        (((r.stateAt trace.sendAt (.inl (W.target trace.parent))).level <
            completedLevels W r s (W.target q) ∧
          (r.stateAt s (.inl (W.target q))).level <
            completedLevels W r s (W.target q)) ∨
          (s < birth ∧
            (CompletedJoinGraph W r birth).Reachable i (W.target q) ∧
            ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target q)))) ∨
    (∃ k < birth, ∃ q u tail, q ≠ trace.parent ∧
      r.events.get? k = some (.internal i (),u) ∧
      (r.stateAt k (.inl i)).inbox = (q,.initiate
        (r.stateAt trace.sendAt (.inl (W.target trace.parent))).level
        trace.peerInstall.core trace.peerInstall.mode) :: tail ∧
      (∃ c < k, ∃ cLevel v,
        r.events.get? c = some (.send trace.parent (.connect cLevel),v) ∧
        cLevel = (r.stateAt c (.inl i)).level) ∧
      ∃ core oldBirth, LogicalParticipationCore W r k i core oldBirth ∧
        W.weight core = trace.peerInstall.core ∧
        W.weight core ≠ W.weight trace.parent ∧
        (CompletedJoinGraph W r birth).Reachable i (W.source core) ∧
        (CompletedJoinGraph W r birth).Reachable i (W.target core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.source core) ∧
        ¬ (CompletedJoinGraph W r birth).Reachable (W.target trace.parent) (W.target core)) := by
  let p := trace.parent
  let lo := (r.stateAt trace.sendAt (.inl (W.target p))).level
  have linked : InitiatesUseCompletedLinks W r h := fun m mh => (earlier m mh).completedInitiate
  have birthBeforeSend := trace.fresh_core_precedes_peer_installation_send origin linked
  have sendH := trace.peerInstall.sendBeforeInstallation.trans
    (trace.peerInstall.installedBeforeObservation.trans (trace.sendBeforeDelivery.trans trace.beforeHalt))
  have birthBeforeH : birth < h := birthBeforeSend.trans sendH
  have peerSent : r.events.get? trace.peerInstall.sentAt =
      some (.send p (.initiate lo trace.peerInstall.core trace.peerInstall.mode),
        trace.peerInstall.sentState) := by
    have payload := trace.peerInstall.sent
    change r.events.get? trace.peerInstall.sentAt =
      some (.send (W.reverse (W.reverse p)) (.initiate
        (r.stateAt trace.sendAt (.inl (W.source (W.reverse p)))).level
        trace.peerInstall.core trace.peerInstall.mode),trace.peerInstall.sentState) at payload
    rw [W.toLinks.reverse_reverse,W.source_reverse] at payload
    exact payload
  obtain ⟨k,kBeforeSend,u,kEvent,kQueued,forward | ⟨cConn,tail,kHead,done,absorbs | higher⟩⟩ :=
    sent_initiate_handler_cases_with_branch run peerSent
  · obtain ⟨_,branchAtK,q,tail,otherPort,kHead⟩ := forward
    rw [trace.owner] at kEvent branchAtK kHead
    rcases lt_trichotomy k birth with kBeforeBirth | rfl | birthBeforeK
    · have conn := trace.prebirth_branch_handler_has_earlier_connect_send run origin
        kBeforeBirth birthBeforeH kEvent branchAtK linked
      rcases trace.prebirth_peer_relay_names_older_core_or_exception run distinct onePort
          origin birthBeforeH successor kBeforeBirth kEvent kHead forest earlier with
        ⟨core,oldBirth,logical,coreEq,coreNe⟩ | exc
      · have forestBirth : (BranchGraph W (r.stateAt birth)).IsAcyclic :=
          forest.anti (branch_graph_mono W run.2 birthBeforeH.le)
        have logicalSource : LogicalParticipationCore W r k (W.source trace.parent) core oldBirth := by
          rw [trace.owner]
          exact logical
        have side := origin.prebirth_core_stays_on_source_side run logicalSource kBeforeBirth forestBirth
        rw [trace.owner] at side
        exact Or.inr (Or.inr (Or.inr
          ⟨k,kBeforeBirth,q,u,tail,otherPort,kEvent,kHead,conn,
            core,oldBirth,logical,coreEq,coreNe,side.1,side.2.1,side.2.2.1,side.2.2.2⟩))
      · exact Or.inr (Or.inl ⟨k,kBeforeSend,exc⟩)
    · obtain ⟨_,_,_,cEvent,_,_⟩ := origin.completed
      have eqAct := Option.some.inj (kEvent.symm.trans cEvent)
      have eqNode : i = W.target trace.parent := PointToPoint.Action.internal.inj (congrArg Prod.fst eqAct) |>.1
      have adjacent := (W.adjacent_iff (W.source trace.parent) (W.target trace.parent)).mpr
        ⟨trace.parent,rfl,rfl⟩
      exact (adjacent.ne (trace.owner.trans eqNode)).elim
    · have post := trace.postbirth_peer_relay_has_sender_lag_or_prebirth_send run origin
        successor birthBeforeK kBeforeSend kHead forest earlier
      exact Or.inr (Or.inr (Or.inl ⟨k,birthBeforeK,kBeforeSend,q,u,tail,otherPort,kEvent,kHead,post⟩))
  · have completion : JoinCompletedAt W.toLinks r (W.reverse p) k :=
      ⟨cConn,by simpa only [W.toLinks.target_reverse,W.toLinks.reverse_reverse] using
        (show ConnectCompletedAt W.toLinks r (W.source p) p cConn k from ⟨u,tail,kEvent,kHead,done⟩)⟩
    have after : birth < k := by
      rcases lt_trichotomy k birth with before | same | after
      · exact (origin.fresh (Or.inr ⟨W.reverse p,W.source_reverse p,W.target_reverse p,k,before,completion⟩)).elim
      · have reversed : W.reverse p = p := completed_join_event_unique (same ▸ completion) origin.completed
        have adjacent := (W.adjacent_iff (W.source p) (W.target p)).mpr ⟨p,rfl,rfl⟩
        exact (adjacent.ne (((congrArg W.source reversed).symm).trans (W.source_reverse p))).elim
      · exact after
    obtain ⟨d,dk,_,v,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run kHead
    obtain ⟨a,ad,w,connect,_⟩ := receive_has_wire_occurrence run received
    have kh := kBeforeSend.trans sendH
    obtain ⟨_,_,_,logicalTag⟩ := reciprocal_send_tag_at_first_completion run distinct onePort
      connect (ad.trans dk) origin.completed after origin.fresh
      (forest.anti (branch_graph_mono W run.2 kh.le)) (fun rj hj => earlier rj (hj.trans kh))
    have oldTag : cConn = lo := by
      have newRank := origin.successor.trans (congrArg (· + 1) origin.equalBelow)
      rw [logicalTag] at newRank
      exact Nat.succ.inj (newRank.symm.trans successor)
    let rest := {r.stateAt k (.inl (W.source p)) with inbox := tail}
    have sameWake := wake_keeps_level_of_sleep_zero (ports := W.incident (W.source p)) (w := W.weight)
      (s := rest) (fun sleep => coreless_level_invariant.stateAt run k _
        (sleeping_core_invariant.stateAt run k _ sleep))
    have stable : NoInstallation r (W.source p) k trace.peerInstall.sentAt := by
      intro s ks sa t q l f mode other atEvent atHead
      rcases ks.eq_or_lt with same | later
      · subst s
        have conflict := congrArg Prod.snd (List.cons.inj (kHead.symm.trans atHead)).1
        cases conflict
      · have part : Participates (process W.toLinks (W.source p)) (r.stateAt s (.inl (W.source p)))
            (.internal (W.source p) ()) (t (.inl (W.source p))) :=
          (run.2 s _ t atEvent).2 (.inl (W.source p))
        have move : localStep W.toLinks (W.source p) (r.stateAt s (.inl (W.source p)))
            (.internal (W.source p) ()) (t (.inl (W.source p))) := by
          simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
        exact List.not_mem_nil (move.2.2.2.2.1 ▸ kQueued s later sa.le)
    have keep := (metadata_preserved_without_installation run kBeforeSend.le stable).2.1
    have impossible := absorbs.1
    change cConn < (wake (W.incident (W.source p)) W.weight rest).level at impossible
    rw [sameWake,← keep,← absorbs.2,oldTag] at impossible
    exact (Nat.lt_irrefl _ impossible).elim
  · have high : (r.stateAt trace.peerInstall.sentAt (.inl (W.source p))).level < lo := by
      rw [higher.2.1]
      exact Nat.lt_succ_self _
    obtain ⟨a,aa,opposite,_,_⟩ := physical_higher_initiate_has_successor_handler run peerSent high
    exact Or.inl (unequal_reciprocal_announcements_require_level_drop W run distinct onePort
      opposite announcement (aa.trans sendH) birthBeforeH
      (Nat.ne_of_lt (show lo < (r.stateAt h (.inl i)).level by rw [successor]; exact Nat.lt_succ_self _)) forest linked)


end DistributedAlgorithms.GHS.Protocol

