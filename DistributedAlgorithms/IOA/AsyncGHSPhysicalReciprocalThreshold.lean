import DistributedAlgorithms.IOA.AsyncGHSPhysicalReciprocalRoute

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A positive staged Connect advertises the installed level in
the handler's prestate. Wake is the only other source of a tag. -/
theorem FreshConnectStaging.positive_advertises_current_level
    (run : r.IsExecution (network W.toLinks)) {e tag a}
    (stage : FreshConnectStaging W r e tag a) (positive : 0 < tag) :
    tag = (r.stateAt a (.inl (W.source e))).level := by
  obtain ⟨action,state,event,old,queued,_⟩ := stage
  rcases actual_connect_generation run event old queued with ⟨_,wake⟩ | ⟨p,packet,tail,_,head,cause⟩
  · exact (Nat.ne_of_gt positive wake.2.2).elim
  · cases cause with
    | wakingConnect wake | wakingTest wake => exact (Nat.ne_of_gt positive wake.2.2).elim
    | changeRoot followed | parentReport followed _ _ _ => exact followed.2.2

/-- A forward staging above the reverse tag forces a real local
threshold installation between deferring the reverse Connect and
staging the forward Connect. Its matched Initiate uses a different
neighbor and an already completed link. -/
theorem ReciprocalPhysicalRoute.higher_forward_stage_has_off_link_installation
    (run : r.IsExecution (network W.toLinks)) {q a h tag}
    (route : ReciprocalPhysicalRoute W r q a)
    (stage : FreshConnectStaging W r q tag a)
    (higher : route.reverseTag < tag) (before : a < h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    ∃ j < a, ∃ t tail, r.events.get? j = some (.internal (W.source q) (),t) ∧
      (r.stateAt j (.inl (W.source q))).inbox = (q,.connect route.reverseTag) :: tail ∧
      ¬ CompletedConnect (W.incident (W.source q)) W.weight
        {r.stateAt j (.inl (W.source q)) with inbox := tail} q route.reverseTag ∧
      ∃ k, j < k ∧ k < a ∧ (r.stateAt k (.inl (W.source q))).level < tag ∧
        ∃ p f mode level state rest,
          r.events.get? k = some (.internal (W.source q) (),state) ∧
          (r.stateAt k (.inl (W.source q))).inbox = (p,.initiate level f mode) :: rest ∧
          (state (.inl (W.source q))).level = level ∧ level = tag ∧
          W.source p = W.source q ∧ W.target p ≠ W.target q ∧
          ∃ sendAt deliverAt, sendAt < deliverAt ∧ deliverAt < k ∧ ∃ s u,
            r.events.get? sendAt = some (.send (W.reverse p) (.initiate level f mode),s) ∧
            r.events.get? deliverAt = some (.receive (W.reverse p) (.initiate level f mode),u) ∧
            WireOccurrenceMatch r (W.reverse p) sendAt deliverAt ∧
            (CompletedJoinGraph W r sendAt).Adj (W.source p) (W.target p) := by
  obtain ⟨_,_,_,_,_,_,j,_,jh,t,tail,event,head,deferred⟩ :=
    route.earlier_deferral run before.le fresh
  have ja := jh.trans_le route.hopServiceBeforeStaging
  have liveLevel := wake_keeps_level_of_sleep_zero
    (ports := W.incident (W.source q)) (w := W.weight)
    (s := {r.stateAt j (.inl (W.source q)) with inbox := tail})
    (fun asleep => coreless_level_invariant.stateAt run j _
      (sleeping_core_invariant.stateAt run j _ asleep))
  have low : (r.stateAt j (.inl (W.source q))).level ≤ route.reverseTag := by
    apply Nat.le_of_not_gt
    intro above
    exact deferred (Or.inl (liveLevel.symm ▸ above))
  have positive := (Nat.zero_le _).trans_lt higher
  have tagAtStage := stage.positive_advertises_current_level run positive
  obtain ⟨k,jk,ka,pre,u,p,level,f,mode,rest,install,atHead,next,upper⟩ :=
    level_threshold_crossing_has_initiate run ja.le (low.trans_lt higher) tagAtStage.le
  have strict : j < k := by
    apply lt_of_le_of_ne jk
    intro same
    subst k
    have clash := congrArg Prod.snd (List.cons.inj (head.symm.trans atHead)).1
    cases clash
  have owner := (inbox_packet_has_receive run k (atHead ▸ List.mem_cons_self ..)).1
  obtain ⟨d,dk,_,s,_,delivered⟩ := inbox_head_occurrence_has_delivery W.toLinks run atHead
  obtain ⟨b,bd,v,sent,ordinal⟩ := receive_has_wire_occurrence run delivered
  have bh := bd.trans (dk.trans (ka.trans before))
  have edge := linked b bh (W.reverse p) level f mode v sent
  rw [W.source_reverse,W.target_reverse] at edge
  have other : W.target p ≠ W.target q := by
    intro sameTarget
    exact fresh (by simpa only [owner,sameTarget] using completed_join_graph_mono W bh.le edge.symm)
  have post : r.stateAt (k+1) = u := by simp only [Path.stateAt,install]
  have aRank := ((earlier a before).staging q tag stage).2
  have bound := (earlier (k+1) ((show k+1 ≤ a from ka).trans_lt before)).upper (W.source q)
  rw [post,next] at bound
  have exactTag := le_antisymm
    (bound.trans ((completedLevels_mono W (show k+1 ≤ a from ka) _).trans aRank.symm.le)) upper
  exact ⟨j,ja,t,tail,event,head,deferred,k,strict,ka,pre,p,f,mode,level,u,rest,install,atHead,
    next,exactTag,owner,other,b,d,bd,dk,v,s,sent,delivered,ordinal,edge.symm⟩

/-- The exact reciprocal send certifies the receiving component's
rank at first completion, and the receiver's minimum uses the
same undirected edge. -/
theorem ReciprocalPhysicalRoute.reverse_send_certifies_receiving_rank
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {q a h} (route : ReciprocalPhysicalRoute W r q a) (before : a ≤ h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ k < h, BoundaryCertificate W r k) :
    route.reverseTag = completedLevels W r h (W.target q) ∧
      MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h) (W.target q) (W.source q) := by
  have sentBefore := route.sendBeforeHopStage.trans (route.hop.stageBeforeSend.trans route.hopBeforeStaging)
  have reverseFresh : ¬ (CompletedJoinGraph W r h).Adj (W.source (W.reverse q)) (W.target (W.reverse q)) := by
    rw [W.source_reverse,W.target_reverse]
    exact fun edge => fresh edge.symm
  have supported (k : Nat) (kh : k < h) (e : Port) (tag : Nat) (act : Action Node Port)
      (state : Config Node Port) (event : r.events.get? k = some (act,state))
      (old : (e,Packet.connect tag) ∉ (r.stateAt k (.inl (W.source e))).outbox)
      (queued : (e,Packet.connect tag) ∈ (state (.inl (W.source e))).outbox)
      (missing : ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e)) :=
    (earlier k kh).staging e tag ⟨act,state,event,old,queued,missing⟩
  have previous := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kh => (earlier k kh).upper) forest linked supported
  have bh := sentBefore.trans_le before
  obtain ⟨minimum,tag⟩ := physical_connect_certified_from_earlier_staging run distinct route.reverseSent
    (fun edge => reverseFresh (completed_join_graph_mono W bh.le edge))
    (fun k kb => supported k (kb.trans bh) (W.reverse q)) (fun k kb => previous k (kb.trans bh))
  obtain ⟨retained,rank⟩ := pending_connect_retains_certified_exit_and_tag run route.reverseSent bh.le distinct
    minimum ((sent_connect_advertises_level run route.reverseSent).symm.trans tag)
    reverseFresh (fun j _ jh => previous j jh)
  exact ⟨by simpa only [W.source_reverse] using rank.symm,
    by simpa only [W.source_reverse,W.target_reverse] using retained⟩


end DistributedAlgorithms.GHS.Protocol

