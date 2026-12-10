import DistributedAlgorithms.IOA.AsyncGHSCrossedProbeLighterJoin

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- The exact outgoing request that explains the lighter Branch port
at the selection of a subsequent physical Test. -/
structure IncidentConnectBeforeProbe (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e p : Port) (n h l : Nat)
    (f : Option Nat) where
  probeStage : Nat
  probeBeforeSend : probeStage < n
  probeState : Config Node Port
  probeInput : Port
  probePacket : Packet
  probeTail : List (Port × Packet)
  selected : r.events.get? probeStage = some (.internal (W.source p) (),probeState)
  probeHead : (r.stateAt probeStage (.inl (W.source p))).inbox = (probeInput,probePacket) :: probeTail
  origin : ProbeOrigin (W.incident (W.source p)) W.weight
    {r.stateAt probeStage (.inl (W.source p)) with inbox := probeTail} probeInput probePacket p l f
  pending : PendingJoin W.toLinks (r.stateAt (probeStage+1)) e
  connectStage : Nat
  connectSend : Nat
  stageBeforeSend : connectStage < connectSend
  sendBeforeProbe : connectSend < probeStage
  tag : Nat
  sendState : Config Node Port
  sent : r.events.get? connectSend = some (.send e (.connect tag),sendState)
  tagBound : l ≤ tag
  tagAtJoin : tag = completedLevels W r h (W.source e)
  staging : FreshConnectStaging W r e tag connectStage
  winner : WinningConnectAt W r e connectStage
  minimum : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r h) (W.source e) (W.target e)

/-- An incident, strictly lighter link that first completes after the
Test send was already a pending, positively ranked Connect when the
Test was staged. Its Connect was staged by ChangeRoot or a parent
Report before the exact handler that selected the Test port. -/
theorem lighter_incident_join_after_test_has_earlier_connect
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n h q e p l f t}
    (sent : r.events.get? n = some (.send p (.test l f),t))
    (before : n < h)
    (owner : W.source e = W.source p) (orientation : e = q ∨ e = W.reverse q)
    (lighter : W.weight e < W.weight p)
    (done : JoinCompletedAt W.toLinks r q h)
    (fresh : ¬ (CompletedJoinGraph W r h).Adj (W.source q) (W.target q))
    (forest : (BranchGraph W (r.stateAt h)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r h)
    (earlier : ∀ j < h, BoundaryCertificate W r j) :
    Nonempty (IncidentConnectBeforeProbe W r e p n h l f) := by
  obtain ⟨j,jn,u,input,packet,tail,event,head,origin,window⟩ :=
    staged_test_has_current_metadata run n (sent_packet_in_outbox run sent)
  have cut : j+1 ≤ h := (show j+1 ≤ n from jn).trans before.le
  have absent : ¬ (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) := by
    rcases orientation with rfl | rfl
    · exact fresh
    · simpa only [W.source_reverse,W.target_reverse,adj_comm] using fresh
  have noEarlier (k : Nat) (kh : k ≤ h) :
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) :=
    fun edge => absent (completed_join_graph_mono W kh edge)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have selected := origin.least_basic_after_dispatch
  rw [← service_head_effect run.2 event head, ← post] at selected
  have notBasic : (r.stateAt (j+1) (.inl (W.source e))).status e ≠ .basic := by
    rw [owner]
    intro basic
    exact (not_le_of_gt lighter) (selected.2.2 e ((W.incident_exact _ _).2 owner) basic)
  have reject := first_completed_edge_cannot_have_prior_rejection W run distinct cut done fresh forest linked
  have notRejected : (r.stateAt (j+1) (.inl (W.source e))).status e ≠ .rejected := by
    rcases orientation with rfl | rfl
    · exact reject.1
    · rw [W.source_reverse]
      exact reject.2
  have branch : HasBranch (r.stateAt (j+1)) (W.source e) e := by
    change (r.stateAt (j+1) (.inl (W.source e))).status e = .branch
    cases mark : (r.stateAt (j+1) (.inl (W.source e))).status e with
    | basic => exact (notBasic mark).elim
    | branch => rfl
    | rejected => exact (notRejected mark).elim
  have pending : PendingJoin W.toLinks (r.stateAt (j+1)) e := by
    rcases branch_has_pending_or_completed_join run branch with waiting | ⟨k,kj,old⟩ | ⟨k,kj,old⟩
    · exact waiting
    · exact (noEarlier _ cut (Or.inl ⟨e,rfl,rfl,k,kj,old⟩)).elim
    · exact (noEarlier _ cut (Or.inr ⟨W.reverse e,W.source_reverse e,W.target_reverse e,k,kj,old⟩)).elim
  have supported (k : Nat) (kh : k < h) (edge : Port) (tag : Nat) (action : Action Node Port)
      (state : Config Node Port) (actual : r.events.get? k = some (action,state))
      (old : (edge,Packet.connect tag) ∉ (r.stateAt k (.inl (W.source edge))).outbox)
      (queued : (edge,Packet.connect tag) ∈ (state (.inl (W.source edge))).outbox)
      (missing : ¬ (CompletedJoinGraph W r k).Adj (W.source edge) (W.target edge)) :=
    (earlier k kh).staging edge tag ⟨action,state,actual,old,queued,missing⟩
  have certified := completed_join_certificates_of_certified_connect_staging run distinct onePort
    (fun k kh => (earlier k kh).upper) forest linked supported
  obtain ⟨minimum,a,aj,tag,action,state,actual,old,queued,rank⟩ :=
    pending.certified_from_earlier_staging run distinct (noEarlier _ cut)
      (fun k kj => supported k (kj.trans_le cut) e)
      (fun k kj => certified k (kj.trans_le cut))
  have ah : a < h := aj.trans_le cut
  have staging : FreshConnectStaging W r e tag a :=
    ⟨action,state,actual,old,queued,noEarlier a ah.le⟩
  obtain ⟨minimumAtJoin,tagAtJoin⟩ := pending_minimum_and_level_survive_certified_interval W distinct
    cut minimum absent (fun k _ kh => certified k kh)
  have physical : (r.stateAt (j+1) (.inl (W.source e))).level = l := by
    rw [owner]
    exact (window (j+1) (Nat.lt_succ_self j) jn).2.1
  have bound : l ≤ tag := by
    have upper := (earlier (j+1) ((show j+1 ≤ n from jn).trans_lt before)).upper (W.source e)
    simpa only [physical, ← rank] using upper
  have positive : 0 < l := by
    cases f with
    | some core => exact (sent_test_has_core_seed run sent).positive_level_and_edge.1
    | none =>
      have metadata := sent_test_has_current_metadata run sent
      have empty := coreless_slot_empty run n (W.source p) metadata.2
      have live := sent_test_matches_slot run sent
      rw [empty] at live
      cases live
  have tagPositive := positive.trans_le bound
  rcases actual_connect_generation run actual old queued with ⟨_,wake⟩ | ⟨incoming,msg,rest,actor,atHead,cause⟩
  · exact (Nat.ne_of_gt tagPositive wake.2.2).elim
  have command : msg = .changeRoot ∨ ∃ value, msg = .report value := by
    cases cause with
    | wakingConnect wake => exact (Nat.ne_of_gt tagPositive wake.2.2).elim
    | wakingTest wake => exact (Nat.ne_of_gt tagPositive wake.2.2).elim
    | changeRoot => exact Or.inl rfl
    | parentReport => exact Or.inr ⟨_,rfl⟩
  have strict : a < j := by
    apply lt_of_le_of_ne (Nat.le_of_lt_succ aj)
    intro eq
    rw [eq,owner,head] at atHead
    have same : packet = msg := congrArg Prod.snd (List.cons.inj atHead).1
    rcases command with rfl | ⟨value,rfl⟩ <;> cases origin <;> cases same
  have locallyLegal : localStep W.toLinks (W.source p)
      (r.stateAt j (.inl (W.source p))) (.internal (W.source p) ()) (u (.inl (W.source p))) := by
    have part : Participates (process W.toLinks (W.source p))
        (r.stateAt j (.inl (W.source p))) (.internal (W.source p) ()) (u (.inl (W.source p))) :=
      (run.2 j _ u event).2 (.inl (W.source p))
    simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
  have drained : (e,Packet.connect tag) ∉ (r.stateAt j (.inl (W.source e))).outbox := by
    rw [owner,locallyLegal.2.2.2.2.1]
    exact List.not_mem_nil
  have stagedState : r.stateAt (a+1) = state := by simp only [Path.stateAt,actual]
  obtain ⟨b,ab,bj,v,physicalSend⟩ :=
    outgoing_disappearance_has_send run (show a+1 ≤ j from strict) (stagedState ▸ queued) drained
  have winner : WinningConnectAt W r e a := by
    rcases staged_connect_has_wake_or_winning_component_bound W run actual old queued with wake | winner
    · exact (Nat.ne_of_gt tagPositive wake.2.2).elim
    · exact winner
  exact ⟨⟨j,jn,u,input,packet,tail,event,head,origin,pending,a,b,ab,bj,tag,v,physicalSend,bound,
    rank.trans tagAtJoin.symm,staging,winner,minimumAtJoin⟩⟩

/-- When the incident request has the direction of the connecting
service, it is the very same physical send as in the join certificate. -/
theorem IncidentConnectBeforeProbe.join_send_precedes_probe_selection
    (run : r.IsExecution (network W.toLinks)) {q p n h l f}
    (prior : IncidentConnectBeforeProbe W r q p n h l f)
    (join : CertifiedOverlapConnect W r q h) :
    join.sendAt < prior.probeStage ∧ join.tag = prior.tag := by
  have sameSend := connect_send_index_unique run join.sent prior.sent
  have sameTag : join.tag = prior.tag := join.serviceRank.trans prior.tagAtJoin.symm
  exact ⟨sameSend ▸ prior.sendBeforeProbe,sameTag⟩

/-- Retain the same first lighter connection for the two actual Test
windows. In either orientation, a still later incident connection
has an outgoing selection and physical send before that probe. -/
theorem matching_ready_probe_failure_has_incident_connect_order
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
      Nonempty (CertifiedOverlapConnect W r q h) ∧
      ∃ cutoff < n, ∃ forward : LiveProbeBefore W.toLinks r (W.reverse p) cutoff,
        ∃ backward : LiveProbeBefore W.toLinks r p n,
          (∀ e, (e = q ∨ e = W.reverse q) → W.source e = W.source (W.reverse p) →
            forward.sendAt < h →
            Nonempty (IncidentConnectBeforeProbe W r e (W.reverse p) forward.sendAt h
              forward.level forward.core)) ∧
          (∀ e, (e = q ∨ e = W.reverse q) → W.source e = W.source p →
            backward.sendAt < h →
            Nonempty (IncidentConnectBeforeProbe W r e p backward.sendAt h backward.level backward.core)) := by
  obtain ⟨h,hn,q,weight,separate,together,done,fresh,join⟩ :=
    matching_ready_probe_failure_has_lighter_first_connection run distinct onePort event head awake ready
      same counts linked forest earlier failure
  obtain ⟨cutoff,before,forward,backward,_⟩ :=
    matching_ready_probe_failure_has_both_search_windows run distinct event head awake ready same counts linked failure
  have forProbe {wire finish} (probe : LiveProbeBefore W.toLinks r wire finish)
      (weightWire : W.weight wire = W.weight p) (e : Port)
      (orientation : e = q ∨ e = W.reverse q) (owner : W.source e = W.source wire)
      (after : probe.sendAt < h) :
      Nonempty (IncidentConnectBeforeProbe W r e wire probe.sendAt h probe.level probe.core) := by
    have lighter : W.weight e < W.weight wire := by
      rw [weightWire]
      rcases orientation with rfl | rfl
      · exact weight
      · simpa only [W.toLinks.weight_reverse] using weight
    exact lighter_incident_join_after_test_has_earlier_connect run distinct onePort probe.sent after owner
      orientation lighter done fresh (forest.anti (branch_graph_mono W run.2 hn.le))
      (fun j jh => linked j (jh.trans hn)) (fun j jh => earlier j (jh.trans hn))
  exact ⟨h,hn,q,weight,separate,together,join,cutoff,before,forward,backward,
    forProbe forward (W.toLinks.weight_reverse p), forProbe backward rfl⟩


end DistributedAlgorithms.GHS.Protocol

