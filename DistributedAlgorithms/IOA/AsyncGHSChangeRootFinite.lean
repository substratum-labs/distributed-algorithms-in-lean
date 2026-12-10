import DistributedAlgorithms.IOA.AsyncGHSChangeRootBacktrack
import DistributedAlgorithms.IOA.AsyncGHSReportFinite

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private def ChangeRootOn (r : Path (Config Node Port) (Action Node Port)) (p : Port) (n : Nat) : Prop :=
  ∃ t, r.events.get? n = some (.send p .changeRoot,t)

/-- Actual physical ChangeRoot sends on this port occur at arbitrarily
late indices. -/
def UnboundedChangeRootOn (r : Path (Config Node Port) (Action Node Port)) (p : Port) : Prop :=
  ∀ bound, ∃ n ≥ bound, ∃ t, r.events.get? n = some (.send p .changeRoot,t)

structure ConsumedRoutingInput (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (j : Nat) where
  wire : Port
  packet : Packet
  sentAt : Nat
  receivedAt : Nat
  sendState : Config Node Port
  receiveState : Config Node Port
  serviceState : Config Node Port
  labels : List (Nat × (Port × Packet))
  sent : r.events.get? sentAt = some (.send wire packet,sendState)
  received : r.events.get? receivedAt = some (.receive wire packet,receiveState)
  handled : r.events.get? j = some (.internal (G.target wire) (),serviceState)
  head : inboxOccurrences G r (G.target wire) j = (receivedAt,G.reverse wire,packet) :: labels
  popped : (serviceState (.inl (G.target wire))).inbox = labels.map Prod.snd
  ordinal : WireOccurrenceMatch r wire sentAt receivedAt

private theorem routing_input_pops (run : r.IsExecution (network G))
    {j i p m t tail} (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,m) :: tail)
    (trigger : ChangeRootTrigger (r.stateAt j (.inl i)) p m) :
    (t (.inl i)).inbox = tail := by
  let rest : State Port := {r.stateAt j (.inl i) with inbox := tail}
  have follow : (followBest rest).inbox = tail := by
    unfold followBest
    split
    · rfl
    · split <;> rfl
  rw [service_head_effect run.2 service head]
  rcases trigger with rfl | ⟨v,rfl,parent,ready,wins⟩
  · exact follow
  · change (receiveReport rest p v).inbox = _
    change rest.parent = some p at parent
    change rest.phase ≠ .searching at ready
    change improves rest.bestWeight v = true at wins
    unfold receiveReport
    rw [ite_eq_right (not_not_intro parent),ite_eq_right ready,ite_eq_left wins]
    exact follow

theorem routing_input_origin (run : r.IsExecution (network G))
    {j i p m t tail} (service : r.events.get? j = some (.internal i (),t))
    (head : (r.stateAt j (.inl i)).inbox = (p,m) :: tail)
    (trigger : ChangeRootTrigger (r.stateAt j (.inl i)) p m) :
    ∃ origin : ConsumedRoutingInput G r j,
      origin.wire = G.reverse p ∧ origin.packet = m ∧ G.target origin.wire = i := by
  obtain ⟨d,_,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a,_,u,sent,ordinal⟩ := receive_has_wire_occurrence run received
  obtain ⟨_,_,_,owner⟩ := inbox_occurrence_label_is_delivery G (labeled ▸ List.mem_cons_self ..)
  have atTarget : r.events.get? j = some (.internal (G.target (G.reverse p)) (),t) := owner.symm ▸ service
  have ghost : inboxOccurrences G r (G.target (G.reverse p)) j = (d,p,m) :: labels :=
    owner.symm ▸ labeled
  have erased := inbox_occurrences_erase G run i j
  rw [labeled,List.map_cons,head] at erased
  have after : (t (.inl i)).inbox = labels.map Prod.snd :=
    (routing_input_pops run service head trigger).trans (List.cons.inj erased).2.symm
  have popped : (t (.inl (G.target (G.reverse p)))).inbox = labels.map Prod.snd :=
    owner.symm ▸ after
  exact ⟨⟨G.reverse p,m,a,d,u,v,t,labels,sent,received,atTarget,
    by simpa only [G.reverse_reverse] using ghost,popped,ordinal⟩,rfl,rfl,owner⟩

theorem ConsumedRoutingInput.same_send_same_service
    {j k} (first : ConsumedRoutingInput G r j) (second : ConsumedRoutingInput G r k)
    (same : first.sentAt = second.sentAt) : j = k := by
  have oneWire := (PointToPoint.Action.send.inj (Prod.mk.inj
    (Option.some.inj (first.sent.symm.trans (same ▸ second.sent)))).1).1
  have other := second.received
  have rank := second.ordinal
  rw [←oneWire] at other rank
  have oneDelivery : first.receivedAt = second.receivedAt := by
    rcases lt_trichotomy first.receivedAt second.receivedAt with earlier | eq | later
    · exact (wire_occurrence_send_ne_of_receive_lt earlier first.received first.ordinal rank same).elim
    · exact eq
    · exact (wire_occurrence_send_ne_of_receive_lt later other rank first.ordinal same.symm).elim
  rcases lt_trichotomy j k with earlier | eq | later
  · have gone := consumed_head_label_cannot_recur first.handled first.head first.popped earlier
    have found : second.receivedAt ∈ inboxDeliveryLabels G r (G.target second.wire) k := by
      simp [inboxDeliveryLabels,second.head]
    exact (gone (oneDelivery.symm ▸ (oneWire.symm ▸ found))).elim
  · exact eq
  · have gone := consumed_head_label_cannot_recur second.handled second.head second.popped later
    have found : first.receivedAt ∈ inboxDeliveryLabels G r (G.target first.wire) j := by
      simp [inboxDeliveryLabels,first.head]
    exact (gone (oneDelivery ▸ (oneWire ▸ found))).elim

private theorem routing_stages_from_old_sends_bounded (b : Nat) :
    ∃ cutoff, ∀ j (origin : ConsumedRoutingInput G r j), origin.sentAt < b → j < cutoff := by
  classical
  let stages := {n : Nat | ∃ origin : ConsumedRoutingInput G r n, origin.sentAt < b}
  let origin (j : stages) := j.property.choose
  let toSend (j : stages) : Fin b := ⟨(origin j).sentAt,j.property.choose_spec⟩
  have inj : Function.Injective toSend := by
    intro j k same
    exact Subtype.ext ((origin j).same_send_same_service (origin k) (congrArg Fin.val same))
  let finite : Finite stages := Finite.of_injective toSend inj
  obtain ⟨last,upper⟩ := (Set.toFinite stages).bddAbove
  exact ⟨last+1,fun j actual old => Nat.lt_succ_of_le (upper ⟨actual,old⟩)⟩

private theorem uniform_cr_bound {α : Type} [Finite α] {P : α → Nat → Prop}
    (individual : ∀ q, ∃ b, ∀ n, P q n → n < b) :
    ∃ bound, ∀ q n, P q n → n < bound := by
  classical
  let bound (q : α) := (individual q).choose
  obtain ⟨last,upper⟩ := (Set.finite_range bound).bddAbove
  exact ⟨last,fun q n h => ((individual q).choose_spec n h).trans_le (upper ⟨q,rfl⟩)⟩

omit [DecidableEq Node] [DecidableEq Port] in
private theorem bounded_or_unbounded (r : Path (Config Node Port) (Action Node Port)) (p : Port) :
    (∃ bound, ∀ n, ChangeRootOn r p n → n < bound) ∨ UnboundedChangeRootOn r p := by
  classical
  by_cases bounded : ∃ bound, ∀ n, ChangeRootOn r p n → n < bound
  · exact Or.inl bounded
  · right
    intro b
    by_contra! absent
    apply bounded
    exact ⟨b,fun n ⟨t,hit⟩ => Nat.lt_of_not_ge (fun later => absent n later t hit)⟩

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- In a live fair Branch forest, either physical ChangeRoot sends
cease or one edge carries arbitrarily late sends in both directions.
In the latter case the common stable routing snapshot has both
opposite ports selected as Branch best hops. -/
theorem branch_forest_changeRoot_finite_or_reciprocal
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    (∃ cutoff, ∀ n ≥ cutoff, ∀ e t, r.events.get? n ≠ some (.send e .changeRoot,t)) ∨
      ∃ b p, MutualBranchBest W.toLinks (r.stateAt b) p ∧
        UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (W.reverse p) := by
  classical
  obtain ⟨snapshot,best,status⟩ := branch_forest_stable_routing W fair live onePort forest
  have stableBest (n : Nat) (after : snapshot ≤ n) (i : Node) :=
    (best n after i).1
  by_cases pair : ∃ p, UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (W.reverse p)
  · obtain ⟨p,first,second⟩ := pair
    obtain ⟨j,after,t,one⟩ := first snapshot
    obtain ⟨k,later,u,two⟩ := second snapshot
    exact Or.inr ⟨snapshot,p,opposite_changeRoot_sends_expose_stable_mutual_best fair.1
      one two after later stableBest status,first,second⟩
  · left
    obtain ⟨reportEnd,reportBefore⟩ := branch_forest_report_indices_bounded W fair live onePort forest
    let marks (n : Nat) := BranchGraph W (r.stateAt n)
    let history := Set.range marks
    let H : SimpleGraph Node := sSup history
    have ordered : DirectedOn (· ≤ ·) history := by
      rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
      exact ⟨marks (max i j),⟨_,rfl⟩,branch_graph_mono W fair.1.2 (le_max_left i j),
        branch_graph_mono W fair.1.2 (le_max_right i j)⟩
    have allForests : ∀ Q ∈ history, Q.IsAcyclic := by
      rintro _ ⟨n,rfl⟩
      exact forest n
    have forestH : H.IsAcyclic := isAcyclic_sSup_of_isAcyclic_directedOn history allForests ordered
    have held (n : Nat) : marks n ≤ H := le_sSup ⟨n,rfl⟩
    let rank (e : Port) := (relaySourceSide H (W.source e) (W.target e)).ncard
    have perPort (e : Port) : ∃ b, ∀ n, ChangeRootOn r e n → n < b := by
      refine (measure rank).wf.induction (C := fun e => ∃ b, ∀ n, ChangeRootOn r e n → n < b) e ?_
      intro e ih
      rcases bounded_or_unbounded r e with done | ongoing
      · exact done
      · have reverseBound : ∃ b, ∀ n, ChangeRootOn r (W.reverse e) n → n < b := by
          rcases bounded_or_unbounded r (W.reverse e) with bounded | reversed
          · exact bounded
          · exact (pair ⟨e,ongoing,reversed⟩).elim
        obtain ⟨reverseEnd,reverseBefore⟩ := reverseBound
        have previous (q : Port) : ∃ b, ∀ n, rank q < rank e ∧ ChangeRootOn r q n → n < b := by
          by_cases lower : rank q < rank e
          · obtain ⟨endAt,cut⟩ := ih q lower
            exact ⟨endAt,fun n earlier => cut n earlier.2⟩
          · exact ⟨0,fun n earlier => (lower earlier.1).elim⟩
        obtain ⟨relayEnd,relayBefore⟩ := uniform_cr_bound previous
        let inputBound := max snapshot (max reportEnd (max reverseEnd relayEnd))
        have snapshotBound : snapshot ≤ inputBound := le_max_left ..
        have reportBound : reportEnd ≤ inputBound := (le_max_left ..).trans (le_max_right ..)
        have oppositeBound : reverseEnd ≤ inputBound :=
          (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
        have lowerBound : relayEnd ≤ inputBound :=
          (le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..))
        obtain ⟨stageEnd,stageBefore⟩ := routing_stages_from_old_sends_bounded (G := W.toLinks) (r := r) inputBound
        let start := max snapshot stageEnd
        obtain ⟨finish,flushed⟩ := fair_live_outbox_flush fair (i := W.source e) (first := start)
          (fun n _ => live n (W.source e))
        obtain ⟨after,empty⟩ := flushed.empty_at_end
        obtain ⟨n,later,t,sent⟩ := ongoing finish
        obtain ⟨j,_,u,p,m,tail,service,head,_,_,trigger,window⟩ :=
          sent_changeRoot_has_staging_window fair.1 sent
        obtain ⟨origin,wire,packet,owner⟩ := routing_input_origin fair.1 service head trigger
        have oldInput : origin.sentAt < inputBound := by
          rcases trigger with rfl | ⟨value,rfl,_,_,_⟩
          · have earlier : r.events.get? origin.sentAt =
                some (.send (W.reverse p) .changeRoot,origin.sendState) := by
              simpa only [wire,packet] using origin.sent
            by_cases old : origin.sentAt < snapshot
            · exact old.trans_le snapshotBound
            · have source : W.source p = W.source e := (W.target_reverse p).symm.trans (wire ▸ owner)
              rcases late_changeRoot_relay_rank_or_backtrack W fair.1 onePort forestH held earlier source sent
                (Nat.le_of_not_gt old) ((le_max_left ..).trans (after.trans later)) stableBest status with
                smaller | ⟨same,_⟩
              · exact (relayBefore (W.reverse p) _ ⟨smaller,_,earlier⟩).trans_le lowerBound
              · exact (reverseBefore _ ⟨_,same ▸ earlier⟩).trans_le oppositeBound
          · exact (reportBefore _ ⟨origin.wire,value,origin.sendState,by
              simpa only [packet] using origin.sent⟩).trans_le reportBound
        have stage := stageBefore j origin oldInput
        have pending := window finish (stage.trans_le ((le_max_right ..).trans after)) later
        rw [empty] at pending
        exact (List.not_mem_nil pending).elim
    obtain ⟨cutoff,all⟩ := uniform_cr_bound perPort
    exact ⟨cutoff,fun n after p t hit => (all p n ⟨t,hit⟩).not_ge after⟩

/-- Conditional global physical communication quiescence, with a
precise actual alternative on a selected bidirectional Branch edge. -/
theorem branch_forest_all_traffic_finite_or_reciprocal
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ h i, (r.stateAt h (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    (∃ cutoff, (∀ n ≥ cutoff, ∀ e m t, r.events.get? n ≠ some (.send e m,t)) ∧
      (∀ n ≥ cutoff, ∀ e m t, r.events.get? n ≠ some (.receive e m,t))) ∨
      ∃ b p, MutualBranchBest W.toLinks (r.stateAt b) p ∧
        UnboundedChangeRootOn r p ∧ UnboundedChangeRootOn r (W.reverse p) := by
  rcases branch_forest_changeRoot_finite_or_reciprocal W fair live onePort forest with
    ⟨crEnd,noChangeRoot⟩ | reciprocal
  · left
    obtain ⟨controlEnd,noConnect,noInitiate,_,_⟩ :=
      stable_control_suffix_of_branch_forest W fair live onePort forest
    obtain ⟨probeEnd,noTest,noReply⟩ := branch_forest_probe_traffic_bounded W fair live onePort forest
    obtain ⟨reportEnd,reportBefore⟩ := branch_forest_report_indices_bounded W fair live onePort forest
    let sendEnd := max (max controlEnd probeEnd) (max reportEnd crEnd)
    have connectBound : controlEnd ≤ sendEnd := (le_max_left ..).trans (le_max_left ..)
    have probeBound : probeEnd ≤ sendEnd := (le_max_right ..).trans (le_max_left ..)
    have reportBound : reportEnd ≤ sendEnd := (le_max_left ..).trans (le_max_right ..)
    have crBound : crEnd ≤ sendEnd := (le_max_right ..).trans (le_max_right ..)
    have sendBefore : ∀ n e m t, r.events.get? n = some (.send e m,t) → n < sendEnd := by
      intro n e m t sent
      by_contra! after
      cases m with
      | connect l => exact noConnect n (connectBound.trans after) e l t sent
      | initiate l f mode => exact noInitiate n (connectBound.trans after) ⟨e,l,f,mode,t,sent⟩
      | test l f => exact noTest n (probeBound.trans after) e l f t sent
      | accept => exact noReply n (probeBound.trans after) e .accept t sent
      | reject => exact noReply n (probeBound.trans after) e .reject t sent
      | report value => exact (reportBefore n ⟨e,value,t,sent⟩).not_ge (reportBound.trans after)
      | changeRoot => exact noChangeRoot n (crBound.trans after) e t sent
    obtain ⟨receiveEnd,receiveBefore⟩ := bounded_packet_receives fair.1 (fun _ _ => True)
      (fun n e m t _ => sendBefore n e m t)
    exact ⟨max sendEnd receiveEnd,
      fun n after e m t sent => (sendBefore n e m t sent).not_ge ((le_max_left ..).trans after),
      fun n after e m t received =>
        (receiveBefore n e m t trivial received).not_ge ((le_max_right ..).trans after)⟩
  · exact Or.inr reciprocal



end Fair

end DistributedAlgorithms.GHS.Protocol

