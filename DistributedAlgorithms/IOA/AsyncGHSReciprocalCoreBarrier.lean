import DistributedAlgorithms.IOA.AsyncGHSReciprocalAbsorptionTag

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- A settled wave's lower Connect reached an earlier service that
deferred it if an ordinary Initiate on the same wire reached the
recipient's head before the later strict absorption. -/
theorem SettledAbsorption.earlier_ordinary_initiate_requires_deferral
    (run : r.IsExecution (network W.toLinks))
    {e stage level core j l mode tail}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (before : j < stage)
    (head : (r.stateAt j (.inl (W.source e))).inbox = (e,.initiate l core mode) :: tail)
    (different : W.weight e ≠ core) :
    ∃ h < j, ∃ t rest, r.events.get? h = some (.internal (W.source e) (),t) ∧
      (r.stateAt h (.inl (W.source e))).inbox = (e,.connect root.incomingLevel) :: rest ∧
      ¬ CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel := by
  let G := W.toLinks
  let q := W.reverse e
  obtain ⟨d,ds,_,td,_,delivery⟩ := inbox_head_occurrence_has_delivery G run root.head
  obtain ⟨a,ad,ta,send,matchConnect⟩ := receive_has_wire_occurrence run delivery
  have actualSend : a = root.connectSend := connect_send_index_unique run send root.connect
  obtain ⟨d',dj,labels,td',labeled,delivered⟩ := inbox_head_occurrence_has_delivery G run head
  obtain ⟨a',ad',ta',sent,matchInitiate⟩ := receive_has_wire_occurrence run delivered
  have ordinaryLevel : l = (r.stateAt a' (.inl (G.source q))).level := by
    rcases sent_initiate_advertises_current_tag_or_successor run sent with ordinary | successor
    · exact ordinary.2.symm
    · exact (different ((G.weight_reverse e).symm.trans successor.2.1.symm)).elim
  have sends : a < a' := actualSend ▸
    ordinary_initiate_requires_earlier_connect run sent ordinaryLevel root.connect
  have delivers : d < d' := by
    rcases lt_trichotomy d d' with old | eq | newer
    · exact old
    · have actions := (Prod.mk.inj (Option.some.inj (delivery.symm.trans (eq.symm ▸ delivered)))).1
      have payload := (PointToPoint.Action.receive.inj actions).2
      cases payload
    · exact (Nat.not_lt_of_ge
        (wire_occurrence_send_lt_of_receive_lt newer delivered matchInitiate matchConnect).le sends).elim
  have labelHead : inboxDeliveryLabels G r (W.source e) j = d' :: labels.map Prod.fst := by
    simp only [inboxDeliveryLabels,labeled,List.map_cons]
  obtain ⟨h,_,hj,t,rest,event,front⟩ :=
    earlier_delivery_serviced_before_later_head G delivery delivered
      (G.target_reverse e) (G.target_reverse e) delivers dj labelHead
  have actualHead : ∃ rest, (r.stateAt h (.inl (W.source e))).inbox =
      (e,.connect root.incomingLevel) :: rest := by
    change (inboxOccurrences G r (W.source e) h).map Prod.fst = _ at front
    cases inbox : inboxOccurrences G r (W.source e) h with
    | nil => rw [inbox] at front; cases front
    | cons entry entries =>
      obtain ⟨label,port,packet⟩ := entry
      rw [inbox, List.map_cons] at front
      have sameLabel : label = d := (List.cons.inj front).1
      subst label
      obtain ⟨_,v,found,_⟩ :=
        inbox_occurrence_label_is_delivery G (inbox ▸ List.mem_cons_self ..)
      have sameAction := (Prod.mk.inj (Option.some.inj (found.symm.trans delivery))).1
      obtain ⟨sameWire,samePacket⟩ := PointToPoint.Action.receive.inj sameAction
      have samePort : port = e := by
        simpa only [G.reverse_reverse] using congrArg G.reverse sameWire
      refine ⟨entries.map Prod.snd,?_⟩
      rw [← inbox_occurrences_erase G run, inbox, List.map_cons,samePort,samePacket]
  obtain ⟨rest,actualHead⟩ := actualHead
  refine ⟨h,hj,t,rest,event,actualHead,?_⟩
  intro done
  have same := completed_connect_index_unique run event actualHead done root.service root.head
    (Or.inl (root.wokenLevel.symm ▸ root.lower))
  exact (hj.trans before).ne same

/-- The first installation of a named core in the source side of
a completed cut. The physical Initiate is sent across the bridge
by a process that already holds that name. -/
structure FirstCoreEntryAcrossCut (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (e : Port) (anchor observed core : Nat) where
  service : Nat
  beforeObservation : service < observed
  noEarlier : ∀ h ≤ service, ∀ x ∈ relaySourceSide (CompletedJoinGraph W r anchor)
    (W.source e) (W.target e), (r.stateAt h (.inl x)).core ≠ some core
  level : Nat
  mode : Mode
  tail : List (Port × Packet)
  afterService : Config Node Port
  handled : r.events.get? service = some (.internal (W.source e) (),afterService)
  head : (r.stateAt service (.inl (W.source e))).inbox = (e,.initiate level core mode) :: tail
  sendAt : Nat
  delivery : Nat
  sendBeforeDelivery : sendAt < delivery
  deliveryBeforeService : delivery < service
  afterSend : Config Node Port
  afterDelivery : Config Node Port
  sent : r.events.get? sendAt = some (.send (W.reverse e) (.initiate level core mode),afterSend)
  received : r.events.get? delivery = some (.receive (W.reverse e) (.initiate level core mode),afterDelivery)
  ordinal : WireOccurrenceMatch r (W.reverse e) sendAt delivery
  labels : List (Nat × (Port × Packet))
  labeled : inboxOccurrences W.toLinks r (W.source e) service = (delivery,e,.initiate level core mode) :: labels
  currentAtSend : (r.stateAt sendAt (.inl (W.target e))).core = some core
  levelAtSend : (r.stateAt sendAt (.inl (W.target e))).level = level

/-- A core named by an edge lying outside the cut side first enters
that side in an ordinary physical Initiate on the reverse wire. -/
theorem first_core_entry_has_cut_initiate
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e observed core n}
    (before : observed ≤ n)
    (linked : InitiatesUseCompletedLinks W r n)
    (outside : ∀ p, W.weight p = core →
      W.target p ∉ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e))
    (present : ∃ i ∈ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e),
      (r.stateAt observed (.inl i)).core = some core) :
    Nonempty (FirstCoreEntryAcrossCut W r e n observed core) := by
  classical
  let H := CompletedJoinGraph W r n
  let side := relaySourceSide H (W.source e) (W.target e)
  let hasCore (h : Nat) := ∃ i ∈ side, (r.stateAt h (.inl i)).core = some core
  have initial : ¬ hasCore 0 := by
    rintro ⟨i,_,named⟩
    have start : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,start,initial] at named
  have occurs : ∃ h, hasCore h := ⟨observed,present⟩
  have first := Nat.find_spec occurs
  have byObservation := Nat.find_min' occurs (show hasCore observed from present)
  have nonzero : Nat.find occurs ≠ 0 := fun eq => initial (eq ▸ first)
  obtain ⟨j,next⟩ := Nat.exists_eq_succ_of_ne_zero nonzero
  have freshAtJ : ¬ hasCore j := Nat.find_min occurs (by omega)
  have now : hasCore j.succ := next ▸ first
  obtain ⟨i,onSide,new⟩ := now
  have previous : (r.stateAt j (.inl i)).core ≠ some core := fun old => freshAtJ ⟨i,onSide,old⟩
  obtain ⟨h,jh,hj,u,p,l,mode,tail,event,head,_,_,_⟩ :=
    enter_core_has_initiate run (Nat.le_succ j) previous new
  have hjEq : h = j := le_antisymm (Nat.le_of_lt_succ hj) jh
  subst h
  have serviceBefore : j < observed := by omega
  obtain ⟨d,dj,labels,v,labeled,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run head
  obtain ⟨a,ad,t,sent,ordinal⟩ := receive_has_wire_occurrence run received
  let q := W.reverse p
  have owner : W.target q = i :=
    (W.target_reverse p).trans (inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)).1
  have aj := ad.trans dj
  have ordinaryMeta : (r.stateAt a (.inl (W.source q))).core = some core ∧
      (r.stateAt a (.inl (W.source q))).level = l := by
    rcases sent_initiate_advertises_current_tag_or_successor run sent with ordinary | successor
    · exact ordinary
    · exact (outside q successor.2.1.symm (owner.symm ▸ onSide)).elim
  have outsideSender : W.source q ∉ side := fun inside =>
    Nat.find_min occurs (by omega : a < Nat.find occurs) ⟨_,inside,ordinaryMeta.1⟩
  have atSend : (CompletedJoinGraph W r a).Adj (W.source q) (W.target q) :=
    linked a (aj.trans (serviceBefore.trans_le before)) q l core mode t sent
  have edge : H.Adj (W.source q) (W.target q) :=
    completed_join_graph_mono W (aj.trans (serviceBefore.trans_le before)).le atSend
  have sameEdge : s(W.source q,W.target q) = s(W.source e,W.target e) := by
    by_contra other
    have within : (H.deleteEdges {s(W.source e,W.target e)}).Adj (W.source q) (W.target q) :=
      deleteEdges_adj.mpr ⟨edge,fun mem => other (Set.mem_singleton_iff.mp mem)⟩
    have targetInside : W.target q ∈ side := owner.symm ▸ onSide
    exact outsideSender (targetInside.trans within.symm.reachable)
  have reversed : q = W.reverse e := by
    rcases Sym2.eq_iff.mp sameEdge with ⟨source,_⟩ | ⟨source,target⟩
    · exact (outsideSender (source.symm ▸ (show W.source e ∈ side from Reachable.refl _))).elim
    · exact onePort (source.trans (W.source_reverse e).symm) (target.trans (W.target_reverse e).symm)
  have here : W.source e = i := (W.target_reverse e).symm.trans
    ((congrArg W.target reversed).symm.trans owner)
  have input : p = e := by
    change W.reverse p = W.reverse e at reversed
    simpa only [W.reverse_reverse] using congrArg W.reverse reversed
  have localHead : (r.stateAt j (.inl (W.source e))).inbox = (e,.initiate l core mode) :: tail := by
    rw [here, ← input]
    exact head

  have handled : r.events.get? j = some (.internal (W.source e) (),u) := here.symm ▸ event
  change W.reverse p = W.reverse e at reversed
  rw [reversed] at sent received ordinal
  have senderMetadata := ordinaryMeta
  change (r.stateAt a (.inl (W.source (W.reverse p)))).core = some core ∧
    (r.stateAt a (.inl (W.source (W.reverse p)))).level = l at senderMetadata
  rw [reversed,W.source_reverse] at senderMetadata
  have noEarlier h (hj : h ≤ j) x (inside : x ∈ side) (named : (r.stateAt h (.inl x)).core = some core) : False :=
    Nat.find_min occurs (by omega : h < Nat.find occurs) ⟨x,inside,named⟩
  exact ⟨⟨j,serviceBefore,noEarlier,l,mode,tail,u,handled,localHead,a,d,ad,dj,t,v,sent,received,ordinal,
    labels,by rw [here,← input]; exact labeled,senderMetadata.1,senderMetadata.2⟩⟩

/-- If a new core edge lies entirely outside the absorber's side of the
final bridge cut, the first occurrence of that name on the absorber side
crossed the bridge on an ordinary Initiate. FIFO forces the root's
later absorbed Connect to have deferred earlier. -/
theorem SettledAbsorption.core_across_cut_requires_earlier_deferral
    (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage level core n}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (before : stage < n)
    (linked : InitiatesUseCompletedLinks W r n)
    (outside : ∀ p, W.weight p = core →
      W.target p ∉ relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e)) :
    ∃ h < stage, ∃ t rest, r.events.get? h = some (.internal (W.source e) (),t) ∧
      (r.stateAt h (.inl (W.source e))).inbox = (e,.connect root.incomingLevel) :: rest ∧
      ¬ CompletedConnect (W.incident (W.source e)) W.weight
        {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel := by
  let side := relaySourceSide (CompletedJoinGraph W r n) (W.source e) (W.target e)
  have awake : (r.stateAt stage (.inl (W.source e))).phase ≠ .asleep := by
    rw [(root.settled_and_reciprocal run).1]
    decide
  have present : ∃ i ∈ side, (r.stateAt stage (.inl i)).core = some core :=
    ⟨W.source e,Reachable.refl _,by simpa [wake,awake] using root.wokenCore⟩
  obtain ⟨entry⟩ := first_core_entry_has_cut_initiate run onePort before.le linked outside present
  have different : W.weight e ≠ core := by
    intro weight
    have reversedWeight : W.weight (W.reverse e) = core := (W.toLinks.weight_reverse e).trans weight
    have inside : W.target (W.reverse e) ∈ side := by rw [W.target_reverse]; exact Reachable.refl _
    exact outside (W.reverse e) reversedWeight inside
  obtain ⟨h,hj,t,rest,event,front,deferred⟩ :=
    root.earlier_ordinary_initiate_requires_deferral run entry.beforeObservation entry.head different
  exact ⟨h,hj.trans entry.beforeObservation,t,rest,event,front,deferred⟩

/-- A named completed edge either is on the absorber side, is the
absorption edge itself, or forces an earlier deferral of the exact
Connect eventually absorbed. -/
theorem SettledAbsorption.named_edge_on_own_side_or_deferral
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage level core n p}
    (root : SettledAbsorption W.toLinks r e stage level core) (before : stage < n)
    (linked : InitiatesUseCompletedLinks W r n)
    (named : W.weight p = core)
    (edge : (CompletedJoinGraph W r n).Adj (W.source p) (W.target p)) :
    W.weight e = core ∨ W.source p ∈ relaySourceSide (CompletedJoinGraph W r n)
      (W.source e) (W.target e) ∨
      ∃ h < stage, ∃ t rest, r.events.get? h = some (.internal (W.source e) (),t) ∧
        (r.stateAt h (.inl (W.source e))).inbox = (e,.connect root.incomingLevel) :: rest ∧
        ¬ CompletedConnect (W.incident (W.source e)) W.weight
          {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel := by
  classical
  let H := CompletedJoinGraph W r n
  let side := relaySourceSide H (W.source e) (W.target e)
  have graphEdge (q : Port) : s(W.source q,W.target q) ∈ W.graph.edgeSet :=
    (W.adjacent_iff ..).mpr ⟨q,rfl,rfl⟩
  by_cases same : W.weight e = core
  · exact Or.inl same
  by_cases here : W.source p ∈ side
  · exact Or.inr (Or.inl here)
  have kept : (H.deleteEdges {s(W.source e,W.target e)}).Adj (W.source p) (W.target p) := by
    refine deleteEdges_adj.mpr ⟨edge,?_⟩
    intro removed
    have equal := Set.mem_singleton_iff.mp removed
    have weights := congrArg W.edgeWeight equal
    rw [← W.correct_weight,← W.correct_weight] at weights
    exact same (weights.symm.trans named)
  have other : W.target p ∉ side := fun member => here (member.trans kept.symm.reachable)
  refine Or.inr (Or.inr (root.core_across_cut_requires_earlier_deferral run onePort before linked ?_))
  intro q qName member
  have sameEdge : s(W.source p,W.target p) = s(W.source q,W.target q) := by
    apply distinct (graphEdge p) (graphEdge q)
    simpa only [← W.correct_weight] using named.trans qName.symm
  rcases Sym2.eq_iff.mp sameEdge with ⟨_,target⟩ | ⟨source,_⟩
  · exact other (target.symm ▸ member)
  · exact here (source.symm ▸ member)

/-- A deferral of the ultimately absorbed Connect must precede the
opposite first completion. That completion marks both directions
Branch, while the deferred head needs the absorber's port Basic. -/
theorem SettledAbsorption.deferral_precedes_reciprocal_first_completion
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e stage level core h first rest t}
    (root : SettledAbsorption W.toLinks r e stage level core)
    (before : h < stage)
    (deferredEvent : r.events.get? h = some (.internal (W.source e) (),t))
    (deferred : ¬ CompletedConnect (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e root.incomingLevel)
    (reciprocal : JoinCompletedAt W.toLinks r e first)
    (forest : (BranchGraph W (r.stateAt stage)).IsAcyclic)
    (linked : InitiatesUseCompletedLinks W r stage) :
    h < first := by
  have unselected : (r.stateAt h (.inl (W.source e))).status e ≠ .branch := by
    intro mark
    have kept := wake_keeps (W.incident (W.source e)) W.weight
      {r.stateAt h (.inl (W.source e)) with inbox := rest} e mark
    have ready : (wake (W.incident (W.source e)) W.weight
        {r.stateAt h (.inl (W.source e)) with inbox := rest}).status e ≠ .basic := by
      rw [kept]
      decide
    exact deferred (Or.inr ready)
  rcases lt_trichotomy h first with early | same | late
  · exact early
  · subst first
    obtain ⟨_,u,_,service,_,_⟩ := reciprocal
    have actions := (Prod.mk.inj (Option.some.inj (deferredEvent.symm.trans service))).1
    have equal := (PointToPoint.Action.internal.inj actions).1
    exact ((W.adjacent_iff ..).mpr ⟨e,rfl,rfl⟩).ne equal |>.elim
  · have edge : (CompletedJoinGraph W r h).Adj (W.source e) (W.target e) :=
      Or.inl ⟨e,rfl,rfl,first,late,reciprocal⟩
    have marks := completed_link_marks_both_ends run distinct onePort edge
      (forest.anti (branch_graph_mono W run.2 before.le)) (fun k kh => linked k (kh.trans before))
    exact (unselected marks.1).elim

/-- Actual history at the settled root corresponding to a retained
equal-rank birth. The first completion carries an old, certified donor
tag. A birth on the far side of a distinct root edge requires a deferral
strictly before that first completion. -/
structure ReciprocalBirthHistory (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port))
    {e a k tag core} (crossing : ProbeRankCrossing W r e a k tag)
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core) where
  root : Port
  stage : Nat
  aboveBirth : crossing.service < stage
  beforeWave : stage < entry.sendAt
  absorption : SettledAbsorption W.toLinks r root stage entry.level core
  first : Nat
  beforeAbsorption : first < stage
  completed : JoinCompletedAt W.toLinks r root first
  fresh : ¬ (CompletedJoinGraph W r first).Adj (W.source root) (W.target root)
  staging : ∃ h ≤ first, FreshConnectStaging W r (W.reverse root) absorption.incomingLevel h
  donorRank : completedLevels W r first (W.target root) = absorption.incomingLevel
  side : W.weight root = core ∨ W.source crossing.port ∈ relaySourceSide (CompletedJoinGraph W r k)
    (W.source root) (W.target root) ∨
    ∃ h < first, ∃ t rest, r.events.get? h = some (.internal (W.source root) (),t) ∧
      (r.stateAt h (.inl (W.source root))).inbox = (root,.connect absorption.incomingLevel) :: rest ∧
      ¬ CompletedConnect (W.incident (W.source root)) W.weight
        {r.stateAt h (.inl (W.source root)) with inbox := rest} root absorption.incomingLevel

theorem ProbeRankCrossing.retained_named_birth_has_reciprocal_history
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {e a k tag core} (crossing : ProbeRankCrossing W r e a k tag)
    (entry : SettledProbeCoreEntry W.toLinks r (W.source e) k core)
    (birth : CompletedRankOrigin W r crossing.port crossing.service (tag+1))
    (named : W.weight crossing.port = core)
    (incoming : entry.level = tag+1)
    (retained : completedLevels W r k (W.source e) = tag+1)
    (forest : (BranchGraph W (r.stateAt k)).IsAcyclic)
    (earlier : ∀ h < k, BoundaryCertificate W r h) :
    Nonempty (ReciprocalBirthHistory W r crossing entry) := by
  obtain ⟨root,stage,afterBirth,early,⟨absorption⟩,first,prior,completed,fresh⟩ :=
    crossing.retained_birth_forces_reciprocal_absorption run distinct onePort entry birth named
      incoming retained forest earlier
  have stageBefore := early.trans (entry.beforeDelivery.trans entry.beforeInstallation)
  have rootForest := forest.anti (branch_graph_mono W run.2 stageBefore.le)
  have linked : InitiatesUseCompletedLinks W r k := fun h hk => (earlier h hk).completedInitiate
  have rootCertificates : ∀ h < stage, BoundaryCertificate W r h :=
    fun h hh => earlier h (hh.trans stageBefore)
  obtain ⟨h,beforeStage,staging,rank⟩ := absorption.reciprocal_tag_at_first_completion run distinct
    onePort completed prior fresh rootForest rootCertificates
  refine ⟨⟨root,stage,afterBirth,early,absorption,first,prior,completed,fresh,⟨h,beforeStage,staging⟩,rank,?_⟩⟩
  rcases absorption.named_edge_on_own_side_or_deferral run distinct onePort stageBefore linked named
    (birth.edge_after crossing.beforeInstall) with same | onSide | ⟨h,hs,t,rest,service,head,deferred⟩
  · exact Or.inl same
  · exact Or.inr (Or.inl onSide)
  · have deferralBefore := absorption.deferral_precedes_reciprocal_first_completion run distinct
      onePort hs service deferred completed rootForest (fun h hh => (rootCertificates h hh).completedInitiate)
    exact Or.inr (Or.inr ⟨h,deferralBefore,t,rest,service,head,deferred⟩)


end DistributedAlgorithms.GHS.Protocol

