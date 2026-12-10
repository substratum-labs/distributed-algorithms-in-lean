import DistributedAlgorithms.IOA.AsyncGHSFirstLevelDrop
import DistributedAlgorithms.IOA.AsyncGHSPendingFragmentExit

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {V : Type}

/-- Both core edges have physically completed and are in one component. -/
def CoreEdgesTogether (W : WeightedLinks Node Port) (H : SimpleGraph Node) (p q : Port) : Prop :=
  H.Adj (W.source p) (W.target p) ∧ H.Adj (W.source q) (W.target q) ∧
    H.Reachable (W.source p) (W.source q)

theorem across_single_edge {H : SimpleGraph V} {x y u v : V}
    (newPath : (H ⊔ edge u v).Reachable x y) (oldMissing : ¬ H.Reachable x y) :
    (H.Reachable x u ∧ H.Reachable v y) ∨ (H.Reachable x v ∧ H.Reachable u y) := by
  by_cases first : H.Reachable x u
  · by_cases second : H.Reachable x v
    · have side : H.Reachable x u ↔ H.Reachable x v :=
        ⟨fun _ => second,fun _ => first⟩
      exact (oldMissing ((component_unchanged_by_internal_or_external_edge H side).mp newPath)).elim
    · rcases (component_after_one_edge H first second).mp newPath with earlier | other
      · exact (oldMissing earlier).elim
      · exact Or.inl ⟨first,other⟩
  · by_cases second : H.Reachable x v
    · rw [edge_comm] at newPath
      rcases (component_after_one_edge H second first).mp newPath with earlier | other
      · exact (oldMissing earlier).elim
      · exact Or.inr ⟨second,other⟩
    · have side : H.Reachable x u ↔ H.Reachable x v :=
        ⟨fun path => (first path).elim,fun path => (second path).elim⟩
      exact (oldMissing ((component_unchanged_by_internal_or_external_edge H side).mp newPath)).elim

/-- The first physical step that places two completed core edges in the
same component. It can complete one core edge itself, or complete another
edge crossing between the two earlier components. -/
structure FirstCoreOverlap (W : WeightedLinks Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (p q : Port) (bound : Nat) where
  service : Nat
  port : Port
  before : service < bound
  completed : JoinCompletedAt W.toLinks r port service
  fresh : ¬ (CompletedJoinGraph W r service).Adj (W.source port) (W.target port)
  step : CompletedJoinGraph W r (service+1) =
    CompletedJoinGraph W r service ⊔ edge (W.source port) (W.target port)
  separate : ¬ (CompletedJoinGraph W r service).Reachable (W.source port) (W.target port)
  together : CoreEdgesTogether W (CompletedJoinGraph W r (service+1)) p q
  first : ∀ k ≤ service, ¬ CoreEdgesTogether W (CompletedJoinGraph W r k) p q
  split :
    let old := CompletedJoinGraph W r service
    (¬ old.Adj (W.source p) (W.target p) ∧ s(W.source p,W.target p) = s(W.source port,W.target port)) ∨
    (¬ old.Adj (W.source q) (W.target q) ∧ s(W.source q,W.target q) = s(W.source port,W.target port)) ∨
    (old.Adj (W.source p) (W.target p) ∧ old.Adj (W.source q) (W.target q) ∧
      ¬ old.Reachable (W.source p) (W.source q) ∧
      ((old.Reachable (W.source p) (W.source port) ∧ old.Reachable (W.target port) (W.source q)) ∨
       (old.Reachable (W.source p) (W.target port) ∧ old.Reachable (W.source port) (W.source q))))

/-- The two cores' first common completed component is caused by one
actual nondeferring Connect service. Before this event, either a seed
link is still missing or the two present seeds occupy opposite sides. -/
theorem first_core_overlap_has_connect_completion
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n p q}
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (together : CoreEdgesTogether W (CompletedJoinGraph W r n) p q) :
    Nonempty (FirstCoreOverlap W r p q n) := by
  classical
  let holds (k : Nat) := CoreEdgesTogether W (CompletedJoinGraph W r k) p q
  have existsOverlap : ∃ k, holds k := ⟨n,together⟩
  let earliest := Nat.find existsOverlap
  have firstHolds : holds earliest := Nat.find_spec existsOverlap
  have bound : earliest ≤ n := Nat.find_min' existsOverlap together
  cases h : earliest with
  | zero =>
    rw [h] at firstHolds
    rcases firstHolds.1 with ⟨e,_,_,j,prior,_⟩ | ⟨e,_,_,j,prior,_⟩ <;>
      exact (Nat.not_lt_zero j prior).elim
  | succ j =>
    rw [h] at firstHolds bound
    have previous : ∀ k ≤ j, ¬ holds k := by
      intro k earlier
      apply Nat.find_min existsOverlap
      rw [show Nat.find existsOverlap = j+1 from h]
      exact Nat.lt_succ_of_le earlier
    have empty := previous j le_rfl
    rcases completed_join_graph_step W (r := r) (n := j) with same | ⟨e,completed,fresh,step⟩
    · exact (empty (by simpa only [holds,same] using firstHolds)).elim
    · have beforeForest := forest.anti (branch_graph_mono W run.2 ((Nat.le_succ j).trans bound))
      have separate := first_completed_join_connects_distinct_components W run completed fresh beforeForest
      refine ⟨⟨j,e,bound,completed,fresh,step,separate,firstHolds,previous,?_⟩⟩
      let old := CompletedJoinGraph W r j
      have newAdj {u v} (new : (CompletedJoinGraph W r (j+1)).Adj u v) (absent : ¬ old.Adj u v) :
          s(u,v) = s(W.source e,W.target e) := by
        rw [step] at new
        rcases new with old | added
        · exact (absent old).elim
        · rcases (edge_adj ..).mp added with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩
          · rfl
          · exact Sym2.eq_swap
      by_cases pOld : old.Adj (W.source p) (W.target p)
      · by_cases qOld : old.Adj (W.source q) (W.target q)
        · refine Or.inr (Or.inr ⟨pOld,qOld,fun connected => empty ⟨pOld,qOld,connected⟩,?_⟩)
          have next := firstHolds.2.2
          rw [step] at next
          exact across_single_edge next (fun connected => empty ⟨pOld,qOld,connected⟩)
        · exact Or.inr (Or.inl ⟨qOld,newAdj firstHolds.2.1 qOld⟩)
      · exact Or.inl ⟨pOld,newAdj firstHolds.1 pOld⟩

/-- Before the first level drop, the first common completed
component of its two core edges comes from an actual Connect. If the
join occurs at or after the lower packet's physical send, it cannot
be the completion of the lower packet's core edge, which is already
in the recipient's completed component at that send. -/
theorem LevelDropInstallations.first_drop_has_prior_core_join
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {i n} (drop : LevelDropInstallations W.toLinks r i n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (noPriorDrop : ∀ k < n, ∀ i, (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    ∃ h, drop.incoming.sentAt ≤ h ∧ h ≤ n ∧ (r.stateAt (n+1) (.inl i)).level < (r.stateAt h (.inl i)).level ∧
      ∃ name, (r.stateAt h (.inl i)).core = some name ∧ name ≠ drop.incoming.core ∧
        ∃ highCore lowCore, W.weight highCore = name ∧ W.weight lowCore = drop.incoming.core ∧
          ∃ overlap : FirstCoreOverlap W r highCore lowCore h,
            (drop.incoming.sentAt ≤ overlap.service →
              (CompletedJoinGraph W r overlap.service).Adj (W.source lowCore) (W.target lowCore)) ∧
            (h = drop.incoming.sentAt → overlap.service < drop.incoming.sentAt) := by
  obtain ⟨h,fromSend,bound,phase,above,name,named,different,p,_,pWeight,_,pEdge,_,attached,_⟩ :=
    drop.first_drop_has_prior_core_overlap W run distinct onePort forest good noPriorDrop
  have prior := drop.incoming.sendBeforeInstallation
  rw [drop.installedNow] at prior
  have sent := drop.incoming.sent
  rw [drop.newOwner] at sent
  obtain ⟨q,qWeight,qAtSend,qAttached⟩ := sent_initiate_core_attached_to_receiver W run good prior sent
  rw [W.target_reverse,drop.newOwner] at qAttached
  have persists := completed_join_graph_mono W (r := r) fromSend
  have common : CoreEdgesTogether W (CompletedJoinGraph W r h) p q :=
    ⟨pEdge,persists qAtSend,attached.symm.trans (qAttached.mono persists)⟩
  obtain ⟨overlap⟩ := first_core_overlap_has_connect_completion W run
    (forest.anti (branch_graph_mono W run.2 bound)) common
  exact ⟨h,fromSend,bound,above,name,named,different,p,q,pWeight,qWeight,overlap,
    fun past => completed_join_graph_mono W past qAtSend,
    fun equal => overlap.before.trans_le equal.le⟩

/-- At a core-overlap join before any local level drop, an incoming
Connect advertising above the receiving level must come from a Test
sent before a settled installation and answered by a locally serviced
Accept after that installation. -/
theorem FirstCoreOverlap.tag_fits_or_probe_survived_settled_installation
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks))
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p q} (overlap : FirstCoreOverlap W r p q n)
    (forest : (BranchGraph W (r.stateAt n)).IsAcyclic)
    (good : InitiatesUseCompletedLinks W r n)
    (counts : ∀ k < n, ProbeMessageInvariant W.toLinks (r.stateAt k))
    (noPriorDrop : ∀ k < n, ∀ i, (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    let e := overlap.port
    let j := overlap.service
    ∃ l stage a t x u tail,
      stage < a ∧ a < j ∧
      r.events.get? stage = some (x,u) ∧
      (e,Packet.connect l) ∈ (u (.inl (W.source e))).outbox ∧
      r.events.get? a = some (.send e (.connect l),t) ∧
      (r.stateAt j (.inl (W.target e))).inbox = (W.reverse e,.connect l) :: tail ∧
      (l ≤ (r.stateAt j (.inl (W.target e))).level ∨
        ∃ h < stage, ∃ probe : AcceptExchange W.toLinks r h (W.source e) e,
          probe.testLevel < l ∧
          ∃ k, probe.testSend ≤ k ∧ k < h ∧ ∃ v p tag core rest,
            r.events.get? k = some (.internal (W.source e) (),v) ∧
            (r.stateAt k (.inl (W.source e))).inbox = (p,.initiate tag core .settled) :: rest) := by
  have earlierForest := forest.anti (branch_graph_mono W run.2 overlap.before.le)
  have earlierGood : InitiatesUseCompletedLinks W r overlap.service :=
    fun k before => good k (before.trans overlap.before)
  obtain ⟨l,stage,a,t,x,u,tail,sa,aj,stageEvent,queued,sent,head,fits | ⟨h,earlier,probe,drop | stale⟩⟩ :=
    first_completed_join_tag_or_stale_probe W run distinct onePort overlap.completed overlap.fresh
      earlierForest earlierGood (fun k prior => counts k (prior.trans_lt overlap.before))
  · exact ⟨l,stage,a,t,x,u,tail,sa,aj,stageEvent,queued,sent,head,Or.inl fits⟩
  · obtain ⟨k,_,prior,decreases⟩ := drop
    exact (Nat.not_lt_of_ge (noPriorDrop k (prior.trans overlap.before) (W.target overlap.port)) decreases).elim
  · obtain ⟨hLt, k, hk1, hk2, v, p, tag, core, rest, ev, hd, _⟩ := stale
    exact ⟨l,stage,a,t,x,u,tail,sa,aj,stageEvent,queued,sent,head,Or.inr ⟨h,earlier,probe,hLt,k,hk1,hk2,v,p,tag,core,rest,ev,hd⟩⟩

/-- With no earlier level drop, a first completed Connect either
still carries the sender's installed level or the sender has crossed
above it by installing an Initiate across another completed link. -/
theorem JoinCompletedAt.sender_tag_or_higher_installation
    (W : WeightedLinks Node Port) {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network W.toLinks)) {n e j}
    (completed : JoinCompletedAt W.toLinks r e j)
    (fresh : ¬ (CompletedJoinGraph W r j).Adj (W.source e) (W.target e))
    (before : j < n) (good : InitiatesUseCompletedLinks W r n)
    (noPriorDrop : ∀ k < n, ∀ i, (r.stateAt k (.inl i)).level ≤ (r.stateAt (k+1) (.inl i)).level) :
    let src := W.source e
    ∃ l a d t u labels,
      a < d ∧ d < j ∧
      r.events.get? a = some (.send e (.connect l),t) ∧
      r.events.get? d = some (.receive e (.connect l),u) ∧
      inboxOccurrences W.toLinks r (W.target e) j = (d,W.reverse e,.connect l) :: labels ∧
      WireOccurrenceMatch r e a d ∧
      ((r.stateAt j (.inl src)).level = l ∨
        ∃ k, a < k ∧ k < j ∧ (r.stateAt k (.inl src)).level ≤ l ∧
          l < (r.stateAt (k+1) (.inl src)).level ∧
          ∃ p, p ≠ e ∧ W.source p = src ∧
            InstallsOn r src k p ∧
            (CompletedJoinGraph W r k).Adj src (W.target p)) := by
  let src := W.source e
  obtain ⟨l,a,d,t,u,tail,labels,ad,dj,sent,received,head,ordinal,level,_⟩ := completed.wire_origin run
  refine ⟨l,a,d,t,u,labels,ad,dj,sent,received,head,ordinal,?_⟩
  have ordered {x y : Nat} (order : x ≤ y) (bound : y ≤ j) :
      (r.stateAt x (.inl src)).level ≤ (r.stateAt y (.inl src)).level := by
    induction order with
    | refl => exact le_rfl
    | @step k _ ih =>
      exact (ih ((Nat.le_succ k).trans bound)).trans
        (noPriorDrop k ((Nat.lt_of_succ_le bound).trans before) src)
  have atLeast := level.trans_le (ordered (ad.trans dj).le le_rfl)
  rcases atLeast.eq_or_lt with equal | greater
  · exact Or.inl equal.symm
  · obtain ⟨k,fromSend,early,pre,v,p,l',f,mode,rest,service,input,installed,after⟩ :=
      level_threshold_crossing_has_initiate run (ad.trans dj).le (by rw [← level]; exact Nat.lt_succ_self _)
        (show l+1 ≤ (r.stateAt j (.inl src)).level from greater)
    have ak : a < k := by
      rcases fromSend.eq_or_lt with same | later
      · have conflict := congrArg Prod.fst (Option.some.inj (sent.symm.trans (same ▸ service)))
        cases conflict
      · exact later
    have post : r.stateAt (k+1) = v := by simp only [Path.stateAt,service]
    have pOwner := (inbox_packet_has_receive run k (input ▸ List.mem_cons_self ..)).1
    obtain ⟨receipt,arrives,_,rx,_,received⟩ := inbox_head_occurrence_has_delivery W.toLinks run input
    obtain ⟨b,transmitted,s,physical,_⟩ := receive_has_wire_occurrence run received
    have bk := transmitted.trans arrives
    have edgeAtSend := good b (bk.trans (early.trans before)) _ _ _ _ _ physical
    rw [W.source_reverse,W.target_reverse,pOwner] at edgeAtSend
    have linked := completed_join_graph_mono W bk.le edgeAtSend.symm
    have different : p ≠ e := by
      intro same
      have atJoin := completed_join_graph_mono W early.le linked
      exact fresh (by simpa only [same,src] using atJoin)
    exact Or.inr ⟨k,ak,early,Nat.le_of_lt_succ pre,by rw [post,installed]; exact after,
      p,different,pOwner,⟨v,l',f,mode,rest,service,input⟩,linked⟩


end DistributedAlgorithms.GHS.Protocol

