import DistributedAlgorithms.IOA.AsyncGHSRelayRank
import DistributedAlgorithms.IOA.AsyncGHSInstallationFiniteness
import DistributedAlgorithms.IOA.AsyncGHSOutboxFlush
import DistributedAlgorithms.IOA.AsyncGHSInitiateLevel

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

private def InitiateOn (r : Path (Config Node Port) (Action Node Port)) (p : Port) (n : Nat) : Prop :=
  ∃ l f mode t, r.events.get? n = some (.send p (.initiate l f mode),t)

private theorem uniform_finite_index_bound {α : Type} [Finite α] {P : α → Nat → Prop}
    (individual : ∀ q, ∃ b, ∀ n, P q n → n < b) :
    ∃ bound, ∀ q n, P q n → n < bound := by
  classical
  let bound (q : α) := (individual q).choose
  obtain ⟨last,upper⟩ := (Set.finite_range bound).bddAbove
  exact ⟨last,fun q n h => ((individual q).choose_spec n h).trans_le (upper ⟨q,rfl⟩)⟩

private theorem bounded_installation_origins (run : r.IsExecution (network G))
    {P : Port → Prop} {cutoff : Nat}
    (finiteInput : ∀ p n, P p → InitiateOn r p n → n < cutoff) :
    ∃ b, ∀ j (origin : InstallationOrigin G r j), P origin.wire → j < b := by
  classical
  let selected := {j : Nat | ∃ origin : InstallationOrigin G r j, P origin.wire}
  let origin (j : selected) := j.property.choose
  let toSend (j : selected) : Fin cutoff :=
    ⟨(origin j).sentAt,finiteInput _ _ j.property.choose_spec
      ⟨_,_,_,_,(origin j).sent⟩⟩
  have injection : Function.Injective toSend := by
    intro i j equal
    exact Subtype.ext ((origin i).same_send_same_service run (origin j) (congrArg Fin.val equal))
  let finite : Finite selected := Finite.of_injective toSend injection
  obtain ⟨last,upper⟩ := (Set.toFinite selected).bddAbove
  exact ⟨last+1,fun j actual selected => Nat.lt_succ_of_le (upper ⟨actual,selected⟩)⟩

private theorem completed_connect_direction_bounded (run : r.IsExecution (network G)) (p : Port) :
    ∃ b, ∀ j u level tail, r.events.get? j = some (.internal (G.source p) (),u) →
      (r.stateAt j (.inl (G.source p))).inbox = (p,.connect level) :: tail →
      CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail} p level → j < b := by
  classical
  by_cases someCompletion : ∃ j u level tail, r.events.get? j = some (.internal (G.source p) (),u) ∧
      (r.stateAt j (.inl (G.source p))).inbox = (p,.connect level) :: tail ∧
      CompletedConnect (G.incident (G.source p)) G.weight
        {r.stateAt j (.inl (G.source p)) with inbox := tail} p level
  · obtain ⟨j,u,l,tail,event,head,done⟩ := someCompletion
    refine ⟨j+1,fun k v m rest actual front completed => ?_⟩
    have same := completed_connect_index_unique run actual front completed event head done
    exact same.symm ▸ Nat.lt_succ_self j
  · exact ⟨0,fun j u l tail event head done =>
      (someCompletion ⟨j,u,l,tail,event,head,done⟩).elim⟩

private theorem physical_initiate_uses_forest_edge (W : WeightedLinks Node Port)
    (run : r.IsExecution (network W.toLinks)) {H : SimpleGraph Node}
    (contained : ∀ n, BranchGraph W (r.stateAt n) ≤ H)
    {n p} (sent : InitiateOn r p n) : H.Adj (W.source p) (W.target p) := by
  obtain ⟨l,f,m,t,event⟩ := sent
  apply contained (n+1)
  exact initiated_edge_in_branch_graph W run ⟨p,rfl,rfl,n,Nat.lt_succ_self n,l,f,m,t,event⟩

section Fair

variable [Countable Node] [Countable Port] [Finite Node] [Finite Port]

/-- Under weak fairness and continued liveness, an acyclic graph
containing all actual Branch edges bounds every physical Initiate
send in a finite prefix. Neither levels nor message tags need a
separate bound. -/
theorem forest_initiate_send_indices_bounded
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    {H : SimpleGraph Node} (forest : H.IsAcyclic)
    (contained : ∀ n, BranchGraph W (r.stateAt n) ≤ H) :
    ∃ bound, ∀ n, IsInitiateSend r n → n < bound := by
  classical
  let rank (p : Port) := (relaySourceSide H (W.source p) (W.target p)).ncard
  have perPort (p : Port) : ∃ b, ∀ n, InitiateOn r p n → n < b := by
    refine (measure rank).wf.induction (C := fun e => ∃ b, ∀ n, InitiateOn r e n → n < b) p ?_
    intro e ih
    by_cases adjacent : H.Adj (W.source e) (W.target e)
    · let predecessor (q : Port) :=
        H.Adj (W.source q) (W.target q) ∧ W.target q = W.source e ∧ W.source q ≠ W.target e
      have earlierPorts (q : Port) : ∃ b, ∀ n, predecessor q ∧ InitiateOn r q n → n < b := by
        by_cases eligible : predecessor q
        · obtain ⟨before,touch,different⟩ := eligible
          have smaller : rank q < rank e := by
            have next : H.Adj (W.target q) (W.target e) := touch.symm ▸ adjacent
            have grew := relaySourceSide_card_lt H forest before next different
            change (relaySourceSide H (W.source q) (W.target q)).ncard <
              (relaySourceSide H (W.source e) (W.target e)).ncard
            simpa only [touch] using grew
          obtain ⟨b,cut⟩ := ih q smaller
          exact ⟨b,fun n h => cut n h.2⟩
        · exact ⟨0,fun n h => (eligible h.1).elim⟩
      obtain ⟨relaySendBound,relayInputs⟩ := uniform_finite_index_bound earlierPorts
      obtain ⟨relayStageBound,relayStage⟩ :=
        bounded_installation_origins fair.1 (fun q n eligible hit => relayInputs q n ⟨eligible,hit⟩)
      obtain ⟨seedBound,seedStage⟩ := completed_connect_direction_bounded fair.1 e
      let start := max relayStageBound seedBound
      obtain ⟨finish,flush⟩ := fair_live_outbox_flush fair (first := start)
        (i := W.source e) (fun n _ => live n (W.source e))
      obtain ⟨fromStart,empty⟩ := flush.empty_at_end
      refine ⟨finish,fun n initiated => ?_⟩
      obtain ⟨l,f,m,t,sent⟩ := initiated
      obtain ⟨j,prior,u,service,queued,origin⟩ := sent_initiate_handler_cases fair.1 sent
      have stageBound : j < start := by
        rcases origin with ⟨_,p,tail,other,head⟩ | ⟨k,tail,head,done,_⟩
        · obtain ⟨input,wire⟩ := installation_has_origin_on_input_wire fair.1 service head
          obtain ⟨owns,_,_,_,_⟩ := inbox_packet_has_receive fair.1 j (head ▸ List.mem_cons_self ..)
          have atTarget : W.target input.wire = W.source e := by
            rw [wire,W.target_reverse]
            exact owns
          have notReturn : W.source input.wire ≠ W.target e := by
            rw [wire,W.source_reverse]
            exact fun eq => other (onePort owns eq)
          have inputEdge := physical_initiate_uses_forest_edge W fair.1 contained
            ⟨_,_,_,_,input.sent⟩
          exact (relayStage j input ⟨inputEdge,atTarget,notReturn⟩).trans_le (le_max_left _ _)
        · exact (seedStage j u k tail service head done).trans_le (le_max_right _ _)
      by_contra! notEarlier
      have pending := queued finish (stageBound.trans_le fromStart) notEarlier
      simp [empty] at pending
    · exact ⟨0,fun n h => (adjacent (physical_initiate_uses_forest_edge W fair.1 contained h)).elim⟩
  obtain ⟨bound,all⟩ := uniform_finite_index_bound perPort
  refine ⟨bound,?_⟩
  intro n actual
  obtain ⟨p,l,f,m,t,event⟩ := actual
  exact all p n ⟨l,f,m,t,event⟩

/-- Forestness at every actual state suffices for a common forest.
The monotone history is directed, so a finite cycle in its union
would already occur in one of its states. -/
theorem initiate_send_indices_bounded_of_branch_forest
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ bound, ∀ n, IsInitiateSend r n → n < bound := by
  let marks (n : Nat) := BranchGraph W (r.stateAt n)
  let history := Set.range marks
  have ordered : DirectedOn (· ≤ ·) history := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact ⟨marks (max i j),⟨max i j,rfl⟩,
      branch_graph_mono W fair.1.2 (le_max_left i j),
      branch_graph_mono W fair.1.2 (le_max_right i j)⟩
  have allForest : ∀ H ∈ history, H.IsAcyclic := by
    rintro _ ⟨n,rfl⟩
    exact forest n
  exact forest_initiate_send_indices_bounded W fair live onePort
    (isAcyclic_sSup_of_isAcyclic_directedOn history allForest ordered)
    (fun n => le_sSup (show marks n ∈ history from ⟨n,rfl⟩))

/-- In a live fair run with acyclic Branch history, the actual
fragment level, core and parent eventually settle at every node. -/
theorem stable_metadata_of_branch_forest
    (W : WeightedLinks Node Port) (fair : r.IsFairExecution (tasks W.toLinks))
    (live : ∀ n i, (r.stateAt n (.inl i)).stopped = false)
    (onePort : ∀ {q p}, W.source q = W.source p → W.target q = W.target p → q = p)
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic) :
    ∃ bound, ∀ n, bound ≤ n → ∀ i,
      (r.stateAt n (.inl i)).core = (r.stateAt bound (.inl i)).core ∧
      (r.stateAt n (.inl i)).level = (r.stateAt bound (.inl i)).level ∧
      (r.stateAt n (.inl i)).parent = (r.stateAt bound (.inl i)).parent := by
  obtain ⟨cutoff,sends⟩ := initiate_send_indices_bounded_of_branch_forest W fair live onePort forest
  exact bounded_initiate_sends_give_stable_metadata fair.1 sends



end Fair

end DistributedAlgorithms.GHS.Protocol

