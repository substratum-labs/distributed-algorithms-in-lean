import DistributedAlgorithms.IOA.AsyncBroadcastAckOccurrences
import Mathlib.Data.Fintype.Card

namespace DistributedAlgorithms.AsyncBroadcastAck

open IOA
open AsyncSpanningTree (Wiring ParentRel)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge] [Fintype Node]
variable {G : Wiring Node Edge} {root : Node} {value : Nat} {input : Node → Nat}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private abbrev execTasks := tasks G root value input

private theorem disabled_locally {state : Config Node Edge}
    (quiet : ∀ job, ¬ (execTasks (G := G) (root := root) (value := value) (input := input)).Enabled job state)
    (component : PointToPoint.Component Node Edge)
    (job : (PointToPoint.localTasks (endpoints G root value input)
      (fun i => processTasks G root value (input i) i) component).Task) :
    ¬ (PointToPoint.localTasks (endpoints G root value input)
      (fun i => processTasks G root value (input i) i) component).Enabled job (state component) := by
  intro enabled
  exact quiet ⟨component,job⟩
    ((family_task_enabled_iff (PointToPoint.compatible (endpoints G root value input))
      (PointToPoint.localTasks (endpoints G root value input)
        (fun i => processTasks G root value (input i) i)) state component job).mpr enabled)

private theorem sent_delivered_before (fair : r.IsFairExecution (tasks G root value input))
    {cut k : Nat} (rest : ∀ j ≥ cut, r.events.get? j = none)
    {e : Edge} {m : Packet} {t : Config Node Edge} (hit : r.events.get? k = some (.send e m,t)) :
    ∃ j < cut, ∃ s, r.events.get? j = some (.receive e m,s) := by
  obtain ⟨j,_,s,received,_⟩ := PointToPoint.network_send_eventually_received
    (endpoints G root value input) (fun i => processTasks G root value (input i) i) r e fair hit
  have earlier : j < cut := by
    by_contra! notBefore
    rw [rest j notBefore] at received
    contradiction
  exact ⟨j,earlier,s,received⟩

private theorem quiet_search_received (fair : r.IsFairExecution (tasks G root value input))
    (live : NoStops r) {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    (quiet : ∀ job, ¬ (tasks G root value input).Enabled job (r.stateAt k))
    (e : Edge) (ownerJoined : joined (r.stateAt k) (G.source e))
    (eligible : e ∈ outgoing G (G.source e) (node (r.stateAt k) (G.source e))) :
    ∃ j < k, ∃ m s, r.events.get? j = some (.receive e (.search m),s) := by
  let i := G.source e
  let localState := node (r.stateAt k) i
  obtain ⟨m,payload⟩ := Option.isSome_iff_exists.mp ownerJoined
  have sent : localState.sent e = true := by
    cases already : localState.sent e with
    | true => rfl
    | false =>
      exfalso
      apply disabled_locally quiet (.inl i) (.inl (⟨e,rfl⟩,sendKind (.search m)))
      exact ⟨.send e (.search m), {localState with sent := (Function.update localState.sent e true)},
        ⟨⟨e,rfl⟩,rfl,rfl⟩,eligible,running fair.1 live k i,payload,already,rfl⟩
  obtain ⟨j,_,payload,s,hit⟩ := (sent_search_iff fair.1 e k).mp sent
  obtain ⟨arrival,before,t,received⟩ := sent_delivered_before fair rest hit
  exact ⟨arrival,before,payload,t,received⟩

omit [Fintype Node] in
theorem first_search (run : r.IsExecution (network G root value input)) (live : NoStops r)
    (e : Edge) {k : Nat} (someReceipt : ∃ j < k, ∃ m t, r.events.get? j = some (.receive e (.search m),t)) :
    joined (r.stateAt k) (G.target e) ∧
      ((node (r.stateAt k) (G.target e)).parent = some e ∨
        ∃ cut ≤ k, (node (r.stateAt cut) (G.target e)).refusals (G.reverse e) = true) := by
  classical
  let i := G.target e
  let hitAt : Nat → Prop := fun j => ∃ m t, r.events.get? j = some (.receive e (.search m),t)
  have existsHit : ∃ j, hitAt j := by
    obtain ⟨j,_,m,t,hit⟩ := someReceipt
    exact ⟨j,m,t,hit⟩
  let j := Nat.find existsHit
  have before : j < k := by
    obtain ⟨p,lt,m,t,hit⟩ := someReceipt
    exact (Nat.find_min' existsHit ⟨m,t,hit⟩).trans_lt lt
  obtain ⟨payload,t,occurs⟩ := Nat.find_spec existsHit
  have unmarked : (node (r.stateAt j) i).heard e = false := by
    cases known : (node (r.stateAt j) i).heard e with
    | false => rfl
    | true =>
      obtain ⟨earlier,strict,other,u,seen⟩ := (heard_search_iff run live e j).mp known
      have impossible := Nat.find_min' existsHit ⟨other,u,seen⟩
      exact (Nat.not_le_of_lt strict impossible).elim
  have received : node (r.stateAt (j+1)) i = searchReceived G root i e payload (node (r.stateAt j) i) := by
    rw [Path.poststate occurs]
    exact (owner_step (run.2 _ _ _ occurs)).2
  have atReceive : joined (r.stateAt (j+1)) i ∧
      ((node (r.stateAt (j+1)) i).parent = some e ∨
        (node (r.stateAt (j+1)) i).refusals (G.reverse e) = true) := by
    have alive := running run live j i
    unfold joined
    rw [received]
    simp only [searchReceived,alive,unmarked,Bool.false_or,Bool.false_eq_true,ite_false]
    split
    · exact ⟨rfl,Or.inl rfl⟩
    · rename_i rejects
      have joinedBefore : joined (r.stateAt j) i := by
        by_cases atRoot : i = root
        · exact atRoot.symm ▸ (rooted_joined run j).1
        · cases current : (node (r.stateAt j) i).payload with
          | none => exact (rejects ⟨atRoot,current⟩).elim
          | some v => simp [joined,current]
      refine ⟨joinedBefore,Or.inr ?_⟩
      simp
  have timeOrder := Nat.succ_le_of_lt before
  have stable := joined_node_stable run timeOrder atReceive.1
  refine ⟨?_,?_⟩
  · unfold joined at *
    rw [stable.2]
    exact atReceive.1
  · rcases atReceive.2 with parent | negative
    · exact Or.inl (stable.1.trans parent)
    · exact Or.inr ⟨j+1,timeOrder,negative⟩

private theorem quiet_discovered (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    (quiet : ∀ job, ¬ (tasks G root value input).Enabled job (r.stateAt k))
    {i : Node} (path : Relation.ReflTransGen (Neighbor G) root i) : joined (r.stateAt k) i := by
  induction path with
  | refl => exact (rooted_joined fair.1 k).1
  | @tail u v _ link prior =>
    obtain ⟨e,source,target⟩ := link
    subst u
    subst v
    by_cases eligible : (node (r.stateAt k) (G.source e)).parent.map G.reverse ≠ some e
    · have member : e ∈ outgoing G (G.source e) (node (r.stateAt k) (G.source e)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,eligible⟩
      exact (first_search fair.1 live e (quiet_search_received fair live rest quiet e prior member)).1
    · push Not at eligible
      cases before : (node (r.stateAt k) (G.source e)).parent with
      | none => simp [before] at eligible
      | some p =>
        rw [before] at eligible
        have eq : G.reverse p = e := Option.some.inj eligible
        rw [← eq,G.target_reverse]
        exact (((rooted_joined fair.1 k).2.2 _ prior).2 p before).2

private theorem answer_present (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    {j : Nat} {wire : Edge} {response : Reply} {t : Config Node Edge}
    (sent : r.events.get? j = some (.send wire (.answer response),t)) :
    ((node (r.stateAt k) (G.target wire)).replies (G.reverse wire)).isSome := by
  obtain ⟨arrives,before,s,hit⟩ := sent_delivered_before fair rest sent
  obtain ⟨answer,stored⟩ := answer_records_reply fair.1 live hit
  have known : (node (r.stateAt (arrives+1)) (G.target wire)).replies (G.reverse wire) = some answer := by
    rwa [Path.poststate hit]
  exact Option.isSome_iff_exists.mpr ⟨answer,reply_persists fair.1 (Nat.succ_le_of_lt before) known⟩

private theorem negative_answers (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    (quiet : ∀ job, ¬ (tasks G root value input).Enabled job (r.stateAt k))
    {e : Edge} {start : Nat} (earlier : start ≤ k)
    (pending : (node (r.stateAt start) (G.target e)).refusals (G.reverse e) = true) :
    ((node (r.stateAt k) (G.source e)).replies e).isSome := by
  classical
  let wire := G.reverse e
  let i := G.target e
  have sourceWire : G.source wire = i := G.source_reverse e
  have replied : ∃ j < k, ∃ t, r.events.get? j = some (.send wire (.answer .nonChild),t) := by
    by_contra! none
    have still := pending_refusal_at fair.1 wire earlier (by simpa [sourceWire] using pending) none
    rw [sourceWire] at still
    apply disabled_locally quiet (.inl i) (.inl (⟨wire,sourceWire⟩,sendKind (.answer .nonChild)))
    exact ⟨.send wire (.answer .nonChild),
      {node (r.stateAt k) i with refusals := (Function.update (node (r.stateAt k) i).refusals wire false)},
      ⟨⟨wire,sourceWire⟩,rfl,rfl⟩,sourceWire,running fair.1 live k i,still,rfl⟩
  obtain ⟨j,_,t,sent⟩ := replied
  have record := answer_present fair live rest sent
  simpa [wire,G.target_reverse,G.reverse_reverse] using record

private theorem positive_answers (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    (quiet : ∀ job, ¬ (tasks G root value input).Enabled job (r.stateAt k))
    {e : Edge} (parent : (node (r.stateAt k) (G.target e)).parent = some e)
    (readyChild : ready G (G.target e) (node (r.stateAt k) (G.target e))) :
    ((node (r.stateAt k) (G.source e)).replies e).isSome := by
  let i := G.target e
  let wire := G.reverse e
  have sourceWire : G.source wire = i := G.source_reverse e
  have nonroot : i ≠ root := by
    intro atRoot
    change G.target e = root at atRoot
    rw [atRoot,(rooted_joined fair.1 k).2.1] at parent
    contradiction
  have complete : (node (r.stateAt k) i).completed = true := by
    cases done : (node (r.stateAt k) i).completed with
    | true => rfl
    | false =>
      exfalso
      let result := aggregate G (input i) i (node (r.stateAt k) i)
      apply disabled_locally quiet (.inl i)
        (.inl (⟨wire,sourceWire⟩,sendKind (.answer (.childComplete result))))
      exact ⟨.send wire (.answer (.childComplete result)),
        {node (r.stateAt k) i with completed := true},
        ⟨⟨wire,sourceWire⟩,rfl,rfl⟩,sourceWire,nonroot,running fair.1 live k i,done,
        by rw [parent]; rfl,readyChild,rfl,rfl⟩
  obtain ⟨j,before,a,t,hit,completes⟩ := completion_occurrence fair.1 k i complete
  cases a with
  | respond v result =>
    have ident : v = i := completes
    subst v
    exact (nonroot (owner_step (fair.1.2 _ _ _ hit)).2.1).elim
  | send d m =>
    cases m with
    | search _ => exact completes.elim
    | answer reply =>
      cases reply with
      | nonChild => exact completes.elim
      | childComplete result =>
        have source : G.source d = i := completes
        have facts := owner_step (fair.1.2 _ _ _ hit)
        have parentAtSend : (node (r.stateAt j) (G.source d)).parent.map G.reverse = some d :=
          facts.2.2.2.2.1
        rw [source] at parentAtSend
        have sendsOnWire : d = wire := by
          cases choice : (node (r.stateAt j) i).parent with
          | none => simp [choice] at parentAtSend
          | some p =>
            have same : p = e := Option.some.inj ((parent_persists fair.1 before.le choice).symm.trans parent)
            subst p
            rw [choice] at parentAtSend
            exact (Option.some.inj parentAtSend).symm
        subst d
        have record := answer_present fair live rest hit
        simpa [wire,G.target_reverse,G.reverse_reverse] using record
  | receive | stop | internal | invoke => exact completes.elim

private theorem ready_at_quiescence (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    {k : Nat} (rest : ∀ j ≥ k, r.events.get? j = none)
    (quiet : ∀ job, ¬ (tasks G root value input).Enabled job (r.stateAt k))
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) (i : Node) :
    ready G i (node (r.stateAt k) i) := by
  let parent := ParentRel G (fun j => (node (r.stateAt k) j).parent)
  let below (c p : Node) := Relation.TransGen parent p c
  have unrolled := (parent_wellFounded fair.1 k).transGen
  let : IsTrans Node below := ⟨fun _ _ _ a b => b.trans a⟩
  let : Std.Irrefl below := ⟨fun q => unrolled.irrefl.irrefl q⟩
  have wellFounded : WellFounded below := Finite.wellFounded_of_trans_of_irrefl _
  induction i using wellFounded.induction with
  | h i ih =>
    have joinedI := quiet_discovered fair live rest quiet (connected i)
    refine ⟨joinedI,?_⟩
    intro e member
    have source : G.source e = i := (Finset.mem_filter.mp member).2.1
    subst i
    have arrived := quiet_search_received fair live rest quiet e joinedI member
    rcases (first_search fair.1 live e arrived).2 with child | ⟨when,earlier,refusal⟩
    · have precedes : below (G.target e) (G.source e) := .single ⟨e,child,rfl⟩
      exact positive_answers fair live rest quiet child (ih _ precedes)
    · exact negative_answers fair live rest quiet earlier refusal

/-- A finite connected graph under weak fairness gives an actual root
completion whose aggregate is the largest original contribution. -/
theorem fair_root_completes (fair : r.IsFairExecution (tasks G root value input)) (live : NoStops r)
    (connected : ∀ i, Relation.ReflTransGen (Neighbor G) root i) :
    ∃ k result t, r.events.get? k = some (.respond root result,t) ∧
      (∀ i, (node (r.stateAt k) i).payload = some value ∧ input i ≤ result) ∧
      ∃ i, result = input i := by
  obtain ⟨k,rest,quiet⟩ := eventually_quiescent fair live
  have readyRoot := ready_at_quiescence fair live rest quiet connected root
  have complete : (node (r.stateAt k) root).completed = true := by
    cases done : (node (r.stateAt k) root).completed with
    | true => rfl
    | false =>
      exfalso
      apply disabled_locally quiet (.inl root) (.inr ())
      exact ⟨.respond root (aggregate G (input root) root (node (r.stateAt k) root)),
        {node (r.stateAt k) root with completed := true},⟨rfl,rfl⟩,
        rfl,rfl,running fair.1 live k root,done,readyRoot,rfl,rfl⟩
  obtain ⟨j,_,a,t,hit,completed⟩ := completion_occurrence fair.1 k root complete
  cases a with
  | respond i result =>
    have ident : i = root := completed
    subst i
    exact ⟨j,result,t,hit,root_report_maximum fair.1 connected hit⟩
  | send e packet =>
    cases packet with
    | search _ => exact completed.elim
    | answer response =>
      cases response with
      | nonChild => exact completed.elim
      | childComplete result =>
        have source : G.source e = root := completed
        have nonroot : G.source e ≠ root := (owner_step (fair.1.2 _ _ _ hit)).2.1
        exact (nonroot source).elim
  | receive | stop | internal | invoke => exact completed.elim

end DistributedAlgorithms.AsyncBroadcastAck
