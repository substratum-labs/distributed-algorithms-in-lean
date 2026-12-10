import DistributedAlgorithms.IOA.AsyncGHSInitiateStagingCount
import DistributedAlgorithms.IOA.AsyncGHSInitiateCountRecurrence
import Mathlib.Data.Fintype.Option

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

/-- The physical transmissions of Initiate on an oriented port before
the observation boundary. Equal payloads at different steps stay distinct. -/
def InitiateSendsOn (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (p : Port) :=
  {a : Fin n // ∃ l f mode t, r.events.get? a.val = some (.send p (.initiate l f mode),t)}

private noncomputable instance initiateSendsOnFintype (n : Nat) (q : Port) :
    Fintype (InitiateSendsOn r n q) := by
  classical
  unfold InitiateSendsOn
  exact inferInstance

private abbrev RelayCharges (r : Path (Config Node Port) (Action Node Port)) (n : Nat)
    (predecessors : Finset Port) :=
  Option (Σ q : predecessors, InitiateSendsOn r n q.val)

private structure InitiateCharge (G : Links Node Port)
    (r : Path (Config Node Port) (Action Node Port)) (n : Nat) (p : Port) (a : Nat)
    (predecessors : Finset Port) where
  level : Nat
  core : Nat
  mode : Mode
  sentState : Config Node Port
  sent : r.events.get? a = some (.send p (.initiate level core mode),sentState)
  stage : Nat
  stagedBefore : stage < a
  window : ∀ h, stage < h → h ≤ a → (p,Packet.initiate level core mode) ∈
    (r.stateAt h (.inl (G.source p))).outbox
  charge : RelayCharges r n predecessors
  origin : match charge with
    | none => ∃ t k tail, r.events.get? stage = some (.internal (G.source p) (),t) ∧
        (r.stateAt stage (.inl (G.source p))).inbox = (p,.connect k) :: tail ∧
        CompletedConnect (G.incident (G.source p)) G.weight
          {r.stateAt stage (.inl (G.source p)) with inbox := tail} p k
    | some prior => ∃ input : InstallationOrigin G r stage, input.sentAt = prior.2.val.val

private theorem initiate_charges_separate_sends (run : r.IsExecution (network G))
    {n p a b predecessors} (x : InitiateCharge G r n p a predecessors)
    (y : InitiateCharge G r n p b predecessors) (equal : x.charge = y.charge) : a = b := by
  have stageEqual : x.stage = y.stage := by
    cases kind : x.charge with
    | none =>
      have other : y.charge = none := equal.symm.trans kind
      have ox := x.origin
      have oy := y.origin
      rw [kind] at ox
      rw [other] at oy
      obtain ⟨t,k,tail,first,firstHead,firstDone⟩ := ox
      obtain ⟨u,l,rest,second,secondHead,secondDone⟩ := oy
      exact completed_connect_index_unique run first firstHead firstDone second secondHead secondDone
    | some prior =>
      have other : y.charge = some prior := equal.symm.trans kind
      have ox := x.origin
      have oy := y.origin
      rw [kind] at ox
      rw [other] at oy
      obtain ⟨first,firstIndex⟩ := ox
      obtain ⟨second,secondIndex⟩ := oy
      exact first.same_send_same_service run second (firstIndex.trans secondIndex.symm)
  exact initiate_sends_with_common_staging_are_equal run x.stagedBefore
    (stageEqual.symm ▸ y.stagedBefore) x.sent y.sent x.window (stageEqual.symm ▸ y.window)

private def relayPredecessors [Fintype Port] (W : WeightedLinks Node Port)
    (H : SimpleGraph Node) [DecidableRel H.Adj] (p : Port) : Finset Port :=
  Finset.univ.filter fun q => H.Adj (W.source q) (W.target q) ∧
    W.target q = W.source p ∧ W.source q ≠ W.target p

private theorem send_is_branch_adjacent
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    {a n p l f mode t} (before : a < n)
    (sent : r.events.get? a = some (.send p (.initiate l f mode),t)) :
    (BranchGraph W (r.stateAt n)).Adj (W.source p) (W.target p) :=
  initiated_edge_in_branch_graph W run ⟨p,rfl,rfl,a,before,l,f,mode,t,sent⟩

private theorem physical_initiate_has_count_charge [Fintype Port]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    {n p} [DecidableRel (BranchGraph W (r.stateAt n)).Adj]
    (a : InitiateSendsOn r n p) :
    Nonempty (InitiateCharge W.toLinks r n p a.val.val
      (relayPredecessors W (BranchGraph W (r.stateAt n)) p)) := by
  obtain ⟨l,f,mode,t,sent⟩ := a.property
  obtain ⟨j,stageBefore,u,service,window,kind⟩ := sent_initiate_handler_cases run sent
  rcases kind with ⟨_,q,tail,different,head⟩ | ⟨k,tail,head,completed,_⟩
  · obtain ⟨input,wire⟩ := installation_has_origin_on_input_wire run service head
    obtain ⟨owner,_,_,_,_⟩ := inbox_packet_has_receive run j (head ▸ List.mem_cons_self ..)
    have target : W.target input.wire = W.source p := by rw [wire,W.target_reverse]; exact owner
    have nonreturning : W.source input.wire ≠ W.target p := by
      rw [wire,W.source_reverse]
      exact fun eq => different (onePort owner eq)
    have receiptBefore := (inbox_occurrence_label_is_delivery W.toLinks
      (input.head.symm ▸ List.mem_cons_self ..)).1
    obtain ⟨actual,physicalBefore,v,physicalSent,ordinal⟩ := receive_has_wire_occurrence run input.delivered
    have sameIndex := wire_occurrence_send_unique input.sent physicalSent input.ordinal ordinal
    have inputBefore : input.sentAt < n := by
      rw [sameIndex]
      exact physicalBefore.trans (receiptBefore.trans (stageBefore.trans a.val.isLt))
    have inputEdge := send_is_branch_adjacent W run inputBefore input.sent
    have member : input.wire ∈ relayPredecessors W (BranchGraph W (r.stateAt n)) p :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,inputEdge,target,nonreturning⟩
    let older : InitiateSendsOn r n input.wire :=
      ⟨⟨input.sentAt,inputBefore⟩,input.level,input.core,input.mode,input.sentState,input.sent⟩
    exact ⟨⟨l,f,mode,t,sent,j,stageBefore,window,some ⟨⟨input.wire,member⟩,older⟩,input,rfl⟩⟩
  · exact ⟨⟨l,f,mode,t,sent,j,stageBefore,window,none,u,k,tail,service,head,completed⟩⟩

/-- Count actual outgoing Initiates by an injection into one connect
completion or a physical incoming Initiate on a non-returning port.
Different outgoing physical sends use different charges. -/
theorem physical_initiate_counts_obey_relay_budget [Fintype Port]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) [DecidableRel (BranchGraph W (r.stateAt n)).Adj] (p : Port) :
    Nat.card (InitiateSendsOn r n p) ≤
      1 + ∑ q ∈ relayPredecessors W (BranchGraph W (r.stateAt n)) p,
        Nat.card (InitiateSendsOn r n q) := by
  classical
  let predecessors := relayPredecessors W (BranchGraph W (r.stateAt n)) p
  let charge (a : InitiateSendsOn r n p) :=
    Classical.choice (physical_initiate_has_count_charge W run onePort a)
  let toCharge (a : InitiateSendsOn r n p) : RelayCharges r n predecessors := (charge a).charge
  have injective : Function.Injective toCharge := by
    intro a b equal
    exact Subtype.ext (Fin.ext (initiate_charges_separate_sends run (charge a) (charge b) equal))
  have bound := Nat.card_le_card_of_injective toCharge injective
  have amount : Nat.card (RelayCharges r n predecessors) =
      1 + ∑ q ∈ predecessors, Nat.card (InitiateSendsOn r n q) := by
    unfold RelayCharges
    simp only [Nat.card_eq_fintype_card,Fintype.card_option,Fintype.card_sigma,
      Finset.univ_eq_attach,Nat.add_comm]
    rw [Finset.sum_attach predecessors (fun q => Fintype.card (InitiateSendsOn r n q))]
  exact bound.trans_eq amount

/-- In any finite prefix with an acyclic Branch graph at its end,
actual Initiates on each marked oriented port are bounded by the
number of nodes on its source side. Fairness is not required. -/
theorem physical_initiates_on_port_le_forest_source_side [Fintype Port] [Finite Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) (p : Port)
    (adjacent : (BranchGraph W (r.stateAt n)).Adj (W.source p) (W.target p)) :
    Nat.card (InitiateSendsOn r n p) ≤
      (relaySourceSide (BranchGraph W (r.stateAt n)) (W.source p) (W.target p)).ncard := by
  classical
  apply relay_counts_bounded_by_forest_source_side W forest onePort
    (fun q => Nat.card (InitiateSendsOn r n q))
    (relayPredecessors W (BranchGraph W (r.stateAt n))) _ _ p adjacent
  · intro a b eligible
    exact (Finset.mem_filter.mp eligible).2
  · intro q _
    exact physical_initiate_counts_obey_relay_budget W run onePort n q

/-- The indices of all actual Initiate sends before state n. -/
def InitiateSends (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :=
  {a : Fin n // IsInitiateSend r a.val}

instance (r : Path (Config Node Port) (Action Node Port)) (n : Nat) :
    Finite (InitiateSends r n) := inferInstanceAs (Finite {a : Fin n // IsInitiateSend r a.val})

omit [DecidableEq Node] [DecidableEq Port] in
private theorem relay_source_sides_opposite_disjoint (H : SimpleGraph Node) (forest : H.IsAcyclic)
    {u v : Node} (adjacent : H.Adj u v) :
    Disjoint (relaySourceSide H u v) (relaySourceSide H v u) := by
  let cut := H.deleteEdges {s(u,v)}
  have added : cut ⊔ edge u v ≤ H := sup_le
    (by intro x y edge; exact (deleteEdges_adj.mp edge).1)
    ((edge_le_iff (G := H)).2 (.inr adjacent))
  have cannot : ¬ cut.Reachable u v := by
    intro path
    have acyclic := forest.anti added
    exact ((isAcyclic_sup_fromEdgeSet_iff.mp acyclic).2 path).elim adjacent.ne
      (fun edge => (deleteEdges_adj.mp edge).2 (Set.mem_singleton _))
  apply Set.disjoint_left.mpr
  intro x left right
  have fromV : cut.Reachable v x := by
    change (H.deleteEdges {s(v,u)}).Reachable v x at right
    rw [show s(v,u) = s(u,v) from Sym2.eq_swap] at right
    exact right
  exact cannot (left.trans fromV.symm)

/-- Actual sends on both orientations of a Branch edge together use
at most one slot per vertex. The two sets of slots are disjoint: they
are the components on opposite sides after deleting that forest edge. -/
theorem physical_initiates_le_vertices_mul_branch_edges [Fintype Port] [Fintype Node]
    (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    Nat.card (InitiateSends r n) ≤
      Fintype.card Node * (BranchGraph W (r.stateAt n)).edgeSet.ncard := by
  classical
  let H := BranchGraph W (r.stateAt n)
  let edgeOf (p : Port) := s(W.source p,W.target p)
  let portOf (a : InitiateSends r n) := a.property.choose
  have sent (a : InitiateSends r n) :
      ∃ l f mode t, r.events.get? a.val.val = some (.send (portOf a) (.initiate l f mode),t) :=
    a.property.choose_spec
  have adjacent (a : InitiateSends r n) : H.Adj (W.source (portOf a)) (W.target (portOf a)) := by
    obtain ⟨l,f,m,t,event⟩ := sent a
    exact send_is_branch_adjacent W run a.val.isLt event
  let rankSet (p : Port) := relaySourceSide H (W.source p) (W.target p)
  let slots (p : Port) (edge : H.Adj (W.source p) (W.target p)) :
      InitiateSendsOn r n p ↪ ↥(rankSet p) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (by
      have count := physical_initiates_on_port_le_forest_source_side W run onePort n forest p edge
      rw [← Nat.card_eq_fintype_card (α := InitiateSendsOn r n p),
        ← Nat.card_eq_fintype_card (α := ↥(rankSet p)), Nat.card_coe_set_eq]
      exact count))
  let tagged (a : InitiateSends r n) : InitiateSendsOn r n (portOf a) := ⟨a.val,sent a⟩
  let charge (a : InitiateSends r n) : H.edgeSet × Node :=
    (⟨edgeOf (portOf a),adjacent a⟩,(slots (portOf a) (adjacent a) (tagged a)).val)
  have samePort (a b : InitiateSends r n) (same : portOf a = portOf b)
      (slotEqual : (charge a).2 = (charge b).2) : a = b := by
    have sameSlot {p q : Port} (eq : p = q)
        {left : InitiateSendsOn r n p} {right : InitiateSendsOn r n q}
        {ap : H.Adj (W.source p) (W.target p)} {aq : H.Adj (W.source q) (W.target q)}
        (h : (slots p ap left).val = (slots q aq right).val) :
        left.val = right.val := by
      subst q
      exact congrArg Subtype.val ((slots p ap).injective (Subtype.ext h))
    exact Subtype.ext (sameSlot same (ap := adjacent a) (aq := adjacent b) slotEqual)
  have injective : Function.Injective charge := by
    intro a b equal
    have edgeEqual : edgeOf (portOf a) = edgeOf (portOf b) :=
      congrArg (fun c : H.edgeSet × Node => c.1.val) equal
    have slotEqual := congrArg Prod.snd equal
    rcases Sym2.eq_iff.mp edgeEqual with ⟨source,target⟩ | ⟨source,target⟩
    · exact samePort a b (onePort source target) slotEqual
    · have slotA : (charge a).2 ∈ relaySourceSide H (W.source (portOf a)) (W.target (portOf a)) :=
        (slots (portOf a) (adjacent a) (tagged a)).property
      have slotB : (charge b).2 ∈ relaySourceSide H (W.source (portOf b)) (W.target (portOf b)) :=
        (slots (portOf b) (adjacent b) (tagged b)).property
      rw [← slotEqual, ← target, ← source] at slotB
      exact (Set.disjoint_left.mp (relay_source_sides_opposite_disjoint H forest (adjacent a))
        slotA slotB).elim
  have bounded := Nat.card_le_card_of_injective charge injective
  rw [Nat.card_prod,Nat.card_coe_set_eq,Nat.card_eq_fintype_card (α := Node),mul_comm] at bounded
  exact bounded

/-- Conditional quadratic bound on physical Initiate transmissions,
including all tags and modes in the prefix. -/
theorem physical_initiates_le_vertices_mul_vertex_sub_one [Fintype Port] [Fintype Node]
    [Nonempty Node] (W : WeightedLinks Node Port)
    {r : Path (Config Node Port) (Action Node Port)} (run : r.IsExecution (network W.toLinks))
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (n : Nat) (forest : (BranchGraph W (r.stateAt n)).IsAcyclic) :
    Nat.card (InitiateSends r n) ≤ Fintype.card Node * (Fintype.card Node - 1) := by
  apply (physical_initiates_le_vertices_mul_branch_edges W run onePort n forest).trans
  apply Nat.mul_le_mul_left
  have edges := forest.ncard_edgeSet_add_one_le_card
  rw [Nat.card_eq_fintype_card] at edges
  omega


end DistributedAlgorithms.GHS.Protocol

