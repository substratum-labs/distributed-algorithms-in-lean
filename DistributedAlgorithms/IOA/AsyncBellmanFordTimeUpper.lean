import DistributedAlgorithms.IOA.AsyncBellmanFordTimedTransit
import DistributedAlgorithms.IOA.AsyncBellmanFordTimedWalk
import DistributedAlgorithms.IOA.AsyncBellmanFordSimpleGraphBudget

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

private theorem inTransit_length_le_sendCountOn (run : r.IsExecution (network G root w)) (e : Edge)
    (k : Nat) : (inTransit (r.stateAt k) e).length ≤ sendCountOn r e k := by
  induction k with
  | zero =>
    have empty : inTransit (r.stateAt 0) e = [] := run.1 (.inr e)
    rw [empty]
    exact Nat.zero_le _
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [sendCountOn,Word.count_succ,hit,Path.stateAt] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases relevant : trafficPort a = some e
      · cases a <;> simp only [trafficPort,Option.some.injEq,reduceCtorEq] at relevant
        case send d m =>
          subst d
          rw [sent_appends step,List.length_append,List.length_singleton]
          simpa [sendCountOn,Word.count_succ,hit]
            using Nat.succ_le_succ ih
        case receive d m =>
          subst d
          have before := received_removes step
          rw [before,List.length_cons] at ih
          have grows : sendCountOn r e (k+1) = sendCountOn r e k := by simp [sendCountOn,Word.count_succ,hit]
          rw [grows]
          omega
      · rw [channel_unchanged step relevant]
        exact ih.trans (Word.rank_mono _ (Nat.le_succ k))

/-- The local pending list and the physical FIFO together fit in the
per-port budget. In particular, neither part needs a factor for total edges. -/
theorem port_buffers_le (run : r.IsExecution (network G root w)) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    (e : Edge) (k : Nat) :
    (inTransit (r.stateAt k) e).length + ((node (r.stateAt k) (G.source e)).pending e).length ≤ costs.card :=
  (Nat.add_le_add_right (inTransit_length_le_sendCountOn run e k) _).trans
    (sendCountOn_add_pending_le run costs cover e k)

variable [Countable Node] [Countable Edge]
variable {time : Nat → ℝ≥0} {bound : (tasks G root w).Task → Option Duration}

/-- Any already pending item is delivered by the actual send and channel
deadlines. The bound counts at most one candidate budget on each queue. -/
theorem pending_delivered_within (run : r.IsExecution (network G root w)) (live : NoStops r)
    (clock : r.Admissible (tasks G root w) bound time) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    {ell d : Duration} (e : Edge)
    (sendCap : bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : bound (deliveryTask G root w e) = some d)
    (k : Nat) {m : ℝ≥0} (waiting : m ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧
      time (j+1) ≤ time k+(↑costs.card : ℝ≥0)*(ell.val+d.val) := by
  obtain ⟨ahead,tail,queued⟩ := List.append_of_mem waiting
  obtain ⟨i,later,s,sent,sendDue⟩ := pending_sent_by run live clock e sendCap ahead queued
  have before := port_buffers_le run costs cover e k
  rw [queued,List.length_append,List.length_cons] at before
  have slots : ahead.length+1 ≤ costs.card := by omega
  have sendBudget : time (i+1) ≤ time k+(↑costs.card : ℝ≥0)*ell.val := by
    refine sendDue.trans (add_le_add_right ?_ (time k))
    apply mul_le_mul_of_nonneg_right _ zero_le
    exact_mod_cast slots
  have channel : m ∈ inTransit (r.stateAt (i+1)) e := by
    rw [Path.poststate sent,sent_appends (run.2 _ _ _ sent)]
    simp
  have after := port_buffers_le run costs cover e (i+1)
  obtain ⟨j,_,t,received,due⟩ := queued_delivery_by run clock e receiveCap channel costs.card
    (le_trans (Nat.le_add_right ..) after)
  refine ⟨j,t,received,due.trans ?_⟩
  rw [mul_add,← add_assoc]
  exact add_le_add_left sendBudget _

section Finite
variable [Fintype Node] [Fintype Edge]

/-- Under explicit send and link head-service caps, a finite candidate
cover gives a uniform deadline for the shortest distances. -/
theorem shortest_distances_within_candidate_budget (fair : r.IsFairExecution (tasks G root w))
    (live : NoStops r) (clock : r.Admissible (tasks G root w) bound time) (costs : Finset ℝ≥0)
    (cover : ∀ k i m, (node (r.stateAt k) i).distance = some m → m ∈ costs)
    {ell d : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : ∀ e, bound (deliveryTask G root w e) = some d) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*((↑costs.card : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i :=
  shortest_distances_by fair live clock.mono clock.origin
    (fun e k _ waiting => pending_delivered_within fair.1 live clock costs cover e (sendCap e) (receiveCap e) k waiting)

/-- With unit weights, each port budget has at most one value for each
possible simple-path hop count. -/
theorem unit_distances_within (fair : r.IsFairExecution (tasks G root w))
    (live : NoStops r) (clock : r.Admissible (tasks G root w) bound time)
    (unit : ∀ e, w.cost e = 1) {ell d : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : ∀ e, bound (deliveryTask G root w e) = some d) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*
        ((↑(Fintype.card Node) : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  obtain ⟨costs,card,cover⟩ := unit_weight_candidate_cover G w unit
  simpa only [card] using shortest_distances_within_candidate_budget fair live clock costs
    (cover fair.1) sendCap receiveCap

/-- In the unit-weight network the number of forwarding stages can be
bounded by a root-to-node hop bound. The endpoints do not use this bound. -/
theorem bfs_distances_within_hop_bound
    {r : Path (Config Node Edge) (Act Node Edge)} {time : Nat → ℝ≥0}
    {bfsBound : (tasks G root (unitWeights G)).Task → Option Duration}
    (fair : r.IsFairExecution (tasks G root (unitWeights G))) (live : NoStops r)
    (clock : r.Admissible (tasks G root (unitWeights G)) bfsBound time)
    (diameter : Nat)
    (hops : ∀ i, (∃ c, WalkCost G (unitWeights G) root i c) →
      ∃ n ≤ diameter, HopWalk G root i n)
    {ell d : Duration}
    (sendCap : ∀ e, bfsBound (sendTask (G := G) (root := root) (w := unitWeights G) e) = some ell)
    (receiveCap : ∀ e, bfsBound (deliveryTask G root (unitWeights G) e) = some d) :
    ∃ cut, time cut ≤ (↑diameter : ℝ≥0)*((↑(Fintype.card Node) : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root (unitWeights G) (r.stateAt j) i := by
  obtain ⟨costs,card,cover⟩ := unit_weight_candidate_cover G (unitWeights G) (fun _ => rfl)
  have lengths (i : Node) (m : ℝ≥0) (edges : List Edge) (visits : List (Node × ℝ≥0))
      (path : SimpleCost G (unitWeights G) root i m edges visits)
      (minimum : ∀ c, WalkCost G (unitWeights G) root i c → m ≤ c) : edges.length ≤ diameter := by
    obtain ⟨n,bounded,walk⟩ := hops i ⟨m,path.toWalk⟩
    have le := minimum _ walk.unit_cost
    have sum_len (xs : List Edge) : (xs.map (unitWeights G).cost).sum = (xs.length : ℝ≥0) := by
      induction xs with
      | nil => simp
      | cons e xs ih => simp [unitWeights,Nat.cast_succ,add_comm]
    have compiled := path.length_and_cost.2.2
    rw [sum_len] at compiled
    rw [← compiled] at le
    exact (show edges.length ≤ n by exact_mod_cast le).trans bounded
  simpa only [card] using shortest_distances_by_hop_budget fair live clock.mono clock.origin diameter lengths
    (fun e k _ waiting => pending_delivered_within fair.1 live clock costs (cover fair.1) e
      (sendCap e) (receiveCap e) k waiting)

/-- For a simple paired graph, an explicit vertex-count bound suffices for
the weighted shortest-distance deadline. -/
theorem simple_graph_distances_within (fair : r.IsFairExecution (tasks G root w))
    (live : NoStops r) (clock : r.Admissible (tasks G root w) bound time)
    (simple : Function.Injective (fun e => (G.source e,G.target e))) {ell d : Duration}
    (sendCap : ∀ e, bound (sendTask (G := G) (root := root) (w := w) e) = some ell)
    (receiveCap : ∀ e, bound (deliveryTask G root w e) = some d) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*
        ((↑(Fintype.card Node^(Fintype.card Node-1)) : ℝ≥0)*(ell.val+d.val)) ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  obtain ⟨costs,count,cover⟩ := simple_graph_candidate_budget (root := root) (w := w) simple
  obtain ⟨cut,deadline,correct⟩ := shortest_distances_within_candidate_budget fair live clock
    costs (cover fair.1) sendCap receiveCap
  refine ⟨cut,deadline.trans ?_,correct⟩
  have castCount : (↑costs.card : ℝ≥0) ≤ (↑(Fintype.card Node^(Fintype.card Node-1)) : ℝ≥0) := by
    exact_mod_cast count
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right castCount zero_le) zero_le

end Finite
end DistributedAlgorithms.AsyncBellmanFord
