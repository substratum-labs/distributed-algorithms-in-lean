import DistributedAlgorithms.IOA.AsyncBellmanFordOptimality

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}
variable {r : Path (Config Node Edge) (Act Node Edge)}

variable {time : Nat → ℝ≥0} {delay : ℝ≥0}

/-- Along a simple weighted witness, the actual endpoint learns a value
at most the path cost within one transport deadline per edge. -/
theorem simple_walk_cost_by (run : r.IsExecution (network G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay)
    {i : Node} {c : ℝ≥0} {edges visits} (walk : SimpleCost G w root i c edges visits) :
    ∃ j, ∃ d ≤ c, (node (r.stateAt j) i).distance = some d ∧ time j ≤ (↑edges.length : ℝ≥0)*delay := by
  induction walk with
  | start => exact ⟨0,0,le_rfl,root_distance_zero run 0,by simp [origin]⟩
  | @extend e m edges visits prior fresh ih =>
    obtain ⟨j,d,below,held,timed⟩ := ih
    obtain ⟨k,c,cheaper,present,due⟩ := edge_relaxation_within run live mono service e j held
    refine ⟨k,c,cheaper.trans (add_le_add_left below _),present,?_⟩
    exact due.trans (by
      simpa only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] using add_le_add_left timed delay)


section Finite

variable [Fintype Node] [Fintype Edge]

def DistancesCorrect (G : Wiring Node Edge) (root : Node) (w : Weights G)
    (s : Config Node Edge) (i : Node) : Prop :=
  ((node s i).distance = none ↔ ¬ ∃ c, WalkCost G w root i c) ∧
    ∀ d, (node s i).distance = some d →
      WalkCost G w root i d ∧ ∀ c, WalkCost G w root i c → d ≤ c

/-- Every reachable endpoint learns an exact shortest distance by a common
boundary. This is a bound on the stored distances, with no notification task. -/
theorem shortest_distances_by_hop_budget (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (hopLimit : Nat)
    (fits : ∀ i m edges visits, SimpleCost G w root i m edges visits →
      (∀ c, WalkCost G w root i c → m ≤ c) → edges.length ≤ hopLimit)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay) :
    ∃ cut, time cut ≤ (↑hopLimit : ℝ≥0)*delay ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  classical
  obtain ⟨anchor,correct⟩ := fair_converges_to_shortest fair live
  have each (i : Node) :
      ∃ k, time k ≤ (↑hopLimit : ℝ≥0)*delay ∧
        ∀ j ≥ k, DistancesCorrect G root w (r.stateAt j) i := by
    cases status : (node (r.stateAt anchor) i).distance with
    | none =>
      have noWalk := ((correct anchor le_rfl i).1.mp status)
      refine ⟨0,by simp [origin],?_⟩
      intro j _
      have unknown : (node (r.stateAt j) i).distance = none := by
        cases seen : (node (r.stateAt j) i).distance with
        | none => rfl
        | some d => exact (noWalk ⟨d,distance_has_walk fair.1 j i seen⟩).elim
      refine ⟨⟨fun _ => noWalk,fun _ => unknown⟩,?_⟩
      intro d seen
      rw [unknown] at seen
      contradiction
    | some m =>
      obtain ⟨reachable,optimal⟩ := (correct anchor le_rfl i).2 m status
      obtain ⟨edges,visits,path,_⟩ := (states_have_simple_costs fair.1 anchor i).1 m status
      have hops := fits i m edges visits path optimal
      obtain ⟨k,d,below,held,due⟩ := simple_walk_cost_by fair.1 live mono origin service path
      have deadline : (↑edges.length : ℝ≥0)*delay ≤ (↑hopLimit : ℝ≥0)*delay := by
        apply mul_le_mul_of_nonneg_right _ zero_le
        exact_mod_cast hops
      refine ⟨k,due.trans deadline,?_⟩
      intro j later
      obtain ⟨v,smaller,present⟩ := distance_persists fair.1 later held
      have exactVal : v = m :=
        le_antisymm (smaller.trans below) (optimal v (distance_has_walk fair.1 j i present))
      rw [exactVal] at present
      refine ⟨⟨fun none => by rw [present] at none; contradiction,
        fun noWalk => (noWalk ⟨m,reachable⟩).elim⟩,?_⟩
      intro d known
      have equal : d = m := Option.some.inj (known.symm.trans present)
      subst d
      exact ⟨reachable,optimal⟩
  choose cutoff deadlines guarantee using each
  let cut := (Finset.univ : Finset Node).sup cutoff
  have occurs : (Finset.univ : Finset Node).Nonempty := ⟨root,Finset.mem_univ _⟩
  obtain ⟨i,_,chosen⟩ := (Finset.univ : Finset Node).exists_mem_eq_sup occurs cutoff
  refine ⟨cut,?_ ,?_⟩
  · have eq : cut = cutoff i := chosen
    rw [eq]
    exact deadlines i
  · intro j later i
    have prior : cutoff i ≤ cut := Finset.le_sup (f := cutoff) (Finset.mem_univ i)
    exact guarantee i j (prior.trans later)

/-- The universal vertex count bounds the number of edges in every simple
witness without any knowledge of the graph at the endpoints. -/
theorem shortest_distances_by (fair : r.IsFairExecution (tasks G root w)) (live : NoStops r)
    (mono : Monotone time) (origin : time 0 = 0)
    (service : ∀ (e : Edge) (k : Nat) (m : ℝ≥0), m ∈ (node (r.stateAt k) (G.source e)).pending e →
      ∃ j, ∃ t, r.events.get? j = some (.receive e m,t) ∧ time (j+1) ≤ time k+delay) :
    ∃ cut, time cut ≤ (↑(Fintype.card Node - 1) : ℝ≥0)*delay ∧
      ∀ j ≥ cut, ∀ i, DistancesCorrect G root w (r.stateAt j) i := by
  apply shortest_distances_by_hop_budget fair live mono origin (Fintype.card Node - 1) _ service
  intro i m edges visits path _
  obtain ⟨len,distinct,_⟩ := path.length_and_cost
  have limited := distinct.length_le_card
  rw [List.length_map,len] at limited
  omega

end Finite
end DistributedAlgorithms.AsyncBellmanFord
