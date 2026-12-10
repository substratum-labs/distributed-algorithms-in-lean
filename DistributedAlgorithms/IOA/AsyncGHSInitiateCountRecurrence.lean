import DistributedAlgorithms.IOA.AsyncGHSRelayRank

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {Node Port : Type} [DecidableEq Node]

/-- Each oriented port receives one local seed allowance plus the
traffic from all non-returning incoming ports. In an acyclic containing
graph this recurrence is bounded by the cardinality of its source side.
The premise is a numeric inequality, independently of how physical
message accounting proves it. -/
theorem relay_counts_bounded_by_forest_source_side
    (W : WeightedLinks Node Port) [Finite Node]
    {H : SimpleGraph Node} (forest : H.IsAcyclic)
    (onePort : ∀ {p q}, W.source p = W.source q → W.target p = W.target q → p = q)
    (count : Port → Nat) (predecessors : Port → Finset Port)
    (eligible : ∀ p q, q ∈ predecessors p →
      H.Adj (W.source q) (W.target q) ∧ W.target q = W.source p ∧ W.source q ≠ W.target p)
    (budget : ∀ p, H.Adj (W.source p) (W.target p) →
      count p ≤ 1 + ∑ q ∈ predecessors p, count q) :
    ∀ p, H.Adj (W.source p) (W.target p) →
      count p ≤ (relaySourceSide H (W.source p) (W.target p)).ncard := by
  classical
  let rank (p : Port) := (relaySourceSide H (W.source p) (W.target p)).ncard
  intro selected
  refine (measure rank).wf.induction
    (C := fun p => H.Adj (W.source p) (W.target p) → count p ≤ rank p) selected ?_
  intro p ih adjacent
  have child (q : Port) (member : q ∈ predecessors p) : count q ≤ rank q := by
    obtain ⟨edge,target,distinct⟩ := eligible p q member
    have next : H.Adj (W.target q) (W.target p) := target.symm ▸ adjacent
    apply ih q _ edge
    change rank q < rank p
    have grows := relaySourceSide_card_lt H forest edge next distinct
    simpa only [rank,target] using grows
  have injective : Set.InjOn W.source (predecessors p) := by
    intro a ha b hb same
    exact onePort same ((eligible p a ha).2.1.trans (eligible p b hb).2.1.symm)
  have arity : ∀ a ∈ (predecessors p).image W.source,
      H.Adj a (W.source p) ∧ a ≠ W.target p := by
    intro a member
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp member
    obtain ⟨edge,target,distinct⟩ := eligible p q hq
    exact ⟨target ▸ edge,distinct⟩
  have pack := relaySourceSide_rank_packs_predecessors H forest adjacent
    ((predecessors p).image W.source) arity
  rw [Finset.sum_image injective] at pack
  have same : ∑ q ∈ predecessors p, (relaySourceSide H (W.source q) (W.source p)).ncard =
      ∑ q ∈ predecessors p, rank q := by
    apply Finset.sum_congr rfl
    intro q member
    simp only [rank,(eligible p q member).2.1]
  rw [same] at pack
  exact (budget p adjacent).trans ((Nat.add_le_add_left (Finset.sum_le_sum child) 1).trans pack)


end DistributedAlgorithms.GHS.Protocol

