import DistributedAlgorithms.IOA.AsyncGHSCertifiedCompletedJoins
import DistributedAlgorithms.IOA.AsyncGHSBoundaryCoverageInterval

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph

variable {V : Type}

/-- Every edge leaving the component of the observer meets the weight bound. -/
def FragmentBoundaryLowerBound (G H : SimpleGraph V) (w : Sym2 V → Nat)
    (root : V) (bound : Nat) : Prop :=
  ∀ x y, H.Reachable root x → ¬ H.Reachable root y → G.Adj x y → bound ≤ w s(x,y)

private theorem FragmentBoundaryLowerBound.absorb
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {root low high : V} {bound : Nat}
    (old : FragmentBoundaryLowerBound G H w root bound)
    (joins : MinimumFragmentExit G w H low high) (receives : H.Reachable root high) :
    FragmentBoundaryLowerBound G (H ⊔ edge low high) w root bound := by
  have outside : ¬ H.Reachable root low := fun path =>
    joins.2.1 (path.symm.trans receives)
  have step {v} : (H ⊔ edge low high).Reachable root v ↔ H.Reachable root v ∨ H.Reachable low v := by
    rw [edge_comm]
    exact component_after_one_edge H receives outside
  have joiningBound : bound ≤ w s(low,high) := by
    simpa only [Sym2.eq_swap (a := high) (b := low)] using
      old high low receives outside joins.1.symm
  intro x y inside outside edge
  rcases step.mp inside with oldMember | absorbed
  · exact old x y oldMember (fun reach => outside (step.mpr (Or.inl reach))) edge
  · exact joiningBound.trans (joins.2.2 x y absorbed
      (fun reach => outside (step.mpr (Or.inr reach))) edge)

private theorem joinedLevel_grows_on_lower_side {a b : Nat} (lower : a ≤ b) :
    a < joinedLevel a b := by
  rcases lower.lt_or_eq with less | same
  · simpa [joinedLevel,Nat.ne_of_lt less,max_eq_right lower] using less
  · simp [joinedLevel,same]

private theorem joinedLevel_grows_on_reverse_lower_side {a b : Nat} (lower : b ≤ a) :
    b < joinedLevel a b := by
  have comm : joinedLevel a b = joinedLevel b a := by
    by_cases eq : a = b
    · simp [eq]
    · simp [joinedLevel,eq,Ne.symm eq,max_comm]
  rw [comm]
  exact joinedLevel_grows_on_lower_side lower

variable {Node Port : Type} [DecidableEq Port]
variable {W : WeightedLinks Node Port} {r : Path (Config Node Port) (Action Node Port)}

/-- At a fixed logical level, a fragment's cut-weight bound survives
every certified completed join. A join that grows the fragment must
be an absorption into it, so the newly attached component brings no
lighter edge across the expanded cut. -/
theorem completed_boundary_lower_bound_survives_same_level
    {a b root bound} (ordered : a ≤ b)
    (old : FragmentBoundaryLowerBound W.graph (CompletedJoinGraph W r a) W.edgeWeight root bound)
    (sameLevel : completedLevels W r b root = completedLevels W r a root)
    (certified : ∀ j, a ≤ j → j < b → ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p) :
    FragmentBoundaryLowerBound W.graph (CompletedJoinGraph W r b) W.edgeWeight root bound := by
  classical
  induction ordered with
  | refl => exact old
  | @step k ak ih =>
    have earlierLevel : completedLevels W r k root = completedLevels W r a root :=
      le_antisymm ((completedLevels_mono W (Nat.le_succ k) root).trans sameLevel.le)
        (completedLevels_mono W ak root)
    have stepLevel := sameLevel.trans earlierLevel.symm
    have previous := ih earlierLevel
      (fun j aj jk => certified j aj (jk.trans (Nat.lt_succ_self k)))
    rcases completed_join_graph_step W (r := r) (n := k) with unchanged | ⟨p,done,fresh,step⟩
    · exact unchanged.symm ▸ previous
    · let H := CompletedJoinGraph W r k
      let oldLevel := completedLevels W r k
      let u := W.source p
      let v := W.target p
      obtain ⟨left,right⟩ := certified k ak (Nat.lt_succ_self k) p done fresh
      have update := completedLevels_at_fresh_join W done fresh
      rw [step]
      by_cases containsU : H.Reachable root u
      · have Ulevel := completedLevels_eq_of_reachable W containsU
        have rankAtRoot : completedLevels W r (k+1) root = joinedLevel (oldLevel u) (oldLevel v) := by
          rw [update,joinedLevels,ite_eq_left (Or.inl containsU.symm)]
        have lowV : oldLevel v < oldLevel u := by
          by_contra! lowerU
          have growth := joinedLevel_grows_on_lower_side lowerU
          rw [← rankAtRoot,stepLevel,Ulevel] at growth
          exact (Nat.lt_irrefl _) growth
        rw [edge_comm]
        exact previous.absorb (right lowV.le) containsU
      · by_cases containsV : H.Reachable root v
        · have Vlevel := completedLevels_eq_of_reachable W containsV
          have rankAtRoot : completedLevels W r (k+1) root = joinedLevel (oldLevel u) (oldLevel v) := by
            rw [update,joinedLevels,ite_eq_left (Or.inr containsV.symm)]
          have lowU : oldLevel u < oldLevel v := by
            by_contra! lowerV
            have growth := joinedLevel_grows_on_reverse_lower_side lowerV
            rw [← rankAtRoot,stepLevel,Vlevel] at growth
            exact (Nat.lt_irrefl _) growth
          exact previous.absorb (left lowU.le) containsV
        · have same {x} : (H ⊔ edge u v).Reachable root x ↔ H.Reachable root x :=
            component_unchanged_by_internal_or_external_edge H
              ⟨fun h => (containsU h).elim,fun h => (containsV h).elim⟩
          intro x y inside outside edge
          exact previous x y (same.mp inside) (fun reach => outside (same.mpr reach)) edge

/-- A lighter exit at a later observation of the same logical level
already had a lighter witness on the historical cut. -/
theorem lighter_completed_exit_has_historical_witness
    {a b root bound q} (ordered : a ≤ b)
    (sameLevel : completedLevels W r b root = completedLevels W r a root)
    (certified : ∀ j, a ≤ j → j < b → ∀ p, JoinCompletedAt W.toLinks r p j →
      ¬ (CompletedJoinGraph W r j).Adj (W.source p) (W.target p) →
      CompletedJoinCertificate W r j p)
    (inside : (CompletedJoinGraph W r b).Reachable root (W.source q))
    (outside : ¬ (CompletedJoinGraph W r b).Reachable root (W.target q))
    (lighter : W.weight q < bound) :
    ∃ p, (CompletedJoinGraph W r a).Reachable root (W.source p) ∧
      ¬ (CompletedJoinGraph W r a).Reachable root (W.target p) ∧ W.weight p < bound := by
  classical
  by_contra! noLighter
  have old : FragmentBoundaryLowerBound W.graph (CompletedJoinGraph W r a) W.edgeWeight root bound := by
    intro x y xInside yOutside edge
    obtain ⟨p,src,dst⟩ := (W.adjacent_iff ..).1 edge
    have weight := noLighter p (src ▸ xInside) (dst ▸ yOutside)
    rwa [W.correct_weight,src,dst] at weight
  have recent := completed_boundary_lower_bound_survives_same_level ordered old sameLevel certified
    (W.source q) (W.target q) inside outside ((W.adjacent_iff ..).2 ⟨q,rfl,rfl⟩)
  rw [← W.correct_weight] at recent
  exact (Nat.not_lt_of_ge recent) lighter


end DistributedAlgorithms.GHS.Protocol

