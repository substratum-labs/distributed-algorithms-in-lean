import DistributedAlgorithms.IOA.AsyncGHSMergeAbsorb
import DistributedAlgorithms.IOA.AsyncGHSBoundaryCoverageInterval
import DistributedAlgorithms.IOA.AsyncGHSCompletedJoinGraph

namespace DistributedAlgorithms.GHS.Protocol

open SimpleGraph

variable {V : Type} {G H : SimpleGraph V} {w : Sym2 V → Nat}

theorem equal_minimum_exits_of_same_component
    (distinct : Set.InjOn w G.edgeSet) {x y u v : V}
    (selected : MinimumFragmentExit G w H x y)
    (joining : MinimumFragmentExit G w H u v)
    (inside : H.Reachable x u) : s(x,y) = s(u,v) := by
  have outside : ¬ H.Reachable x v := fun path => joining.2.1 (inside.symm.trans path)
  have bound := selected.2.2 u v inside outside joining.1
  have opposed := joining.2.2 x y inside.symm
    (fun path => selected.2.1 (inside.trans path)) selected.1
  exact distinct (by simpa using selected.1) (by simpa using joining.1)
    (Nat.le_antisymm bound opposed)

/-- In any legal abstract join across a least exit of its source,
an older pending minimum exit stays a minimum exit, or that very
edge is the one joined. In particular, an absorption into a
fragment cannot change its selected minimum to a different edge. -/
theorem minimum_fragment_exit_persists_or_joins
    (distinct : Set.InjOn w G.edgeSet) {x y u v : V}
    (selected : MinimumFragmentExit G w H x y)
    (joining : MinimumFragmentExit G w H u v) :
    s(x,y) = s(u,v) ∨ MinimumFragmentExit G w (H ⊔ edge u v) x y := by
  classical
  by_cases insideU : H.Reachable x u
  · exact Or.inl (equal_minimum_exits_of_same_component distinct selected joining insideU)
  · by_cases insideV : H.Reachable x v
    · have bound : w s(x,y) ≤ w s(u,v) := by
        simpa only [Sym2.eq_swap (a := v) (b := u)] using
          selected.2.2 v u insideV insideU joining.1.symm
      have separated : ¬ H.Reachable u x := fun path => insideU path.symm
      by_cases swallowed : H.Reachable u y
      · have reverseBound : w s(u,v) ≤ w s(x,y) := by
          simpa only [Sym2.eq_swap (a := y) (b := x)] using
            joining.2.2 y x swallowed separated selected.1.symm
        exact Or.inl (distinct (by simpa using selected.1) (by simpa using joining.1)
          (Nat.le_antisymm bound reverseBound))
      · have component {z} : (H ⊔ edge u v).Reachable x z ↔
            H.Reachable x z ∨ H.Reachable u z := by
          rw [edge_comm]
          exact component_after_one_edge H insideV insideU
        refine Or.inr ⟨selected.1,fun path => (component.mp path).elim selected.2.1 swallowed,?_⟩
        intro a b atA outsideB actual
        rcases component.mp atA with previous | incoming
        · exact selected.2.2 a b previous (fun path => outsideB (component.mpr (Or.inl path))) actual
        · exact bound.trans (joining.2.2 a b incoming
            (fun path => outsideB (component.mpr (Or.inr path))) actual)
    · have component {z} : (H ⊔ edge u v).Reachable x z ↔ H.Reachable x z :=
        component_unchanged_by_internal_or_external_edge H
          ⟨fun path => (insideU path).elim,fun path => (insideV path).elim⟩
      refine Or.inr ⟨selected.1,fun path => selected.2.1 (component.mp path),?_⟩
      intro a b atA outsideB actual
      exact selected.2.2 a b (component.mp atA) (fun path => outsideB (component.mpr path)) actual

/-- Joining a different edge by an equal-level merge cannot change
the level of the fragment that owns a pending minimum. Both merged
fragments choose the same joining edge. -/
theorem pending_fragment_level_preserved_by_other_merge
    (distinct : Set.InjOn w G.edgeSet) {x y u v : V} {levels : V → Nat}
    (selected : MinimumFragmentExit G w H x y)
    (left : MinimumFragmentExit G w H u v) (right : MinimumFragmentExit G w H v u)
    (other : s(x,y) ≠ s(u,v)) :
    joinedLevels H levels u v (levels u + 1) x = levels x := by
  classical
  have noLeft : ¬ H.Reachable u x := fun path =>
    other (equal_minimum_exits_of_same_component distinct selected left path.symm)
  have noRight : ¬ H.Reachable v x := fun path =>
    other ((equal_minimum_exits_of_same_component distinct selected right path.symm).trans Sym2.eq_swap)
  simp [joinedLevels,noLeft,noRight]

/-- Joining a different edge by absorption may grow the fragment of
a pending minimum on the retaining side. Its level stays fixed. -/
theorem pending_fragment_level_preserved_by_other_absorption
    (distinct : Set.InjOn w G.edgeSet) {x y u v : V} {levels : V → Nat}
    (history : MergeAbsorbHistory G w H levels)
    (selected : MinimumFragmentExit G w H x y) (left : MinimumFragmentExit G w H u v)
    (other : s(x,y) ≠ s(u,v)) :
    joinedLevels H levels u v (levels v) x = levels x := by
  classical
  have noLeft : ¬ H.Reachable u x := fun path =>
    other (equal_minimum_exits_of_same_component distinct selected left path.symm)
  by_cases receiving : H.Reachable v x
  · simpa [joinedLevels,receiving] using history.level_eq_of_reachable v x receiving
  · simp [joinedLevels,noLeft,receiving]

/-- Through a concrete interval whose first completions already have
their least-exit certificates, an uncompleted selected exit remains
a least exit of the selected source's completed component. The
certificate may be oriented either way on the completing link. -/
theorem pending_exit_survives_certified_completed_interval
    {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
    (W : WeightedLinks Node Port) {r : IOA.Path (Config Node Port) (Action Node Port)}
    (distinct : Set.InjOn W.edgeWeight W.graph.edgeSet) {a b x y}
    (ordered : a ≤ b)
    (selected : MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r a) x y)
    (uncompleted : ¬ (CompletedJoinGraph W r b).Adj x y)
    (certificates : ∀ k, a ≤ k → k < b → ∀ e, JoinCompletedAt W.toLinks r e k →
      ¬ (CompletedJoinGraph W r k).Adj (W.source e) (W.target e) →
      (MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k) (W.source e) (W.target e) ∨
        MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r k) (W.target e) (W.source e))) :
    MinimumFragmentExit W.graph W.edgeWeight (CompletedJoinGraph W r b) x y := by
  induction ordered with
  | refl => exact selected
  | @step k fromStart ih =>
    have noEarlier : ¬ (CompletedJoinGraph W r k).Adj x y :=
      fun marked => uncompleted (completed_join_graph_mono W (Nat.le_succ k) marked)
    have earlier := ih noEarlier (fun j start finish => certificates j start (finish.trans (Nat.lt_succ_self k)))
    rcases completed_join_graph_step W (r := r) (n := k) with same | ⟨e,joined,fresh,changed⟩
    · exact same.symm ▸ earlier
    · have missing : s(x,y) ≠ s(W.source e,W.target e) := by
        intro equal
        have link : (CompletedJoinGraph W r (k+1)).Adj (W.source e) (W.target e) :=
          Or.inl ⟨e,rfl,rfl,k,Nat.lt_succ_self _,joined⟩
        rcases Sym2.eq_iff.mp equal with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact uncompleted link
        · exact uncompleted link.symm
      rcases certificates k fromStart (Nat.lt_succ_self _) e joined fresh with left | right
      · exact changed.symm ▸ (minimum_fragment_exit_persists_or_joins distinct earlier left).resolve_left missing
      · have changed' : CompletedJoinGraph W r (k+1) =
            CompletedJoinGraph W r k ⊔ edge (W.target e) (W.source e) := by
          rw [changed,edge_comm (W.target e)]
        have noReverse : s(x,y) ≠ s(W.target e,W.source e) :=
          fun swapped => missing (swapped.trans Sym2.eq_swap)
        exact changed'.symm ▸
          (minimum_fragment_exit_persists_or_joins distinct earlier right).resolve_left noReverse


end DistributedAlgorithms.GHS.Protocol

