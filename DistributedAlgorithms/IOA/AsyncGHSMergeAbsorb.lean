import DistributedAlgorithms.IOA.AsyncGHSBoundaryGrowth
import Mathlib.Data.Nat.Log

namespace DistributedAlgorithms.GHS.Protocol

open SimpleGraph

variable {V : Type}

/-- An available least-weight edge from the component of its source. -/
def MinimumFragmentExit (G : SimpleGraph V) (w : Sym2 V → Nat)
    (H : SimpleGraph V) (u v : V) : Prop :=
  G.Adj u v ∧ ¬ H.Reachable u v ∧
    ∀ x y, H.Reachable u x → ¬ H.Reachable u y → G.Adj x y →
      w s(u,v) ≤ w s(x,y)

noncomputable def joinedLevels (H : SimpleGraph V) (levels : V → Nat)
    (u v : V) (level : Nat) : V → Nat := by
  classical
  exact fun x => if H.Reachable u x ∨ H.Reachable v x then level else levels x

/-- The abstract fragment history. A merge requires the same least
exit at both ends. An absorption uses the lower-level side's least
exit and retains the higher level. -/
inductive MergeAbsorbHistory (G : SimpleGraph V) (w : Sym2 V → Nat) :
    SimpleGraph V → (V → Nat) → Prop
  | initial : MergeAbsorbHistory G w ⊥ (fun _ => 0)
  | merge {H levels u v}
      (earlier : MergeAbsorbHistory G w H levels)
      (sameLevel : levels u = levels v)
      (leftExit : MinimumFragmentExit G w H u v)
      (rightExit : MinimumFragmentExit G w H v u) :
      MergeAbsorbHistory G w (H ⊔ edge u v) (joinedLevels H levels u v (levels u + 1))
  | absorb {H levels u v}
      (earlier : MergeAbsorbHistory G w H levels)
      (higher : levels u < levels v)
      (exit : MinimumFragmentExit G w H u v) :
      MergeAbsorbHistory G w (H ⊔ edge u v) (joinedLevels H levels u v (levels v))

theorem MergeAbsorbHistory.le_minimumTree [Fintype V]
    {G H T : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) (minimum : GHS.IsMinimumTree G w T)
    (distinct : Set.InjOn w G.edgeSet) : H ≤ T := by
  have safe {J : SimpleGraph V} {u v} (exit : MinimumFragmentExit G w J u v) : edge u v ≤ T := by
    have member := lightest_cut_edge_mem minimum distinct {x | J.Reachable u x}
      (Reachable.refl u) exit.2.1 exit.1 exit.2.2
    exact (edge_le_iff (G := T)).mpr (Or.inr member)
  induction run with
  | initial => exact bot_le
  | merge _ _ exit _ earlier => exact sup_le earlier (safe exit)
  | absorb _ _ exit earlier => exact sup_le earlier (safe exit)

theorem join_preserves_component_levels {H : SimpleGraph V} {levels : V → Nat}
    {u v : V} {newLevel : Nat}
    (old : ∀ x y, H.Reachable x y → levels x = levels y) :
    ∀ x y, (H ⊔ edge u v).Reachable x y →
      joinedLevels H levels u v newLevel x = joinedLevels H levels u v newLevel y := by
  classical
  intro x y reachable
  obtain ⟨walk⟩ := reachable
  induction walk with
  | nil => rfl
  | @cons x y z next rest ih =>
    apply Eq.trans _ ih
    rcases next with next | added
    · have member : (H.Reachable u x ∨ H.Reachable v x) ↔ (H.Reachable u y ∨ H.Reachable v y) :=
        ⟨fun h => h.imp (fun p => p.trans next.reachable) (fun p => p.trans next.reachable),
         fun h => h.imp (fun p => p.trans next.symm.reachable) (fun p => p.trans next.symm.reachable)⟩
      simp only [joinedLevels, member, old x y next.reachable]
    · rcases (edge_adj ..).mp added with ⟨⟨rfl,rfl⟩ | ⟨rfl,rfl⟩,_⟩ <;>
        simp [joinedLevels]

theorem MergeAbsorbHistory.level_eq_of_reachable
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) :
    ∀ x y, H.Reachable x y → levels x = levels y := by
  induction run with
  | initial => intros; rfl
  | merge _ _ _ _ old => exact join_preserves_component_levels old
  | absorb _ _ _ old => exact join_preserves_component_levels old

private theorem joined_component_card [Finite V] {H : SimpleGraph V} {u v x : V}
    (separate : ¬ H.Reachable u v) (member : H.Reachable u x ∨ H.Reachable v x) :
    {y | (H ⊔ edge u v).Reachable x y}.ncard =
      {y | H.Reachable u y}.ncard + {y | H.Reachable v y}.ncard := by
  have union : {y | (H ⊔ edge u v).Reachable x y} =
      {y | H.Reachable u y} ∪ {y | H.Reachable v y} := by
    have connects : (H ⊔ edge u v).Reachable u x :=
      (component_after_one_edge H (Reachable.refl u) separate).mpr member
    ext y
    exact ⟨fun reach => (component_after_one_edge H (Reachable.refl u) separate).mp
      (connects.trans reach),
      fun sides => connects.symm.trans ((component_after_one_edge H (Reachable.refl u) separate).mpr sides)⟩
  have disjoint : Disjoint {y | H.Reachable u y} {y | H.Reachable v y} :=
    Set.disjoint_left.mpr (fun _ fromU fromV => separate (fromU.trans fromV.symm))
  rw [union, Set.ncard_union_eq disjoint]

theorem level_bound_after_join [Finite V] {H : SimpleGraph V} {levels : V → Nat}
    {u v : V} {newLevel : Nat}
    (separate : ¬ H.Reachable u v)
    (before : ∀ x, 2 ^ levels x ≤ {y | H.Reachable x y}.ncard)
    (joined : 2 ^ newLevel ≤ 2 ^ levels u + 2 ^ levels v) :
    ∀ x, 2 ^ (joinedLevels H levels u v newLevel x) ≤ {y | (H ⊔ edge u v).Reachable x y}.ncard := by
  classical
  intro x
  by_cases member : H.Reachable u x ∨ H.Reachable v x
  · rw [joinedLevels,ite_eq_left member,joined_component_card separate member]
    exact joined.trans (Nat.add_le_add (before u) (before v))
  · rw [joinedLevels,ite_eq_right member]
    exact (before x).trans (Set.ncard_le_ncard (fun _ run => run.mono le_sup_left))

/-- A level-L abstract fragment has at least 2^L members. -/
theorem MergeAbsorbHistory.pow_level_le_card [Finite V]
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) :
    ∀ x, 2 ^ levels x ≤ {y | H.Reachable x y}.ncard := by
  induction run with
  | initial =>
    intro x
    have singleton : {y | (⊥ : SimpleGraph V).Reachable x y} = {x} := by
      ext y
      simp [SimpleGraph.reachable_bot,eq_comm]
    rw [singleton, Set.ncard_singleton]
    exact le_rfl
  | merge _ sameLevel exit _ earlier =>
    apply level_bound_after_join exit.2.1 earlier
    rw [←sameLevel,pow_succ,Nat.mul_two]
  | absorb _ _ exit earlier =>
    apply level_bound_after_join exit.2.1 earlier
    exact Nat.le_add_left ..

theorem MergeAbsorbHistory.pow_level_le_network_card [Fintype V]
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) (x : V) :
    2 ^ levels x ≤ Fintype.card V := by
  have card := (run.pow_level_le_card x).trans (Set.ncard_le_card {y | H.Reachable x y})
  rwa [Nat.card_eq_fintype_card] at card

theorem MergeAbsorbHistory.level_le_log2 [Fintype V]
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) (x : V) :
    levels x ≤ Nat.log2 (Fintype.card V) := by
  have bound := run.pow_level_le_network_card x
  have positive : 0 < 2 ^ levels x := pow_pos (by decide) _
  exact (Nat.le_log2 (Nat.ne_of_gt (positive.trans_le bound))).2 bound

/-- If the network is connected, every incomplete abstract forest can
perform a Merge or an Absorb. Choose the lightest edge over all exits
from minimum-level components. -/
theorem MergeAbsorbHistory.exists_next_of_not_connected
    {G H : SimpleGraph V} {w : Sym2 V → Nat} {levels : V → Nat}
    (run : MergeAbsorbHistory G w H levels) (networkConnected : G.Connected)
    (incomplete : ¬ H.Connected) :
    ∃ u v next, ¬ H.Reachable u v ∧
      MergeAbsorbHistory G w (H ⊔ edge u v) next := by
  classical
  obtain ⟨start⟩ := networkConnected.nonempty
  let _ : Nonempty V := ⟨start⟩
  have anyLevel : ∃ level, ∃ v, levels v = level := ⟨_,start,rfl⟩
  let low := Nat.find anyLevel
  obtain ⟨root,atLow⟩ := Nat.find_spec anyLevel
  have lower (x : V) : low ≤ levels x := Nat.find_min' anyLevel ⟨x,rfl⟩
  have missing : ∃ z, ¬ H.Reachable root z := by
    by_contra! all
    exact incomplete ⟨fun x y => (all x).symm.trans (all y)⟩
  obtain ⟨z,notReached⟩ := missing
  obtain ⟨walk⟩ := networkConnected.preconnected root z
  obtain ⟨dart,_,inside,outside⟩ :=
    walk.exists_boundary_dart {y | H.Reachable root y} (Reachable.refl root) notReached
  let exit (x y : V) := levels x = low ∧ G.Adj x y ∧ ¬ H.Reachable x y
  have hasExit : ∃ weight, ∃ x y, exit x y ∧ w s(x,y) = weight :=
    ⟨_,dart.fst,dart.snd,
      ⟨(run.level_eq_of_reachable _ _ inside).symm.trans atLow,dart.adj,
        fun path => outside (inside.trans path)⟩,rfl⟩
  obtain ⟨u,v,⟨uLow,adj,separate⟩,lightest⟩ := Nat.find_spec hasExit
  have cert {p q : V} (pLow : levels p = low) (edge : G.Adj p q)
      (crossing : ¬ H.Reachable p q) (weightEq : w s(p,q) = Nat.find hasExit) :
      MinimumFragmentExit G w H p q := by
    refine ⟨edge,crossing,?_⟩
    intro x y inSide outSide available
    rw [weightEq]
    apply Nat.find_min' hasExit
    exact ⟨x,y,⟨(run.level_eq_of_reachable _ _ inSide).symm.trans pLow,
      available,fun path => outSide (inSide.trans path)⟩,rfl⟩
  have left := cert uLow adj separate lightest
  rcases eq_or_lt_of_le (lower v) with equal | higher
  · have right := cert equal.symm adj.symm (fun path => separate path.symm)
      (by rwa [Sym2.eq_swap])
    exact ⟨u,v,_,separate,.merge run (uLow.trans equal) left right⟩
  · exact ⟨u,v,_,separate,.absorb run (uLow ▸ higher) left⟩


end DistributedAlgorithms.GHS.Protocol

