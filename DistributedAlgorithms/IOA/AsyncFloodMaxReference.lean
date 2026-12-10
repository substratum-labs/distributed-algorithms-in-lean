import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

namespace DistributedAlgorithms.AsyncFloodMax

variable {Node : Type} [Fintype Node] [DecidableEq Node]

/-- The reference uses one input value from each incoming neighbor and
retains the node's own value. The implementation will attach this
reference's round index to each physical message. -/
def inputs (adjacent : Node → Node → Bool) (v : Node) : Finset Node :=
  insert v (Finset.univ.filter fun u => adjacent u v)

theorem mem_inputs {adjacent : Node → Node → Bool} {v u : Node} :
    u ∈ inputs adjacent v ↔ u = v ∨ adjacent u v = true := by simp [inputs]

/-- At most the given number of communication hops. A step can also
retain a value at the same process, so any shorter walk is included. -/
inductive Exposure (adjacent : Node → Node → Bool) : Nat → Node → Node → Prop where
  | initial (u : Node) : Exposure adjacent 0 u u
  | retained {k u v} : Exposure adjacent k u v → Exposure adjacent (k+1) u v
  | received {k u w v} : Exposure adjacent k u w → adjacent w v = true →
      Exposure adjacent (k+1) u v

def roundValue (adjacent : Node → Node → Bool) (uid : Node → Nat) : Nat → Node → Nat
  | 0,v => uid v
  | k+1,v => (inputs adjacent v).sup (roundValue adjacent uid k)

theorem exposed_le_roundValue {adjacent : Node → Node → Bool} (uid : Node → Nat)
    {k : Nat} {u v : Node} (exposed : Exposure adjacent k u v) :
    uid u ≤ roundValue adjacent uid k v := by
  induction exposed with
  | initial => exact le_rfl
  | retained _ ih =>
    exact ih.trans (Finset.le_sup (f := roundValue adjacent uid _) (mem_inputs.mpr (Or.inl rfl)))
  | received _ wire ih =>
    exact ih.trans (Finset.le_sup (f := roundValue adjacent uid _) (mem_inputs.mpr (Or.inr wire)))

theorem roundValue_origin (adjacent : Node → Node → Bool) (uid : Node → Nat) (k : Nat) (v : Node) :
    ∃ u, Exposure adjacent k u v ∧ roundValue adjacent uid k v = uid u := by
  induction k generalizing v with
  | zero => exact ⟨v,.initial v,rfl⟩
  | succ k ih =>
    have nonempty : (inputs adjacent v).Nonempty := ⟨v,mem_inputs.mpr (Or.inl rfl)⟩
    obtain ⟨w,visible,eq⟩ := (inputs adjacent v).exists_mem_eq_sup nonempty
      (roundValue adjacent uid k)
    obtain ⟨u,path,origin⟩ := ih w
    have here : Exposure adjacent (k+1) u v := by
      rcases mem_inputs.mp visible with rfl | wire
      · exact .retained path
      · exact .received path wire
    exact ⟨u,here,eq.trans origin⟩

/-- Diameter information is used to choose the stopping round. It does
not enter the transition or the proof that a candidate came from a UID. -/
theorem roundValue_eq_max_at_diameter {adjacent : Node → Node → Bool} {uid : Node → Nat}
    {top : Node} (maximum : ∀ u, uid u ≤ uid top) {diameter : Nat}
    (covers : ∀ u v, Exposure adjacent diameter u v) (v : Node) :
    roundValue adjacent uid diameter v = uid top := by
  obtain ⟨u,_,equal⟩ := roundValue_origin adjacent uid diameter v
  exact le_antisymm (equal.trans_le (maximum u)) (exposed_le_roundValue uid (covers top v))

theorem roundValue_elects_max_at_diameter {adjacent : Node → Node → Bool} {uid : Node → Nat}
    (distinct : Function.Injective uid) {top : Node} (maximum : ∀ u, uid u ≤ uid top)
    {diameter : Nat} (covers : ∀ u v, Exposure adjacent diameter u v) (v : Node) :
    (roundValue adjacent uid diameter v = uid v) ↔ v = top := by
  rw [roundValue_eq_max_at_diameter maximum covers v]
  exact ⟨fun equal => (distinct equal).symm,fun equal => congrArg uid equal.symm⟩

end DistributedAlgorithms.AsyncFloodMax
