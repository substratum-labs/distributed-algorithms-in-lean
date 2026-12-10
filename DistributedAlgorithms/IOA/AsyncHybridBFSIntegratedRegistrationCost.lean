import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedRegistration

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)
open scoped BigOperators

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge] [Fintype Edge]
variable {G : Wiring Node Edge}

omit [DecidableEq Node] in
private theorem parent_indicator_sum (choice : Option Edge) :
    (∑ d : Edge, if choice = some (G.reverse d) then 1 else (0 : Nat)) ≤ 1 := by
  cases choice with
  | none => simp
  | some parent =>
    have atReverse (d : Edge) : parent = G.reverse d ↔ d = G.reverse parent := by
      constructor
      · intro equal
        rw [equal, G.reverse_reverse]
      · intro equal
        rw [equal, G.reverse_reverse]
    simp only [Option.some.injEq, atReverse]
    calc
      (∑ d : Edge, if d = G.reverse parent then 1 else (0 : Nat)) =
          (if G.reverse parent = G.reverse parent then 1 else (0 : Nat)) := by
        apply Finset.sum_eq_single (G.reverse parent)
        · intro d _ different
          simp [different]
        · simp
      _ ≤ 1 := by simp

/-- One parent-choice transition produces at most two notices across all ports. -/
theorem change_parent_notice_budget (i : Node) (next : Option Edge) (s : Registration.Local Edge) :
    (∑ d : Edge, ((Registration.changeParent G i next s).pending d).length) ≤
      (∑ d : Edge, (s.pending d).length) + 2 := by
  unfold Registration.changeParent
  split
  · have pointwise (d : Edge) :
        (s.pending d ++
          (if s.parent = some (G.reverse d) then [false]
           else if next = some (G.reverse d) then [true] else [])).length ≤
          (s.pending d).length +
            (if s.parent = some (G.reverse d) then 1 else 0) +
            (if next = some (G.reverse d) then 1 else 0) := by
      rw [List.length_append]
      split <;> split <;> simp_all
    calc
      _ ≤ ∑ d : Edge, ((s.pending d).length +
          (if s.parent = some (G.reverse d) then 1 else 0) +
          (if next = some (G.reverse d) then 1 else 0)) :=
        Finset.sum_le_sum (fun d _ => pointwise d)
      _ ≤ _ := by
        simp only [Finset.sum_add_distrib]
        have former := parent_indicator_sum (G := G) s.parent
        have current := parent_indicator_sum (G := G) next
        omega
  · simp


end DistributedAlgorithms.HybridBFS.Integrated

