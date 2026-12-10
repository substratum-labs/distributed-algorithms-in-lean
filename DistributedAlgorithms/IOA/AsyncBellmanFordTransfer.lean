import DistributedAlgorithms.IOA.AsyncBellmanFordConcreteSteps

namespace DistributedAlgorithms.AsyncBellmanFord

open IOA
open AsyncSpanningTree (Wiring)
open scoped NNReal

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {w : Weights G}

noncomputable def transfer (G : Wiring Node Edge) (w : Weights G) (s : Config Node Edge)
    (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0) : Config Node Edge :=
  afterReceive G w (afterSend G s e m tail) e m []

theorem transfer_execution (s : Config Node Edge) (e : Edge) {m : ℝ≥0} {tail : List ℝ≥0}
    (active : (node s (G.source e)).stopped = false)
    (waiting : (node s (G.source e)).pending e = m::tail)
    (empty : inTransit s e = []) :
    Execution (network G root w) s [.send e m,.receive e m] (transfer G w s e m tail) := by
  obtain ⟨send,recv,_⟩ := forward_once (root := root) (w := w) s e active waiting empty
  exact .cons send (.cons recv (.nil _))

theorem transfer_source (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    (apart : G.source e ≠ G.target e) :
    node (transfer G w s e m tail) (G.source e) =
      {node s (G.source e) with pending := Function.update (node s (G.source e)).pending e tail} := by
  simp [transfer,afterSend,afterReceive,node,Ne.symm apart]

theorem transfer_target (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    (apart : G.source e ≠ G.target e) :
    node (transfer G w s e m tail) (G.target e) = relax G w (G.target e) e m (node s (G.target e)) := by
  simp [transfer,afterSend,afterReceive,node,apart]

theorem transfer_other (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    {i : Node} (notSource : i ≠ G.source e) (notTarget : i ≠ G.target e) :
    node (transfer G w s e m tail) i = node s i := by
  simp [transfer,afterSend,afterReceive,node,Ne.symm notSource,Ne.symm notTarget]
  rfl

theorem transfer_empty (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    (empty : ∀ d, inTransit s d = []) :
    ∀ d, inTransit (transfer G w s e m tail) d = [] := by
  intro d
  by_cases here : e = d
  · subst d
    simp [transfer,afterReceive,inTransit]
  · have prior : s (.inr d) = [] := empty d
    simp [transfer,afterReceive,afterSend,inTransit,here,prior]

theorem transfer_active (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    (live : ∀ i, (node s i).stopped = false) :
    ∀ i, (node (transfer G w s e m tail) i).stopped = false := by
  intro i
  unfold transfer
  change (if G.target e = i then
    relax G w i e m (node (afterSend G s e m tail) i) else node (afterSend G s e m tail) i).stopped = false
  have before : (node (afterSend G s e m tail) i).stopped = false := by
    by_cases here : G.source e = i
    · simpa [node,afterSend,here] using live i
    · simpa [node,afterSend,here] using live i
  by_cases arrives : G.target e = i
  · simp only [ite_eq_left arrives,relax]
    by_cases better : (node (afterSend G s e m tail) i).stopped = false ∧
        improves (m+w.cost e) (node (afterSend G s e m tail) i).distance
    · simpa only [ite_eq_left better] using before
    · simpa only [ite_eq_right better] using before
  · simpa only [ite_eq_right arrives] using before

/-- A transfer removes its actual head and, on a strict improvement,
updates the destination stamp and appends on each eligible output port. -/
theorem transfer_improves (s : Config Node Edge) (e : Edge) (m : ℝ≥0) (tail : List ℝ≥0)
    (apart : G.source e ≠ G.target e) (live : (node s (G.target e)).stopped = false)
    (fits : improves (m+w.cost e) (node s (G.target e)).distance) :
    (node (transfer G w s e m tail) (G.target e)).distance = some (m+w.cost e) ∧
      ∀ d, G.source d = G.target e → d ≠ G.reverse e →
        (node (transfer G w s e m tail) (G.target e)).pending d =
          (node s (G.target e)).pending d ++ [m+w.cost e] := by
  rw [transfer_target s e m tail apart]
  simp only [relax,live,fits,and_self,ite_true]
  exact ⟨trivial,fun d sourceEq noReverse => by simp [sourceEq,noReverse]⟩

end DistributedAlgorithms.AsyncBellmanFord
