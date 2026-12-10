import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedCredits

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def actor (G : Wiring Node Edge) : Act Node Edge → Node
  | .send e _ => G.source e
  | .receive e _ => G.target e
  | .invoke i _ | .respond i _ | .internal i _ | .stop i => i

theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) :
    localStep G root b old parents (actor G a) (node s (actor G a)) a (node t (actor G a)) := by
  have part : Participates (process G root b old parents (actor G a)) (node s (actor G a)) a (node t (actor G a)) :=
    move.2 (.inl (actor G a))
  cases a <;>
    simpa [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem other_endpoint {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) {i : Node} (other : actor G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G root b old parents i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;> simp_all [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]


theorem handled_wake_fields (i : Node) (e : Edge) (job : Job) (s : LocalState Edge) :
    let t := perform G b old parents i e job s
    t.engagedVia = s.engagedVia ∧ t.outstanding = s.outstanding ∧ t.acks = s.acks ∧ t.stopped = s.stopped := by
  cases job with
  | search _ | register _ => exact ⟨rfl,rfl,rfl,rfl⟩
  | wake tag =>
    simp only [perform]
    split
    · unfold activate
      split <;> exact ⟨rfl,rfl,rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl,rfl⟩

omit [DecidableEq Edge] in
theorem activate_credit_fields (i : Node) (s : LocalState Edge) :
    let t := activate G b old i s
    t.engagedVia = s.engagedVia ∧ t.outstanding = s.outstanding ∧ t.acks = s.acks ∧ t.stopped = s.stopped := by
  unfold activate
  split <;> exact ⟨rfl,rfl,rfl,rfl⟩

end DistributedAlgorithms.HybridBFS.Integrated

