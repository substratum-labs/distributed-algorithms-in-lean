import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedDiscovery

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def carriesDiscovery (G : Wiring Node Edge) (root i : Node) (s : LocalState Edge) : Prop :=
  owns root i s ∨ ∃ e, G.source e = i ∧ 0 < s.acks e

theorem received_work_owns {i : Node} {s : LocalState Edge} {e : Edge}
    (job : Job) (running : s.stopped = false) :
    owns root i (receiveWork G root b old parents i e job s) := by
  by_cases owner : owns root i s
  · have held := receive_engagement (G := G) (root := root) (b := b) (old := old) (parents := parents)
      (i := i) (s := s) (e := e) job
    rw [ite_eq_left (Or.inr owner)] at held
    unfold owns at owner ⊢
    rw [held]
    exact owner
  · right
    rw [receive_engagement, ite_eq_right]
    · rfl
    · simp [running,owner]

theorem received_work_carries {i : Node} {s : LocalState Edge} {e : Edge}
    (job : Job) (has : carriesDiscovery G root i s) :
    carriesDiscovery G root i (receiveWork G root b old parents i e job s) := by
  cases stopped : s.stopped
  · exact Or.inl (received_work_owns job stopped)
  · simpa [receiveWork,stopped] using has

/-- A live event can remove the last local carrier of a true discovery
bit only by sending an acknowledgment that carries that bit. -/
theorem local_discovery_carrier {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (step : localStep G root b old parents i s a t)
    (ports : ∀ e, s.engagedVia = some e → G.target e = i)
    (has : carriesDiscovery G root i s) :
    carriesDiscovery G root i t ∨ ∃ e, a = .send e .acknowledgment ∧ G.source e = i := by
  cases a with
  | invoke _ impossible => exact impossible.elim
  | stop => obtain ⟨_,rfl⟩ := step; exact Or.inl has
  | respond _ result =>
    cases result
    obtain ⟨_,_,_,_,_,_,rfl⟩ := step
    exact Or.inl has
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,atRoot,_,_,rfl⟩ := step
      exact Or.inl (Or.inl (Or.inl atRoot))
    | release =>
      obtain ⟨_,_,_,_,e,held,rfl⟩ := step
      refine Or.inl (Or.inr ⟨G.reverse e,?_,?_⟩)
      · rw [G.source_reverse]
        exact ports e held
      · simp
  | send e frame =>
    cases frame with
    | acknowledgment =>
      exact Or.inr ⟨e,rfl,step.1⟩
    | work job =>
      cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := step <;> exact Or.inl has
  | receive e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_,rfl⟩ := step; exact Or.inl has
    | work job =>
      obtain ⟨_,rfl⟩ := step
      exact Or.inl (received_work_carries job has)

/-- Acknowledgment delivery always reaches a process that owns credit.
The incoming acknowledgment itself accounts for positive debt there. -/
theorem acknowledgment_receiver_owns {s t : Config Node Edge} {e : Edge}
    (move : (network G root b old parents).step s (.receive e .acknowledgment) t)
    (valid : CreditInvariant G root s) :
    owns root (G.target e) (node t (G.target e)) := by
  have debt := valid.balanced (G.reverse e)
  unfold credit at debt
  rw [G.reverse_reverse, remove_frame move, List.countP_cons, G.source_reverse] at debt
  simp only [isAck,ite_true] at debt
  have positive : 0 < (node s (G.target e)).outstanding (G.reverse e) := by omega
  have ownsBefore := valid.debtOwned (G.reverse e)
  rw [G.source_reverse] at ownsBefore
  have localMove : localStep G root b old parents (G.target e)
      (node s (G.target e)) (.receive e .acknowledgment) (node t (G.target e)) := actor_step move
  obtain ⟨_,post⟩ := localMove
  rw [post]
  exact ownsBefore positive


end DistributedAlgorithms.HybridBFS.Integrated

