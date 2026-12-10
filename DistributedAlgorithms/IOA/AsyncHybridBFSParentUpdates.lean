import DistributedAlgorithms.IOA.AsyncHybridBFSSuccessorSnapshot
import DistributedAlgorithms.IOA.AsyncHybridBFSRegistrationDrain
import DistributedAlgorithms.IOA.AsyncHybridBFSControlReport

namespace DistributedAlgorithms.HybridBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

private theorem Control.activate_keeps_parent (i : Node) (s : Control.LocalState Edge) :
    (Control.activate G b old parents i s).search.work.parent = s.search.work.parent := by
  unfold Control.activate
  split
  · rfl
  · simp only [DelayedSeed.activate,DelayedSeed.project]
    split <;> rfl

private theorem Control.credit_choice_keeps_parent (i : Node) (e : Edge) (s : Control.LocalState Edge) :
    (Control.engageOrAck G root i e s).search.work.parent = s.search.work.parent := by
  unfold Control.engageOrAck
  split <;> rfl

/-- A parent correction in the actual controller occurs only when a
search is received on the incoming port selected as the new parent. -/
theorem Control.local_parent_correction {i : Node} {s t : Control.LocalState Edge} {a : Control.Act Node Edge}
    (step : Control.localStep G root b old parents i s a t)
    (changed : t.search.work.parent ≠ s.search.work.parent) :
    ∃ e frame, a = .receive e (.work (.search frame)) ∧ G.target e = i ∧
      t.search.work.parent = some e := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := step
    exact (changed rfl).elim
  | respond j u =>
    cases u
    obtain ⟨_,_,_,_,_,_,rfl⟩ := step
    exact (changed rfl).elim
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := step
      exact (changed (Control.activate_keeps_parent i s)).elim
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := step
      exact (changed rfl).elim
  | send e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := step
      exact (changed rfl).elim
    | work job =>
      cases job <;> obtain ⟨_,_,_,_,_,rfl⟩ := step <;> exact (changed rfl).elim
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := step
      exact (changed rfl).elim
    | work job =>
      obtain ⟨target,rfl⟩ := step
      by_cases halted : s.stopped = true
      · simp [Control.receiveWork,halted] at changed
      · simp only [Control.receiveWork,ite_eq_right halted,Control.credit_choice_keeps_parent] at changed ⊢
        cases job with
        | wake tag =>
          simp only [Control.perform] at changed
          split at changed
          · exact (changed (Control.activate_keeps_parent i s)).elim
          · exact (changed rfl).elim
        | search payload =>
          refine ⟨e,payload,rfl,target,?_⟩
          simp only [Control.perform,DelayedSeed.acceptSearch] at changed ⊢
          simp only [HybridBFS.receive] at changed ⊢
          split
          · rfl
          · exact (changed (by simp_all)).elim

theorem Control.actual_parent_correction {s t : Control.Config Node Edge} {a : Control.Act Node Edge} {i : Node}
    (move : (Control.network G root b old parents).step s a t)
    (changed : reportParents t i ≠ reportParents s i) :
    ∃ e frame, a = .receive e (.work (.search frame)) ∧ G.target e = i ∧ reportParents t i = some e := by
  by_cases acts : Control.actor G a = i
  · have step := Control.actor_step move
    rw [acts] at step
    exact Control.local_parent_correction step changed
  · exact (changed (congrArg (fun s : Control.LocalState Edge => s.search.work.parent)
      (Control.other_endpoint move acts))).elim

namespace Registration

def chooseState (G : Wiring Node Edge) (s : Config Node Edge) (i : Node) (next : Option Edge) :
    Config Node Edge
  | .inl j => if j = i then changeParent G j next (node s j) else node s j
  | .inr e => transit s e

theorem actual_choice_step {oldParent : Node → Option Edge} {registered : Edge → Bool}
    (s : Config Node Edge) (i : Node) (next : Option Edge) :
    (network G oldParent registered).step s (.invoke i next) (chooseState G s i next) := by
  constructor
  · intro absent
    have chosen := ((familyRole_absent_iff _ _).mp absent) (.inl i)
    simp [PointToPoint.family,endpoints,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] at chosen
  · intro component
    cases component with
    | inr e => simp [Participates,LabeledFIFO.channel,PointToPoint.port,chooseState,PointToPoint.family]
    | inl j =>
      change Participates (process G oldParent registered j) (node s j) (.invoke i next)
        (node (chooseState G s i next) j)
      by_cases here : j = i
      · subst j
        simp [process,Participates,PointToPoint.role,PointToPoint.control,PointToPoint.listener,localStep,
          chooseState,node]
      · simp [process,Participates,PointToPoint.role,PointToPoint.control,PointToPoint.listener,here,Ne.symm here,
          chooseState,node]
        rfl

theorem selected_parent (i : Node) (next : Option Edge) (s : Local Edge)
    (valid : ∀ e, next = some e → G.target e = i) :
    (changeParent G i next s).parent = next := by
  unfold changeParent
  by_cases different : next ≠ s.parent
  · rw [ite_eq_left ⟨valid,different⟩]
  · rw [ite_eq_right (fun h => different h.2)]
    exact (Classical.byContradiction different).symm

end Registration

end DistributedAlgorithms.HybridBFS
