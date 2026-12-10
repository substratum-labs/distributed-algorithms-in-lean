import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedCredits

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def InitialFrontierStillExact (b : Block) (old : Node → Option Nat) (i : Node) (s : LocalState Edge) : Prop :=
  old i = some b.base → s.search.work.distance = some b.base

def DormantFrontierHasNoSearch (b : Block) (old : Node → Option Nat) (i : Node) (s : LocalState Edge) : Prop :=
  old i = some b.base → s.search.started = false → ∀ e, s.search.work.pending e = []

def project (G : Wiring Node Edge) (b : Block) (old : Node → Option Nat) (i : Node) (s : LocalState Edge) : HybridBFS.Local Edge :=
  DelayedSeed.project G i b (decide (old i = some b.base)) s.search

omit [DecidableEq Edge] in
theorem control_activation_erases (i : Node) (s : LocalState Edge) :
    project G b old i (activate G b old i s) = project G b old i s := by
  simp only [activate]
  split
  · rfl
  · exact DelayedSeed.activation_erases G i b _ s.search

theorem control_ack_choice_erases (i : Node) (e : Edge) (s : LocalState Edge) :
    project G b old i (engageOrAck G root i e s) = project G b old i s := by
  simp only [engageOrAck]
  split <;> rfl

def projectWork (G : Wiring Node Edge) (b : Block) (old : Node → Option Nat)
    (i : Node) (s : LocalState Edge) : HybridBFS.WorkState Edge :=
  ⟨project G b old i s,s.stopped⟩

def searchFrame : Frame → Option HybridBFS.Frame
  | .work (.search m) => some m
  | _ => none

def projectConfig (G : Wiring Node Edge) (b : Block) (old : Node → Option Nat)
    (s : Config Node Edge) : HybridBFS.Config Node Edge
  | .inl i => projectWork G b old i (node s i)
  | .inr e => (transit s e).filterMap searchFrame

/-- The delayed model starts with physical queues empty. The projection
inserts the old frontier's virtual seed and erases control traffic. -/
theorem initial_projects {s : Config Node Edge} (initial : (network G root b old parents).initial s) :
    (HybridBFS.network G b old parents).initial (projectConfig G b old s) := by
  intro component
  cases component with
  | inl i =>
    have localInit : node s i = makeInitial G old parents i := initial (.inl i)
    change projectWork G b old i (node s i) = HybridBFS.initial G b old parents i
    rw [localInit]
    simp only [projectWork,project,makeInitial,HybridBFS.initial]
    rw [DelayedSeed.unstarted_initial_projects]
  | inr e =>
    have empty : transit s e = [] := initial (.inr e)
    change (transit s e).filterMap searchFrame = []
    rw [empty]
    rfl

theorem local_search_receive_projects {i : Node} {s t : LocalState Edge} {e : Edge}
    {m : HybridBFS.Frame}
    (move : localStep G root b old parents i s (.receive e (.work (.search m))) t)
    (exactFrontier : InitialFrontierStillExact b old i s) :
    HybridBFS.localStep G b i (projectWork G b old i s) (.receive e m) (projectWork G b old i t) := by
  obtain ⟨here,post⟩ := move
  refine ⟨here,?_⟩
  rw [post]
  have stoppedField (q : LocalState Edge) : (engageOrAck G root i e q).stopped = q.stopped := by
    unfold engageOrAck
    split <;> rfl
  by_cases stopped : s.stopped = true
  · simp [receiveWork,projectWork,stopped]
  · change projectWork G b old i (receiveWork G root b old parents i e (.search m) s) =
      if s.stopped = true then projectWork G b old i s else
        {projectWork G b old i s with search := receive G i b e m (project G b old i s)}
    rw [ite_eq_right stopped]
    simp only [receiveWork,ite_eq_right stopped,projectWork,control_ack_choice_erases,stoppedField,perform]
    congr 1
    exact DelayedSeed.search_receive_projects G i b _ s.search e m
      (fun tagged => exactFrontier (by simpa using tagged))

theorem local_search_send_projects {i : Node} {s t : LocalState Edge} {e : Edge}
    {m : HybridBFS.Frame}
    (move : localStep G root b old parents i s (.send e (.work (.search m))) t)
    (unseeded : DormantFrontierHasNoSearch b old i s) :
    HybridBFS.localStep G b i (projectWork G b old i s) (.send e m) (projectWork G b old i t) := by
  obtain ⟨here,active,_,tail,head,post⟩ := move
  have noVirtual : ¬ (old i = some b.base ∧ s.search.started = false) := by
    intro wait
    have empty := unseeded wait.1 wait.2 e
    rw [empty] at head
    cases head
  refine ⟨here,active,tail,?_,?_⟩
  · simpa [projectWork,project,DelayedSeed.project,noVirtual] using head
  · rw [post]
    simp [projectWork,project,DelayedSeed.project,noVirtual]


end DistributedAlgorithms.HybridBFS.Integrated

