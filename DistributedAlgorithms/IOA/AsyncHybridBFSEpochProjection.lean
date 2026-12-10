import DistributedAlgorithms.IOA.AsyncHybridBFSEpochFinish

namespace DistributedAlgorithms.HybridBFS.Epochs

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {width : Nat}

/-- A still-dormant process is read as reset for the current phase by the
proof. Its physical reset is performed at its first current-epoch receipt. -/
def phaseView (epoch : Nat) (s : Local Edge) : Local Edge :=
  if s.epoch < epoch then reset epoch s else s

omit [DecidableEq Edge] in
theorem phase_view_epoch {s : Local Edge} {epoch : Nat} (past : s.epoch ≤ epoch) :
    (phaseView epoch s).epoch = epoch := by
  by_cases older : s.epoch < epoch
  · simp [phaseView,older,reset]
  · have same : s.epoch = epoch := by omega
    simp [phaseView,same]

private theorem receiveWork_reads_own_snapshot (i : Node) (b : Block) (e : Edge)
    (job : Integrated.Job) (s : Integrated.LocalState Edge)
    {old old' : Node → Option Nat} {parents parents' : Node → Option Edge}
    (depth : old i = old' i) (parent : parents i = parents' i) :
    Integrated.receiveWork G root b old parents i e job s =
      Integrated.receiveWork G root b old' parents' i e job s := by
  cases job <;> simp [Integrated.receiveWork,Integrated.perform,Integrated.activate,depth,parent]

theorem inner_uses_local_snapshot (i : Node) (s : Local Edge)
    (a : Integrated.Act Node Edge) (next : Integrated.LocalState Edge)
    {old : Node → Option Nat} {parents : Node → Option Edge}
    (depth : s.startDepth = old i) (parent : s.startParent = parents i) :
    inner G root width i s a next ↔
      Integrated.localStep G root (blockAt width s.epoch) old parents i s.core a next := by
  unfold inner
  cases a with
  | invoke _ x => exact x.elim
  | respond | stop => rfl
  | send e frame => cases frame with
    | work job => cases job <;> rfl
    | acknowledgment => rfl
  | receive e frame => cases frame with
    | acknowledgment => rfl
    | work job =>
      simp only [Integrated.localStep]
      rw [receiveWork_reads_own_snapshot (G := G) (root := root) i _ e job s.core depth parent]
  | internal j c => cases c with
    | release => rfl
    | begin => simp [Integrated.localStep,Integrated.activate,depth]

/-- Installing the new epoch on the first actual work receipt projects to a
single legal block receipt on a previously dormant virtual state. -/
theorem project_current_work_receive {i : Node} {e : Edge} {epoch : Nat}
    {s t : Local Edge} {job : Integrated.Job}
    (move : localStep G root width i s (.receive e ⟨epoch,.work job⟩) t)
    (running : s.core.stopped = false) (unfinished : s.finished = false)
    (past : s.epoch ≤ epoch)
    (mayReset : s.epoch < epoch → i ≠ root ∧ localDrained G i s)
    {old : Node → Option Nat} {parents : Node → Option Edge}
    (depth : (phaseView epoch s).startDepth = old i)
    (parent : (phaseView epoch s).startParent = parents i) :
    t.epoch = epoch ∧ t.startDepth = old i ∧ t.startParent = parents i ∧
      Integrated.localStep G root (blockAt width epoch) old parents i
        (phaseView epoch s).core (.receive e (.work job)) t.core := by
  obtain ⟨target,post⟩ := move
  have performed : t = acceptWork G root width i e job (phaseView epoch s) := by
    rw [post]
    by_cases older : s.epoch < epoch
    · have admitted := mayReset older
      have diff : epoch ≠ s.epoch := by omega
      simp [receivePacket,running,unfinished,diff,phaseView,older,admitted.1,admitted.2]
    · have same : epoch = s.epoch := by omega
      simp [receivePacket,running,unfinished,same,phaseView]
  have view := phase_view_epoch past
  refine ⟨by rw [performed]; exact view,by rw [performed]; exact depth,
    by rw [performed]; exact parent,?_⟩
  have localMove : inner G root width i (phaseView epoch s) (.receive e (.work job)) t.core := by
    rw [performed]
    exact ⟨target,rfl⟩
  simpa only [view] using (inner_uses_local_snapshot i _ _ _ depth parent).mp localMove

/-- An acknowledgment's bit is delivered on its real incoming port and
latched at the running recipient of the matching epoch. -/
theorem project_current_acknowledgment {i : Node} {e : Edge} {epoch : Nat}
    {s t : Local Edge} {bit : Bool}
    (move : localStep G root width i s (.receive e ⟨epoch,.ack bit⟩) t)
    (running : s.core.stopped = false) (unfinished : s.finished = false) (same : s.epoch = epoch)
    {old : Node → Option Nat} {parents : Node → Option Edge} :
    t.found = (s.found || bit) ∧
      Integrated.localStep G root (blockAt width epoch) old parents i
        s.core (.receive e .acknowledgment) t.core := by
  obtain ⟨target,post⟩ := move
  rw [post]
  simp [receivePacket,running,unfinished,same,Integrated.localStep,target]


end DistributedAlgorithms.HybridBFS.Epochs

