import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedTree

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

omit [DecidableEq Edge] in
private theorem activate_keeps_oldChildren (i : Node) (s : LocalState Edge) :
    (activate G b old i s).oldChildren = s.oldChildren := by
  unfold activate
  split <;> rfl

private theorem perform_keeps_oldChildren (i : Node) (e : Edge)
    (job : Job) (s : LocalState Edge) :
    (perform G b old parents i e job s).oldChildren = s.oldChildren := by
  cases job with
  | wake tag =>
    change (if tag = b.base ∧ parents i = some e then activate G b old i s else s).oldChildren = s.oldChildren
    split
    · exact activate_keeps_oldChildren i s
    · rfl
  | search | register => rfl

private theorem receiveWork_keeps_oldChildren (i : Node) (e : Edge)
    (job : Job) (s : LocalState Edge) :
    (receiveWork G root b old parents i e job s).oldChildren = s.oldChildren := by
  unfold receiveWork
  split
  · rfl
  · unfold engageOrAck
    split <;> exact perform_keeps_oldChildren i e job s

private theorem localStep_keeps_oldChildren {i : Node} {s t : LocalState Edge}
    {a : Act Node Edge} (step : localStep G root b old parents i s a t) :
    t.oldChildren = s.oldChildren := by
  cases a with
  | invoke _ x => exact x.elim
  | stop => obtain ⟨_, rfl⟩ := step; rfl
  | respond _ response => cases response; obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
  | internal _ command =>
    cases command with
    | begin =>
      obtain ⟨_, _, _, _, rfl⟩ := step
      exact activate_keeps_oldChildren i s
    | release => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; rfl
  | send e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_, _, _, rfl⟩ := step; rfl
    | work job =>
      cases job with
      | wake => obtain ⟨_, _, _, _, _, rfl⟩ := step; rfl
      | search | register => obtain ⟨_, _, _, _, _, rfl⟩ := step; rfl
  | receive e frame =>
    cases frame with
    | acknowledgment => obtain ⟨_, rfl⟩ := step; rfl
    | work job =>
      obtain ⟨_, rfl⟩ := step
      exact receiveWork_keeps_oldChildren i e job s

/-- Wake dissemination always uses the original tree, even if a search has
already selected a different parent and its registration has been delivered. -/
theorem actual_old_children {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (n : Nat) (i : Node) (e : Edge) :
    (node (r.stateAt n) i).oldChildren e =
      decide (G.source e = i ∧ parents (G.target e) = some e) := by
  induction n with
  | zero =>
    have initial := run.1 (.inl i)
    change node r.start i = makeInitial G old parents i at initial
    rw [Path.stateAt, initial]
    rfl
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt, hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        rw [localStep_keeps_oldChildren (actor_step move)]
        exact ih
      · rw [other_endpoint move here]
        exact ih


end DistributedAlgorithms.HybridBFS.Integrated

