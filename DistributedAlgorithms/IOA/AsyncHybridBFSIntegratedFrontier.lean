import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedProjection

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

def FrontierInvariant (b : Block) (old : Node → Option Nat) (i : Node) (s : LocalState Edge) : Prop :=
  InitialFrontierStillExact b old i s ∧ DormantFrontierHasNoSearch b old i s

private theorem frontier_init (i : Node) :
    FrontierInvariant b old i (makeInitial G old parents i) := by
  exact ⟨fun eq => eq,fun _ _ _ => rfl⟩

omit [DecidableEq Edge] in
private theorem activate_preserves {i : Node} {s : LocalState Edge}
    (valid : FrontierInvariant b old i s) :
    FrontierInvariant b old i (activate G b old i s) := by
  unfold activate
  split
  · exact valid
  · constructor
    · intro known
      have original := valid.1 known
      cases status : s.search.started <;> simp [DelayedSeed.activate,DelayedSeed.project,known,original,status]
    · intro _ impossible
      cases impossible

private theorem perform_preserves {i : Node} {s : LocalState Edge} {e : Edge}
    (job : Job) (valid : FrontierInvariant b old i s) :
    FrontierInvariant b old i (perform G b old parents i e job s) := by
  cases job with
  | wake tag =>
    change FrontierInvariant b old i (if tag = b.base ∧ parents i = some e then activate G b old i s else s)
    split
    · exact activate_preserves valid
    · exact valid
  | register => exact valid
  | search m =>
    constructor
    · intro exactOld
      have retained := settled_distance_unchanged (G := G) i b e m s.search.work (valid.1 exactOld) le_rfl
      exact (congrArg HybridBFS.Local.distance retained).trans (valid.1 exactOld)
    · intro exactOld wait d
      have retained := settled_distance_unchanged (G := G) i b e m s.search.work (valid.1 exactOld) le_rfl
      exact (congrArg (fun work : HybridBFS.Local Edge => work.pending d) retained).trans
        (valid.2 exactOld wait d)

private theorem work_receive_preserves {i : Node} {s : LocalState Edge} {e : Edge}
    (job : Job) (valid : FrontierInvariant b old i s) :
    FrontierInvariant b old i (receiveWork G root b old parents i e job s) := by
  unfold receiveWork
  split
  · exact valid
  · unfold engageOrAck
    split <;> exact perform_preserves job valid

theorem step_preserves_frontier {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) (valid : FrontierInvariant b old i s) :
    FrontierInvariant b old i t := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact valid
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact valid
  | internal j command =>
    cases command with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact activate_preserves valid
    | release =>
      obtain ⟨_,_,_,_,e,_,rfl⟩ := move
      exact valid
  | receive port frame =>
    cases frame with
    | work job =>
      obtain ⟨_,rfl⟩ := move
      exact work_receive_preserves job valid
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact valid
  | send port frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact valid
    | work job =>
      cases job with
      | wake tag =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact valid
      | register =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact valid
      | search m =>
        obtain ⟨_,_,_,tail,head,rfl⟩ := move
        refine ⟨valid.1,?_⟩
        intro frontier unstarted e
        have empty := valid.2 frontier unstarted port
        rw [empty] at head
        cases head

private theorem component_preserves_frontier {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root b old parents).step s a t) (i : Node)
    (valid : FrontierInvariant b old i (node s i)) :
    FrontierInvariant b old i (node t i) := by
  have part : Participates (process G root b old parents i) (node s i) a (node t i) := move.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact valid
  · exact step_preserves_frontier part valid

/-- The installed old frontier is immutable. Until start arrives it has
no physical search seed; the eager search projection may hold it virtually. -/
theorem actual_frontier_invariant {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (k : Nat) (i : Node) :
    FrontierInvariant b old i (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    have start : node (r.stateAt 0) i = makeInitial G old parents i := run.1 (.inl i)
    rw [start]
    exact frontier_init i
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      rw [Path.poststate hit]
      exact component_preserves_frontier (run.2 _ _ _ hit) i ih


end DistributedAlgorithms.HybridBFS.Integrated

