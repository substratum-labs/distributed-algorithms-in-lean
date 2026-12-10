import DistributedAlgorithms.IOA.AsyncHybridBFSIntegratedWakeSnapshot

namespace DistributedAlgorithms.HybridBFS.Integrated

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node} {b : Block}
variable {old : Node → Option Nat} {parents : Node → Option Edge}

/-- The recipient uses its immutable old parent port to authorize a wake. -/
def TreeEdge (G : Wiring Node Edge) (parents : Node → Option Edge) (p i : Node) : Prop :=
  ∃ e, G.source e = p ∧ G.target e = i ∧ parents i = some e

private def WakeEffect (b : Block) (s t : LocalState Edge) (a : Act Node Edge) : Prop :=
  (t.search.started = s.search.started ∧
    ∀ e, t.wakePending e ≠ s.wakePending e → a = .send e (.work (.wake b.base))) ∨
  (t.search.started = true ∧ ∀ e, s.oldChildren e = true →
    t.wakePending e = true)

omit [DecidableEq Node] [DecidableEq Edge] in
private theorem identical_wake_effect {s t : LocalState Edge} {a : Act Node Edge}
    (started : t.search.started = s.search.started) (wakes : t.wakePending = s.wakePending) :
    WakeEffect b s t a := by
  exact Or.inl ⟨started,fun e change => (change (congrFun wakes e)).elim⟩

omit [DecidableEq Edge] in
private theorem activate_wake_effect (i : Node) (s : LocalState Edge) (a : Act Node Edge) :
    WakeEffect b s (activate G b old i s) a := by
  unfold activate
  split
  · exact identical_wake_effect rfl rfl
  · exact Or.inr ⟨rfl,fun _ registered => registered⟩

private theorem perform_wake_effect (i : Node) (s : LocalState Edge) (e : Edge) (job : Job) :
    WakeEffect (Node := Node) b s (perform G b old parents i e job s) (.receive e (.work job)) := by
  cases job with
  | search | register => exact identical_wake_effect rfl rfl
  | wake tag =>
    change WakeEffect b s (if tag = b.base ∧ parents i = some e then activate G b old i s else s) _
    split
    · exact activate_wake_effect i s _
    · exact identical_wake_effect rfl rfl

private theorem local_wake_effect {i : Node} {s t : LocalState Edge} {a : Act Node Edge}
    (move : localStep G root b old parents i s a t) : WakeEffect b s t a := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact identical_wake_effect rfl rfl
  | respond j x =>
    cases x
    obtain ⟨_,_,_,_,_,_,rfl⟩ := move
    exact identical_wake_effect rfl rfl
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,_,rfl⟩ := move
      exact activate_wake_effect i s _
    | release =>
      obtain ⟨_,_,_,_,_,_,rfl⟩ := move
      exact identical_wake_effect rfl rfl
  | send d frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,_,_,rfl⟩ := move
      exact identical_wake_effect rfl rfl
    | work job =>
      cases job with
      | search | register =>
        obtain ⟨_,_,_,_,_,rfl⟩ := move
        exact identical_wake_effect rfl rfl
      | wake tag =>
        obtain ⟨_,_,_,_,rfl,rfl⟩ := move
        left
        refine ⟨rfl,?_⟩
        intro e differs
        by_cases same : e = d
        · subst e
          rfl
        · exact (differs (Function.update_of_ne same _ _)).elim
  | receive e frame =>
    cases frame with
    | acknowledgment =>
      obtain ⟨_,rfl⟩ := move
      exact identical_wake_effect rfl rfl
    | work job =>
      obtain ⟨_,rfl⟩ := move
      unfold receiveWork
      split
      · exact identical_wake_effect rfl rfl
      · unfold engageOrAck
        split <;> exact perform_wake_effect i s e job

private theorem step_wake_effect {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) (i : Node) :
    WakeEffect b (node s i) (node t i) a := by
  by_cases here : actor G a = i
  · subst i
    exact local_wake_effect (actor_step step)
  · rw [other_endpoint step here]
    exact identical_wake_effect rfl rfl

private theorem stays_started {s t : Config Node Edge} {a : Act Node Edge}
    (step : (network G root b old parents).step s a t) {i : Node} (already : (node s i).search.started = true) :
    (node t i).search.started = true := by
  rcases step_wake_effect step i with ⟨unchanged,_⟩ | ⟨started,_⟩
  · exact unchanged.trans already
  · exact started

theorem actual_wake_starts {s t : Config Node Edge} {e : Edge}
    (step : (network G root b old parents).step s (.receive e (.work (.wake b.base))) t)
    (active : (node s (G.target e)).stopped = false)
    (authorized : parents (G.target e) = some e) :
    (node t (G.target e)).search.started = true := by
  have action : localStep G root b old parents (G.target e) (node s (G.target e))
      (.receive e (.work (.wake b.base))) (node t (G.target e)) := actor_step step
  obtain ⟨_,post⟩ := action
  rw [post]
  simp only [receiveWork,active,Bool.false_eq_true,ite_false,perform,authorized,true_and,ite_true]
  unfold engageOrAck
  have activation : (activate G b old (G.target e) (node s (G.target e))).search.started = true := by
    unfold activate
    split
    · assumption
    · rfl
  split <;> exact activation

/-- Along an old parent port, a started source has a wake waiting or in
transit, or its destination has already started. -/
theorem wake_obligation {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r) (n : Nat)
    (e : Edge) (registered : parents (G.target e) = some e)
    (started : (node (r.stateAt n) (G.source e)).search.started = true) :
    (node (r.stateAt n) (G.source e)).wakePending e = true ∨
      Frame.work (.wake b.base) ∈ transit (r.stateAt n) e ∨
      (node (r.stateAt n) (G.target e)).search.started = true := by
  induction n with
  | zero =>
    have initial : node (r.stateAt 0) (G.source e) = makeInitial G old parents (G.source e) := run.1 (.inl _)
    rw [initial] at started
    contradiction
  | succ n ih =>
    cases hit : r.events.get? n with
    | none => simpa [Path.stateAt,hit] using ih (by simpa [Path.stateAt,hit] using started)
    | some event =>
      obtain ⟨a,t⟩ := event
      let s := r.stateAt n
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit] at started ⊢
      rcases step_wake_effect step (G.source e) with ⟨priorStart,changes⟩ | ⟨_,newWakes⟩
      · rcases ih (priorStart.symm.trans started) with pending | queued | delivered
        · by_cases remains : (node t (G.source e)).wakePending e = true
          · exact Or.inl remains
          · have sent := changes e (fun same => remains (same.trans pending))
            subst a
            exact Or.inr (Or.inl (by rw [append_frame step]; simp))
        · right
          cases a with
          | invoke _ impossible => exact impossible.elim
          | stop _ | respond _ _ | internal _ _ =>
            exact Or.inl (by rwa [other_channel step (by simp [channelPort])])
          | send d frame =>
            by_cases here : d = e
            · subst d
              exact Or.inl (by rw [append_frame step]; exact List.mem_append_left _ queued)
            · exact Or.inl (by rwa [other_channel step (by simp [channelPort,here])])
          | receive d frame =>
            by_cases here : d = e
            · subst d
              rw [remove_frame step,List.mem_cons] at queued
              rcases queued with atHead | remains
              · subst frame
                exact Or.inr (actual_wake_starts step (actual_running run live n _) registered)
              · exact Or.inl remains
            · exact Or.inl (by rwa [other_channel step (by simp [channelPort,here])])
        · exact Or.inr (Or.inr (stays_started step delivered))
      · apply Or.inl (newWakes e ?_)
        rw [actual_old_children run n]
        simp [registered]

private theorem no_work_members {frames : List Frame} (empty : frames.countP isWork = 0)
    {job : Job} (member : Frame.work job ∈ frames) : False := by
  induction frames with
  | nil => simp at member
  | cons first tail ih =>
    rw [List.mem_cons] at member
    rcases member with same | rest
    · subst first
      simp [isWork] at empty
    · have count := empty
      simp only [List.countP_cons] at count
      exact ih (by omega) rest

theorem report_old_tree_started {r : Path (Config Node Edge) (Act Node Edge)}
    (run : r.IsExecution (network G root b old parents)) (live : NoStops r)
    {n : Nat} {i : Node} {t : Config Node Edge} (report : r.events.get? n = some (.respond i (),t))
    {v : Node} (inTree : Relation.ReflTransGen (TreeEdge G parents) root v) :
    (node (r.stateAt n) v).search.started = true := by
  obtain ⟨_,rootStart,drained⟩ := actual_report_no_work run live report
  induction inTree with
  | refl => exact rootStart
  | @tail p j _ link ih =>
    obtain ⟨e,source,target,registered⟩ := link
    have prior : (node (r.stateAt n) (G.source e)).search.started = true := source.symm ▸ ih
    have progress := wake_obligation run live n e (target.symm ▸ registered) prior
    obtain ⟨notWaiting,_,_,noWire⟩ := drained e
    rcases progress with waiting | queued | started
    · rw [notWaiting] at waiting
      contradiction
    · exact (no_work_members noWire queued).elim
    · exact target ▸ started


end DistributedAlgorithms.HybridBFS.Integrated

