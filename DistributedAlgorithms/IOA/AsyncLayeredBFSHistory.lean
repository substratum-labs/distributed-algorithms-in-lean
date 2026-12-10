import DistributedAlgorithms.IOA.AsyncLayeredBFSModel
import DistributedAlgorithms.IOA.LayeredBFSReference

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)
open AsyncBellmanFord (HopWalk)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

abbrev node (s : Config Node Edge) (i : Node) : Local Edge := s (.inl i)

def actor (G : Wiring Node Edge) : Act Node Edge → Node
  | .send d _ => G.source d
  | .receive d _ => G.target d
  | .invoke i _ | .respond i _ | .internal i _ | .stop i => i

theorem actor_step {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) :
    localStep G root (actor G a) (node s (actor G a)) a (node t (actor G a)) := by
  have part : Participates (process G root (actor G a)) (node s (actor G a)) a (node t (actor G a)) :=
    move.2 (.inl (actor G a))
  cases a <;> simpa [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener] using part

theorem other_endpoint {s t : Config Node Edge} {a : Act Node Edge}
    (move : (network G root).step s a t) {i : Node} (other : actor G a ≠ i) :
    node t i = node s i := by
  have part : Participates (process G root i) (node s i) a (node t i) := move.2 (.inl i)
  cases a <;> simp_all [actor,Participates,process,PointToPoint.role,PointToPoint.control,PointToPoint.listener]

private def memory (s : Local Edge) : Option Nat × Option Edge := (s.depth,s.parent)

private theorem start_layer_memory (i : Node) (h : Nat) (s : Local Edge) :
    memory (startLayer G i h s) = memory s := by
  unfold startLayer
  split <;> rfl

private theorem phase_memory (i : Node) (e : Edge) (h : Nat) (s : Local Edge) :
    memory (phaseReceived G i e h s) = memory s := by
  unfold phaseReceived
  split
  · exact start_layer_memory i h s
  · rfl

omit [DecidableEq Edge] in
private theorem notify_memory (i : Node) (s : Local Edge) : memory (finishNotify G i s) = memory s := rfl

private theorem close_memory {i : Node} {h : Nat} {s t : Local Edge} (closes : closeLayer G root i h s t) :
    memory t = memory s := by
  unfold closeLayer at closes
  split at closes
  · split at closes
    · rw [closes]; rfl
    · rw [closes,notify_memory]
  · obtain ⟨_,_,rfl⟩ := closes
    rfl

/-- Changes to the discovered distance and parent can only come from the
first actual search delivery to that endpoint. -/
theorem local_memory_change {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) :
    memory t = memory s ∨
      ∃ e h, a = .receive e (.search h) ∧ G.target e = i ∧ s.depth = none ∧
        t.depth = some (h+1) ∧ t.parent = some e := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := move
    exact Or.inl (by rw [post]; rfl)
  | send e frame =>
    obtain ⟨_,_,tail,_,post⟩ := move
    exact Or.inl (by rw [post]; rfl)
  | respond j _ =>
    obtain ⟨_,_,_,_,_,post⟩ := move
    exact Or.inl (by rw [post]; rfl)
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,post⟩ := move
      exact Or.inl (post ▸ start_layer_memory i h s)
    | complete =>
      obtain ⟨_,_,_,h,_,closes⟩ := move
      exact Or.inl (close_memory closes)
  | receive e frame =>
    obtain ⟨here,post⟩ := move
    rw [post,receiveFrame]
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped]
      exact Or.inl rfl
    · rw [ite_eq_right stopped]
      cases frame <;> simp only [handleFrame]
      case phase h => exact Or.inl (phase_memory i e h s)
      case search h =>
        simp only [searchReceived]
        split
        · rename_i fresh
          exact Or.inr ⟨e,h,rfl,here,fresh,rfl,rfl⟩
        · exact Or.inl rfl
      case answer h fresh =>
        left
        simp only [answerReceived]
        split <;> rfl
      case done h fresh =>
        left
        simp only [doneReceived]
        split <;> rfl
      case finished =>
        left
        split
        · exact notify_memory i s
        · rfl

def PendingSearch (s : Local Edge) : Prop :=
  ∀ d h, Frame.search h ∈ s.pending d → s.depth = some h

private theorem append_nonsearch {s : Local Edge} (prior : PendingSearch s) (e : Edge) (m : Frame)
    (nonsearch : ∀ h, Frame.search h ≠ m) :
    PendingSearch (appendOn s e m) := by
  intro d h queued
  by_cases here : d = e
  · subst d
    change Frame.search h ∈ Function.update s.pending e (s.pending e++[m]) e at queued
    rw [Function.update_self,List.mem_append,List.mem_singleton] at queued
    exact queued.elim (prior e h) (fun eq => (nonsearch h eq).elim)
  · change Frame.search h ∈ Function.update s.pending e (s.pending e++[m]) d at queued
    rw [Function.update_of_ne here] at queued
    exact prior d h queued

private theorem start_layer_search (i : Node) (h : Nat) (s : Local Edge) (prior : PendingSearch s) :
    PendingSearch (startLayer G i h s) := by
  unfold startLayer
  split
  · rename_i atFront
    intro d k held
    change Frame.search k ∈ (if searchEligible G i s d then s.pending d++[.search h] else s.pending d) at held
    split at held
    · rw [List.mem_append,List.mem_singleton] at held
      rcases held with before | new
      · exact prior d k before
      · cases new
        exact atFront
    · exact prior d k held
  · intro d k held
    change Frame.search k ∈ (if childPort G i s d then s.pending d++[.phase h] else s.pending d) at held
    split at held
    · rw [List.mem_append,List.mem_singleton] at held
      exact held.elim (prior d k) (by intro bad; cases bad)
    · exact prior d k held

omit [DecidableEq Edge] in
private theorem finish_search (i : Node) (s : Local Edge) (prior : PendingSearch s) :
    PendingSearch (finishNotify G i s) := by
  intro d k held
  change Frame.search k ∈ (if childPort G i s d then s.pending d++[.finished] else s.pending d) at held
  split at held
  · rw [List.mem_append,List.mem_singleton] at held
    exact held.elim (prior d k) (by intro bad; cases bad)
  · exact prior d k held

omit [DecidableEq Node] in
private theorem search_received_search (d : Edge) (h : Nat) (s : Local Edge) (prior : PendingSearch s) :
    PendingSearch (searchReceived G d h s) := by
  unfold searchReceived
  split
  · rename_i fresh
    have noPending : PendingSearch {s with depth := some (h+1),parent := some d} := by
      intro e k held
      have old := prior e k held
      rw [fresh] at old
      contradiction
    exact append_nonsearch noPending _ _ (by intro _ eq; cases eq)
  · exact append_nonsearch prior _ _ (by intro _ eq; cases eq)

private theorem local_pending_search {i : Node} {s t : Local Edge} {a : Act Node Edge}
    (move : localStep G root i s a t) (prior : PendingSearch s) : PendingSearch t := by
  cases a with
  | invoke _ x => exact x.elim
  | stop j =>
    obtain ⟨_,post⟩ := move
    rw [post]
    exact prior
  | send e frame =>
    obtain ⟨_,_,tail,queueEq,post⟩ := move
    rw [post]
    intro d h held
    by_cases here : d = e
    · subst d
      change Frame.search h ∈ Function.update s.pending e tail e at held
      rw [Function.update_self] at held
      exact prior e h (by rw [queueEq]; exact List.mem_cons_of_mem _ held)
    · change Frame.search h ∈ Function.update s.pending e tail d at held
      rw [Function.update_of_ne here] at held
      exact prior d h held
  | respond j _ =>
    obtain ⟨_,_,_,_,_,post⟩ := move
    rw [post]
    exact prior
  | internal j cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,h,_,post⟩ := move
      rw [post]
      exact start_layer_search i h s prior
    | complete =>
      obtain ⟨_,_,_,h,_,closes⟩ := move
      unfold closeLayer at closes
      split at closes
      · split at closes
        · rw [closes]; exact prior
        · rw [closes]; exact finish_search i s prior
      · obtain ⟨e,_,post⟩ := closes
        rw [post]
        exact append_nonsearch prior _ _ (by intro _ eq; cases eq)
  | receive e frame =>
    obtain ⟨_,post⟩ := move
    rw [post,receiveFrame]
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped]
      exact prior
    · rw [ite_eq_right stopped]
      cases frame <;> simp only [handleFrame]
      case phase h =>
        unfold phaseReceived
        split
        · exact start_layer_search i h s prior
        · exact prior
      case search h => exact search_received_search e h s prior
      case answer h found => simp only [answerReceived]; split <;> exact prior
      case done h found => simp only [doneReceived]; split <;> exact prior
      case finished =>
        split
        · exact finish_search i s prior
        · exact prior

/-- Outgoing search tags are authentic on every initialized prefix. -/
theorem actual_pending_search (run : r.IsExecution (network G root)) (k : Nat) (i : Node) :
    PendingSearch (node (r.stateAt k) i) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init]
    intro d h held
    cases held
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        exact local_pending_search (actor_step move) ih
      · rwa [other_endpoint move here]

/-- A legal existing depth is never overwritten by another search. -/
theorem depth_persists (run : r.IsExecution (network G root)) {a b : Nat} (after : a ≤ b)
    {i : Node} {h : Nat} (known : (node (r.stateAt a) i).depth = some h) :
    (node (r.stateAt b) i).depth = some h := by
  induction after with
  | refl => exact known
  | @step k later ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      rw [Path.poststate hit]
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step step) with unchanged | ⟨e,depth,_,_,previous,_,_⟩
        · exact (congrArg Prod.fst unchanged).trans ih
        · rw [previous] at ih
          contradiction
      · rwa [other_endpoint step here]

/-- A delivered search carries the depth of its source, both when it was
sent and at the delivery boundary. -/
theorem actual_search_source_depth (run : r.IsExecution (network G root))
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (hit : r.events.get? k = some (.receive e (.search h),t)) :
    (node (r.stateAt k) (G.source e)).depth = some h := by
  obtain ⟨j,earlier,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run hit
  obtain ⟨_,_,tail,prior,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt j) (G.source e)).pending e = .search h :: tail at prior
  have queued : Frame.search h ∈ (node (r.stateAt j) (G.source e)).pending e := by
    rw [prior]
    exact List.mem_cons_self
  exact depth_persists run earlier.le (actual_pending_search run j (G.source e) e h queued)

/-- Each recorded depth comes from a real rooted directed walk, using the
matching send of the search that caused first discovery. -/
theorem recorded_depth_has_walk (run : r.IsExecution (network G root)) (k : Nat)
    (i : Node) (h : Nat) (record : (node (r.stateAt k) i).depth = some h) :
    HopWalk G root i h := by
  induction k using Nat.strong_induction_on generalizing i h with
  | ind k ih =>
    cases k with
    | zero =>
      have initial : node (r.stateAt 0) i = start root i := run.1 (.inl i)
      rw [initial] at record
      by_cases here : i = root
      · subst i
        have zero : 0 = h := Option.some.inj (by simpa only [start,ite_true] using record)
        subst h
        exact .zero
      · simp only [start,here,ite_false] at record
        contradiction
    | succ k =>
      cases hit : r.events.get? k with
      | none => exact ih k (Nat.lt_succ_self _) i h (by simpa [Path.stateAt,hit] using record)
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        rw [Path.poststate hit] at record
        by_cases here : actor G a = i
        · subst i
          rcases local_memory_change (actor_step move) with old | ⟨e,depth,rfl,same,_,stored,_⟩
          · exact ih k (Nat.lt_succ_self _) _ _ ((congrArg Prod.fst old).symm.trans record)
          · have equal : depth+1 = h := Option.some.inj (stored.symm.trans record)
            have sourceDepth := actual_search_source_depth run hit
            have walk := ih k (Nat.lt_succ_self _) (G.source e) depth sourceDepth
            exact equal ▸ HopWalk.extend (e := e) walk
        · exact ih k (Nat.lt_succ_self _) i h (by rwa [other_endpoint move here] at record)

/-- Every installed parent points at the endpoint that sent the discovery
search. Its current depth is exactly one less than the discovered depth. -/
theorem actual_parent_depth (run : r.IsExecution (network G root)) (k : Nat)
    {i : Node} {e : Edge} (parent : (node (r.stateAt k) i).parent = some e) :
    G.target e = i ∧ ∃ h, (node (r.stateAt k) (G.source e)).depth = some h ∧
      (node (r.stateAt k) i).depth = some (h+1) := by
  induction k generalizing i e with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at parent
    cases parent
  | succ k ih =>
    cases hit : r.events.get? k with
    | none => simpa [Path.stateAt,hit] using ih (by simpa [Path.stateAt,hit] using parent)
    | some event =>
      obtain ⟨a,t⟩ := event
      have step := run.2 _ _ _ hit
      have childPost : r.stateAt (k+1) = t := Path.poststate hit
      have liftOld (oldParent : (node (r.stateAt k) i).parent = some e) :
          G.target e = i ∧ ∃ h, (node (r.stateAt (k+1)) (G.source e)).depth = some h ∧
            (node (r.stateAt (k+1)) i).depth = some (h+1) := by
        obtain ⟨target,h,sourceDepth,childDepth⟩ := ih oldParent
        exact ⟨target,h,depth_persists run (Nat.le_succ k) sourceDepth,
          depth_persists run (Nat.le_succ k) childDepth⟩
      rw [childPost] at parent
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step step) with unchanged | ⟨port,h,rfl,target,_,child,installed⟩
        · exact liftOld ((congrArg Prod.snd unchanged).symm.trans parent)
        · have same := Option.some.inj (installed.symm.trans parent)
          subst e
          have auth := actual_search_source_depth run hit
          exact ⟨target,h,depth_persists run (Nat.le_succ k) auth,childPost.symm ▸ child⟩
      · exact liftOld (by rwa [other_endpoint step here] at parent)

/-- Parent edges in any reached snapshot admit the stored depth as a rank. -/
theorem actual_parent_wellFounded (run : r.IsExecution (network G root)) (k : Nat) :
    WellFounded (fun p c => ∃ e, G.source e = p ∧ (node (r.stateAt k) c).parent = some e) := by
  let rank (i : Node) := (node (r.stateAt k) i).depth.getD 0
  apply Subrelation.wf (r := (measure rank).rel) ?_ (measure rank).wf
  rintro p c ⟨e,rfl,parent⟩
  obtain ⟨_,h,smaller,bigger⟩ := actual_parent_depth run k parent
  change rank (G.source e) < rank c
  simp [rank,smaller,bigger]

end DistributedAlgorithms.LayeredBFS
