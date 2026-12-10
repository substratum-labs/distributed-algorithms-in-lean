import DistributedAlgorithms.IOA.AsyncLayeredBFSTreeBarrier

namespace DistributedAlgorithms.LayeredBFS

open IOA
open AsyncSpanningTree (Wiring)

variable {Node Edge : Type} [DecidableEq Node] [DecidableEq Edge]
variable {G : Wiring Node Edge} {root : Node}
variable {r : Path (Config Node Edge) (Act Node Edge)}

inductive ProbeKind where
  | phase
  | search

def probe : ProbeKind → Nat → Frame
  | .phase => .phase
  | .search => .search

private theorem other_frame_append {s : Local Edge} {e d : Edge} {wanted m : Frame}
    (absent : wanted ∉ s.pending e) (different : wanted ≠ m) :
    wanted ∉ (appendOn s d m).pending e := by
  by_cases same : e = d
  · subst d
    simp [appendOn,absent,different]
  · simpa [appendOn,Function.update_of_ne same] using absent

private theorem appended_probe_start (kind : ProbeKind) {s : Local Edge} {e : Edge} {h j : Nat} (i : Node)
    (absent : probe kind h ∉ s.pending e)
    (present : probe kind h ∈ (startLayer G i j s).pending e) :
    (startLayer G i j s).mode = .active h := by
  unfold startLayer at present ⊢
  by_cases front : s.depth = some j
  · simp only [ite_eq_left front] at present ⊢
    change probe kind h ∈ (if searchEligible G i s e then s.pending e ++ [.search j] else s.pending e) at present
    split at present
    · cases kind <;> simp only [probe] at absent
      case search =>
        have same : h = j := by simpa [probe,absent] using present
        rw [same]
      case phase => simp [probe,absent] at present
    · exact (absent present).elim
  · simp only [ite_eq_right front] at present ⊢
    change probe kind h ∈ (if childPort G i s e then s.pending e ++ [.phase j] else s.pending e) at present
    split at present
    · cases kind <;> simp only [probe] at absent
      case search => simp [probe,absent] at present
      case phase =>
        have same : h = j := by simpa [probe,absent] using present
        rw [same]
    · exact (absent present).elim

omit [DecidableEq Edge] in
private theorem probe_not_notified (kind : ProbeKind) {s : Local Edge} {e : Edge} {h : Nat} (i : Node)
    (absent : probe kind h ∉ s.pending e) :
    probe kind h ∉ (finishNotify G i s).pending e := by
  unfold finishNotify
  dsimp
  split <;> cases kind <;> simp only [probe] at absent <;> simpa [probe] using absent

private theorem probe_added (kind : ProbeKind) {i : Node} {s t : Local Edge} {a : Act Node Edge}
    {e : Edge} {h : Nat} (move : localStep G root i s a t)
    (absent : probe kind h ∉ s.pending e)
    (present : probe kind h ∈ t.pending e) : t.mode = .active h := by
  cases a with
  | invoke _ x => exact x.elim
  | stop _ =>
    obtain ⟨_,rfl⟩ := move
    exact (absent present).elim
  | respond _ _ =>
    obtain ⟨_,_,_,_,_,rfl⟩ := move
    exact (absent present).elim
  | send d m =>
    obtain ⟨_,_,tail,old,rfl⟩ := move
    by_cases same : e = d
    · subst d
      exact (absent (by
        rw [old]
        exact List.mem_cons_of_mem _ (by simpa using present))).elim
    · exact (absent (by simpa [Function.update_of_ne same] using present)).elim
  | internal _ cmd =>
    cases cmd with
    | begin =>
      obtain ⟨_,_,_,j,_,rfl⟩ := move
      exact appended_probe_start kind i absent present
    | complete =>
      obtain ⟨_,_,_,j,_,close⟩ := move
      unfold closeLayer at close
      split at close
      · split at close
        · subst t
          exact (absent present).elim
        · subst t
          exact (probe_not_notified kind i absent present).elim
      · obtain ⟨d,_,rfl⟩ := close
        exact (other_frame_append (s := {s with mode := .idle}) absent (by cases kind <;> intro eq <;> cases eq) present).elim
  | receive e' frame =>
    obtain ⟨_,rfl⟩ := move
    unfold receiveFrame at present ⊢
    by_cases stopped : s.stopped = true
    · rw [ite_eq_left stopped] at present
      exact (absent present).elim
    · rw [ite_eq_right stopped] at present ⊢
      cases frame <;> simp only [handleFrame] at present ⊢
      case phase j =>
        unfold phaseReceived at present ⊢
        split at present
        · rename_i guard
          rw [ite_eq_left guard]
          exact appended_probe_start kind i absent present
        · exact (absent present).elim
      case search j =>
        unfold searchReceived at present
        split at present
        · exact (other_frame_append (s := {s with depth := some (j+1),parent := some e'})
            absent (by cases kind <;> intro eq <;> cases eq) present).elim
        · exact (other_frame_append absent (by cases kind <;> intro eq <;> cases eq) present).elim
      case answer j found => simp only [answerReceived] at present; split at present <;> exact (absent present).elim
      case done j found => simp only [doneReceived] at present; split at present <;> exact (absent present).elim
      case finished =>
        split at present
        · exact (probe_not_notified kind i absent present).elim
        · exact (absent present).elim

private theorem pending_probe_has_activation (kind : ProbeKind) (run : r.IsExecution (network G root))
    {k : Nat} {e : Edge} {h : Nat}
    (queued : probe kind h ∈ (node (r.stateAt k) (G.source e)).pending e) :
    ∃ j, j ≤ k ∧ (node (r.stateAt j) (G.source e)).mode = .active h := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) (G.source e) = start root (G.source e) := run.1 (.inl (G.source e))
    rw [init] at queued
    cases queued
  | succ k ih =>
    by_cases present : probe kind h ∈ (node (r.stateAt k) (G.source e)).pending e
    · obtain ⟨j,earlier,active⟩ := ih present
      exact ⟨j,earlier.trans (Nat.le_succ _),active⟩
    · cases hit : r.events.get? k with
      | none =>
        have same : r.stateAt (k+1) = r.stateAt k := by simp [Path.stateAt,hit]
        rw [same] at queued
        contradiction
      | some event =>
        obtain ⟨a,t⟩ := event
        have move := run.2 _ _ _ hit
        have post := Path.poststate hit
        rw [post] at queued
        by_cases here : actor G a = G.source e
        · have localMove := actor_step move
          rw [here] at localMove
          exact ⟨k+1,le_rfl,by rw [post]; exact probe_added kind localMove present queued⟩
        · rw [other_endpoint move here] at queued
          contradiction

/-- A received phase announcement implies an earlier activation at its
source. This derives announcement provenance from actual local queue updates
and the matching physical FIFO send. -/
theorem probe_received_has_active_source (kind : ProbeKind) (run : r.IsExecution (network G root))
    {k : Nat} {e : Edge} {h : Nat} {t : Config Node Edge}
    (delivery : r.events.get? k = some (.receive e (probe kind h),t)) :
    ∃ j < k, (node (r.stateAt j) (G.source e)).mode = .active h := by
  obtain ⟨l,before,u,sent,_⟩ := PointToPoint.network_receive_has_earlier_send
    (endpoints G root) r e run delivery
  obtain ⟨_,_,tail,head,_⟩ := actor_step (run.2 _ _ _ sent)
  change (node (r.stateAt l) (G.source e)).pending e = probe kind h :: tail at head
  have queued : probe kind h ∈ (node (r.stateAt l) (G.source e)).pending e := by
    rw [head]
    exact List.mem_cons_self
  obtain ⟨j,early,active⟩ := pending_probe_has_activation kind run queued
  exact ⟨j,early.trans_lt before,active⟩

/-- Every actual activation of phase h can be traced back to the root's
actual begin event for h, through strictly earlier activation boundaries. -/
theorem active_phase_started_at_root (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} {h : Nat} (active : (node (r.stateAt k) i).mode = .active h) :
    ∃ b < k, ∃ t, r.events.get? b = some (.internal root .begin,t) ∧
      node (r.stateAt (b+1)) root = startLayer G root h (node (r.stateAt b) root) := by
  induction k using Nat.strong_induction_on generalizing i with
  | ind k ih =>
    obtain ⟨j,before,a,t,hit,entry,trigger⟩ := active_has_activation run active
    rcases trigger with ⟨rfl,rfl⟩ | ⟨d,rfl,_⟩
    · exact ⟨j,before,t,hit,entry⟩
    · obtain ⟨earlier,strict,parent⟩ := probe_received_has_active_source .phase run hit
      obtain ⟨b,low,u,began,start⟩ := ih earlier (strict.trans before) parent
      exact ⟨b,low.trans (strict.trans before),u,began,start⟩

theorem recorded_stamp_activation (run : r.IsExecution (network G root)) (i : Node)
    {k stampValue : Nat} (positive : 0 < stampValue)
    (atBoundary : stamp (node (r.stateAt k) i) = stampValue) :
    ∃ j ≤ k, ∃ h, (node (r.stateAt j) i).mode = .active h ∧ stampValue = h+1 := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    simp [init,start,stamp] at atBoundary
    omega
  | succ k ih =>
    have step := actual_clock_step run k i (actual_clock_ok run k i)
    by_cases same : stamp (node (r.stateAt k) i) = stampValue
    · obtain ⟨j,early,h,active,eq⟩ := ih same
      exact ⟨j,early.trans (Nat.le_succ _),h,active,eq⟩
    · have advanced : stamp (node (r.stateAt k) i) < stamp (node (r.stateAt (k+1)) i) :=
        lt_of_le_of_ne step.2.1 (by rwa [atBoundary])
      obtain ⟨h,active⟩ := step.2.2.2 advanced
      exact ⟨k+1,le_rfl,h,active,atBoundary.symm.trans (active_stamp run active)⟩

/-- No node has started a later phase than the root. This includes idle
and finished nodes that retain their last phase stamp. -/
theorem root_stamp_dominates (run : r.IsExecution (network G root)) (k : Nat) (i : Node) :
    stamp (node (r.stateAt k) i) ≤ stamp (node (r.stateAt k) root) := by
  cases eq : stamp (node (r.stateAt k) i) with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨j,bound,h,active,value⟩ := recorded_stamp_activation run i (Nat.zero_lt_succ n) eq
    obtain ⟨b,prior,_,_,entry⟩ := active_phase_started_at_root run active
    have rootStamp : stamp (node (r.stateAt (b+1)) root) = h+1 := by
      rw [entry]
      unfold startLayer
      split <;> rfl
    change n.succ ≤ _
    rw [value,← rootStamp]
    exact actual_stamp_mono run root (prior.trans_le bound)

/-- At a real root phase-entry boundary the global stamp premise of the
next-ball lemma follows from execution, rather than a supplied schedule. -/
theorem root_entry_has_no_later_phase (run : r.IsExecution (network G root)) {a h : Nat}
    (ready : (node (r.stateAt a) root).mode = .advance h) :
    ∀ i, stamp (node (r.stateAt a) i) ≤ h := by
  intro i
  have exactStamp : stamp (node (r.stateAt a) root) = h := by
    simpa [PhaseClockOK,ready] using actual_clock_ok run a root
  exact (root_stamp_dominates run a i).trans exactStamp.le

/-- A depth installed by a search is bounded by the root's actual
phase stamp at all later observations. -/
theorem recorded_depth_le_root_stamp (run : r.IsExecution (network G root))
    {k : Nat} {i : Node} {h : Nat}
    (stored : (node (r.stateAt k) i).depth = some h) :
    h ≤ stamp (node (r.stateAt k) root) := by
  induction k with
  | zero =>
    have init : node (r.stateAt 0) i = start root i := run.1 (.inl i)
    rw [init] at stored
    by_cases atRoot : i = root
    · have zero : 0 = h := Option.some.inj (by simpa [start,atRoot] using stored)
      subst h
      exact Nat.zero_le _
    · simp [start,atRoot] at stored
  | succ k ih =>
    have extend (old : (node (r.stateAt k) i).depth = some h) :
        h ≤ stamp (node (r.stateAt (k+1)) root) :=
      (ih old).trans (actual_stamp_mono run root (Nat.le_succ k))
    cases hit : r.events.get? k with
    | none => exact extend (by simpa [Path.stateAt,hit] using stored)
    | some event =>
      obtain ⟨a,t⟩ := event
      have move := run.2 _ _ _ hit
      rw [Path.poststate hit] at stored
      by_cases here : actor G a = i
      · subst i
        rcases local_memory_change (actor_step move) with old | ⟨e,depth,rfl,_,_,registered,_⟩
        · exact extend ((congrArg Prod.fst old).symm.trans stored)
        · have same : depth+1 = h := Option.some.inj (registered.symm.trans stored)
          obtain ⟨j,earlier,active⟩ := probe_received_has_active_source .search run hit
          rw [← same,← active_stamp run active]
          exact (root_stamp_dominates run j (G.source e)).trans
            (actual_stamp_mono run root (earlier.le.trans (Nat.le_succ k)))
      · exact extend (by rwa [other_endpoint move here] at stored)

end DistributedAlgorithms.LayeredBFS
