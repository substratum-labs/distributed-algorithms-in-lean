import DistributedAlgorithms.IOA.AsyncGHSSleepingQuiet
import DistributedAlgorithms.IOA.AsyncGHSConnectGeneration
import DistributedAlgorithms.IOA.AsyncGHSChannelOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

private def isConnect (entry : Port × Packet) : Bool :=
  match entry.2 with
  | .connect _ => true
  | _ => false

private def connectCount (s : State Port) : Nat := s.outbox.countP isConnect

private theorem emit_connect_count (s : State Port) (p : Port) (m : Packet) :
    connectCount (emit s p m) = connectCount s + if isConnect (p,m) then 1 else 0 := by
  simp [connectCount,emit]

private theorem relay_connect_count (s : State Port) :
    connectCount (relayReport s) = connectCount s := by
  unfold relayReport
  split
  · split
    · rfl
    · rw [emit_connect_count]
      rfl
  · rfl

private theorem probe_connect_count (ports : List Port) (w : Port → Nat) (s : State Port) :
    connectCount (probe ports w s) = connectCount s := by
  unfold probe
  split
  · exact relay_connect_count _
  · rw [emit_connect_count]
    rfl

private theorem update_connect_count (s : State Port) (p : Port) (v : Option Nat) :
    connectCount (updateBest s p v) = connectCount s := by
  unfold updateBest
  split <;> rfl

variable [DecidableEq Port]

private theorem wake_connect_count_bound (ports : List Port) (w : Port → Nat) (s : State Port)
    (quiet : SleepingQuiet s) (bound : connectCount s ≤ 1) :
    connectCount (wake ports w s) ≤ 1 := by
  unfold wake
  split
  · rename_i asleep
    split
    · exact bound
    · rw [emit_connect_count]
      simp [connectCount,select,(quiet asleep).1,isConnect]
  · exact bound

private theorem follow_connect_count_bound (s : State Port) (empty : s.outbox = []) :
    connectCount (followBest s) ≤ 1 := by
  unfold followBest
  split
  · simp [connectCount,empty]
  · split <;> simp [emit,connectCount,select,empty,isConnect]

private theorem reject_connect_count (s : State Port) (p : Port) :
    connectCount (rejectBasic s p) = connectCount s := by
  unfold rejectBasic
  split <;> rfl

private theorem handle_connect_count_bound {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} (m : Packet) (quiet : SleepingQuiet s) (empty : s.outbox = []) :
    connectCount (dispatch ports w s p m) ≤ 1 := by
  have awake := wake_connect_count_bound ports w s quiet (by simp [connectCount,empty])
  have forwarded (children : List Port) (l f : Nat) (mode : Mode) :
      (children.map (fun e => (e,Packet.initiate l f mode))).countP isConnect = 0 := by
    induction children with
    | nil => rfl
    | cons child children ih => simp [isConnect,ih]
  cases m with
  | connect l =>
    change connectCount (receiveConnect ports w s p l) ≤ 1
    unfold receiveConnect
    dsimp only
    split
    · split
      · exact awake
      · split <;> rw [emit_connect_count] <;> exact awake
    · split
      · exact awake
      · rw [emit_connect_count]
        exact awake
  | initiate l f m =>
    change connectCount (receiveInitiate ports w s p l f m) ≤ 1
    unfold receiveInitiate
    dsimp only
    split
    · rw [probe_connect_count]
      simp [connectCount,empty,forwarded]
    · simp [connectCount,empty,forwarded]
  | test l f =>
    change connectCount (receiveTest ports w s p l f) ≤ 1
    unfold receiveTest
    dsimp only
    split
    · exact awake
    · split
      · rw [emit_connect_count]
        exact awake
      · split
        · rw [probe_connect_count,reject_connect_count]
          exact awake
        · rw [emit_connect_count]
          change connectCount (rejectBasic (wake ports w s) p) ≤ 1
          rwa [reject_connect_count]
  | accept =>
    change connectCount (relayReport (updateBest {s with testing := none} p (some (w p)))) ≤ 1
    rw [relay_connect_count,update_connect_count]
    simp [connectCount,empty]
  | reject =>
    change connectCount (probe ports w (rejectBasic s p)) ≤ 1
    rw [probe_connect_count,reject_connect_count]
    simp [connectCount,empty]
  | report v =>
    change connectCount (receiveReport s p v) ≤ 1
    unfold receiveReport
    split
    · rw [relay_connect_count,update_connect_count]
      simp [connectCount,empty]
    · split
      · simp [connectCount,defer,empty]
      · split
        · exact follow_connect_count_bound s empty
        · split <;> simp [connectCount,empty]
  | changeRoot => exact follow_connect_count_bound s empty

variable {G : Links Node Port}

private theorem local_connect_count_bound {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (quiet : SleepingQuiet s) (bound : connectCount s ≤ 1) :
    connectCount t ≤ 1 := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact bound
    · exact wake_connect_count_bound _ _ _ quiet bound
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact bound
  | send =>
    obtain ⟨_,_,tail,front,rfl⟩ := step
    change tail.countP isConnect ≤ 1
    simp only [connectCount,front,List.countP_cons] at bound
    omega
  | internal j x =>
    cases x
    obtain ⟨rfl,_,_,nonempty,empty,rfl⟩ := step
    cases head : s.inbox with
    | nil => exact (nonempty head).elim
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      simp only [handle,head]
      exact handle_connect_count_bound (s := {s with inbox := tail}) packet quiet empty

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

private theorem connect_count_at (run : r.IsExecution (network G)) (n : Nat) (i : Node) :
    connectCount (r.stateAt n (.inl i)) ≤ 1 := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,connectCount,initial]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have part : Participates (process G i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 _ _ _ event).2 (.inl i)
      have after : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
      rw [after]
      unfold Participates at part
      split at part
      · rw [part]
        exact ih
      · exact local_connect_count_bound part (sleeping_quiet_at run k i) ih

theorem connect_generation_requires_unselected (run : r.IsExecution (network G))
    {j i e l a t} (event : r.events.get? j = some (a,t))
    (old : (e,Packet.connect l) ∉ (r.stateAt j (.inl i)).outbox)
    (new : (e,Packet.connect l) ∈ (t (.inl i)).outbox) :
    (r.stateAt j (.inl i)).status e ≠ .branch := by
  have fromWake (asleep : (r.stateAt j (.inl i)).phase = .asleep) :
      (r.stateAt j (.inl i)).status e ≠ .branch := by
    rw [(sleeping_quiet_at run j i asleep).2.2 e]
    simp
  rcases actual_connect_generation run event old new with
    ⟨_,wake⟩ | ⟨p,packet,tail,_,head,cause⟩
  · exact fromWake wake.1
  · cases cause with
    | wakingConnect wake | wakingTest wake => exact fromWake wake.1
    | changeRoot follow | parentReport follow => exact follow.2.1

/-- A later Connect carrying a level above an internal service's poststate
was staged strictly after that service, on a port not yet Branch. -/
theorem later_higher_connect_has_later_staging
    (run : r.IsExecution (network G)) {j n p l u t} (before : j < n)
    (event : r.events.get? j = some (.internal (G.source p) (),u))
    (sent : r.events.get? n = some (.send p (.connect l),t))
    (higher : (u (.inl (G.source p))).level < l) :
    ∃ k, j < k ∧ k < n ∧ ∃ a v, r.events.get? k = some (a,v) ∧
      (r.stateAt k (.inl (G.source p))).status p ≠ .branch ∧
      (p,Packet.connect l) ∉ (r.stateAt k (.inl (G.source p))).outbox ∧
      (p,Packet.connect l) ∈ (v (.inl (G.source p))).outbox := by
  obtain ⟨k,prior,a,v,generated,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have kNotBefore : j ≤ k := by
    by_contra! earlier
    have queued := (window j earlier before.le).1
    have part : Participates (process G (G.source p)) (r.stateAt j (.inl (G.source p)))
        (.internal (G.source p) ()) (u (.inl (G.source p))) :=
      (run.2 j _ u event).2 (.inl (G.source p))
    have move : localStep G (G.source p) (r.stateAt j (.inl (G.source p)))
        (.internal (G.source p) ()) (u (.inl (G.source p))) := by
      simpa [Participates,process,PointToPoint.role,PointToPoint.control] using part
    exact List.not_mem_nil (move.2.2.2.2.1 ▸ queued)
  have afterStage : r.stateAt (k+1) = v := by simp only [Path.stateAt,generated]
  have staged := window (k+1) (Nat.lt_succ_self k) prior
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  rcases kNotBefore.eq_or_lt with same | later
  · subst k
    have level : (r.stateAt (j+1) (.inl (G.source p))).level = l := staged.2.2.1
    rw [post] at level
    exact ((Nat.ne_of_lt higher) level).elim
  · have queued := afterStage ▸ staged.1
    exact ⟨k,later,prior,a,v,generated,
      connect_generation_requires_unselected run generated absent queued,absent,queued⟩


private theorem connect_send_drains_connects (run : r.IsExecution (network G))
    {n p l t} (sent : r.events.get? n = some (.send p (.connect l),t)) :
    connectCount (t (.inl (G.source p))) = 0 := by
  let i := G.source p
  have part : Participates (process G i) (r.stateAt n (.inl i)) (.send p (.connect l)) (t (.inl i)) :=
    (run.2 _ _ _ sent).2 (.inl i)
  have moved : localStep G i (r.stateAt n (.inl i)) (.send p (.connect l)) (t (.inl i)) := by
    simpa [Participates,process,PointToPoint.role,PointToPoint.control,i] using part
  obtain ⟨_,_,tail,front,after⟩ := moved
  have bound := connect_count_at run n i
  rw [after]
  simp only [connectCount,front,List.countP_cons,isConnect,ite_true] at bound
  change tail.countP isConnect = 0
  omega

/-- Distinct physical Connect sends on the same oriented port are
impossible in an initialized execution, even with duplicate payloads. -/
theorem no_later_connect_send (run : r.IsExecution (network G))
    {m n e l k s t} (before : m < n)
    (first : r.events.get? m = some (.send e (.connect l),s))
    (second : r.events.get? n = some (.send e (.connect k),t)) : False := by
  let i := G.source e
  obtain ⟨j,earlier,a,u,generated,absent,window⟩ := sent_connect_has_staging_snapshot run second
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,generated]
  have born := post ▸ (window (j+1) (Nat.lt_succ_self j) earlier).1
  have unselected := connect_generation_requires_unselected run generated absent born
  have beforeFirst : j < m := by
    by_contra! late
    exact unselected (branch_persists run.2 late (sent_connect_has_branch run first))
  have laterQueued := (window (m+1) (beforeFirst.trans (Nat.lt_succ_self m)) before).1
  have next : r.stateAt (m+1) = s := by simp only [Path.stateAt,first]
  have drained := connect_send_drains_connects run first
  have wouldRemain : 0 < ((s (.inl i)).outbox).countP isConnect :=
    List.countP_pos_iff.mpr ⟨(e,.connect k),next ▸ laterQueued,rfl⟩
  exact (Nat.ne_of_gt wouldRemain) drained

theorem connect_send_index_unique (run : r.IsExecution (network G))
    {m n e l k s t}
    (first : r.events.get? m = some (.send e (.connect l),s))
    (second : r.events.get? n = some (.send e (.connect k),t)) : m = n := by
  rcases lt_trichotomy m n with before | eq | after
  · exact (no_later_connect_send run before first second).elim
  · exact eq
  · exact (no_later_connect_send run after second first).elim

/-- A Connect is delivered at most once per direction, even if two
candidate receive events carry the same level. -/
theorem connect_receive_index_unique (run : r.IsExecution (network G))
    {m n e l k s t}
    (first : r.events.get? m = some (.receive e (.connect l),s))
    (second : r.events.get? n = some (.receive e (.connect k),t)) : m = n := by
  have noLater {d d' level level' u u'} (earlier : d < d')
      (received : r.events.get? d = some (.receive e (.connect level),u))
      (received' : r.events.get? d' = some (.receive e (.connect level'),u')) : False := by
    obtain ⟨_,_,_,_,_,_,sent,sent',different⟩ :=
      distinct_receives_have_distinct_sends run earlier received received'
    exact different (connect_send_index_unique run sent sent')
  rcases lt_trichotomy m n with earlier | same | later
  · exact (noLater earlier first second).elim
  · exact same
  · exact (noLater later second first).elim


end DistributedAlgorithms.GHS.Protocol

