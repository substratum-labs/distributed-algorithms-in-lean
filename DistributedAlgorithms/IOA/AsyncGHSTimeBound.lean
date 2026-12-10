import DistributedAlgorithms.IOA.AsyncGHSFairHandler
import DistributedAlgorithms.IOA.AsyncGHSLevelBound
import DistributedAlgorithms.IOA.TaskDeadlines

namespace DistributedAlgorithms.GHS.Protocol

open IOA SimpleGraph
open scoped NNReal

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {W : WeightedLinks Node Port}
variable {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Node] in
private theorem wakeInput_eq_of_awake_local (G : Links Node Port) {i : Node} {s : State Port}
    (awake : s.phase ≠ .asleep) : wakeInput G i s = s := by
  unfold wakeInput
  split
  · rfl
  · simp [wake,awake]

private theorem outbox_same_or_pop_local (run : r.IsExecution (network W.toLinks))
    {i : Node} {j : Nat} {a : Action Node Port} {t : Config Node Port} {p m tail}
    (event : r.events.get? j = some (a,t))
    (head : (r.stateAt j (.inl i)).outbox = (p,m) :: tail) :
    (t (.inl i)).outbox = (p,m) :: tail ∨
      a = .send p m ∧ (t (.inl i)).outbox = tail := by
  have awake : (r.stateAt j (.inl i)).phase ≠ .asleep := by
    intro asleep
    have empty := (sleeping_quiet_at run j i asleep).1
    simp [head] at empty
  have part : Participates (process W.toLinks i) (r.stateAt j (.inl i)) a (t (.inl i)) :=
    (run.2 j a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact Or.inl (part.symm ▸ head)
  · cases a with
    | invoke l x =>
      cases x
      obtain ⟨_,effect⟩ := part
      have unchanged := wakeInput_eq_of_awake_local W.toLinks (i := i) awake
      exact Or.inl ((effect.trans unchanged).symm ▸ head)
    | respond _ x => exact x.elim
    | stop | receive =>
      obtain ⟨_,effect⟩ := part
      exact Or.inl (effect.symm ▸ head)
    | internal l x =>
      cases x
      have empty := part.2.2.2.2.1
      simp [head] at empty
    | send q msg =>
      obtain ⟨_,_,rest,before,effect⟩ := part
      have pair := List.cons.inj (head.symm.trans before)
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pair.1
      exact Or.inr ⟨rfl,by rw [effect,← pair.2]⟩

omit [DecidableEq Node] in
private theorem before_handler_local_step {i : Node} {s t : State Port} {a : Action Node Port}
    (move : localStep W.toLinks i s a t) (awake : s.phase ≠ .asleep)
    (other : a ≠ .internal i ()) :
    t.phase = s.phase ∧ s.inbox <+: t.inbox ∧ (s.outbox = [] → t.outbox = []) := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := move
    have same := wakeInput_eq_of_awake_local W.toLinks (i := i) awake
    rw [same]
    exact ⟨rfl,by rfl,id⟩
  | internal j x =>
    cases x
    exact (other (move.1 ▸ rfl)).elim
  | receive p m =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨rfl,⟨[(W.reverse p,m)],rfl⟩,id⟩
  | stop j =>
    obtain ⟨_,rfl⟩ := move
    exact ⟨rfl,by rfl,id⟩
  | send p m =>
    obtain ⟨_,_,tail,head,rfl⟩ := move
    refine ⟨rfl,by rfl,?_⟩
    intro empty
    simp [empty] at head

private theorem before_handler_history_local (run : r.IsExecution (network W.toLinks))
    {i : Node} {n j : Nat} (later : n ≤ j)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (quiet : ∀ h, n ≤ h → h < j → ¬ HandlerAt r i h) :
    (r.stateAt j (.inl i)).phase = (r.stateAt n (.inl i)).phase ∧
      (r.stateAt n (.inl i)).inbox <+: (r.stateAt j (.inl i)).inbox ∧
      ((r.stateAt n (.inl i)).outbox = [] → (r.stateAt j (.inl i)).outbox = []) := by
  induction later with
  | refl => exact ⟨rfl,by rfl,id⟩
  | @step k before ih =>
    obtain ⟨phase,inbox,empty⟩ := ih (fun h after earlier => quiet h after (Nat.lt_succ_of_lt earlier))
    cases hit : r.events.get? k with
    | none => simpa only [Path.stateAt,hit] using And.intro phase ⟨inbox,empty⟩
    | some event =>
      obtain ⟨a,t⟩ := event
      have part : Participates (process W.toLinks i) (r.stateAt k (.inl i)) a (t (.inl i)) :=
        (run.2 k a t hit).2 (.inl i)
      simp only [Path.stateAt,hit]
      unfold Participates at part
      split at part
      · simpa only [part] using (And.intro phase ⟨inbox,empty⟩)
      · have other : a ≠ .internal i () := fun same =>
          quiet k before (Nat.lt_succ_self _) ⟨t,same ▸ hit⟩
        have oldAwake : (r.stateAt k (.inl i)).phase ≠ .asleep :=
          fun asleep => awake (phase.symm.trans asleep)
        obtain ⟨keepPhase,keepInbox,keepEmpty⟩ := before_handler_local_step part oldAwake other
        exact ⟨keepPhase.trans phase,inbox.trans keepInbox,keepEmpty ∘ empty⟩

section Timed

variable [Countable Node] [Countable Port]
variable {time : Nat → ℝ≥0} {bound : (tasks W.toLinks).Task → Option Duration}

/-- The per-outgoing-port physical send task in `tasks W.toLinks`. -/
def sendTask (G : Links Node Port) (p : Port) : (tasks G).Task :=
  ⟨.inl (G.source p),.inr ⟨p,rfl⟩⟩

/-- The per-node local inbox handler task in `tasks W.toLinks`. -/
def nodeHandleTask (G : Links Node Port) (i : Node) : (tasks G).Task :=
  ⟨.inl i,.inl ()⟩

private theorem send_task_enabled
    {s : Config Node Port} {p : Port} {packet : Packet} {tail}
    (running : (s (.inl (W.source p))).stopped = false)
    (head : (s (.inl (W.source p))).outbox = (p,packet) :: tail) :
    (tasks W.toLinks).Enabled (sendTask W.toLinks p) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints W.toLinks))
    (PointToPoint.localTasks (endpoints W.toLinks) (processTasks W.toLinks))
    s (.inl (W.source p)) (.inr ⟨p,rfl⟩)).2
  exact ⟨.send p packet,{s (.inl (W.source p)) with outbox := tail},
    ⟨⟨p,rfl⟩,rfl,rfl⟩,rfl,running,tail,head,rfl⟩

private theorem node_handle_task_enabled
    {s : Config Node Port} {i : Node}
    (running : (s (.inl i)).stopped = false)
    (active : (s (.inl i)).phase ≠ .halted)
    (waiting : (s (.inl i)).inbox ≠ [])
    (empty : (s (.inl i)).outbox = []) :
    (tasks W.toLinks).Enabled (nodeHandleTask W.toLinks i) s := by
  apply (family_task_enabled_iff (PointToPoint.compatible (endpoints W.toLinks))
    (PointToPoint.localTasks (endpoints W.toLinks) (processTasks W.toLinks))
    s (.inl i) (.inl ())).2
  exact ⟨.internal i (),handle (W.incident i) W.weight (s (.inl i)),
    ⟨rfl,rfl⟩,rfl,running,active,waiting,empty,rfl⟩

private theorem send_task_member_iff (p : Port) (a : Action Node Port) :
    (tasks W.toLinks).member (sendTask W.toLinks p) a ↔ ∃ m, a = .send p m := by
  constructor
  · intro member
    change (processTasks W.toLinks (W.source p)).member (.inr ⟨p,rfl⟩) a at member
    cases a with
    | send q m =>
      change ∃ port : {q : Port // W.source q = W.source p},
        (Sum.inr ⟨p,rfl⟩ : Unit ⊕ {q : Port // W.source q = W.source p}) = Sum.inr port ∧
        q = port.val at member
      obtain ⟨port,hEq,rfl⟩ := member
      have hP : port = ⟨p,rfl⟩ := Sum.inr.inj hEq.symm
      rw [hP]
      exact ⟨m,rfl⟩
    | internal _ _ => exact nomatch member.1
    | respond _ x => exact x.elim
    | invoke _ _ | receive _ _ | stop => cases member
  · rintro ⟨m,rfl⟩
    change (processTasks W.toLinks (W.source p)).member (.inr ⟨p,rfl⟩) (.send p m)
    exact ⟨⟨p,rfl⟩,rfl,rfl⟩

private theorem node_handle_task_member_iff (i : Node) (a : Action Node Port) :
    (tasks W.toLinks).member (nodeHandleTask W.toLinks i) a ↔ a = .internal i () := by
  constructor
  · intro member
    change (processTasks W.toLinks i).member (.inl ()) a at member
    cases a with
    | internal j x =>
      cases x
      have same : j = i := member.2
      rw [same]
    | send _ _ => exact nomatch member.choose_spec.1
    | respond _ x => exact x.elim
    | invoke _ _ | receive _ _ | stop => cases member
  · rintro rfl
    change (processTasks W.toLinks i).member (.inl ()) (.internal i ())
    exact ⟨rfl,rfl⟩

/-- Under an admissible clock with send cap `ell` on `sendTask W.toLinks p`,
any head entry `(p, packet)` of `W.source p`'s outbox at state `n` is
physically sent at some `j ≥ n` with `time (j+1) ≤ time n + ell.val`,
leaving the tail `tail` in the outbox. -/
theorem ghs_outbox_head_send_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {n : Nat} {p : Port} {packet : Packet} {tail} {ell : Duration}
    (cap : bound (sendTask W.toLinks p) = some ell)
    (live : ∀ k ≥ n, (r.stateAt k (.inl (W.source p))).stopped = false)
    (head : (r.stateAt n (.inl (W.source p))).outbox = (p,packet) :: tail) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.send p packet,t) ∧
      time (j+1) ≤ time n + ell.val ∧
      (r.stateAt (j+1) (.inl (W.source p))).outbox = tail := by
  obtain ⟨j,nj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (send_task_enabled (live n le_rfl) head)
  have noEarlier : ∀ h, n ≤ h → h < j → ¬ ∃ u, r.events.get? h = some (.send p packet,u) := by
    rintro h nh hj ⟨u,ev⟩
    exact first h nh hj ⟨.send p packet,u,ev,Or.inl ((send_task_member_iff p _).2 ⟨packet,rfl⟩)⟩
  have stable : (r.stateAt j (.inl (W.source p))).outbox = (p,packet) :: tail :=
    exact_outbox_until_send run nj head noEarlier
  have belongs : (tasks W.toLinks).member (sendTask W.toLinks p) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notSend
      have notThis : a ≠ .send p packet :=
        fun eq => notSend ((send_task_member_iff p a).2 ⟨packet,eq⟩)
      have keep : (t (.inl (W.source p))).outbox = (p,packet) :: tail := by
        rcases outbox_same_or_pop_local run hit stable with same | ⟨eq,_⟩
        · exact same
        · exact (notThis eq).elim
      have livePost : (t (.inl (W.source p))).stopped = false := by
        have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
        rw [← hPost]
        exact live (j+1) (nj.trans (Nat.le_succ j))
      exact disabled (send_task_enabled livePost keep)
  obtain ⟨m,rfl⟩ := (send_task_member_iff p a).1 belongs
  rcases outbox_same_or_pop_local run hit stable with same | ⟨eq,popped⟩
  · have part := (run.2 j (.send p m) t hit).2 (.inl (W.source p))
    unfold Participates at part
    split at part
    · rename_i hAbs
      simp [PointToPoint.family,endpoints,process,PointToPoint.role,PointToPoint.control] at hAbs
    · rcases part with ⟨_,_,tail',head',post⟩
      rw [stable] at head'
      have eqM := (Prod.mk.inj (List.cons.inj head').1).2
      have eqTail := (List.cons.inj head').2
      subst eqM eqTail
      have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
      exact ⟨j,nj,t,hit,due,by rw [hPost,post]⟩
  · have eqM := (PointToPoint.Action.send.inj eq).2
    subst eqM
    have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
    exact ⟨j,nj,t,hit,due,by rw [hPost,popped]⟩

/-- Under a uniform send cap `ell` on all outgoing ports of `i`, any
outbox of length `k` at a live node `i` drains completely to `[]` by
some `j ≥ n` with `time j ≤ time n + k • ell.val`. -/
theorem ghs_outbox_drain_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {i : Node} {ell : Duration}
    (caps : ∀ p, W.source p = i → bound (sendTask W.toLinks p) = some ell)
    (live : ∀ k, (r.stateAt k (.inl i)).stopped = false) :
    ∀ k n, (r.stateAt n (.inl i)).outbox.length = k →
      ∃ j ≥ n, (r.stateAt j (.inl i)).outbox = [] ∧
        time j ≤ time n + k • ell.val := by
  intro k
  induction k with
  | zero =>
      intro n hLen
      exact ⟨n,le_rfl,List.eq_nil_of_length_eq_zero hLen,by simp⟩
  | succ k' ih =>
      intro n hLen
      cases hOut : (r.stateAt n (.inl i)).outbox with
      | nil => simp [hOut] at hLen
      | cons hd tl =>
          obtain ⟨p,packet⟩ := hd
          have owner : W.source p = i :=
            outbox_packet_at_source run (hOut ▸ List.mem_cons_self ..)
          have hOutP : (r.stateAt n (.inl (W.source p))).outbox = (p,packet) :: tl := by
            rw [owner]; exact hOut
          obtain ⟨j1,nj1,_,ev1,due1,post1⟩ :=
            ghs_outbox_head_send_deadline run clock (caps p owner)
              (fun m _ => owner ▸ live m) hOutP
          rw [owner] at post1
          have tlLen : (r.stateAt (j1+1) (.inl i)).outbox.length = k' := by
            rw [post1]
            simp [hOut] at hLen
            exact hLen
          obtain ⟨j2,j12,empty2,due2⟩ := ih (j1+1) tlLen
          refine ⟨j2,(nj1.trans (Nat.le_succ j1)).trans j12,empty2,?_⟩
          calc
            time j2 ≤ time (j1+1) + k' • ell.val := due2
            _ ≤ (time n + ell.val) + k' • ell.val := add_le_add due1 le_rfl
            _ = time n + (k' + 1) • ell.val := by
              rw [succ_nsmul,add_assoc,add_comm ell.val]

/-- Under an admissible clock with handler cap `ellH` on `nodeHandleTask W.toLinks i`,
an awake, nonhalted, live node `i` with nonempty inbox and empty outbox at `n`
executes an internal handler step `.internal i ()` at some `j ≥ n` with
`time (j+1) ≤ time n + ellH.val`. -/
theorem ghs_empty_outbox_handle_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {i : Node} {n : Nat} {ellH : Duration}
    (cap : bound (nodeHandleTask W.toLinks i) = some ellH)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : (r.stateAt n (.inl i)).phase ≠ .halted)
    (waiting : (r.stateAt n (.inl i)).inbox ≠ [])
    (empty : (r.stateAt n (.inl i)).outbox = [])
    (live : ∀ k ≥ n, (r.stateAt k (.inl i)).stopped = false) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.internal i (),t) ∧
      time (j+1) ≤ time n + ellH.val := by
  obtain ⟨j,nj,⟨a,t,hit,closed⟩,due,first⟩ :=
    clock.firstClose cap (node_handle_task_enabled (live n le_rfl) active waiting empty)
  have noEarlier : ∀ h, n ≤ h → h < j → ¬ HandlerAt r i h := by
    rintro h nh hj ⟨u,ev⟩
    exact first h nh hj ⟨.internal i (),u,ev,Or.inl ((node_handle_task_member_iff i _).2 rfl)⟩
  have belongs : (tasks W.toLinks).member (nodeHandleTask W.toLinks i) a := by
    rcases closed with actual | disabled
    · exact actual
    · by_contra notHandle
      have notInt : a ≠ .internal i () :=
        fun eq => notHandle ((node_handle_task_member_iff i a).2 eq)
      have noAtJ : ∀ h, n ≤ h → h < j + 1 → ¬ HandlerAt r i h := by
        intro h nh hj1 ⟨u,ev⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj1 with lt | rfl
        · exact noEarlier h nh lt ⟨u,ev⟩
        · have eqA := (Prod.mk.inj (Option.some.inj (hit.symm.trans ev))).1
          exact notInt eqA
      have atNext := before_handler_history_local run (nj.trans (Nat.le_succ j)) awake noAtJ
      have hPost : r.stateAt (j+1) = t := by simp only [Path.stateAt,hit]
      rw [hPost] at atNext
      have activePost : (t (.inl i)).phase ≠ .halted := fun h => active (atNext.1.symm.trans h)
      have waitingPost : (t (.inl i)).inbox ≠ [] := by
        intro hNil
        obtain ⟨extra,hApp⟩ := atNext.2.1
        rw [hNil] at hApp
        exact waiting (List.append_eq_nil_iff.mp hApp).1
      have emptyPost : (t (.inl i)).outbox = [] := atNext.2.2 empty
      have livePost : (t (.inl i)).stopped = false := hPost ▸ live (j+1) (nj.trans (Nat.le_succ j))
      exact disabled (node_handle_task_enabled livePost activePost waitingPost emptyPost)
  have eqInt : a = .internal i () := (node_handle_task_member_iff i a).1 belongs
  subst eqInt
  exact ⟨j,nj,t,hit,due⟩

/-- Under a uniform send cap `ell` on all outgoing ports of `i` and handler
cap `ellH` on `nodeHandleTask W.toLinks i`, an awake, nonhalted, live node
`i` with nonempty inbox and outbox of length `k` at state `n` executes an
internal handler step `.internal i ()` at some `j ≥ n` with
`time (j+1) ≤ time n + k • ell.val + ellH.val`. -/
theorem ghs_waiting_handle_deadline
    (run : r.IsExecution (network W.toLinks))
    (clock : r.Admissible (tasks W.toLinks) bound time)
    {i : Node} {n k : Nat} {ell ellH : Duration}
    (sendCaps : ∀ p, W.source p = i → bound (sendTask W.toLinks p) = some ell)
    (handleCap : bound (nodeHandleTask W.toLinks i) = some ellH)
    (awake : (r.stateAt n (.inl i)).phase ≠ .asleep)
    (active : (r.stateAt n (.inl i)).phase ≠ .halted)
    (waiting : (r.stateAt n (.inl i)).inbox ≠ [])
    (outLen : (r.stateAt n (.inl i)).outbox.length = k)
    (live : ∀ m, (r.stateAt m (.inl i)).stopped = false) :
    ∃ j ≥ n, ∃ t, r.events.get? j = some (.internal i (),t) ∧
      time (j+1) ≤ time n + k • ell.val + ellH.val := by
  obtain ⟨j1,nj1,empty1,due1⟩ := ghs_outbox_drain_deadline run clock sendCaps live k n outLen
  by_cases handled : ∃ h, n ≤ h ∧ h < j1 ∧ HandlerAt r i h
  · obtain ⟨h,nh,hj1,t,ev⟩ := handled
    refine ⟨h,nh,t,ev,?_⟩
    have h1Le : h + 1 ≤ j1 := Nat.succ_le_of_lt hj1
    calc
      time (h+1) ≤ time j1 := clock.mono h1Le
      _ ≤ time n + k • ell.val := due1
      _ ≤ time n + k • ell.val + ellH.val := le_add_of_nonneg_right zero_le
  · have noEarlier : ∀ h, n ≤ h → h < j1 → ¬ HandlerAt r i h := by
      intro h nh hj1 act
      exact handled ⟨h,nh,hj1,act⟩
    have atDrain := before_handler_history_local run nj1 awake noEarlier
    have awake1 : (r.stateAt j1 (.inl i)).phase ≠ .asleep := fun h => awake (atDrain.1.symm.trans h)
    have active1 : (r.stateAt j1 (.inl i)).phase ≠ .halted := fun h => active (atDrain.1.symm.trans h)
    have waiting1 : (r.stateAt j1 (.inl i)).inbox ≠ [] := by
      intro hNil
      obtain ⟨extra,hApp⟩ := atDrain.2.1
      rw [hNil] at hApp
      exact waiting (List.append_eq_nil_iff.mp hApp).1
    obtain ⟨j2,j12,t,ev,due2⟩ :=
      ghs_empty_outbox_handle_deadline run clock handleCap awake1 active1 waiting1 empty1
        (fun m _ => live m)
    refine ⟨j2,nj1.trans j12,t,ev,?_⟩
    calc
      time (j2+1) ≤ time j1 + ellH.val := due2
      _ ≤ (time n + k • ell.val) + ellH.val := add_le_add due1 le_rfl

omit [DecidableEq Node] [Countable Node] [Countable Port] in
/-- Conditional level-induction helper: given an abstract per-level latency
premise `levelStep` (not yet discharged from the task deadlines above),
unrolls `l` level steps from `time 0` to bound the timestamp of reaching
level `l` or a spanning `CompletedJoinGraph` by `time 0 + l • stepCap`. -/
theorem ghs_logarithmic_level_elapsed_bound [Fintype Node]
    (stepCap : ℝ≥0)
    (levelStep : ∀ l m,
      (∀ x, l ≤ completedLevels W r m x) →
      (CompletedJoinGraph W r m).Preconnected ∨
        ∃ m' ≥ m, time m' ≤ time m + stepCap ∧
          ((CompletedJoinGraph W r m').Preconnected ∨
            ∀ x, l + 1 ≤ completedLevels W r m' x)) :
    ∀ l, l ≤ Nat.log 2 (Fintype.card Node) + 1 →
      ∃ m, time m ≤ time 0 + l • stepCap ∧
        ((CompletedJoinGraph W r m).Preconnected ∨
          ∀ x, l ≤ completedLevels W r m x) := by
  intro l
  induction l with
  | zero =>
      intro _
      exact ⟨0,by simp,Or.inr (fun _ => Nat.zero_le _)⟩
  | succ l' ih =>
      intro hLe
      obtain ⟨m,tm,span | reached⟩ := ih (Nat.le_of_succ_le hLe)
      · exact ⟨m,tm.trans (add_le_add le_rfl (nsmul_le_nsmul_left zero_le (Nat.le_succ l'))),
          Or.inl span⟩
      · rcases levelStep l' m reached with span | ⟨m',_,tm',span' | next⟩
        · exact ⟨m,tm.trans (add_le_add le_rfl (nsmul_le_nsmul_left zero_le (Nat.le_succ l'))),
            Or.inl span⟩
        · refine ⟨m',?_,Or.inl span'⟩
          calc
            time m' ≤ time m + stepCap := tm'
            _ ≤ (time 0 + l' • stepCap) + stepCap := add_le_add tm le_rfl
            _ = time 0 + (l' + 1) • stepCap := by rw [succ_nsmul,add_assoc]
        · refine ⟨m',?_,Or.inr next⟩
          calc
            time m' ≤ time m + stepCap := tm'
            _ ≤ (time 0 + l' • stepCap) + stepCap := add_le_add tm le_rfl
            _ = time 0 + (l' + 1) • stepCap := by rw [succ_nsmul,add_assoc]

omit [Countable Node] [Countable Port] in
/-- Conditional spanning-time corollary: combining
`ghs_logarithmic_level_elapsed_bound` with `completedLevels_le_log2_card`,
if an execution satisfies the abstract per-level latency premise `levelStep`
and maintains Branch forestness, it reaches a spanning `CompletedJoinGraph`
by `time 0 + (Nat.log 2 (Fintype.card Node) + 1) • stepCap`. Discharging
`levelStep` from the concrete task deadlines remains open. -/
theorem ghs_spanning_elapsed_bound [Fintype Node] [Nonempty Node]
    (run : r.IsExecution (network W.toLinks))
    (forest : ∀ n, (BranchGraph W (r.stateAt n)).IsAcyclic)
    (stepCap : ℝ≥0)
    (levelStep : ∀ l m,
      (∀ x, l ≤ completedLevels W r m x) →
      (CompletedJoinGraph W r m).Preconnected ∨
        ∃ m' ≥ m, time m' ≤ time m + stepCap ∧
          ((CompletedJoinGraph W r m').Preconnected ∨
            ∀ x, l + 1 ≤ completedLevels W r m' x)) :
    ∃ m, (CompletedJoinGraph W r m).Preconnected ∧
      time m ≤ time 0 + (Nat.log 2 (Fintype.card Node) + 1) • stepCap := by
  obtain ⟨m,tm,span | impossible⟩ :=
    ghs_logarithmic_level_elapsed_bound (W := W) (r := r) (time := time) stepCap levelStep
      (Nat.log 2 (Fintype.card Node) + 1) le_rfl
  · exact ⟨m,span,tm⟩
  · obtain ⟨x0⟩ := ‹Nonempty Node›
    have hLe := completedLevels_le_log2_card run m (forest m) x0
    have hGe := impossible x0
    omega

end Timed


end DistributedAlgorithms.GHS.Protocol

