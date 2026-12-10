import DistributedAlgorithms.IOA.AsyncGHSBranchSlot
import DistributedAlgorithms.IOA.AsyncGHSTestNamed

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

private theorem select_new_branch_port {s : State Port} {e p : Port}
    (old : s.status p ≠ .branch) (new : (select s e).status p = .branch) : p = e := by
  by_contra different
  exact old (by simpa [select,different] using new)

private theorem follow_new_branch {s : State Port} {p : Port}
    (old : s.status p ≠ .branch) (new : (followBest s).status p = .branch) :
    s.bestHop = some p := by
  unfold followBest at new
  split at new
  · exact (old new).elim
  · rename_i e path
    split at new
    · exact (old new).elim
    · obtain rfl := select_new_branch_port old new
      exact path

omit [DecidableEq Port] in
private theorem relay_preserves_marks (s : State Port) : (relayReport s).status = s.status := by
  unfold relayReport
  split
  · split <;> rfl
  · rfl

omit [DecidableEq Port] in
private theorem probe_preserves_marks (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).status = s.status := by
  unfold probe
  split
  · exact relay_preserves_marks _
  · rfl

private theorem reject_does_not_add_branch (s : State Port) (p q : Port)
    (marked : (rejectBasic s p).status q = .branch) : s.status q = .branch := by
  unfold rejectBasic at marked
  split at marked
  · by_cases same : q = p
    · simp [same] at marked
    · simpa [same] using marked
  · exact marked

private theorem report_new_branch {s : State Port} {p e : Port} {value : Option Nat}
    (old : s.status e ≠ .branch) (marked : (receiveReport s p value).status e = .branch) :
    s.bestHop = some e ∧ s.parent = some p ∧
      s.phase ≠ .searching ∧ improves s.bestWeight value = true := by
  unfold receiveReport at marked
  split at marked
  · rw [relay_preserves_marks] at marked
    unfold updateBest at marked
    split at marked <;> exact (old marked).elim
  · rename_i parent
    split at marked
    · exact (old marked).elim
    · rename_i phase
      split at marked
      · rename_i improvement
        exact ⟨follow_new_branch old marked, Classical.not_not.mp parent, phase, improvement⟩
      · split at marked <;> exact (old marked).elim

/-- The possible local events that newly mark an edge Branch. Head packets
refer to the actual processed input. The route via a Report retains its
parent and comparison guards. -/
inductive BranchCause (ports : List Port) (w : Port → Nat) (s : State Port)
    (e : Port) : Port → Packet → Prop
  | wakeConnect {p l} (asleep : s.phase = .asleep) (leastPort : least w ports = some e) :
      BranchCause ports w s e p (.connect l)
  | wakeTest {p l f} (asleep : s.phase = .asleep) (leastPort : least w ports = some e) :
      BranchCause ports w s e p (.test l f)
  | absorb {l} (lower : l < (wake ports w s).level) : BranchCause ports w s e e (.connect l)
  | changeRoot {p} (best : s.bestHop = some e) : BranchCause ports w s e p .changeRoot
  | parentReport {p v} (best : s.bestHop = some e) (parent : s.parent = some p)
      (phase : s.phase ≠ .searching) (improvement : improves s.bestWeight v = true) :
      BranchCause ports w s e p (.report v)

theorem dispatch_new_branch_cause {ports : List Port} {w : Port → Nat}
    {s : State Port} {e p : Port} {m : Packet}
    (old : s.status e ≠ .branch) (new : (dispatch ports w s p m).status e = .branch) :
    BranchCause ports w s e p m := by
  cases m with
  | connect l =>
    by_cases already : (wake ports w s).status e = .branch
    · obtain ⟨asleep, chosen⟩ := wake_new_branch_witness already old
      exact .wakeConnect asleep chosen
    · change (receiveConnect ports w s p l).status e = .branch at new
      unfold receiveConnect at new
      dsimp only at new
      split at new
      · rename_i lower
        have marked : (select (wake ports w s) p).status e = .branch := by
          split at new
          · exact new
          · split at new <;> exact new
        obtain rfl := select_new_branch_port already marked
        exact .absorb lower
      · split at new <;> exact (already new).elim
  | initiate l f mode =>
    change (receiveInitiate ports w s p l f mode).status e = .branch at new
    unfold receiveInitiate at new
    dsimp only at new
    split at new
    · rw [probe_preserves_marks] at new
      exact (old new).elim
    · exact (old new).elim
  | test l f =>
    have woke : (wake ports w s).status e = .branch := by
      change (receiveTest ports w s p l f).status e = .branch at new
      unfold receiveTest at new
      dsimp only at new
      split at new
      · exact new
      · split at new
        · exact new
        · split at new
          · rw [probe_preserves_marks] at new
            exact reject_does_not_add_branch _ _ _ new
          · exact reject_does_not_add_branch _ _ _ new
    obtain ⟨asleep, chosen⟩ := wake_new_branch_witness woke old
    exact .wakeTest asleep chosen
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).status e =
      .branch at new
    rw [relay_preserves_marks] at new
    unfold updateBest at new
    split at new <;> exact (old new).elim
  | reject =>
    change (probe ports w (rejectBasic s p)).status e = .branch at new
    rw [probe_preserves_marks] at new
    exact (old (reject_does_not_add_branch s p e new)).elim
  | report value =>
    obtain ⟨best, parent, phase, improvement⟩ := report_new_branch old new
    exact .parentReport best parent phase improvement
  | changeRoot => exact .changeRoot (follow_new_branch old new)

private theorem wake_keeps_testing (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> rfl
  · rfl

private theorem dispatch_keeps_slot_when_passive (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) :
    (∀ l, (dispatch ports w s p (.connect l)).testing = s.testing) ∧
    (∀ v, (dispatch ports w s p (.report v)).testing = s.testing) ∧
    (dispatch ports w s p .changeRoot).testing = s.testing := by
  have follow_keeps (u : State Port) : (followBest u).testing = u.testing := by
    unfold followBest
    split
    · rfl
    · split <;> rfl
  refine ⟨?_, ?_, follow_keeps s⟩
  · intro l
    change (receiveConnect ports w s p l).testing = s.testing
    unfold receiveConnect
    dsimp only
    split
    · split
      · exact wake_keeps_testing _ _ _
      · split <;> exact wake_keeps_testing _ _ _
    · split <;> exact wake_keeps_testing _ _ _
  · intro v
    change (receiveReport s p v).testing = s.testing
    unfold receiveReport
    split
    · unfold updateBest
      split <;> unfold relayReport <;> split <;> first | rfl | (split <;> rfl)
    · split
      · rfl
      · split
        · exact follow_keeps s
        · split <;> rfl

variable [DecidableEq Node] {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem coreless_step_retains_slot (run : r.IsExecution (network G))
    {n i a t} (event : r.events.get? n = some (a,t))
    (empty : (t (.inl i)).core = none) :
    (t (.inl i)).testing = (r.stateAt n (.inl i)).testing := by
  have step := run.2 n a t event
  by_cases service : a = .internal i ()
  · subst a
    have part : Participates (process G i) (r.stateAt n (.inl i))
        (.internal i ()) (t (.inl i)) := step.2 (.inl i)
    have localMove : localStep G i (r.stateAt n (.inl i)) (.internal i ()) (t (.inl i)) := by
      simpa [Participates, process, PointToPoint.role, PointToPoint.control] using part
    obtain ⟨_, _, _, notEmpty, _, _⟩ := localMove
    cases head : (r.stateAt n (.inl i)).inbox with
    | nil => exact (notEmpty head).elim
    | cons entry tail =>
      obtain ⟨p,packet⟩ := entry
      have mem : (p,packet) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
      have old := (network_coreless step (sleeping_core_invariant.stateAt run n i) empty).1
      have passive := dispatch_keeps_slot_when_passive (G.incident i) G.weight
        {r.stateAt n (.inl i) with inbox := tail} p
      have effect := service_head_effect run.2 event head
      cases packet with
      | connect l => exact (congrArg State.testing effect).trans (passive.1 l)
      | initiate l f m =>
        rw [effect, dispatch_initiate_stores_core] at empty
        cases empty
      | test l f =>
        rw [coreless_receiver_defers_test run event head old]
        exact wake_keeps_testing _ _ _
      | accept => exact (inbox_reply_receiver_has_core run mem (Or.inl rfl) old).elim
      | reject => exact (inbox_reply_receiver_has_core run mem (Or.inr rfl) old).elim
      | report v => exact (congrArg State.testing effect).trans (passive.2.1 v)
      | changeRoot => exact (congrArg State.testing effect).trans passive.2.2
  · exact network_testing_unchanged step service

/-- A process with no installed core has never opened a live probe. -/
theorem coreless_slot_empty (run : r.IsExecution (network G)) (n : Nat) (i : Node)
    (empty : (r.stateAt n (.inl i)).core = none) : (r.stateAt n (.inl i)).testing = none := by
  induction n with
  | zero =>
    have initialized : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt, initialized, initial]
  | succ n ih =>
    cases event : r.events.get? n with
    | none =>
      simp only [Path.stateAt,event] at empty ⊢
      exact ih empty
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have current : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      rw [current] at empty ⊢
      have step := run.2 n a t event
      have old := (network_coreless step (sleeping_core_invariant.stateAt run n i) empty).1
      exact (coreless_step_retains_slot run event empty).trans (ih old)

omit [DecidableEq Node] in
private theorem awake_wake_input_eq {s : State Port} {i : Node} (awake : s.phase ≠ .asleep) :
    wakeInput G i s = s := by
  unfold wakeInput
  split
  · rfl
  · unfold wake
    rw [ite_eq_right awake]

/-- A live-slot promotion is an actual inbox service. Its source cannot be
a wake path because an asleep process has no core and no live slot. -/
theorem live_promotion_has_service (run : r.IsExecution (network G))
    {n i e} (promotion : LiveBranchPromotion r n i e) :
    ∃ p packet tail, promotion.action = .internal i () ∧
      (r.stateAt promotion.index (.inl i)).inbox = (p,packet) :: tail ∧
      BranchCause (G.incident i) G.weight {r.stateAt promotion.index (.inl i) with inbox := tail}
        e p packet ∧ (r.stateAt promotion.index (.inl i)).phase ≠ .asleep := by
  let s := r.stateAt promotion.index (.inl i)
  have slot := promotion.liveThrough promotion.index le_rfl promotion.prior.le
  have awake : s.phase ≠ .asleep := by
    intro asleep
    have noCore := sleeping_core_invariant.stateAt run promotion.index i asleep
    have empty := coreless_slot_empty run promotion.index i noCore
    rw [empty] at slot
    cases slot
  have step := run.2 _ _ _ promotion.event
  have part : Participates (process G i) s promotion.action (promotion.after (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · exact (promotion.beforeBranch ((congrArg (fun u : State Port => u.status e) part).symm.trans promotion.afterBranch)).elim
  · cases label : promotion.action with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      rw [label] at part
      obtain ⟨_, after⟩ := (show localStep G i s (.invoke j ()) (promotion.after (.inl i)) from part)
      have same : wakeInput G i s = s := awake_wake_input_eq awake
      exact (promotion.beforeBranch (by simpa only [after,same] using promotion.afterBranch)).elim
    | stop j =>
      rw [label] at part
      obtain ⟨_, after⟩ := (show localStep G i s (.stop j) (promotion.after (.inl i)) from part)
      exact (promotion.beforeBranch (by simpa only [after] using promotion.afterBranch)).elim
    | send p packet =>
      rw [label] at part
      obtain ⟨_, _, _, _, after⟩ :=
        (show localStep G i s (.send p packet) (promotion.after (.inl i)) from part)
      exact (promotion.beforeBranch (by simpa only [after] using promotion.afterBranch)).elim
    | receive p packet =>
      rw [label] at part
      obtain ⟨_, after⟩ :=
        (show localStep G i s (.receive p packet) (promotion.after (.inl i)) from part)
      exact (promotion.beforeBranch (by simpa only [after] using promotion.afterBranch)).elim
    | internal j x =>
      cases x
      rw [label] at part
      obtain ⟨here, _, _, nonempty, _, after⟩ :=
        (show localStep G i s (.internal j ()) (promotion.after (.inl i)) from part)
      subst j
      cases head : s.inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        have marked : (dispatch (G.incident i) G.weight {s with inbox := tail} p packet).status e =
            .branch := by simpa only [after,handle,head] using promotion.afterBranch
        exact ⟨p,packet,tail,rfl,rfl,
          dispatch_new_branch_cause promotion.beforeBranch marked,awake⟩

/-- A port promoted while its Test slot is live was selected by actual
lower-level absorption or by the local best-hop route. -/
theorem live_promotion_absorbs_or_follows_best (run : r.IsExecution (network G))
    {n i e} (promotion : LiveBranchPromotion r n i e) :
    let s := r.stateAt promotion.index (.inl i)
    ∃ p packet tail, promotion.action = .internal i () ∧ s.inbox = (p,packet) :: tail ∧
      ((∃ l, packet = .connect l ∧ p = e ∧ l < s.level) ∨
        (s.bestHop = some e ∧ (packet = .changeRoot ∨
          ∃ v, packet = .report v ∧ s.parent = some p ∧ s.phase ≠ .searching ∧
            improves s.bestWeight v = true))) := by
  obtain ⟨p, packet, tail, service, head, cause, awake⟩ :=
    live_promotion_has_service run promotion
  refine ⟨p,packet,tail,service,head,?_⟩
  cases cause with
  | wakeConnect asleep _ => exact (awake asleep).elim
  | wakeTest asleep _ => exact (awake asleep).elim
  | absorb lower => exact Or.inl ⟨_,rfl,rfl,by simpa [wake,awake] using lower⟩
  | changeRoot best => exact Or.inr ⟨best,Or.inl rfl⟩
  | parentReport best parent phase improvement =>
    exact Or.inr ⟨best,Or.inr ⟨_,rfl,parent,phase,improvement⟩⟩


end DistributedAlgorithms.GHS.Protocol

