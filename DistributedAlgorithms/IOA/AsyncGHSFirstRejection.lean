import DistributedAlgorithms.IOA.AsyncGHSCoreSeedOrder

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem select_rejected_was_rejected (s : State Port) (p q : Port)
    (marked : (select s p).status q = .rejected) : s.status q = .rejected := by
  by_cases same : q = p
  · subst q
    simp [select] at marked
  · simpa [select,Function.update_of_ne same] using marked

theorem wake_rejected_was_rejected (ports : List Port) (w : Port → Nat) (s : State Port)
    (q : Port) (marked : (wake ports w s).status q = .rejected) : s.status q = .rejected := by
  unfold wake at marked
  split at marked
  · split at marked
    · exact marked
    · exact select_rejected_was_rejected _ _ _ marked
  · exact marked

omit [DecidableEq Node] in
private theorem wake_input_rejected_was_rejected {i : Node} {s : State Port} {p : Port}
    (marked : (wakeInput G i s).status p = .rejected) : s.status p = .rejected := by
  unfold wakeInput at marked
  split at marked
  · exact marked
  · exact wake_rejected_was_rejected _ _ _ _ marked

private theorem followed_rejected_was_rejected (s : State Port) (q : Port)
    (marked : (followBest s).status q = .rejected) : s.status q = .rejected := by
  unfold followBest at marked
  split at marked
  · exact marked
  · split at marked
    · exact marked
    · exact select_rejected_was_rejected _ _ _ marked

/-- Creating a Rejected bit requires an explicit Reject or a ready
same-core Test at that very port. -/
inductive RejectionCause (ports : List Port) (w : Port → Nat) (s : State Port) :
    Packet → Prop where
  | explicit : RejectionCause ports w s .reject
  | sameCore {l f} (ready : l ≤ (wake ports w s).level)
      (same : f = (wake ports w s).core) : RejectionCause ports w s (.test l f)

private theorem dispatch_new_rejected {ports : List Port} {w : Port → Nat} {s : State Port}
    {input e : Port} {msg : Packet}
    (old : s.status e ≠ .rejected)
    (new : (dispatch ports w s input msg).status e = .rejected) :
    input = e ∧ RejectionCause ports w s msg := by
  have localReject {current : State Port} (was : current.status e ≠ .rejected)
      (marked : (rejectBasic current input).status e = .rejected) : input = e := by
    by_contra other
    unfold rejectBasic at marked
    split at marked
    · exact was (by simpa [Function.update_of_ne (Ne.symm other)] using marked)
    · exact was marked
  have awake : (wake ports w s).status e ≠ .rejected :=
    fun bad => old (wake_rejected_was_rejected _ _ _ _ bad)
  cases msg with
  | connect l =>
    change (receiveConnect ports w s input l).status e = .rejected at new
    unfold receiveConnect at new
    dsimp only at new
    split at new
    · split at new
      · exact (awake (select_rejected_was_rejected _ _ _ new)).elim
      · split at new <;> exact (awake (select_rejected_was_rejected _ _ _ new)).elim
    · split at new <;> exact (awake new).elim
  | initiate l f mode =>
    change (receiveInitiate ports w s input l f mode).status e = .rejected at new
    unfold receiveInitiate at new
    dsimp only at new
    split at new
    · rw [probe_keeps_status] at new
      exact (old new).elim
    · exact (old new).elim
  | accept =>
    change (relayReport (updateBest {s with testing := none} input (some (w input)))).status e =
      .rejected at new
    rw [relay_report_keeps_status] at new
    unfold updateBest at new
    split at new <;> exact (old new).elim
  | reject =>
    change (probe ports w (rejectBasic s input)).status e = .rejected at new
    rw [probe_keeps_status] at new
    exact ⟨localReject old new,.explicit⟩
  | report value =>
    change (receiveReport s input value).status e = .rejected at new
    unfold receiveReport at new
    split at new
    · rw [relay_report_keeps_status] at new
      unfold updateBest at new
      split at new <;> exact (old new).elim
    · split at new
      · exact (old new).elim
      · split at new
        · exact (old (followed_rejected_was_rejected _ _ new)).elim
        · split at new <;> exact (old new).elim
  | changeRoot => exact (old (followed_rejected_was_rejected _ _ new)).elim
  | test level core =>
    change (receiveTest ports w s input level core).status e = .rejected at new
    unfold receiveTest at new
    dsimp only at new
    split at new
    · exact (awake new).elim
    · rename_i early
      split at new
      · exact (awake new).elim
      · rename_i foreign
        have ready := Nat.le_of_not_gt early
        have same : core = (wake ports w s).core := Decidable.not_not.mp foreign
        split at new
        · rw [probe_keeps_status] at new
          exact ⟨localReject awake new,.sameCore ready same⟩
        · exact ⟨localReject awake new,.sameCore ready same⟩

theorem actual_new_rejected (run : r.IsExecution (network G))
    {n i p a t} (event : r.events.get? n = some (a,t))
    (old : (r.stateAt n (.inl i)).status p ≠ .rejected)
    (new : (t (.inl i)).status p = .rejected) :
    ∃ msg tail, a = .internal i () ∧ (r.stateAt n (.inl i)).inbox = (p,msg) :: tail ∧
      RejectionCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} msg := by
  let s := r.stateAt n (.inl i)
  have part : Participates (process G i) s a (t (.inl i)) := (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (old ((congrArg (fun u : State Port => u.status p) part).symm.trans new)).elim
  · have moved : localStep G i s a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,after⟩ := moved
      rw [after] at new
      exact (old (wake_input_rejected_was_rejected (G := G) new)).elim
    | stop | receive =>
      obtain ⟨_,after⟩ := moved
      exact (old (by simpa only [after] using new)).elim
    | send =>
      obtain ⟨_,_,_,_,after⟩ := moved
      exact (old (by simpa only [after] using new)).elim
    | internal j x =>
      cases x
      obtain ⟨owner,_,_,nonempty,_,_⟩ := moved
      subst j
      cases head : s.inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p',packet⟩ := entry
        rw [service_head_effect run.2 event head] at new
        obtain ⟨rfl,cause⟩ := dispatch_new_rejected (s := {s with inbox := tail}) old new
        exact ⟨packet,tail,rfl,rfl,cause⟩

/-- Any observed Rejected mark has a prior actual local rejection origin.
The chosen origin has a Basic prestate, since Branch cannot revert. -/
theorem rejected_mark_has_basic_origin (run : r.IsExecution (network G))
    {n i p} (rejected : (r.stateAt n (.inl i)).status p = .rejected) :
    ∃ j < n, ∃ t msg tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).status p = .basic ∧
      (r.stateAt j (.inl i)).inbox = (p,msg) :: tail ∧
      RejectionCause (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail} msg := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at rejected
  | succ n ih =>
    by_cases old : (r.stateAt n (.inl i)).status p = .rejected
    · obtain ⟨j,prior,witness⟩ := ih old
      exact ⟨j,prior.trans (Nat.lt_succ_self n),witness⟩
    · cases event : r.events.get? n with
      | none => exact (old (by simpa only [Path.stateAt,event] using rejected)).elim
      | some hit =>
        obtain ⟨a,t⟩ := hit
        have post : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
        have new := post ▸ rejected
        obtain ⟨msg,tail,rfl,head,cause⟩ := actual_new_rejected run event old new
        have basic : (r.stateAt n (.inl i)).status p = .basic := by
          cases mark : (r.stateAt n (.inl i)).status p with
          | basic => rfl
          | rejected => exact (old mark).elim
          | branch =>
            have kept := branch_persists run.2 (Nat.le_succ n) mark
            unfold HasBranch at kept
            rw [rejected] at kept
            cases kept
        exact ⟨n,Nat.lt_succ_self n,t,msg,tail,event,basic,head,cause⟩

/-- Either cause of a new rejection has an actual earlier Test on
one of the two orientations of the rejected link. -/
theorem rejection_cause_has_earlier_test (run : r.IsExecution (network G))
    {n i p msg tail} (head : (r.stateAt n (.inl i)).inbox = (p,msg) :: tail)
    (cause : RejectionCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} msg) :
    ∃ wire, (wire = p ∨ wire = G.reverse p) ∧
      ∃ k < n, ∃ l f t, r.events.get? k = some (.send wire (.test l f),t) := by
  cases cause with
  | explicit =>
    obtain ⟨_,witness⟩ := inbox_reject_has_earlier_test run (head ▸ List.mem_cons_self ..)
    exact ⟨p,Or.inl rfl,witness⟩
  | sameCore _ _ =>
    obtain ⟨_,d,prior,u,received⟩ := inbox_packet_has_receive run n
      (head ▸ List.mem_cons_self ..)
    obtain ⟨k,early,t,sent,_⟩ := receive_has_wire_residence run received
    exact ⟨G.reverse p,Or.inr rfl,k,early.trans prior,_,_,t,sent⟩


end DistributedAlgorithms.GHS.Protocol

