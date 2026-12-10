import DistributedAlgorithms.IOA.AsyncGHSReportParent
import DistributedAlgorithms.IOA.AsyncGHSTestNamed

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Port]

/-- An asleep process still has its initial marks and no staged work or
saved outgoing candidate. Incoming messages may already be buffered. -/
def SleepingQuiet (s : State Port) : Prop :=
  s.phase = .asleep → s.outbox = [] ∧ s.bestHop = none ∧ ∀ p, s.status p = .basic

private theorem wake_leaves_sleep (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).phase ≠ .asleep := by
  unfold wake
  split
  · split <;> simp [emit,select]
  · assumption

omit [DecidableEq Port] in
private theorem probe_does_not_sleep (ports : List Port) (w : Port → Nat) (s : State Port)
    (awake : s.phase ≠ .asleep) : (probe ports w s).phase ≠ .asleep := by
  unfold probe
  split
  · unfold relayReport
    split
    · split
      · exact awake
      · simp [emit]
    · exact awake
  · exact awake

private theorem connect_leaves_sleep (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (level : Nat) : (receiveConnect ports w s p level).phase ≠ .asleep := by
  have awake := wake_leaves_sleep ports w s
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact awake
    · split <;> exact awake
  · split <;> exact awake

private theorem test_leaves_sleep (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (level : Nat) (name : Option Nat) :
    (receiveTest ports w s p level name).phase ≠ .asleep := by
  have awake := wake_leaves_sleep ports w s
  have rejected : (rejectBasic (wake ports w s) p).phase ≠ .asleep := by
    unfold rejectBasic
    split <;> exact awake
  unfold receiveTest
  dsimp only
  split
  · exact awake
  · split
    · exact awake
    · split
      · exact probe_does_not_sleep _ _ _ rejected
      · exact rejected

variable [DecidableEq Node] {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

private theorem sleeping_quiet_step (run : r.IsExecution (network G)) {n i a t}
    (event : r.events.get? n = some (a,t)) (old : SleepingQuiet (r.stateAt n (.inl i))) :
    SleepingQuiet (t (.inl i)) := by
  let s : State Port := r.stateAt n (.inl i)
  intro asleep
  have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
  have part : Participates (process G i) s a (t (.inl i)) := (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part] at asleep ⊢
    exact old asleep
  · have move : localStep G i s a (t (.inl i)) := part
    have sleeping : SleepingCore s := sleeping_core_invariant.stateAt run n i
    have prior := local_sleep_persists_backwards move sleeping asleep
    obtain ⟨empty,candidate,marks⟩ := old prior
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,effect⟩ := move
      have ifSleep (u : State Port) (sleep : (wakeInput G i u).phase = .asleep) :
          wakeInput G i u = u := by
        unfold wakeInput at sleep ⊢
        split at sleep
        · rename_i stopped
          rw [ite_eq_left stopped]
        · exact (wake_leaves_sleep _ _ _ sleep).elim
      rw [effect,ifSleep s (effect ▸ asleep)]
      exact ⟨empty,candidate,marks⟩
    | stop | receive =>
      obtain ⟨_,after⟩ := move
      rw [after]
      exact ⟨empty,candidate,marks⟩
    | send =>
      obtain ⟨_,_,_,front,_⟩ := move
      rw [empty] at front
      cases front
    | internal j x =>
      cases x
      obtain ⟨here,_,_,nonempty,_,_⟩ := move
      subst j
      cases head : s.inbox with
      | nil => exact (nonempty head).elim
      | cons item tail =>
        obtain ⟨p,packet⟩ := item
        have mem : (p,packet) ∈ s.inbox := head ▸ List.mem_cons_self ..
        have effect := service_head_effect run.2 event head
        cases packet with
        | connect level =>
          exact (connect_leaves_sleep _ _ _ _ _ ((congrArg State.phase effect).symm.trans asleep)).elim
        | initiate l f m =>
          have noCore : (t (.inl i)).core = none :=
            next ▸ sleeping_core_invariant.stateAt run (n+1) i (next.symm ▸ asleep)
          rw [effect,dispatch_initiate_stores_core] at noCore
          cases noCore
        | test l f =>
          exact (test_leaves_sleep _ _ _ _ _ _ ((congrArg State.phase effect).symm.trans asleep)).elim
        | accept => exact (inbox_reply_receiver_has_core run mem (.inl rfl) (sleeping prior)).elim
        | reject => exact (inbox_reply_receiver_has_core run mem (.inr rfl) (sleeping prior)).elim
        | report v => exact (inbox_report_uses_nonbasic_port run mem (marks p)).elim
        | changeRoot =>
          have same : followBest {s with inbox := tail} = {s with inbox := tail} := by
            unfold followBest
            have noCandidate : ({s with inbox := tail} : State Port).bestHop = none := candidate
            rw [noCandidate]
          rw [effect]
          change _ = [] ∧ _ = none ∧ _
          change (followBest {s with inbox := tail}).outbox = [] ∧
            (followBest {s with inbox := tail}).bestHop = none ∧
            ∀ p, (followBest {s with inbox := tail}).status p = .basic
          rw [same]
          exact ⟨empty,candidate,marks⟩

/-- Sleeping processes only accumulate input. In particular they cannot
have preselected a Branch port before their first wake. -/
theorem sleeping_quiet_at (run : r.IsExecution (network G)) (n : Nat) (i : Node) :
    SleepingQuiet (r.stateAt n (.inl i)) := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,SleepingQuiet,initial]
  | succ k ih =>
    cases event : r.events.get? k with
    | none => simpa only [Path.stateAt,event] using ih
    | some hit =>
      obtain ⟨a,t⟩ := hit
      simpa only [Path.stateAt,event] using sleeping_quiet_step run event ih


end DistributedAlgorithms.GHS.Protocol

