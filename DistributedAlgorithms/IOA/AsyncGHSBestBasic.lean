import DistributedAlgorithms.IOA.AsyncGHSReportParent
import DistributedAlgorithms.IOA.AsyncGHSConnectGeneration
import DistributedAlgorithms.IOA.AsyncGHSProbeSafety

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- A saved candidate on a Basic port can only coexist with an empty probe slot. -/
def BestBasicQuiet (s : State Port) : Prop :=
  ∀ p, s.bestHop = some p → s.status p = .basic → s.testing = none

private theorem relay_keeps_best_slot (s : State Port) :
    (relayReport s).bestHop = s.bestHop ∧ (relayReport s).testing = s.testing := by
  unfold relayReport
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem probe_keeps_best (ports : List Port) (w : Port → Nat) (s : State Port) :
    (probe ports w s).bestHop = s.bestHop := by
  unfold probe
  split
  · exact (relay_keeps_best_slot _).1
  · rfl

private theorem update_keeps_slot (s : State Port) (p : Port) (v : Option Nat) :
    (updateBest s p v).testing = s.testing := by
  unfold updateBest
  split <;> rfl

variable [DecidableEq Port]

private theorem wake_keeps_best_slot (ports : List Port) (w : Port → Nat) (s : State Port) :
    (wake ports w s).bestHop = s.bestHop ∧ (wake ports w s).testing = s.testing := by
  unfold wake
  split
  · split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

private theorem follow_keeps_best_slot (s : State Port) :
    (followBest s).bestHop = s.bestHop ∧ (followBest s).testing = s.testing := by
  unfold followBest
  split
  · exact ⟨rfl,rfl⟩
  · split <;> exact ⟨rfl,rfl⟩

private theorem reject_keeps_best_slot (s : State Port) (p : Port) :
    (rejectBasic s p).bestHop = s.bestHop ∧ (rejectBasic s p).testing = s.testing := by
  unfold rejectBasic
  split <;> exact ⟨rfl,rfl⟩

private theorem connect_keeps_best_slot (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) :
    (receiveConnect ports w s p l).bestHop = s.bestHop ∧
      (receiveConnect ports w s p l).testing = s.testing := by
  have wake := wake_keeps_best_slot ports w s
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact wake
    · split <;> exact wake
  · split <;> exact wake

omit [DecidableEq Port] in
private theorem passive_quiet {s t : State Port} (quiet : BestBasicQuiet s)
    (marks : KeepsPortMarks s t) (best : t.bestHop = s.bestHop) (slot : t.testing = s.testing) :
    BestBasicQuiet t := by
  intro e found basic
  have prior : s.status e = .basic := by
    by_contra nonbasic
    exact marks.nonbasic e nonbasic basic
  exact slot.trans (quiet e (best.symm ▸ found) prior)

omit [DecidableEq Port] in
private theorem retry_quiet {s t : State Port} {p : Port} (quiet : BestBasicQuiet s)
    (marks : KeepsPortMarks s t) (best : t.bestHop = s.bestHop) (active : s.testing = some p) :
    BestBasicQuiet t := by
  intro e found basic
  have prior : s.status e = .basic := by
    by_contra nonbasic
    exact marks.nonbasic e nonbasic basic
  have idle := quiet e (best.symm ▸ found) prior
  rw [active] at idle
  cases idle

private theorem test_keeps_best_quiet (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (l : Nat) (f : Option Nat) (quiet : BestBasicQuiet s)
    (marks : KeepsPortMarks s (receiveTest ports w s p l f)) :
    BestBasicQuiet (receiveTest ports w s p l f) := by
  obtain ⟨wakeBest,wakeSlot⟩ := wake_keeps_best_slot ports w s
  obtain ⟨rejectBest,rejectSlot⟩ := reject_keeps_best_slot (wake ports w s) p
  unfold receiveTest at marks ⊢
  dsimp only at marks ⊢
  by_cases early : l > (wake ports w s).level
  · simp only [ite_eq_left early] at marks ⊢
    exact passive_quiet quiet marks wakeBest wakeSlot
  · simp only [ite_eq_right early] at marks ⊢
    by_cases foreign : f ≠ (wake ports w s).core
    · simp only [ite_eq_left foreign] at marks ⊢
      exact passive_quiet quiet marks wakeBest wakeSlot
    · simp only [ite_eq_right foreign] at marks ⊢
      by_cases active : (wake ports w s).testing = some p
      · simp only [ite_eq_left active] at marks ⊢
        exact retry_quiet quiet marks ((probe_keeps_best _ _ _).trans (rejectBest.trans wakeBest))
          (wakeSlot.symm.trans active)
      · simp only [ite_eq_right active] at marks ⊢
        exact passive_quiet quiet marks (rejectBest.trans wakeBest) (rejectSlot.trans wakeSlot)

private theorem report_keeps_best_quiet (s : State Port) (p : Port) (v : Option Nat)
    (quiet : BestBasicQuiet s) (nonbasic : s.status p ≠ .basic)
    (marks : KeepsPortMarks s (receiveReport s p v)) :
    BestBasicQuiet (receiveReport s p v) := by
  unfold receiveReport at marks ⊢
  by_cases child : s.parent ≠ some p
  · simp only [ite_eq_left child] at marks ⊢
    unfold updateBest at marks ⊢
    by_cases better : improves v s.bestWeight = true
    · simp only [ite_eq_left better] at marks ⊢
      intro e found basic
      have same : p = e := Option.some.inj ((relay_keeps_best_slot _).1.symm.trans found)
      exact (marks.nonbasic p nonbasic (same.symm ▸ basic)).elim
    · simp only [ite_eq_right better] at marks ⊢
      exact passive_quiet quiet marks (relay_keeps_best_slot _).1 (relay_keeps_best_slot _).2
  · simp only [ite_eq_right child] at marks ⊢
    by_cases searching : s.phase = .searching
    · simp only [ite_eq_left searching] at marks ⊢
      exact passive_quiet quiet marks rfl rfl
    · simp only [ite_eq_right searching] at marks ⊢
      by_cases better : improves s.bestWeight v = true
      · simp only [ite_eq_left better] at marks ⊢
        exact passive_quiet quiet marks (follow_keeps_best_slot _).1 (follow_keeps_best_slot _).2
      · simp only [ite_eq_right better] at marks ⊢
        by_cases done : v = none ∧ s.bestWeight = none
        · simp only [ite_eq_left done] at marks ⊢
          exact passive_quiet quiet marks rfl rfl
        · simp only [ite_eq_right done] at marks ⊢
          exact passive_quiet quiet marks rfl rfl

private theorem dispatch_best_basic (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) (packet : Packet) (quiet : BestBasicQuiet s)
    (reportMarked : ∀ v, packet = .report v → s.status p ≠ .basic)
    (rejectActive : packet = .reject → s.testing = some p) :
    BestBasicQuiet (dispatch ports w s p packet) := by
  have marks := dispatch_keeps_marks ports w s p packet
  cases packet with
  | connect l =>
    obtain ⟨best,slot⟩ := connect_keeps_best_slot ports w s p l
    exact passive_quiet quiet marks best slot
  | initiate l f m =>
    intro e best _
    change (receiveInitiate ports w s p l f m).bestHop = some e at best
    unfold receiveInitiate at best
    dsimp only at best
    split at best
    · rw [probe_keeps_best] at best
      cases best
    · cases best
  | test l f => exact test_keeps_best_quiet ports w s p l f quiet marks
  | accept =>
    intro e _ _
    exact (relay_keeps_best_slot _).2.trans (update_keeps_slot _ _ _)
  | reject =>
    exact retry_quiet quiet marks ((probe_keeps_best _ _ _).trans (reject_keeps_best_slot _ _).1)
      (rejectActive rfl)
  | report v => exact report_keeps_best_quiet s p v quiet (reportMarked v rfl) marks
  | changeRoot =>
    exact passive_quiet quiet marks (follow_keeps_best_slot s).1 (follow_keeps_best_slot s).2

variable [DecidableEq Node] {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

theorem best_basic_quiet_initial {s : Config Node Port} (init : (network G).initial s)
    (i : Node) : BestBasicQuiet (s (.inl i)) := by
  have initialized : s (.inl i) = initial := init (.inl i)
  rw [initialized]
  simp [BestBasicQuiet,initial]

/-- This step depends only on the *prestate* count. It can be used in a
simultaneous induction with count preservation, without assuming the result
for the poststate. -/
theorem best_basic_quiet_step (run : r.IsExecution (network G))
    {n i a t} (event : r.events.get? n = some (a,t))
    (quiet : BestBasicQuiet (r.stateAt n (.inl i)))
    (count : ProbeMessageInvariant G (r.stateAt n)) : BestBasicQuiet (t (.inl i)) := by
  have step := run.2 n a t event
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) := step.2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact quiet
  · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
    have marks := local_step_keeps_marks move
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,effect⟩ := move
      have fields (s : State Port) :
          (wakeInput G i s).bestHop = s.bestHop ∧ (wakeInput G i s).testing = s.testing := by
        unfold wakeInput
        split
        · exact ⟨rfl,rfl⟩
        · exact wake_keeps_best_slot _ _ _
      exact passive_quiet quiet marks
        ((congrArg State.bestHop effect).trans (fields _).1)
        ((congrArg State.testing effect).trans (fields _).2)
    | stop | receive =>
      obtain ⟨_,effect⟩ := move
      rw [effect]
      exact quiet
    | send =>
      obtain ⟨_,_,_,_,effect⟩ := move
      rw [effect]
      exact quiet
    | internal j x =>
      cases x
      obtain ⟨here,_,_,nonempty,_,_⟩ := move
      subst j
      cases head : (r.stateAt n (.inl i)).inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        have mem : (p,packet) ∈ (r.stateAt n (.inl i)).inbox := head ▸ List.mem_cons_self ..
        rw [service_head_effect run.2 event head]
        apply dispatch_best_basic (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} p packet quiet
        · intro v eq
          subst packet
          exact inbox_report_uses_nonbasic_port run mem
        · intro eq
          subst packet
          exact (buffered_test_reply_matches G run n mem rfl count).2

theorem best_basic_quiet_from_prefix_count (run : r.IsExecution (network G)) (n : Nat)
    (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k)) (i : Node) :
    BestBasicQuiet (r.stateAt n (.inl i)) := by
  induction n with
  | zero => exact best_basic_quiet_initial run.1 i
  | succ n ih =>
    have old := ih (fun k before => counts k (before.trans (Nat.lt_succ_self n)))
    cases event : r.events.get? n with
    | none => simpa only [Path.stateAt,event] using old
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have updated := best_basic_quiet_step run event old (counts n (Nat.lt_succ_self n))
      simpa only [Path.stateAt,event] using updated

/-- Branch mutual exclusion now follows from the count on strict earlier
prefixes. It need not be supplied as a separate fragment fact. -/
theorem branch_excludes_mutual_from_prefix_count (run : r.IsExecution (network G))
    {n : Nat} (counts : ∀ k < n, ProbeMessageInvariant G (r.stateAt k)) {p : Port}
    (slot : slotAt G (r.stateAt n) p) (branch : portStatus G (r.stateAt n) p = .branch) :
    ¬ slotAt G (r.stateAt n) (G.reverse p) := by
  intro opposite
  have live : (r.stateAt n (.inl (G.target p))).testing = some (G.reverse p) := by
    unfold slotAt at opposite
    rw [G.source_reverse] at opposite
    exact opposite
  have noConflict (j : Nat) (earlier : j < n) (i : Node) (e : Port)
      (conflict : BasicBestHopConflict (r.stateAt j (.inl i)) e) : False := by
    obtain ⟨active,basic,best⟩ := conflict
    have quiet := best_basic_quiet_from_prefix_count run j
      (fun k before => counts k (before.trans earlier)) i
    have idle := quiet e best basic
    rw [active] at idle
    cases idle
  exact branch_excludes_opposite_slot_of_no_earlier_conflict run slot branch noConflict live


/-- Best-hop selection must not use a direction that the endpoint rejected. -/
def BestHopUnrejected (s : State Port) : Prop :=
  ∀ p, s.bestHop = some p → s.status p ≠ .rejected

private theorem selected_rejected_was_rejected (s : State Port) (p q : Port) :
    (select s p).status q = .rejected → s.status q = .rejected := by
  by_cases eq : q = p <;> simp [select,eq]

private theorem wake_rejected_was_rejected (ports : List Port) (w : Port → Nat) (s : State Port)
    (p : Port) : (wake ports w s).status p = .rejected → s.status p = .rejected := by
  unfold wake
  split
  · split
    · exact id
    · exact selected_rejected_was_rejected _ _ _
  · exact id

private theorem follow_rejected_was_rejected (s : State Port) (p : Port) :
    (followBest s).status p = .rejected → s.status p = .rejected := by
  unfold followBest
  split
  · exact id
  · split
    · exact id
    · exact selected_rejected_was_rejected _ _ _

private theorem connect_rejected_was_rejected (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) (q : Port) :
    (receiveConnect ports w s p l).status q = .rejected → s.status q = .rejected := by
  intro rejected
  apply wake_rejected_was_rejected ports w s q
  unfold receiveConnect at rejected
  dsimp only at rejected
  split at rejected
  · split at rejected
    · exact selected_rejected_was_rejected _ _ q rejected
    · split at rejected <;> exact selected_rejected_was_rejected _ _ q rejected
  · split at rejected <;> exact rejected

private theorem reject_result {s : State Port} {p q : Port}
    (rejected : (rejectBasic s p).status q = .rejected) :
    s.status q = .rejected ∨ (p = q ∧ s.status p = .basic) := by
  unfold rejectBasic at rejected
  split at rejected
  · rename_i basic
    by_cases same : q = p
    · exact Or.inr ⟨same.symm,basic⟩
    · exact Or.inl (by simpa [same] using rejected)
  · exact Or.inl rejected

/-- The two ways a previously safe best hop can become Rejected. -/
inductive RejectedBestCause (ports : List Port) (w : Port → Nat) (s : State Port) :
    Port → Packet → Prop
  | test {p l f} (best : s.bestHop = some p) (basic : s.status p = .basic)
      (quiet : s.testing = none) (ready : l ≤ (wake ports w s).level)
      (same : f = (wake ports w s).core) :
      RejectedBestCause ports w s p (.test l f)
  | report {p v} (rejected : s.status p = .rejected)
      (fromChild : s.parent ≠ some p) (improvement : improves v s.bestWeight = true) :
      RejectedBestCause ports w s p (.report v)

private theorem dispatch_rejected_best_cause (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (packet : Packet) {e : Port}
    (safe : s.bestHop = some e → s.status e ≠ .rejected)
    (quiet : BestBasicQuiet s) (activeSafe : ActivePortUnrejected s)
    (reply : testReply packet = true → s.testing = some p)
    (best : (dispatch ports w s p packet).bestHop = some e)
    (rejected : (dispatch ports w s p packet).status e = .rejected) :
    e = p ∧ RejectedBestCause ports w s p packet := by
  cases packet with
  | connect l =>
    have oldBest := (connect_keeps_best_slot ports w s p l).1.symm.trans best
    exact (safe oldBest (connect_rejected_was_rejected ports w s p l e rejected)).elim
  | initiate l f m =>
    change (receiveInitiate ports w s p l f m).bestHop = some e at best
    unfold receiveInitiate at best
    dsimp only at best
    split at best
    · rw [probe_keeps_best] at best
      cases best
    · cases best
  | test l f =>
    change (receiveTest ports w s p l f).bestHop = some e at best
    change (receiveTest ports w s p l f).status e = .rejected at rejected
    unfold receiveTest at best rejected
    dsimp only at best rejected
    by_cases early : l > (wake ports w s).level
    · rw [ite_eq_left early] at best rejected
      exact (safe ((wake_keeps_best_slot ports w s).1.symm.trans best)
        (wake_rejected_was_rejected ports w s e rejected)).elim
    · rw [ite_eq_right early] at best rejected
      by_cases foreign : f ≠ (wake ports w s).core
      · rw [ite_eq_left foreign] at best rejected
        exact (safe ((wake_keeps_best_slot ports w s).1.symm.trans best)
          (wake_rejected_was_rejected ports w s e rejected)).elim
      · rw [ite_eq_right foreign] at best rejected
        have oldBest : s.bestHop = some e := by
          rw [← (wake_keeps_best_slot ports w s).1, ← (reject_keeps_best_slot (wake ports w s) p).1]
          split at best
          · simpa only [probe_keeps_best] using best
          · exact best
        have marked : (rejectBasic (wake ports w s) p).status e = .rejected := by
          split at rejected
          · simpa only [probe_keeps_status] using rejected
          · exact rejected
        obtain old | ⟨rfl,basic⟩ := reject_result marked
        · exact (safe oldBest (wake_rejected_was_rejected ports w s e old)).elim
        have priorBasic : s.status p = .basic := by
          cases mark : s.status p
          · rfl
          · have conflict := wake_keeps ports w s p mark
            rw [basic] at conflict
            cases conflict
          · exact (safe oldBest mark).elim
        exact ⟨rfl, .test oldBest priorBasic (quiet p oldBest priorBasic) (Nat.le_of_not_gt early)
          (Classical.not_not.mp foreign)⟩
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).bestHop =
      some e at best
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).status e =
      .rejected at rejected
    rw [relay_report_keeps_status] at rejected
    rw [(relay_keeps_best_slot _).1] at best
    unfold updateBest at best rejected
    split at best
    · rename_i improved
      rw [ite_eq_left improved] at rejected
      have same := Option.some.inj best
      subst e
      exact (activeSafe p (reply rfl) rejected).elim
    · rename_i unchanged
      rw [ite_eq_right unchanged] at rejected
      exact (safe best rejected).elim
  | reject =>
    change (probe ports w (rejectBasic s p)).bestHop = some e at best
    change (probe ports w (rejectBasic s p)).status e = .rejected at rejected
    rw [probe_keeps_best,(reject_keeps_best_slot s p).1] at best
    rw [probe_keeps_status] at rejected
    obtain old | ⟨rfl,basic⟩ := reject_result rejected
    · exact (safe best old).elim
    · have idle := quiet p best basic
      rw [reply rfl] at idle
      cases idle
  | report v =>
    change (receiveReport s p v).bestHop = some e at best
    change (receiveReport s p v).status e = .rejected at rejected
    unfold receiveReport at best rejected
    by_cases child : s.parent ≠ some p
    · rw [ite_eq_left child,(relay_keeps_best_slot _).1] at best
      rw [ite_eq_left child,relay_report_keeps_status] at rejected
      unfold updateBest at best rejected
      by_cases better : improves v s.bestWeight = true
      · rw [ite_eq_left better] at best rejected
        obtain rfl := Option.some.inj best
        exact ⟨rfl, .report rejected child better⟩
      · rw [ite_eq_right better] at best rejected
        exact (safe best rejected).elim
    · rw [ite_eq_right child] at best rejected
      by_cases searching : s.phase = .searching
      · rw [ite_eq_left searching] at best rejected
        exact (safe best rejected).elim
      · rw [ite_eq_right searching] at best rejected
        by_cases better : improves s.bestWeight v = true
        · rw [ite_eq_left better,(follow_keeps_best_slot _).1] at best
          rw [ite_eq_left better] at rejected
          exact (safe best (follow_rejected_was_rejected _ _ rejected)).elim
        · rw [ite_eq_right better] at best rejected
          split at best
          · rename_i done
            rw [ite_eq_left done] at rejected
            exact (safe best rejected).elim
          · rename_i notDone
            rw [ite_eq_right notDone] at rejected
            exact (safe best rejected).elim
  | changeRoot =>
    have oldBest := (follow_keeps_best_slot s).1.symm.trans best
    exact (safe oldBest (follow_rejected_was_rejected _ _ rejected)).elim

/-- With the prestate probe count, the first loss of best-hop safety at an
endpoint is either an actual same-core Test on its idle Basic best hop or
an improving child Report on an already Rejected direction. -/
theorem rejected_best_hop_has_trigger_on_port (run : r.IsExecution (network G))
    {n i a t e} (event : r.events.get? n = some (a,t))
    (safe : (r.stateAt n (.inl i)).bestHop = some e → (r.stateAt n (.inl i)).status e ≠ .rejected)
    (quiet : BestBasicQuiet (r.stateAt n (.inl i)))
    (count : ProbeMessageInvariant G (r.stateAt n))
    (best : (t (.inl i)).bestHop = some e) (rejected : (t (.inl i)).status e = .rejected) :
    ∃ p packet tail, a = .internal i () ∧
      (r.stateAt n (.inl i)).inbox = (p,packet) :: tail ∧ e = p ∧
      RejectedBestCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} p packet := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact (safe (part ▸ best) (part ▸ rejected)).elim
  · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,effect⟩ := move
      let s : State Port := r.stateAt n (.inl i)
      by_cases stopped : s.stopped = true
      · have unchanged : wakeInput G i s = s := ite_eq_left stopped
        rw [effect, unchanged] at best rejected
        exact (safe best rejected).elim
      · have awakened : wakeInput G i s = wake (G.incident i) G.weight s := ite_eq_right stopped
        rw [effect, awakened] at best rejected
        exact (safe ((wake_keeps_best_slot _ _ _).1.symm.trans best)
          (wake_rejected_was_rejected _ _ _ _ rejected)).elim
    | stop | receive =>
      obtain ⟨_,effect⟩ := move
      rw [effect] at best rejected
      exact (safe best rejected).elim
    | send =>
      obtain ⟨_,_,_,_,effect⟩ := move
      rw [effect] at best rejected
      exact (safe best rejected).elim
    | internal j x =>
      cases x
      obtain ⟨here,_,_,nonempty,_,_⟩ := move
      subst j
      cases head : (r.stateAt n (.inl i)).inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        rw [service_head_effect run.2 event head] at best rejected
        refine ⟨p,packet,tail,rfl,rfl,dispatch_rejected_best_cause _ _ _ _ _ safe quiet
          (active_port_unrejected_invariant.stateAt run n i) ?_ best rejected⟩
        intro isReply
        exact (buffered_test_reply_matches G run n (head ▸ List.mem_cons_self ..) isReply count).2

/-- The all-ports premise is a convenient specialization for first-loss
arguments that track the entire local best-hop field. -/
theorem rejected_best_hop_has_trigger (run : r.IsExecution (network G))
    {n i a t e} (event : r.events.get? n = some (a,t))
    (safe : BestHopUnrejected (r.stateAt n (.inl i)))
    (quiet : BestBasicQuiet (r.stateAt n (.inl i)))
    (count : ProbeMessageInvariant G (r.stateAt n))
    (best : (t (.inl i)).bestHop = some e) (rejected : (t (.inl i)).status e = .rejected) :
    ∃ p packet tail, a = .internal i () ∧
      (r.stateAt n (.inl i)).inbox = (p,packet) :: tail ∧
      RejectedBestCause (G.incident i) G.weight {r.stateAt n (.inl i) with inbox := tail} p packet := by
  obtain ⟨p, packet, tail, internal, head, _, cause⟩ :=
    rejected_best_hop_has_trigger_on_port run event (safe e) quiet count best rejected
  exact ⟨p, packet, tail, internal, head, cause⟩


private theorem initiate_clears_best_hop (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l f : Nat) (m : Mode) :
    (dispatch ports w s p (.initiate l f m)).bestHop = none := by
  change (receiveInitiate ports w s p l f m).bestHop = none
  unfold receiveInitiate
  dsimp only
  split
  · rw [probe_keeps_best]
  · rfl

private theorem report_best_hop_origin (s : State Port) (p : Port) (v : Option Nat)
    {e : Port} (best : (receiveReport s p v).bestHop = some e) :
    s.bestHop = some e ∨ e = p := by
  unfold receiveReport at best
  split at best
  · rw [(relay_keeps_best_slot _).1] at best
    unfold updateBest at best
    split at best
    · exact Or.inr (Option.some.inj best).symm
    · exact Or.inl best
  · split at best
    · exact Or.inl best
    · split at best
      · exact Or.inl ((follow_keeps_best_slot s).1.symm.trans best)
      · split at best <;> exact Or.inl best

private theorem test_keeps_best_hop (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (l : Nat) (f : Option Nat) :
    (receiveTest ports w s p l f).bestHop = s.bestHop := by
  have kept := (wake_keeps_best_slot ports w s).1
  have rejected := (reject_keeps_best_slot (wake ports w s) p).1.trans kept
  unfold receiveTest
  dsimp only
  split
  · exact kept
  · split
    · exact kept
    · split
      · exact (probe_keeps_best ports w _).trans rejected
      · exact rejected

private theorem dispatch_basic_best_origin (ports : List Port) (w : Port → Nat)
    (s : State Port) (p : Port) (packet : Packet) {e : Port}
    (best : (dispatch ports w s p packet).bestHop = some e)
    (basic : (dispatch ports w s p packet).status e = .basic)
    (reportMarked : ∀ v, packet = .report v → s.status p ≠ .basic) :
    s.bestHop = some e ∨ (p = e ∧ packet = .accept ∧
      improves (some (w e)) s.bestWeight = true) := by
  have marks := dispatch_keeps_marks ports w s p packet
  cases packet with
  | connect l => exact Or.inl ((connect_keeps_best_slot ports w s p l).1.symm.trans best)
  | initiate l f m => rw [initiate_clears_best_hop] at best; cases best
  | test l f => exact Or.inl ((test_keeps_best_hop ports w s p l f).symm.trans best)
  | accept =>
    change (relayReport (updateBest {s with testing := none} p (some (w p)))).bestHop =
      some e at best
    rw [(relay_keeps_best_slot _).1] at best
    unfold updateBest at best
    split at best
    · rename_i improved
      have same := Option.some.inj best
      subst e
      exact Or.inr ⟨rfl,rfl,improved⟩
    · exact Or.inl best
  | reject => exact Or.inl (((probe_keeps_best ports w _).trans (reject_keeps_best_slot s p).1).symm.trans best)
  | report v =>
    rcases report_best_hop_origin s p v best with old | same
    · exact Or.inl old
    · subst e
      exact (marks.nonbasic p (reportMarked v rfl) basic).elim
  | changeRoot => exact Or.inl ((follow_keeps_best_slot s).1.symm.trans best)

private theorem basic_best_step_origin (run : r.IsExecution (network G))
    {n i a t e} (event : r.events.get? n = some (a,t))
    (best : (t (.inl i)).bestHop = some e) (basic : (t (.inl i)).status e = .basic) :
    (r.stateAt n (.inl i)).bestHop = some e ∨
      ∃ tail, a = .internal i () ∧ (r.stateAt n (.inl i)).inbox = (e,.accept) :: tail ∧
        improves (some (G.weight e)) (r.stateAt n (.inl i)).bestWeight = true := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · exact Or.inl (part ▸ best)
  · have move : localStep G i (r.stateAt n (.inl i)) a (t (.inl i)) := part
    cases a with
    | respond _ x => exact x.elim
    | invoke j x =>
      cases x
      obtain ⟨_,after⟩ := move
      rw [after] at best
      have wakeBest (s : State Port) : (wakeInput G i s).bestHop = s.bestHop := by
        unfold wakeInput
        split
        · rfl
        · exact (wake_keeps_best_slot _ _ _).1
      exact Or.inl ((wakeBest _).symm.trans best)
    | stop | receive =>
      obtain ⟨_,after⟩ := move
      rw [after] at best
      exact Or.inl best
    | send =>
      obtain ⟨_,_,_,_,after⟩ := move
      rw [after] at best
      exact Or.inl best
    | internal j x =>
      cases x
      obtain ⟨here,_,_,nonempty,_,_⟩ := move
      subst j
      cases head : (r.stateAt n (.inl i)).inbox with
      | nil => exact (nonempty head).elim
      | cons entry tail =>
        obtain ⟨p,packet⟩ := entry
        rw [service_head_effect run.2 event head] at best basic
        rcases dispatch_basic_best_origin _ _ _ _ _ best basic (fun v eq => by
          subst packet
          exact inbox_report_uses_nonbasic_port run (head ▸ List.mem_cons_self ..)) with
          old | ⟨rfl,rfl,improved⟩
        · exact Or.inl old
        · exact Or.inr ⟨tail,rfl,rfl,improved⟩

private theorem saved_best_blocks_installation (run : r.IsExecution (network G))
    {n i a t e} (event : r.events.get? n = some (a,t)) (best : (t (.inl i)).bestHop = some e)
    {p l f m tail} (service : a = .internal i ())
    (head : (r.stateAt n (.inl i)).inbox = (p,.initiate l f m) :: tail) : False := by
  subst a
  rw [service_head_effect run.2 event head,initiate_clears_best_hop] at best
  cases best

private theorem saved_best_preserves_metadata (run : r.IsExecution (network G))
    {n i a t e} (event : r.events.get? n = some (a,t)) (best : (t (.inl i)).bestHop = some e) :
    (t (.inl i)).core = (r.stateAt n (.inl i)).core ∧
      (t (.inl i)).level = (r.stateAt n (.inl i)).level ∧
      (t (.inl i)).parent = (r.stateAt n (.inl i)).parent := by
  have part : Participates (process G i) (r.stateAt n (.inl i)) a (t (.inl i)) :=
    (run.2 n a t event).2 (.inl i)
  unfold Participates at part
  split at part
  · rw [part]
    exact ⟨rfl,rfl,rfl⟩
  · exact local_noninstall_keeps_metadata part (sleeping_core_invariant.stateAt run n i)
      (coreless_level_invariant.stateAt run n i) (fun _ _ _ _ _ service head =>
        saved_best_blocks_installation run event best service head)

/-- A saved Basic candidate and its installed metadata throughout an observation window. -/
def BasicBestWindow (r : Path (Config Node Port) (Action Node Port))
    (j n : Nat) (i : Node) (p : Port) : Prop :=
  ∀ k, j < k → k ≤ n → (r.stateAt k (.inl i)).bestHop = some p ∧
    (r.stateAt k (.inl i)).status p = .basic ∧
    (r.stateAt k (.inl i)).core = (r.stateAt j (.inl i)).core ∧
    (r.stateAt k (.inl i)).level = (r.stateAt j (.inl i)).level ∧
    (r.stateAt k (.inl i)).parent = (r.stateAt j (.inl i)).parent

/-- A Basic best hop was selected by an actual improving Accept. From
that service to observation, the hop remains Basic and saved, with the
same core, level and parent as at the service's prestate. -/
theorem basic_best_has_accept (run : r.IsExecution (network G))
    (n : Nat) {i p} (best : (r.stateAt n (.inl i)).bestHop = some p)
    (basic : (r.stateAt n (.inl i)).status p = .basic) :
    ∃ j < n, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
      (r.stateAt j (.inl i)).inbox = (p,.accept) :: tail ∧
      improves (some (G.weight p)) (r.stateAt j (.inl i)).bestWeight = true ∧
      Nonempty (AcceptExchange G r j i p) ∧ BasicBestWindow r j n i p := by
  induction n with
  | zero =>
    have init : r.start (.inl i) = initial := run.1 (.inl i)
    simp [Path.stateAt,init,initial] at best
  | succ n ih =>
    have extend (priorBest : (r.stateAt n (.inl i)).bestHop = some p)
        (priorBasic : (r.stateAt n (.inl i)).status p = .basic)
        (core : (r.stateAt (n+1) (.inl i)).core = (r.stateAt n (.inl i)).core)
        (level : (r.stateAt (n+1) (.inl i)).level = (r.stateAt n (.inl i)).level)
        (parent : (r.stateAt (n+1) (.inl i)).parent = (r.stateAt n (.inl i)).parent) :
        ∃ j < n+1, ∃ t tail, r.events.get? j = some (.internal i (),t) ∧
          (r.stateAt j (.inl i)).inbox = (p,.accept) :: tail ∧
          improves (some (G.weight p)) (r.stateAt j (.inl i)).bestWeight = true ∧
          Nonempty (AcceptExchange G r j i p) ∧ BasicBestWindow r j (n+1) i p := by
      obtain ⟨j,before,t,tail,event,head,improved,exchange,window⟩ := ih priorBest priorBasic
      refine ⟨j,before.trans (Nat.lt_succ_self n),t,tail,event,head,improved,exchange,?_⟩
      intro k after bound
      rcases bound.eq_or_lt with rfl | earlier
      · obtain ⟨_,_,oldCore,oldLevel,oldParent⟩ := window n before le_rfl
        exact ⟨best,basic,core.trans oldCore,level.trans oldLevel,parent.trans oldParent⟩
      · exact window k after (Nat.lt_succ_iff.mp earlier)
    cases event : r.events.get? n with
    | none =>
      have same : r.stateAt (n+1) = r.stateAt n := by simp only [Path.stateAt,event]
      exact extend (same ▸ best) (same ▸ basic)
        (congrArg (fun s : Config Node Port => (s (.inl i)).core) same)
        (congrArg (fun s : Config Node Port => (s (.inl i)).level) same)
        (congrArg (fun s : Config Node Port => (s (.inl i)).parent) same)
    | some hit =>
      obtain ⟨a,t⟩ := hit
      have next : r.stateAt (n+1) = t := by simp only [Path.stateAt,event]
      have atPost := next ▸ best
      obtain ⟨core,level,parent⟩ := saved_best_preserves_metadata run event atPost
      have same := congrArg (fun s : Config Node Port => (s (.inl i) : State Port)) next
      have oldBasic : (r.stateAt n (.inl i)).status p = .basic := by
        by_contra nonbasic
        exact network_keeps_nonbasic (run.2 n a t event) nonbasic (next ▸ basic)
      rcases basic_best_step_origin run event atPost (next ▸ basic) with
        old | ⟨tail,rfl,head,improved⟩
      · exact extend old oldBasic ((congrArg State.core same).trans core)
          ((congrArg State.level same).trans level) ((congrArg State.parent same).trans parent)
      · refine ⟨n,Nat.lt_succ_self n,t,tail,event,head,improved,
          buffered_accept_has_exchange run n (head ▸ List.mem_cons_self ..),?_⟩
        intro k after bound
        obtain rfl : k = n+1 := by omega
        exact ⟨best,basic,(congrArg State.core same).trans core,
          (congrArg State.level same).trans level,(congrArg State.parent same).trans parent⟩

/-- No Initiate can be installed between the selection and observation of
a continuously saved Basic best hop. -/
theorem BasicBestWindow.excludes_installation (run : r.IsExecution (network G))
    {j n i p} (window : BasicBestWindow r j n i p) {k q l f m t tail}
    (after : j ≤ k) (before : k < n)
    (event : r.events.get? k = some (.internal i (),t))
    (head : (r.stateAt k (.inl i)).inbox = (q,.initiate l f m) :: tail) : False := by
  have post : r.stateAt (k+1) = t := by simp only [Path.stateAt,event]
  exact saved_best_blocks_installation run event
    (post ▸ (window (k+1) (Nat.lt_succ_of_le after) before).1) rfl head


end DistributedAlgorithms.GHS.Protocol

