import DistributedAlgorithms.IOA.AsyncGHSSleepingQuiet
import DistributedAlgorithms.IOA.AsyncGHSSettledProbeDischarge
import DistributedAlgorithms.IOA.AsyncGHSCoreReportComparison

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port} {r : Path (Config Node Port) (Action Node Port)}

omit [DecidableEq Port] in
private theorem emit_other_keeps_changeRoot {s : State Port} {q e : Port} {m : Packet}
    (different : m ≠ .changeRoot)
    (queued : (e,Packet.changeRoot) ∈ (emit s q m).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox := by
  simpa [emit,Ne.symm different] using queued

private theorem wake_keeps_queued_changeRoot (ports : List Port) (w : Port → Nat)
    (s : State Port) {e : Port}
    (queued : (e,Packet.changeRoot) ∈ (wake ports w s).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox := by
  unfold wake at queued
  split at queued
  · split at queued
    · exact queued
    · exact emit_other_keeps_changeRoot (by simp) queued
  · exact queued

omit [DecidableEq Port] in
private theorem relay_keeps_queued_changeRoot {s : State Port} {e : Port}
    (queued : (e,Packet.changeRoot) ∈ (relayReport s).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox := by
  unfold relayReport at queued
  split at queued
  · split at queued
    · exact queued
    · exact emit_other_keeps_changeRoot (by simp) queued
  · exact queued

omit [DecidableEq Port] in
private theorem probe_keeps_queued_changeRoot {ports : List Port} {w : Port → Nat}
    {s : State Port} {e : Port}
    (queued : (e,Packet.changeRoot) ∈ (probe ports w s).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox := by
  unfold probe at queued
  split at queued
  · exact relay_keeps_queued_changeRoot (s := {s with testing := none}) queued
  · exact emit_other_keeps_changeRoot (by simp) queued

private theorem follow_queues_changeRoot {s : State Port} {e : Port}
    (queued : (e,Packet.changeRoot) ∈ (followBest s).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox ∨ (s.bestHop = some e ∧ s.status e = .branch) := by
  unfold followBest at queued
  split at queued
  · exact Or.inl queued
  · rename_i p best
    split at queued
    · rename_i marked
      rw [emit,List.mem_append,List.mem_singleton] at queued
      rcases queued with old | new
      · exact Or.inl old
      · have same : e = p := congrArg Prod.fst new
        subst p
        exact Or.inr ⟨best,marked⟩
    · exact Or.inl (emit_other_keeps_changeRoot (by simp) queued)

def ChangeRootTrigger (s : State Port) (p : Port) (m : Packet) : Prop :=
  m = .changeRoot ∨ ∃ v, m = .report v ∧ s.parent = some p ∧
    s.phase ≠ .searching ∧ improves s.bestWeight v = true

theorem dispatch_changeRoot_origin {ports : List Port} {w : Port → Nat}
    {s : State Port} {e p : Port} {m : Packet}
    (queued : (e,Packet.changeRoot) ∈ (dispatch ports w s p m).outbox) :
    (e,Packet.changeRoot) ∈ s.outbox ∨
      (s.bestHop = some e ∧ s.status e = .branch ∧ ChangeRootTrigger s p m) := by
  cases m with
  | changeRoot =>
    exact (follow_queues_changeRoot queued).imp_right
      (fun ⟨best,marked⟩ => ⟨best,marked,Or.inl rfl⟩)
  | report v =>
    simp only [dispatch,receiveReport] at queued
    split at queued
    · have old := relay_keeps_queued_changeRoot queued
      unfold updateBest at old
      split at old <;> exact Or.inl old
    · rename_i parent
      split at queued
      · exact Or.inl queued
      · rename_i ready
        split at queued
        · rename_i wins
          exact (follow_queues_changeRoot queued).imp_right
            (fun ⟨best,marked⟩ => ⟨best,marked,Or.inr ⟨v,rfl,not_not.mp parent,ready,wins⟩⟩)
        · split at queued <;> exact Or.inl queued
  | connect l =>
    simp only [dispatch,receiveConnect] at queued
    apply Or.inl
    apply wake_keeps_queued_changeRoot ports w s
    split at queued
    · split at queued
      · exact queued
      · split at queued <;> exact emit_other_keeps_changeRoot (by simp) queued
    · split at queued
      · exact queued
      · exact emit_other_keeps_changeRoot (by simp) queued
  | initiate l f mode =>
    simp only [dispatch,receiveInitiate] at queued
    have old (cs : List Port)
        (mem : (e,Packet.changeRoot) ∈ s.outbox ++ cs.map (fun q => (q,.initiate l f mode))) :
        (e,Packet.changeRoot) ∈ s.outbox := by
      simp only [List.mem_append,List.mem_map] at mem
      rcases mem with previous | ⟨q,_,impossible⟩
      · exact previous
      · have no : Packet.initiate l f mode = .changeRoot := congrArg Prod.snd impossible
        cases no
    apply Or.inl
    split at queued
    · exact old _ (probe_keeps_queued_changeRoot queued)
    · exact old _ queued
  | test l f =>
    simp only [dispatch,receiveTest] at queued
    apply Or.inl
    apply wake_keeps_queued_changeRoot ports w s
    split at queued
    · exact queued
    · split at queued
      · exact emit_other_keeps_changeRoot (by simp) queued
      · split at queued
        · have old := probe_keeps_queued_changeRoot queued
          unfold rejectBasic at old
          split at old <;> exact old
        · have old := emit_other_keeps_changeRoot (by simp) queued
          unfold rejectBasic at old
          split at old <;> exact old
  | accept =>
    have old := relay_keeps_queued_changeRoot queued
    unfold updateBest at old
    split at old <;> exact Or.inl old
  | reject =>
    have old := probe_keeps_queued_changeRoot queued
    unfold rejectBasic at old
    split at old <;> exact Or.inl old

/-- A ChangeRoot send follows a stored Branch best hop. Its actual
origin service either used a parent Report comparison or forwarded
another ChangeRoot. -/
theorem sent_changeRoot_has_origin
    (run : r.IsExecution (network G)) {n e t}
    (sent : r.events.get? n = some (.send e .changeRoot,t)) :
    ∃ j < n, ∃ u p m tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,m) :: tail ∧
      (r.stateAt j (.inl (G.source e))).bestHop = some e ∧
      (r.stateAt j (.inl (G.source e))).status e = .branch ∧
      ChangeRootTrigger (r.stateAt j (.inl (G.source e))) p m := by
  exact pending_outbox_has_origin run n (fun s queued => wake_keeps_queued_changeRoot _ _ s queued)
    (fun _ _ _ queued => dispatch_changeRoot_origin queued) (sent_packet_in_outbox run sent)


/-- A physical ChangeRoot has a producing handler and continuous
outbox membership from that handler's successor to the send prestate. -/
theorem sent_changeRoot_has_staging_window
    (run : r.IsExecution (network G)) {n e t}
    (sent : r.events.get? n = some (.send e .changeRoot,t)) :
    ∃ j < n, ∃ u p m tail, r.events.get? j = some (.internal (G.source e) (),u) ∧
      (r.stateAt j (.inl (G.source e))).inbox = (p,m) :: tail ∧
      (r.stateAt j (.inl (G.source e))).bestHop = some e ∧
      HasBranch (r.stateAt j) (G.source e) e ∧ ChangeRootTrigger (r.stateAt j (.inl (G.source e))) p m ∧
      ∀ k, j < k → k ≤ n → (e,Packet.changeRoot) ∈ (r.stateAt k (.inl (G.source e))).outbox := by
  obtain ⟨j,prior,a,u,event,fresh,window⟩ :=
    staged_packet_has_stable_window run n (sent_packet_in_outbox run sent)
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) prior).1
  have part : Participates (process G (G.source e)) (r.stateAt j (.inl (G.source e))) a
      (u (.inl (G.source e))) := (run.2 j a u event).2 (.inl (G.source e))
  unfold Participates at part
  split at part
  · exact (fresh (part ▸ staged)).elim
  · rcases local_outbox_origin
      (cause := fun s p m => s.bestHop = some e ∧ s.status e = .branch ∧ ChangeRootTrigger s p m)
      (fun s queued => wake_keeps_queued_changeRoot _ _ s queued)
      (fun _ _ _ queued => dispatch_changeRoot_origin queued) part staged with
        old | ⟨p,m,tail,rfl,head,best,branch,trigger⟩
    · exact (fresh old).elim
    · exact ⟨j,prior,u,p,m,tail,event,head,best,branch,trigger,fun k after before =>
        (window k after before).1⟩

private theorem ChangeRootTrigger.keeps_bestHop {s : State Port} {p : Port} {m : Packet}
    (trigger : ChangeRootTrigger s p m) (ports : List Port) (w : Port → Nat) :
    (dispatch ports w s p m).bestHop = s.bestHop := by
  have follow : (followBest s).bestHop = s.bestHop := by
    unfold followBest
    split
    · rfl
    · split <;> rfl
  rcases trigger with rfl | ⟨v,rfl,parent,ready,wins⟩
  · exact follow
  · change (receiveReport s p v).bestHop = _
    unfold receiveReport
    rw [ite_eq_right (not_not_intro parent),ite_eq_right ready,ite_eq_left wins]
    exact follow

/-- The chosen best hop of a physically sent ChangeRoot is still
present at its send prestate, when no local handler can intervene
between its actual stage and its transmission. -/
theorem sent_changeRoot_uses_current_best
    (run : r.IsExecution (network G)) {n e t}
    (sent : r.events.get? n = some (.send e .changeRoot,t)) :
    (r.stateAt n (.inl (G.source e))).bestHop = some e ∧
      HasBranch (r.stateAt n) (G.source e) e := by
  obtain ⟨j,prior,u,p,m,tail,event,head,best,branch,trigger,window⟩ :=
    sent_changeRoot_has_staging_window run sent
  let i := G.source e
  have post : r.stateAt (j+1) = u := by simp only [Path.stateAt,event]
  have handler := service_head_effect run.2 event head
  have postBest : (r.stateAt (j+1) (.inl i)).bestHop = some e := by
    let rest : State Port := {r.stateAt j (.inl i) with inbox := tail}
    have sameTrigger : ChangeRootTrigger rest p m := trigger
    rw [post,handler]
    exact (sameTrigger.keeps_bestHop (G.incident i) G.weight).trans best
  have laterBranch := branch_persists run.2 prior.le branch
  refine ⟨?_,laterBranch⟩
  have carries : ∀ k, j+1 ≤ k → k ≤ n → (r.stateAt k (.inl i)).bestHop = some e := by
    intro k later
    induction later with
    | refl => exact fun _ => postBest
    | @step k earlier ih =>
      intro sendBound
      have old := ih (Nat.le_trans (Nat.le_succ k) sendBound)
      cases hit : r.events.get? k with
      | none => simpa only [Path.stateAt,hit] using old
      | some entry =>
        obtain ⟨a,v⟩ := entry
        have pending := window k (show j < k from earlier) (Nat.le_trans (Nat.le_succ k) sendBound)
        have part : Participates (process G i) (r.stateAt k (.inl i)) a (v (.inl i)) :=
          (run.2 k a v hit).2 (.inl i)
        simp only [Path.stateAt,hit]
        unfold Participates at part
        split at part
        · rw [part]
          exact old
        · cases a with
          | respond _ x => exact x.elim
          | invoke h x =>
            cases x
            obtain ⟨_,effect⟩ := part
            have awake : (r.stateAt k (.inl i)).phase ≠ .asleep := by
              intro sleeping
              have empty := (sleeping_quiet_at run k i sleeping).1
              change (e,Packet.changeRoot) ∈ (r.stateAt k (.inl i)).outbox at pending
              rw [empty] at pending
              exact List.not_mem_nil pending
            rw [effect]
            have keeps : ∀ s : State Port, s.phase ≠ .asleep →
                (wakeInput G i s).bestHop = s.bestHop := by
              intro s awake
              unfold wakeInput
              split
              · rfl
              · simp [wake,awake]
            rw [keeps _ awake]
            exact old
          | internal h x =>
            cases x
            have clear := part.2.2.2.2.1
            change (e,Packet.changeRoot) ∈ (r.stateAt k (.inl i)).outbox at pending
            rw [clear] at pending
            exact (List.not_mem_nil pending).elim
          | stop | receive =>
            obtain ⟨_,after⟩ := part
            rw [after]
            exact old
          | send q msg =>
            obtain ⟨_,_,_,_,after⟩ := part
            rw [after]
            exact old
  exact carries n prior le_rfl

/-- The local Report service that chooses the winning candidate at
the start of a ChangeRoot route. -/
def WinningParentReportAt (r : Path (Config Node Port) (Action Node Port))
    (i : Node) (j : Nat) : Prop :=
  ∃ p v t tail, r.events.get? j = some (.internal i (),t) ∧
    (r.stateAt j (.inl i)).inbox = (p,.report v) :: tail ∧
    (r.stateAt j (.inl i)).parent = some p ∧
    (r.stateAt j (.inl i)).phase ≠ .searching ∧
    improves (r.stateAt j (.inl i)).bestWeight v = true

/-- The causal route of each physical ChangeRoot, with actual
service heads and wire-occurrence matches at each hop. -/
inductive ChangeRootChain (G : Links Node Port) (r : Path (Config Node Port) (Action Node Port)) :
    Port → Nat → Prop
  | root {e n t j}
      (sent : r.events.get? n = some (.send e .changeRoot,t))
      (earlier : j < n)
      (started : WinningParentReportAt r (G.source e) j)
      (best : (r.stateAt j (.inl (G.source e))).bestHop = some e)
      (branch : (r.stateAt j (.inl (G.source e))).status e = .branch) :
      ChangeRootChain G r e n
  | relay {e n t j u p tail a d v w}
      (sent : r.events.get? n = some (.send e .changeRoot,t))
      (earlier : j < n)
      (serviced : r.events.get? j = some (.internal (G.source e) (),u))
      (head : (r.stateAt j (.inl (G.source e))).inbox = (p,.changeRoot) :: tail)
      (best : (r.stateAt j (.inl (G.source e))).bestHop = some e)
      (branch : (r.stateAt j (.inl (G.source e))).status e = .branch)
      (beforeDelivery : a < d) (beforeService : d < j)
      (reverseSend : r.events.get? a = some (.send (G.reverse p) .changeRoot,v))
      (delivery : r.events.get? d = some (.receive (G.reverse p) .changeRoot,w))
      (ordinal : WireOccurrenceMatch r (G.reverse p) a d)
      (ancestry : ChangeRootChain G r (G.reverse p) a) :
      ChangeRootChain G r e n

/-- Every physical ChangeRoot rests on an actual winning Report
service, via a finite chain of strictly earlier sends and services. -/
theorem sent_changeRoot_has_chain (run : r.IsExecution (network G)) {n e t}
    (sent : r.events.get? n = some (.send e .changeRoot,t)) :
    ChangeRootChain G r e n := by
  induction n using Nat.strong_induction_on generalizing e t with
  | ind n ih =>
    obtain ⟨j,before,u,p,m,tail,event,head,best,branch,trigger⟩ := sent_changeRoot_has_origin run sent
    rcases trigger with rfl | ⟨v,rfl,parent,ready,wins⟩
    · obtain ⟨d,deliveredBefore,labels,w,labeled,delivered⟩ :=
        inbox_head_occurrence_has_delivery G run head
      obtain ⟨a,sentBefore,v,reverseSend,ordinal⟩ := receive_has_wire_occurrence run delivered
      have ancestry := ih a (sentBefore.trans (deliveredBefore.trans before)) reverseSend
      exact .relay sent before event head best branch sentBefore deliveredBefore reverseSend delivered ordinal ancestry
    · exact .root sent before ⟨p,v,u,tail,event,head,parent,ready,wins⟩ best branch

omit [DecidableEq Node] in
theorem ChangeRootChain.has_winning_report {e n} (chain : ChangeRootChain G r e n) :
    ∃ i j, j < n ∧ WinningParentReportAt r i j := by
  induction chain with
  | root sent earlier started best branch => exact ⟨_,_,earlier,started⟩
  | relay sent earlier serviced head best branch beforeDelivery beforeService reverseSend delivery ordinal ancestry ih =>
    obtain ⟨i,j,prior,root⟩ := ih
    exact ⟨i,j,prior.trans (beforeDelivery.trans (beforeService.trans earlier)),root⟩

/-- The root comparison in a ChangeRoot route is with the exact
physical Report and the opposing endpoint's candidate at its send. -/
theorem WinningParentReportAt.has_physical_comparison
    (run : r.IsExecution (network G)) {i j} (winner : WinningParentReportAt r i j) :
    ∃ p value a d u v, a < d ∧ d < j ∧
      r.events.get? a = some (.send (G.reverse p) (.report value),u) ∧
      r.events.get? d = some (.receive (G.reverse p) (.report value),v) ∧
      candidateWeight (r.stateAt j (.inl i)).bestWeight <
        candidateWeight (r.stateAt a (.inl (G.target p))).bestWeight := by
  obtain ⟨p,value,t,tail,event,head,parent,ready,wins⟩ := winner
  obtain ⟨_,comparison⟩ := winning_parent_report_has_peer_snapshot run event head parent ready wins
  exact ⟨p,value,comparison⟩

/-- Each physical Connect is a wake selection or originates at an
actual winning parent Report, directly or through preceding ChangeRoot
messages. This records the decision's origin without assuming that the
saved best hops stayed in one fragment. -/
theorem sent_connect_has_wake_or_winning_report
    (run : r.IsExecution (network G)) {n e l t}
    (sent : r.events.get? n = some (.send e (.connect l),t)) :
    (∃ j < n, WakeConnect (G.incident (G.source e)) G.weight
      (r.stateAt j (.inl (G.source e))) e l) ∨
    (∃ i j, j < n ∧ WinningParentReportAt r i j) := by
  obtain ⟨j,before,a,t',event,absent,window⟩ := sent_connect_has_staging_snapshot run sent
  have post : r.stateAt (j+1) = t' := by simp only [Path.stateAt,event]
  have staged := post ▸ (window (j+1) (Nat.lt_succ_self j) before).1
  rcases actual_connect_generation run event absent staged with ⟨_,woke⟩ |
    ⟨p,msg,tail,rfl,head,cause⟩
  · exact Or.inl ⟨j,before,woke⟩
  · cases cause with
    | wakingConnect woke | wakingTest woke => exact Or.inl ⟨j,before,woke⟩
    | parentReport route parent ready wins =>
      exact Or.inr ⟨_,j,before,_,_,_,tail,event,head,parent,ready,wins⟩
    | changeRoot route =>
      obtain ⟨d,deliveredBefore,labels,w,labeled,delivered⟩ :=
        inbox_head_occurrence_has_delivery G run head
      obtain ⟨s,sentBefore,v,reverseSend,ordinal⟩ := receive_has_wire_occurrence run delivered
      obtain ⟨i,k,rootBefore,root⟩ := (sent_changeRoot_has_chain run reverseSend).has_winning_report
      exact Or.inr ⟨i,k,rootBefore.trans (sentBefore.trans (deliveredBefore.trans before)),root⟩


end DistributedAlgorithms.GHS.Protocol

