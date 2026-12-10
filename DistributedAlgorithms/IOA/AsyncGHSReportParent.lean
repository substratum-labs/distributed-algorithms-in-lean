import DistributedAlgorithms.IOA.AsyncGHSInitiateMark
import DistributedAlgorithms.IOA.Invariants

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type}

/-- A staged Report goes along the sender's current parent direction. -/
def ReportToParent (s : State Port) : Prop :=
  ∀ e v, (e, Packet.report v) ∈ s.outbox → s.parent = some e

private theorem emit_report_parent {s : State Port} {p : Port} {packet : Packet}
    (old : ReportToParent s) (source : ∀ v, packet = .report v → s.parent = some p) :
    ReportToParent (emit s p packet) := by
  intro e v queued
  rcases List.mem_append.mp queued with prior | fresh
  · exact old e v prior
  · obtain ⟨rfl, eq⟩ := Prod.mk.inj (List.mem_singleton.mp fresh)
    exact source v eq.symm

private theorem relay_report_parent {s : State Port} (old : ReportToParent s) :
    ReportToParent (relayReport s) := by
  unfold relayReport
  split
  · split
    · exact old
    · rename_i p parent
      exact emit_report_parent old (fun _ _ => parent)
  · exact old

private theorem probe_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    (old : ReportToParent s) : ReportToParent (probe ports w s) := by
  unfold probe
  split
  · exact relay_report_parent old
  · exact emit_report_parent old (by simp)

private theorem update_report_parent {s : State Port} {p : Port} {v : Option Nat}
    (old : ReportToParent s) : ReportToParent (updateBest s p v) := by
  unfold updateBest
  split <;> exact old

variable [DecidableEq Port]

private theorem wake_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    (old : ReportToParent s) : ReportToParent (wake ports w s) := by
  unfold wake
  split
  · split
    · exact old
    · exact emit_report_parent old (by simp)
  · exact old

private theorem reject_report_parent {s : State Port} {p : Port}
    (old : ReportToParent s) : ReportToParent (rejectBasic s p) := by
  unfold rejectBasic
  split <;> exact old

private theorem follow_report_parent {s : State Port} (old : ReportToParent s) :
    ReportToParent (followBest s) := by
  unfold followBest
  split
  · exact old
  · split <;> exact emit_report_parent old (by simp)

private theorem connect_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} (old : ReportToParent s) : ReportToParent (receiveConnect ports w s p l) := by
  have awake : ReportToParent (wake ports w s) := wake_report_parent old
  unfold receiveConnect
  dsimp only
  split
  · split
    · exact awake
    · split <;> exact emit_report_parent awake (by simp)
  · split
    · exact awake
    · exact emit_report_parent awake (by simp)

private theorem initiate_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l f : Nat} {m : Mode} (empty : s.outbox = []) :
    ReportToParent (receiveInitiate ports w s p l f m) := by
  have forwarded {e : Port} {v : Option Nat} {children : List Port}
      (mem : (e, Packet.report v) ∈
        s.outbox ++ children.map (fun d => (d, Packet.initiate l f m))) : False := by
    rw [empty,List.nil_append] at mem
    obtain ⟨_, _, eq⟩ := List.mem_map.mp mem
    cases congrArg Prod.snd eq
  unfold receiveInitiate
  dsimp only
  split
  · exact probe_report_parent (fun _ _ mem => (forwarded mem).elim)
  · exact fun _ _ mem => (forwarded mem).elim

private theorem test_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} {l : Nat} {f : Option Nat} (old : ReportToParent s) :
    ReportToParent (receiveTest ports w s p l f) := by
  have awake : ReportToParent (wake ports w s) := wake_report_parent old
  unfold receiveTest
  dsimp only
  split
  · exact awake
  · split
    · exact emit_report_parent awake (by simp)
    · split
      · exact probe_report_parent (reject_report_parent awake)
      · exact emit_report_parent (reject_report_parent awake) (by simp)

private theorem receive_report_parent {s : State Port} {p : Port} {v : Option Nat}
    (old : ReportToParent s) : ReportToParent (receiveReport s p v) := by
  unfold receiveReport
  split
  · exact relay_report_parent (update_report_parent (s := {s with reportsDue := s.reportsDue - 1}) old)
  · split
    · exact old
    · split
      · exact follow_report_parent old
      · split <;> exact old

private theorem dispatch_report_parent {ports : List Port} {w : Port → Nat} {s : State Port}
    {p : Port} (m : Packet) (empty : s.outbox = []) :
    ReportToParent (dispatch ports w s p m) := by
  have old : ReportToParent s := by simp [ReportToParent,empty]
  cases m with
  | connect => exact connect_report_parent old
  | initiate => exact initiate_report_parent empty
  | test => exact test_report_parent old
  | accept => exact relay_report_parent (update_report_parent (s := {s with testing := none}) old)
  | reject => exact probe_report_parent (reject_report_parent old)
  | report => exact receive_report_parent old
  | changeRoot => exact follow_report_parent old

variable {G : Links Node Port}

private theorem local_report_parent {s t : State Port} {i : Node} {a : Action Node Port}
    (step : localStep G i s a t) (old : ReportToParent s) : ReportToParent t := by
  cases a with
  | respond _ x => exact x.elim
  | invoke j x =>
    cases x
    obtain ⟨_,rfl⟩ := step
    unfold wakeInput
    split
    · exact old
    · exact wake_report_parent old
  | stop | receive =>
    obtain ⟨_,rfl⟩ := step
    exact old
  | send =>
    obtain ⟨_,_,_,front,rfl⟩ := step
    exact fun e v mem => old e v (front ▸ List.mem_cons_of_mem _ mem)
  | internal j x =>
    cases x
    obtain ⟨_,_,_,_,empty,rfl⟩ := step
    cases head : s.inbox with
    | nil => simpa only [handle,head] using old
    | cons entry tail =>
      obtain ⟨p,m⟩ := entry
      simp only [handle,head]
      exact dispatch_report_parent m empty

variable [DecidableEq Node] {r : Path (Config Node Port) (Action Node Port)}

theorem report_to_parent_invariant :
    (network G).IsInvariant (fun s => ∀ i, ReportToParent (s (.inl i))) := by
  apply Automaton.isInvariant_of_step
  · intro s init i
    have initialized : s (.inl i) = initial := init (.inl i)
    simp [initialized,ReportToParent,initial]
  · intro s a t _ old step i
    have part : Participates (process G i) (s (.inl i)) a (t (.inl i)) := step.2 (.inl i)
    unfold Participates at part
    split at part
    · rw [part]
      exact old i
    · exact local_report_parent part (old i)

theorem sent_report_uses_parent (run : r.IsExecution (network G))
    {n e v t} (sent : r.events.get? n = some (.send e (.report v),t)) :
    (r.stateAt n (.inl (G.source e))).parent = some e :=
  report_to_parent_invariant.stateAt run n _ e v (sent_packet_in_outbox run sent)

/-- At the receiver an actual buffered Report has a non-Basic local port.
Its earlier physical send used the sender's parent port. -/
theorem inbox_report_uses_nonbasic_port (run : r.IsExecution (network G))
    {n i p v} (mem : (p,Packet.report v) ∈ (r.stateAt n (.inl i)).inbox) :
    (r.stateAt n (.inl i)).status p ≠ .basic := by
  obtain ⟨owner, k, before, u, received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨j, earlier, t, sent, _⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  have marked := (parent_port_has_remote_nonbasic run j (sent_report_uses_parent run sent)).2
  rw [G.target_reverse, G.reverse_reverse, owner] at marked
  exact nonbasic_persists run.2 (earlier.trans before).le marked

/-- A buffered Report on Rejected can only have returned along a parent
edge set by an earlier Initiate announcement from a Rejected port. -/
theorem inbox_rejected_report_has_earlier_rejected_announcement (run : r.IsExecution (network G))
    {n i p v} (mem : (p,Packet.report v) ∈ (r.stateAt n (.inl i)).inbox)
    (rejected : (r.stateAt n (.inl i)).status p = .rejected) :
    ∃ j < n, ∃ u k tail, r.events.get? j = some (.internal i (),u) ∧
      (r.stateAt j (.inl i)).inbox = (p,.connect k) :: tail ∧
      let woken := wake (G.incident i) G.weight {r.stateAt j (.inl i) with inbox := tail}
      woken.level ≤ k ∧ woken.status p = .rejected := by
  obtain ⟨owner,d,prior,t,received⟩ := inbox_packet_has_receive run n mem
  obtain ⟨k,early,u,sent,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r (G.reverse p) run received
  obtain ⟨installed,earlier,_,l,f,m,_,_,head⟩ :=
    parent_port_has_earlier_initiate run k (sent_report_uses_parent run sent)
  obtain ⟨_,a,deliveredEarlier,b,delivered⟩ := inbox_packet_has_receive run installed
    (head ▸ List.mem_cons_self ..)
  obtain ⟨sendAt,sendEarlier,c,initiative,_⟩ :=
    PointToPoint.network_receive_has_earlier_send (endpoints G) r
      (G.reverse (G.reverse p)) run delivered
  rw [G.reverse_reverse] at initiative
  have sendBefore : sendAt < n := sendEarlier.trans (deliveredEarlier.trans
    (earlier.trans (early.trans prior)))
  have rejectedAtSource : (r.stateAt n (.inl (G.source p))).status p = .rejected := by
    rw [owner]
    exact rejected
  obtain ⟨j,previous,z,k',tail,service,atHead,guards⟩ :=
    initiate_on_port_later_rejected_has_announcement run initiative sendBefore.le rejectedAtSource
  rw [owner] at service atHead guards
  exact ⟨j,previous.trans sendBefore,z,k',tail,service,atHead,guards⟩



end DistributedAlgorithms.GHS.Protocol

