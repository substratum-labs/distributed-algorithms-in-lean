import DistributedAlgorithms.IOA.BoundedReordering

open DistributedAlgorithms.IOA.DataLink
open DistributedAlgorithms.IOA.DataLink.BoundedReordering

#print axioms QueryAdapter.Run.exists_fresh_witness
#print axioms QueryAdapter.Run.ordering
#print axioms QueryAdapter.Run.virtual_fairLoss
#print axioms QueryAdapter.Run.virtualWire_deliver
#print axioms Composed.Run.toAlternatingBit
#print axioms Composed.Run.queue_refinement
#print axioms Composed.Run.reliable_fifo

example : Fintype (Composed.WirePacket Bool) := inferInstance

namespace DuplicationControl

open QueryAdapter

/-- Extension of `QueryAdapter.Action` allowing a channel to duplicate an
in-flight response occurrence. -/
inductive DupAction (B : Type)
  | base (a : QueryAdapter.Action B)
  | duplicateResponse (r : ResponseOcc B)

inductive DupStep {B : Type} [DecidableEq B] (t : Nat) (s : QueryAdapter.State B) :
    DupAction B → QueryAdapter.State B → Prop
  | base {a s'} (h : QueryAdapter.Step t s a s') : DupStep t s (.base a) s'
  | duplicateResponse (r : ResponseOcc B) (hmem : r ∈ s.respWire) :
      DupStep t s (.duplicateResponse r) { s with respWire := r :: s.respWire }

structure DupRun (B : Type) [DecidableEq B] where
  state : Nat → QueryAdapter.State B
  action : Nat → DupAction B
  start : state 0 = QueryAdapter.State.empty
  step : ∀ t, DupStep t (state t) (action t) (state (t + 1))

private def r0 : ResponseOcc Bool := ⟨3, 0, 1, false⟩
private def r1 : ResponseOcc Bool := ⟨7, 4, 5, true⟩

private def dupAction : Nat → DupAction Bool
  | 0 => .base .sendQuery
  | 1 => .base (.virtualSend false)
  | 2 => .base (.receiveQuery ⟨0, ()⟩)
  | 3 => .base (.sendResponse r0)
  | 4 => .base .sendQuery
  | 5 => .base (.virtualSend true)
  | 6 => .base (.receiveQuery ⟨4, ()⟩)
  | 7 => .base (.sendResponse r1)
  | 8 => .base (.deliverResponse r1)
  | 9 => .base .sendQuery
  | 10 => .duplicateResponse r0
  | 11 => .base (.receiveResponse r0)
  | 12 => .base (.deliverResponse r0)
  | _ => .base .idle

private def replayState0 : QueryAdapter.State Bool :=
  QueryAdapter.State.empty

private def replayState1 : QueryAdapter.State Bool :=
  { QueryAdapter.State.empty with pending := 1, queryWire := [⟨0, ()⟩] }

private def replayState2 : QueryAdapter.State Bool :=
  { replayState1 with latest := some ⟨1, false⟩ }

private def replayState3 : QueryAdapter.State Bool :=
  { replayState2 with credits := [0], queryWire := [] }

private def replayState4 : QueryAdapter.State Bool :=
  { replayState3 with credits := [], respWire := [r0] }

private def replayState5 : QueryAdapter.State Bool :=
  { replayState4 with pending := 2, queryWire := [⟨4, ()⟩] }

private def replayState6 : QueryAdapter.State Bool :=
  { replayState5 with latest := some ⟨5, true⟩ }

private def replayState7 : QueryAdapter.State Bool :=
  { replayState6 with credits := [4], queryWire := [] }

private def replayState8 : QueryAdapter.State Bool :=
  { replayState7 with credits := [], respWire := [r0, r1] }

private def replayState9 : QueryAdapter.State Bool :=
  { replayState8 with pending := 1, old := 1, count := fun _ => 0, respWire := [r0] }

private def replayState10 : QueryAdapter.State Bool :=
  { replayState9 with pending := 2, queryWire := [⟨9, ()⟩] }

private def replayState11 : QueryAdapter.State Bool :=
  { replayState10 with respWire := [r0, r0] }

private def replayState12 : QueryAdapter.State Bool :=
  { replayState11 with
      pending := 1
      count := QueryAdapter.updateCount (fun _ => 0) false
      respWire := [r0] }

private def replayState13 : QueryAdapter.State Bool :=
  { replayState12 with pending := 0, old := 0, count := fun _ => 0, respWire := [] }

private def dupState : Nat → QueryAdapter.State Bool
  | 0 => replayState0
  | 1 => replayState1
  | 2 => replayState2
  | 3 => replayState3
  | 4 => replayState4
  | 5 => replayState5
  | 6 => replayState6
  | 7 => replayState7
  | 8 => replayState8
  | 9 => replayState9
  | 10 => replayState10
  | 11 => replayState11
  | 12 => replayState12
  | _ => replayState13

private theorem dupStep : ∀ t, DupStep t (dupState t) (dupAction t) (dupState (t + 1))
  | 0 => .base .sendQuery
  | 1 => .base (.virtualSend false)
  | 2 => .base (.receiveQuery ⟨0, ()⟩ (Remove.here [] []))
  | 3 => .base (.sendResponse 0 ⟨1, false⟩ (Remove.here [] []) rfl)
  | 4 => .base .sendQuery
  | 5 => .base (.virtualSend true)
  | 6 => .base (.receiveQuery ⟨4, ()⟩ (Remove.here [] []))
  | 7 => .base (.sendResponse 4 ⟨5, true⟩ (Remove.here [] []) rfl)
  | 8 => .base (.deliverResponse r1 (Remove.here [r0] []) (by decide))
  | 9 => .base .sendQuery
  | 10 => .duplicateResponse r0 List.mem_cons_self
  | 11 => .base (.receiveResponse r0 (Remove.here [] [r0]) (by decide))
  | 12 => .base (.deliverResponse r0 (Remove.here [] [])
      (by decide))
  | _ + 13 => .base .idle

private def dupRun : DupRun Bool where
  state := dupState
  action := dupAction
  start := rfl
  step := dupStep

/-- **Assumption-sensitive control**: if response duplication is allowed, a
single old response (`r0`, with `queryAt = 0 < 8` and `virtualAt = 1 < 5`) can
be duplicated to exceed `old = 1` after `true` (sent at `t = 5`) was delivered
at `t = 8`, delivering `false` at `t = 12` out of order even though `false` was
only ever virtually sent at `t = 1`. -/
theorem duplication_breaks_ordering :
    ∃ r : DupRun Bool,
      r.action 1 = .base (.virtualSend false) ∧
      r.action 5 = .base (.virtualSend true) ∧
      (∀ t, r.action t = .base (.virtualSend false) → t = 1) ∧
      r.action 8 = .base (.deliverResponse r1) ∧
      r.action 12 = .base (.deliverResponse r0) ∧
      (∀ t, 8 < t → t ≤ 12 → ∀ resp,
        (r.action t = .base (.receiveResponse resp) ∨
          r.action t = .base (.deliverResponse resp)) →
        resp.queryAt < 8 ∧ resp.virtualAt < 5) := by
  refine ⟨dupRun, rfl, rfl, ?_, rfl, rfl, ?_⟩
  · intro t ht
    match t with
    | 0 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | _ + 13 => cases ht
    | 1 => rfl
  · intro t hgt hle resp hact
    match t with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | _ + 13 => omega
    | 9 => rcases hact with h | h <;> cases h
    | 10 => rcases hact with h | h <;> cases h
    | 11 =>
        rcases hact with h | h
        · cases h; exact ⟨by decide, by decide⟩
        · cases h
    | 12 =>
        rcases hact with h | h
        · cases h
        · cases h; exact ⟨by decide, by decide⟩

end DuplicationControl

#print axioms DuplicationControl.duplication_breaks_ordering

private def stalledState : Nat → Composed.State Bool
  | 0 => Composed.State.empty
  | _ + 1 => { Composed.State.empty with inputs := [true] }

private def stalledAction : Nat → Composed.Action Bool
  | 0 => .submit true
  | _ + 1 => .idle

private def stalledRun : Composed.Run Bool where
  state := stalledState
  action := stalledAction
  start := rfl
  step
    | 0 => .submit true
    | _ + 1 => .idle

/-- A legal run may idle after a submission. In the absence of fairness it
never delivers, even though the universal FIFO prefix proof applies. -/
example : ¬ ReliableFIFO (fun t => (stalledRun.state t).inputs)
    (fun t => (stalledRun.state t).outputs) := by
  intro reliable
  obtain ⟨t, _, delivered⟩ := reliable.progress 1 0 (by decide)
  cases t <;> cases delivered
