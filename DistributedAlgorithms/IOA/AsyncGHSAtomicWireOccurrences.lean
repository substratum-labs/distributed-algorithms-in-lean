import DistributedAlgorithms.IOA.AsyncGHSAtomicSearchParticipation

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- New entries on a wire in an atomic event. Wake may emit its initial
Connect. Local dispatch contributes its batch on the owner's wires. -/
def atomicPostsAt (G : Links Node Port) (q : AtomicHandlerPath Node Port) (p : Port) (j : Nat) :
    List Packet :=
  match q.events.get? j with
  | some (.invoke i _,_) =>
    if G.source p = i then
      portPayloads p (wakeInput G i ((q.stateAt j).localState i)).outbox else []
  | _ => portPayloads p (atomicHandlerBatch G q (G.source p) j)

def atomicReceiptsAt (q : AtomicHandlerPath Node Port) (p : Port) (j : Nat) : List Packet :=
  match q.events.get? j with
  | some (.receive e m,_) => if e = p then [m] else []
  | _ => []

def atomicPostedBefore (G : Links Node Port) (q : AtomicHandlerPath Node Port) (p : Port) :
    Nat → List Packet
  | 0 => []
  | j+1 => atomicPostedBefore G q p j ++ atomicPostsAt G q p j

def atomicReceivedBefore (q : AtomicHandlerPath Node Port) (p : Port) : Nat → List Packet
  | 0 => []
  | j+1 => atomicReceivedBefore q p j ++ atomicReceiptsAt q p j

private theorem atomic_wire_step
    {q : AtomicHandlerPath Node Port} (legal : q.Legal (atomicHandlerNetwork G)) (p : Port) (j : Nat) :
    (q.stateAt j).wire p ++ atomicPostsAt G q p j =
      atomicReceiptsAt q p j ++ (q.stateAt (j+1)).wire p := by
  cases event : q.events.get? j with
  | none => simp [Path.stateAt,event,atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,portPayloads]
  | some pair =>
    obtain ⟨a,t⟩ := pair
    have after : q.stateAt (j+1) = t := by simp only [Path.stateAt,event]
    have step := legal j a t event
    rw [after]
    cases a with
    | send | respond => exact step.elim
    | invoke i x =>
      cases x
      have wire : t.wire p = (q.stateAt j).wire p ++ if G.source p = i then
          portPayloads p (wakeInput G i ((q.stateAt j).localState i)).outbox else [] :=
        congrArg (fun s : AtomicHandlerState Node Port => s.wire p) step
      simp [atomicPostsAt,atomicReceiptsAt,event,wire]
    | stop i =>
      have wire : t.wire p = (q.stateAt j).wire p :=
        by
          have output : t = ⟨Function.update (q.stateAt j).localState i
            {((q.stateAt j).localState i) with stopped := true}, (q.stateAt j).wire⟩ := step
          rw [output]
      simp [atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,portPayloads,event,wire]
    | receive e m =>
      obtain ⟨tail,head,step⟩ := step
      have wire : t.wire = Function.update (q.stateAt j).wire e tail :=
        congrArg AtomicHandlerState.wire step
      by_cases same : e = p
      · subst e
        simp [atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,portPayloads,event,wire,head]
      · simp [atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,portPayloads,event,wire,same,Ne.symm same]
    | internal i x =>
      cases x
      have wire : t.wire p = (q.stateAt j).wire p ++ if G.source p = i then
          portPayloads p (handle (G.incident i) G.weight ((q.stateAt j).localState i)).outbox else [] :=
        congrArg (fun s : AtomicHandlerState Node Port => s.wire p) step.2.2.2
      by_cases same : G.source p = i
      · subst i
        simp [atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,event,wire]
      · simp [atomicPostsAt,atomicReceiptsAt,atomicHandlerBatch,portPayloads,event,wire,same,Ne.symm same]

/-- The full posted sequence is the delivered sequence followed by
the current wire tail. This applies to an atomic execution regardless
of how many handlers posted the same payload. -/
theorem atomic_wire_prefix_balance {q : AtomicHandlerPath Node Port}
    (run : q.IsExecution (atomicHandlerNetwork G)) (p : Port) (n : Nat) :
    atomicPostedBefore G q p n = atomicReceivedBefore q p n ++ (q.stateAt n).wire p := by
  induction n with
  | zero =>
    have init : q.start = ⟨fun _ => initial, fun _ => []⟩ := run.1
    simp [atomicPostedBefore,atomicReceivedBefore,Path.stateAt,init]
  | succ n ih =>
    rw [atomicPostedBefore,atomicReceivedBefore,ih,List.append_assoc,List.append_assoc,
      atomic_wire_step run.2]

private theorem posted_length_mono (q : AtomicHandlerPath Node Port) (p : Port)
    {a b : Nat} (ordered : a ≤ b) :
    (atomicPostedBefore G q p a).length ≤ (atomicPostedBefore G q p b).length := by
  induction ordered with
  | refl => rfl
  | @step n _ ih =>
    exact ih.trans (by simp [atomicPostedBefore])

/-- The exact ordinal of a packet names one event and one offset in
its batch, even in a prefix with repeated identical payloads. -/
private theorem posted_index_locates_event (q : AtomicHandlerPath Node Port) (p : Port)
    (n k : Nat) (m : Packet) (found : (atomicPostedBefore G q p n)[k]? = some m) :
    ∃ j < n, ∃ offset, offset < (atomicPostsAt G q p j).length ∧
      (atomicPostsAt G q p j)[offset]? = some m ∧
      k = (atomicPostedBefore G q p j).length + offset := by
  induction n with
  | zero => simp [atomicPostedBefore] at found
  | succ n ih =>
    rw [atomicPostedBefore] at found
    by_cases earlier : k < (atomicPostedBefore G q p n).length
    · rw [List.getElem?_append_left earlier] at found
      obtain ⟨j,jn,offset,within,has,eq⟩ := ih found
      exact ⟨j,jn.trans (Nat.lt_succ_self n),offset,within,has,eq⟩
    · have inside := Nat.le_of_not_gt earlier
      rw [List.getElem?_append_right inside] at found
      have within : k - (atomicPostedBefore G q p n).length < (atomicPostsAt G q p n).length :=
        List.getElem?_eq_some_iff.mp found |>.1
      exact ⟨n,Nat.lt_succ_self n,_,within,found,(Nat.add_sub_of_le inside).symm⟩

private theorem postal_origin_unique (q : AtomicHandlerPath Node Port) (p : Port)
    {j j' k k'} (inside : k < (atomicPostsAt G q p j).length)
    (inside' : k' < (atomicPostsAt G q p j').length)
    (same : (atomicPostedBefore G q p j).length + k = (atomicPostedBefore G q p j').length + k') :
    j = j' ∧ k = k' := by
  have strictlyOrdered {a b i} (before : a < b) (valid : i < (atomicPostsAt G q p a).length) :
      (atomicPostedBefore G q p a).length + i < (atomicPostedBefore G q p b).length := by
    have later := posted_length_mono (G := G) q p before
    rw [atomicPostedBefore,List.length_append] at later
    omega
  rcases lt_trichotomy j j' with prior | equal | later
  · have incompatible := strictlyOrdered prior inside
    omega
  · subst j'
    exact ⟨rfl, Nat.add_left_cancel same⟩
  · have incompatible := strictlyOrdered later inside'
    omega

/-- Each atomic receipt has one exact posting event and position.
The ordinal counts prior receipts on that wire independently of
packet equality. -/
theorem atomic_receive_has_unique_post
    {q : AtomicHandlerPath Node Port} (run : q.IsExecution (atomicHandlerNetwork G))
    {n p m t} (receipt : q.events.get? n = some (.receive p m,t)) :
    ∃ j < n, ∃ offset, offset < (atomicPostsAt G q p j).length ∧
      (atomicPostsAt G q p j)[offset]? = some m ∧
      (atomicReceivedBefore q p n).length = (atomicPostedBefore G q p j).length + offset ∧
      ∀ j' offset', offset' < (atomicPostsAt G q p j').length →
        (atomicReceivedBefore q p n).length = (atomicPostedBefore G q p j').length + offset' →
          j = j' ∧ offset = offset' := by
  obtain ⟨tail,head,_⟩ := run.2 n _ _ receipt
  have atIndex : (atomicPostedBefore G q p n)[(atomicReceivedBefore q p n).length]? = some m := by
    rw [atomic_wire_prefix_balance run p n,head,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  obtain ⟨j,jn,offset,valid,payload,eq⟩ :=
    posted_index_locates_event q p n _ _ atIndex
  refine ⟨j,jn,offset,valid,payload,eq,?_⟩
  intro j' offset' valid' eq'
  exact postal_origin_unique q p valid valid' (eq.symm.trans eq')

omit [DecidableEq Node] in
private theorem wake_cannot_post_report (i : Node) (s : State Port) (p : Port)
    (empty : s.outbox = []) (value : Option Nat) :
    Packet.report value ∉ portPayloads p (wakeInput G i s).outbox := by
  by_cases stopped : s.stopped = true
  · simp [wakeInput,stopped,empty,portPayloads]
  · by_cases asleep : s.phase = .asleep
    · cases leastPort : least G.weight (G.incident i) with
      | none => simp [wakeInput,stopped,wake,asleep,leastPort,empty,portPayloads]
      | some e =>
        by_cases same : e = p <;>
          simp [wakeInput,stopped,wake,asleep,leastPort,emit,select,empty,portPayloads,same]
    · simp [wakeInput,stopped,wake,asleep,empty,portPayloads]

/-- A delivered Report has an exact producing event and posting offset.
The same event leaves the sender settled with no pending child report
or live probe, and emits the stored value to its parent. -/
theorem atomic_report_receipt_has_ready_producer
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {n p value t}
    (receipt : (projectAtomic G r).events.get? n = some (.receive p (.report value),t)) :
    let q := projectAtomic G r
    ∃ j < n, ∃ offset, ∃ u,
      q.events.get? j = some (.internal (G.source p) (),u) ∧
      offset < (atomicPostsAt G q p j).length ∧
      (atomicPostsAt G q p j)[offset]? = some (.report value) ∧
      (atomicReceivedBefore q p n).length = (atomicPostedBefore G q p j).length + offset ∧
      let after := (q.stateAt (j+1)).localState (G.source p)
      after.phase = .settled ∧ after.reportsDue = 0 ∧ after.testing = none ∧
        after.bestWeight = value ∧ after.parent = some p := by
  let q := projectAtomic G r
  have atomicRun := atomic_handler_execution run
  obtain ⟨j,earlier,offset,within,posted,ordinal,_⟩ :=
    atomic_receive_has_unique_post atomicRun.1 receipt
  have inBatch : Packet.report value ∈ atomicPostsAt G q p j :=
    List.mem_of_getElem? posted
  cases event : q.events.get? j with
  | none => simp [atomicPostsAt,atomicHandlerBatch,portPayloads,event] at inBatch
  | some pair =>
    obtain ⟨a,u⟩ := pair
    cases a with
    | invoke i input =>
      cases input
      obtain ⟨k,_,_,_,index,_⟩ :=
        (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
      have state := atomicRun.2 k
      rw [index] at state
      have empty : ((q.stateAt j).localState i).outbox = [] := by rw [state]; rfl
      by_cases same : G.source p = i
      · have existsReport : Packet.report value ∈
            portPayloads p (wakeInput G i ((q.stateAt j).localState i)).outbox := by
          simpa [atomicPostsAt,event,same] using inBatch
        exact (wake_cannot_post_report i _ p empty value existsReport).elim
      · simp [atomicPostsAt,event,same] at inBatch
    | stop | receive | send | respond =>
      simp [atomicPostsAt,atomicHandlerBatch,portPayloads,event] at inBatch
    | internal i input =>
      cases input
      by_cases owner : G.source p = i
      · subst i
        have filtered : Packet.report value ∈
            portPayloads p (atomicHandlerBatch G q (G.source p) j) := by
          simpa only [atomicPostsAt,event] using inBatch
        obtain ⟨⟨e,m⟩,member,payloadEq⟩ := List.mem_filterMap.mp filtered
        by_cases same : e = p
        · subst e
          have packet : m = .report value := by simpa using payloadEq
          subst m
          obtain ⟨phase,zero,probe,minimum,parent,_⟩ :=
            atomic_emitted_report_has_ready_snapshot run event member
          exact ⟨j,earlier,offset,u,event,within,posted,ordinal,phase,zero,probe,minimum,parent⟩
        · simp [same] at payloadEq
      · simp [atomicPostsAt,atomicHandlerBatch,portPayloads,event,Ne.symm owner] at inBatch


end DistributedAlgorithms.GHS.Protocol

