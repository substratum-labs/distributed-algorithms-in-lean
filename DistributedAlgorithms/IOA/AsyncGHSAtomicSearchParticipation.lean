import DistributedAlgorithms.IOA.AsyncGHSAtomicSearchAccounting

namespace DistributedAlgorithms.GHS.Protocol

open IOA

variable {Node Port : Type} [DecidableEq Node] [DecidableEq Port]
variable {G : Links Node Port}

/-- Recover the local response and its ordered batch from a serviced
atomic input. The response is computed from the actual queue head. -/
theorem atomic_service_local_effect
    {q : AtomicHandlerPath Node Port} (legal : q.Legal (atomicHandlerNetwork G))
    {j i p t m tail} (event : q.events.get? j = some (.internal i (),t))
    (head : ((q.stateAt j).localState i).inbox = (p,m) :: tail) :
    let result := dispatch (G.incident i) G.weight
      {(q.stateAt j).localState i with inbox := tail} p m
    ((q.stateAt (j+1)).localState i) = {result with outbox := []} ∧
      atomicHandlerBatch G q i j = result.outbox := by
  have step := legal j _ t event
  let before := (q.stateAt j).localState i
  let after := handle (G.incident i) G.weight before
  have localEffect : t.localState i = {after with outbox := []} := by
    have output : t = ⟨Function.update (q.stateAt j).localState i {after with outbox := []},
      fun p => (q.stateAt j).wire p ++ if G.source p = i then portPayloads p after.outbox else []⟩ :=
      step.2.2.2
    rw [output]
    exact Function.update_self i _ _
  change before.inbox = _ at head
  have expected : after = dispatch (G.incident i) G.weight {before with inbox := tail} p m := by
    simp [after,handle,head]
  constructor
  · rw [Path.stateAt, event]
    exact localEffect.trans (congrArg (fun s : State Port => {s with outbox := []}) expected)
  · simp only [atomicHandlerBatch,event]
    exact congrArg State.outbox expected

/-- The branch children other than the input are precisely the ports
visited by an installation's broadcast. -/
def installationChildren (G : Links Node Port) (s : State Port) (i : Node) (p : Port) :
    List Port :=
  (G.incident i).filter (fun e => e != p && s.status e == .branch)

omit [DecidableEq Node] [DecidableEq Port] in
private theorem probe_extends_batch
    (ports : List Port) (w : Port → Nat) (s : State Port) :
    let next := probe ports w s
    next.reportsDue = s.reportsDue ∧ next.parent = s.parent ∧
      next.level = s.level ∧ next.core = s.core ∧
      ∃ suffix, next.outbox = s.outbox ++ suffix ∧
        (suffix = [] ∨ (∃ p, suffix = [(p,.test s.level s.core)]) ∨
          ∃ p, suffix = [(p,.report s.bestWeight)]) := by
  unfold probe
  split
  · unfold relayReport
    split
    · split
      · exact ⟨rfl,rfl,rfl,rfl,[],by simp,Or.inl rfl⟩
      · exact ⟨rfl,rfl,rfl,rfl,_,rfl,Or.inr (Or.inr ⟨_,rfl⟩)⟩
    · exact ⟨rfl,rfl,rfl,rfl,[],by simp,Or.inl rfl⟩
  · exact ⟨rfl,rfl,rfl,rfl,_,rfl,Or.inr (Or.inl ⟨_,rfl⟩)⟩

/-- Starting a search posts a same-level request to each actual
child, adds exactly those obligations, then optionally posts one
Test or Report. Child ports are distinct and exclude the new parent. -/
theorem atomic_search_installation_broadcasts_to_exact_children
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i p l core tail t}
    (event : (projectAtomic G r).events.get? j = some (.internal i (),t))
    (head : (((projectAtomic G r).stateAt j).localState i).inbox =
      (p,.initiate l core .searching) :: tail) :
    let q := projectAtomic G r
    let before := (q.stateAt j).localState i
    let after := (q.stateAt (j+1)).localState i
    let children := installationChildren G before i p
    after.parent = some p ∧ after.level = l ∧ after.core = some core ∧
      after.reportsDue = before.reportsDue + children.length ∧
      children.Nodup ∧ p ∉ children ∧
      (∀ e, e ∈ children ↔ e ≠ p ∧ e ∈ G.incident i ∧ before.status e = .branch) ∧
      ∃ suffix, atomicHandlerBatch G q i j =
          children.map (fun e => (e,.initiate l core .searching)) ++ suffix ∧
        (suffix = [] ∨ (∃ e, suffix = [(e,.test l (some core))]) ∨
          ∃ e, suffix = [(e,.report none)]) := by
  let q := projectAtomic G r
  let before := (q.stateAt j).localState i
  let children := installationChildren G before i p
  obtain ⟨post,batch⟩ := atomic_service_local_effect (atomic_handler_execution run).1.2 event head
  obtain ⟨n,_,_,_,index,_⟩ :=
    (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
  have state := (atomic_handler_execution run).2 n
  rw [index] at state
  have emptied : before.outbox = [] := by
    change ((q.stateAt j).localState i).outbox = []
    rw [state]
    rfl
  let next : State Port :=
    {before with
      inbox := tail
      level := l
      core := some core
      phase := .searching
      parent := some p
      bestHop := none
      bestWeight := none
      reportsDue := before.reportsDue + children.length
      outbox := children.map (fun e => (e,.initiate l core .searching))}
  have dispatchEq :
      dispatch (G.incident i) G.weight {before with inbox := tail} p (.initiate l core .searching) =
        probe (G.incident i) G.weight next := by
    simp [dispatch,receiveInitiate,next,children,installationChildren,emptied]
  rw [dispatchEq] at post batch
  obtain ⟨due,parent,level,name,suffix,queued,shape⟩ := probe_extends_batch (G.incident i) G.weight next
  change ((q.stateAt (j+1)).localState i).parent = some p ∧
    ((q.stateAt (j+1)).localState i).level = l ∧ ((q.stateAt (j+1)).localState i).core = some core ∧
    ((q.stateAt (j+1)).localState i).reportsDue = before.reportsDue + children.length ∧
    children.Nodup ∧ p ∉ children ∧
    (∀ e, e ∈ children ↔ e ≠ p ∧ e ∈ G.incident i ∧ before.status e = .branch) ∧
    ∃ suffix, atomicHandlerBatch G q i j =
        children.map (fun e => (e,.initiate l core .searching)) ++ suffix ∧
      (suffix = [] ∨ (∃ e, suffix = [(e,.test l (some core))]) ∨ ∃ e, suffix = [(e,.report none)])
  rw [post]
  refine ⟨parent,level,name,due,(G.incident_nodup i).filter _,?_,?_,suffix,batch.trans queued,shape⟩
  · simp [children,installationChildren]
  · intro e
    simp [children,installationChildren, and_left_comm]

/-- A settled installation propagates settled state to the same
branch children and adds no child obligation. Existing obligations
and the live probe are inherited. -/
theorem atomic_settled_installation_preserves_existing_obligations
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i p l core tail t}
    (event : (projectAtomic G r).events.get? j = some (.internal i (),t))
    (head : (((projectAtomic G r).stateAt j).localState i).inbox =
      (p,.initiate l core .settled) :: tail) :
    let q := projectAtomic G r
    let before := (q.stateAt j).localState i
    let after := (q.stateAt (j+1)).localState i
    after.phase = .settled ∧ after.parent = some p ∧ after.level = l ∧ after.core = some core ∧
      after.testing = before.testing ∧ after.reportsDue = before.reportsDue ∧
      atomicHandlerBatch G q i j = (installationChildren G before i p).map
        (fun e => (e,.initiate l core .settled)) := by
  let q := projectAtomic G r
  obtain ⟨post,batch⟩ := atomic_service_local_effect (atomic_handler_execution run).1.2 event head
  obtain ⟨n,_,_,_,index,_⟩ :=
    (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
  have state := (atomic_handler_execution run).2 n
  rw [index] at state
  have empty : ((q.stateAt j).localState i).outbox = [] := by rw [state]; rfl
  change ((q.stateAt (j+1)).localState i).phase = .settled ∧ _
  rw [post,batch]
  simpa [dispatch,receiveInitiate,installationChildren] using empty

/-- An actual Report in a response batch marks local completion at
that handler. Its value is the stored `bestWeight` and it goes to the
current parent, with no outstanding child reports or probe. -/
theorem atomic_emitted_report_has_ready_snapshot
    {r : Path (Config Node Port) (Action Node Port)}
    (run : r.IsExecution (network G)) {j i e v t}
    (event : (projectAtomic G r).events.get? j = some (.internal i (),t))
    (emitted : (e,Packet.report v) ∈ atomicHandlerBatch G (projectAtomic G r) i j) :
    let after := ((projectAtomic G r).stateAt (j+1)).localState i
    after.phase = .settled ∧ after.reportsDue = 0 ∧ after.testing = none ∧
      after.bestWeight = v ∧ after.parent = some e ∧ G.source e = i := by
  obtain ⟨n,u,handled,_,index,post⟩ :=
    (r.project_event_iff (atomicHandlerNetwork G) (atomicHandlerView G) _ _ _).1 event
  have batch := atomic_batch_matches_handler_outbox run handled
  rw [index] at batch
  rw [batch] at emitted
  have afterConcrete : r.stateAt (n+1) = u := by simp only [Path.stateAt,handled]
  have emitted' : (e,Packet.report v) ∈ (r.stateAt (n+1) (.inl i)).outbox := by
    rw [afterConcrete]
    exact emitted
  obtain ⟨value,zero,probe,phase⟩ := report_snapshot_invariant.stateAt run (n+1) i e v emitted'
  have parent := report_to_parent_invariant.stateAt run (n+1) i e v emitted'
  have owner := outbox_packet_at_source run emitted'
  rw [afterConcrete] at value zero probe phase parent
  have afterAtomic : (projectAtomic G r).stateAt (j+1) = atomicHandlerView G u := by
    rw [Path.stateAt,event,← post]
  change (((projectAtomic G r).stateAt (j+1)).localState i).phase = .settled ∧ _
  rw [afterAtomic]
  exact ⟨phase,zero,probe,value,parent,owner⟩


end DistributedAlgorithms.GHS.Protocol

