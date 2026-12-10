import DistributedAlgorithms.IOA.AsyncGHSNetwork
import DistributedAlgorithms.IOA.FairExtension

namespace DistributedAlgorithms.GHS.Protocol.StaleBestExample

open IOA

abbrev Node := Fin 4
abbrev Port := Fin 8
abbrev Snapshot := Config Node Port

def source (e : Port) : Node := ([0,1,2,3,1,2,0,3] : List Node).get e
def target (e : Port) : Node := ([1,0,3,2,2,1,3,0] : List Node).get e
def reverse (e : Port) : Port := ([1,0,3,2,5,4,7,6] : List Port).get e
def weight (e : Port) : Nat := e.val / 2 + 1
private def incident (i : Node) : List Port := (List.finRange 8).filter fun e => source e == i

def links : Links Node Port where
  source := source
  target := target
  reverse := reverse
  source_reverse := by decide
  target_reverse := by decide
  reverse_reverse := by decide
  weight := weight
  weight_reverse := by decide
  incident := incident
  incident_exact := by decide
  incident_nodup := by decide

private def start : Snapshot
  | .inl _ => initial
  | .inr _ => []

private def setNode (s : Snapshot) (i : Node) (value : State Port) : Snapshot
  | .inl j => if i = j then value else s (.inl j)
  | .inr p => s (.inr p)

private def setWire (s : Snapshot) (p : Port) (value : List Packet) : Snapshot
  | .inl j => s (.inl j)
  | .inr q => if p = q then value else s (.inr q)

private inductive Pick where
  | wake (i : Node)
  | handle (i : Node)
  | send (i : Node)
  | deliver (p : Port)

private def step (s : Snapshot) : Pick → Option (Action Node Port × Snapshot)
  | .wake i => some (.invoke i (), setNode s i (wakeInput links i (s (.inl i))))
  | .handle i =>
    let localState := s (.inl i)
    if localState.stopped = false ∧ localState.phase ≠ .halted ∧ localState.inbox ≠ [] ∧ localState.outbox = [] then
      some (.internal i (), setNode s i (handle (incident i) weight localState))
    else none
  | .send i =>
    let localState := s (.inl i)
    match localState.outbox with
    | [] => none
    | (e,m) :: tail =>
      if source e = i ∧ localState.stopped = false then
        some (.send e m, setWire (setNode s i {localState with outbox := tail}) e (List.append (s (.inr e)) [m]))
      else none
  | .deliver e =>
    match s (.inr e) with
    | [] => none
    | msg :: tail =>
      let i := target e
      let localState := s (.inl i)
      some (.receive e msg, setWire (setNode s i {localState with inbox := localState.inbox ++ [(reverse e,msg)]}) e tail)


private theorem replay_step_legal {s : Snapshot} {p : Pick} {a : Action Node Port} {t : Snapshot}
    (found : step s p = some (a,t)) : (network links).step s a t := by
  cases p with
  | wake i =>
    simp only [step, Option.some.injEq, Prod.mk.injEq] at found
    obtain ⟨rfl,rfl⟩ := found
    refine ⟨?_,?_⟩
    · exact fun all => by
        have h := (familyRole_absent_iff _ _).1 all (.inl i)
        rw [PointToPoint.family_role] at h
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at h
    · intro coordinate
      unfold Participates
      rw [PointToPoint.family_role]
      cases coordinate with
      | inl j =>
        by_cases same : i = j
        · subst j
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, PointToPoint.family,
            endpoints, process, localStep, setNode]
        · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setNode, same]
      | inr e =>
        simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setNode]
  | handle i =>
    simp only [step] at found
    split at found
    next good =>
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl,rfl⟩ := found
      refine ⟨?_,?_⟩
      · exact fun all => by
          have h := (familyRole_absent_iff _ _).1 all (.inl i)
          rw [PointToPoint.family_role] at h
          simp [PointToPoint.role, PointToPoint.control] at h
      · intro coordinate
        unfold Participates
        rw [PointToPoint.family_role]
        cases coordinate with
        | inl j =>
          by_cases same : i = j
          · subst j
            simpa [PointToPoint.role, PointToPoint.control, PointToPoint.listener, PointToPoint.family,
              endpoints, process, localStep, setNode, links] using good
          · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setNode, same]
        | inr e =>
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setNode]
    next => contradiction
  | send i =>
    cases queued : (s (.inl i)).outbox with
    | nil => simp [step,queued] at found
    | cons head tail =>
      obtain ⟨e,m⟩ := head
      simp only [step,queued] at found
      split at found
      next good =>
        simp only [Option.some.injEq, Prod.mk.injEq] at found
        obtain ⟨rfl,rfl⟩ := found
        refine ⟨?_,?_⟩
        · intro all
          have h := (familyRole_absent_iff _ _).1 all (.inr e)
          rw [PointToPoint.family_role] at h
          simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener] at h
        · intro coordinate
          unfold Participates
          rw [PointToPoint.family_role]
          cases coordinate with
          | inl j =>
            by_cases same : i = j
            · subst j
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.family,
                endpoints, process, localStep, setNode, setWire, links, good.1, good.2, queued]
            · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setNode, setWire, links, good.1, same]
          | inr q =>
            by_cases same : e = q
            · subst q
              simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, PointToPoint.family,
                LabeledFIFO.channel, PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, setWire]
              rfl
            · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setWire, setNode, same]
      next => contradiction
  | deliver e =>
    simp only [step] at found
    split at found
    next => contradiction
    next m tail queued =>
      simp only [Option.some.injEq, Prod.mk.injEq] at found
      obtain ⟨rfl,rfl⟩ := found
      refine ⟨?_,?_⟩
      · intro all
        have h := (familyRole_absent_iff _ _).1 all (.inr e)
        rw [PointToPoint.family_role] at h
        simp [PointToPoint.role, PointToPoint.control] at h
      · intro coordinate
        unfold Participates
        rw [PointToPoint.family_role]
        cases coordinate with
        | inl j =>
          by_cases same : target e = j
          · subst j
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, PointToPoint.family,
              endpoints, process, localStep, setWire, setNode, links]
          · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setWire, setNode, links, same]
        | inr q =>
          by_cases same : e = q
          · subst q
            simp [PointToPoint.role, PointToPoint.control, PointToPoint.family, LabeledFIFO.channel,
              PointToPoint.port, SerialFIFO.single, SerialFIFO.channel, setWire, queued]
          · simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, setWire, setNode, same]

private def traceFrom (s : Snapshot) : List Pick → Option (List (Action Node Port × Snapshot))
  | [] => some []
  | p :: ps => do
    let event ← step s p
    let rest ← traceFrom event.2 ps
    pure (event :: rest)

private theorem traceFrom_legal {s : Snapshot} {choices : List Pick}
    {events : List (Action Node Port × Snapshot)}
    (found : traceFrom s choices = some events) : (IOA.Path.ofList s events).Legal (network links) := by
  induction choices generalizing s events with
  | nil =>
    simp [traceFrom] at found
    subst events
    intro n a t h
    simp [IOA.Path.ofList,Word.ofList] at h
  | cons p ps ih =>
    cases picked : step s p with
    | none => simp [traceFrom,picked] at found
    | some event =>
      rcases event with ⟨first,t⟩
      cases remaining : traceFrom t ps with
      | none => simp [traceFrom,picked,remaining] at found
      | some suffix =>
        simp [traceFrom,picked,remaining] at found
        subst events
        intro n a u h
        cases n with
        | zero =>
          change some (first,t) = some (a,u) at h
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
          exact replay_step_legal picked
        | succ n =>
          rw [IOA.Path.stateAt_cons]
          exact ih remaining n a u h

private theorem traceFrom_length {s : Snapshot} {choices : List Pick}
    {events : List (Action Node Port × Snapshot)}
    (found : traceFrom s choices = some events) : events.length = choices.length := by
  induction choices generalizing s events with
  | nil => simp [traceFrom] at found; simp [← found]
  | cons p ps ih =>
    cases picked : step s p with
    | none => simp [traceFrom,picked] at found
    | some event =>
      cases remaining : traceFrom event.2 ps with
      | none => simp [traceFrom,picked,remaining] at found
      | some suffix =>
        simp [traceFrom,picked,remaining] at found
        simp [← found, ih remaining]

def branchOn (s : Snapshot) (p : Port) : Bool :=
  (s (.inl (source p))).status p == .branch ||
    (s (.inl (target p))).status (reverse p) == .branch

def joined (s : Snapshot) : Bool :=
  branchOn s 0 && branchOn s 4 && branchOn s 2

private def schedule : List Pick :=
  [.wake 3, .send 3, .wake 1, .send 1, .deliver 1, .handle 0, .deliver 3,
   .send 0, .wake 2, .send 2, .deliver 2, .handle 3, .handle 2, .deliver 0,
   .send 2, .handle 1, .deliver 2, .send 3, .deliver 3, .handle 3, .send 1,
   .send 3, .deliver 7, .deliver 1, .send 0, .handle 0, .handle 2, .send 2,
   .deliver 5, .deliver 0, .handle 0, .handle 1, .send 0, .deliver 6, .handle 1,
   .handle 0, .handle 3, .send 1, .deliver 4, .handle 2, .send 0, .send 2,
   .deliver 5, .handle 1, .send 1, .deliver 6, .handle 1, .send 3, .send 1,
   .deliver 7, .deliver 1, .handle 3, .handle 0, .send 0, .deliver 0, .deliver 4,
   .handle 0, .handle 2, .send 3, .send 2, .deliver 3, .handle 2]

/-- The three lighter links form a path when each link is marked
Branch at either endpoint. The middle edge need not yet be mutual. -/
def Observations (r : IOA.Path Snapshot (Action Node Port)) : Prop :=
  let final := r.stateAt 62
  (r.stateAt 36 (.inl (3 : Node))).inbox.head? =
      some (7,Packet.test 1 (some 1)) ∧
  (r.stateAt 36 (.inl (3 : Node))).level = 1 ∧
  (r.stateAt 36 (.inl (3 : Node))).core = some 2 ∧
  (r.stateAt 37 (.inl (3 : Node))).outbox = [(7,Packet.accept)] ∧
  joined (r.stateAt 37) = false ∧
  (r.stateAt 52 (.inl (0 : Node))).inbox.head? = some (6,Packet.accept) ∧
  (r.stateAt 53 (.inl (0 : Node))).bestWeight = some 4 ∧
  joined (r.stateAt 53) = false ∧
  (r.stateAt 56 (.inl (0 : Node))).inbox.head? = some (0,Packet.report (some 3)) ∧
  (r.stateAt 57 (.inl (0 : Node))).outbox = [] ∧
  joined final = true ∧
  (final (.inl (0 : Node))).status 6 = .basic ∧
  (final (.inl (3 : Node))).status 7 = .basic ∧
  (final (.inl (0 : Node))).phase = .settled ∧
  (final (.inl (0 : Node))).bestHop = some 6 ∧
  (final (.inl (0 : Node))).bestWeight = some 4

private def ObservedByReplay (events : Option (List (Action Node Port × Snapshot))) : Prop :=
  match events with
  | some trace => Observations (IOA.Path.ofList start trace)
  | none => False

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem trace_observed : ObservedByReplay (traceFrom start schedule) := by
  change Observations _
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
/-- A fair execution saves the weight-four candidate before a lighter
attachment joins its endpoints in the union of Branch marks. The
source is settled and retains that candidate without marking it Branch. -/
theorem actual_fifo_execution_with_stale_local_best :
    ∃ r : IOA.Path Snapshot (Action Node Port), r.IsFairExecution (tasks links) ∧
      Observations r := by
  obtain ⟨events,trace⟩ : ∃ events, traceFrom start schedule = some events := by
    cases result : traceFrom start schedule with
    | none =>
      have impossible : ObservedByReplay none := Eq.mp (congrArg ObservedByReplay result) trace_observed
      exact impossible.elim
    | some events => exact ⟨events,rfl⟩
  have answer : ObservedByReplay (some events) := Eq.mp (congrArg ObservedByReplay trace) trace_observed
  let initialTrace := IOA.Path.ofList start events
  have run : initialTrace.IsExecution (network links) := by
    refine ⟨?_,traceFrom_legal trace⟩
    intro coordinate
    cases coordinate <;> rfl
  obtain ⟨suffix,whole,join,_⟩ := fair_execution_extension (tasks links) run
    (show initialTrace.events = Word.ofList events from rfl)
  have length : events.length = 62 := traceFrom_length trace
  have agrees {n : Nat} (within : n ≤ 62) : whole.stateAt n = initialTrace.stateAt n := by
    rw [join.path_eq, Path.join_state_le initialTrace suffix join.prefix_events (length ▸ within)]
  refine ⟨whole,join.execution,?_⟩
  simp only [Observations, agrees (n := 36) (by decide), agrees (n := 37) (by decide),
    agrees (n := 52) (by decide), agrees (n := 53) (by decide), agrees (n := 56) (by decide),
    agrees (n := 57) (by decide), agrees (n := 62) (by decide)]
  exact answer


end DistributedAlgorithms.GHS.Protocol.StaleBestExample

