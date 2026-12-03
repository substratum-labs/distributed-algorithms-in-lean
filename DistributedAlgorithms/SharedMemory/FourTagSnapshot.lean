import DistributedAlgorithms.SharedMemory.FourTagSnapshot.TimedHistory
import DistributedAlgorithms.SharedMemory.AtomicHistorySafety
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup

/-!
# Atomic snapshots with unbounded tags

Each component is an atomic single-writer register. Its writer publishes a
value, an increasing tag, and an embedded scan. A scanner returns a clean
double collect or borrows the saved view associated with the third of four
observed tags on one component. The proofs track actual primitive steps,
construct the linearization of the visible history, and bound both the
operation's own steps and its primitive register accesses.
-/

namespace DistributedAlgorithms.SharedMemory.FourTagSnapshot

/-- Port identifier: `m` update ports and `p` snapshot ports. -/
inductive Port (m p : Nat) where
  | upd (k : Fin m)
  | snap (q : Fin p)
  deriving DecidableEq, Repr

/-- High-level input matching the snapshot object interface. -/
inductive OpInput (V : Type) (m : Nat) where
  | update (k : Fin m) (val : V)
  | scan
  deriving DecidableEq, Repr

/-- High-level output matching the snapshot object interface. -/
inductive OpOutput (V : Type) (m : Nat) where
  | ack
  | view (vals : Fin m → V)

/-- Sequential specification of an `m`-component atomic snapshot object. -/
def seqStep {V : Type} {m : Nat} (s : Fin m → V) :
    OpInput V m → OpOutput V m → (Fin m → V) → Prop
  | .update k v, .ack, s' => s' = fun j => if j = k then v else s j
  | .scan, .view view, s' => view = s ∧ s' = s
  | _, _, _ => False

/-- Single-writer multi-reader register contents for one update component. -/
structure RegVal (V : Type) (m : Nat) where
  val : V
  tag : Nat
  view : Fin m → V

/-- Point update on a function. -/
def setAt {α ι : Type} [DecidableEq ι] (f : ι → α) (k : ι) (a : α) : ι → α :=
  fun j => if j = k then a else f j

@[simp] theorem setAt_self {α ι : Type} [DecidableEq ι] (f : ι → α) (k : ι) (a : α) :
    setAt f k a k = a := by
  simp [setAt]

@[simp] theorem setAt_ne {α ι : Type} [DecidableEq ι] (f : ι → α) (k j : ι) (a : α)
    (h : j ≠ k) : setAt f k a j = f j := by
  simp [setAt, h]

/-- Shared scan state machine used identically by snapshot ports and embedded scans
inside update ports. -/
structure ScanState (V : Type) (m : Nat) where
  /-- Next component index to read in the current collect pass (`0 .. m`). -/
  next : Nat
  /-- Current collect buffer (populated for indices `< next`). -/
  curr : Fin m → RegVal V m
  /-- Previous completed collect pass, if at least one pass has finished. -/
  prev : Option (Fin m → RegVal V m)
  /-- Per-component list of observed register records with strictly increasing tags
  (chronological, oldest first). -/
  seen : Fin m → List (RegVal V m)

def ScanState.init {V : Type} {m : Nat} (regs : Fin m → RegVal V m) : ScanState V m where
  next := 0
  curr := regs
  prev := none
  seen := fun _ => []

/-- Append `curr k` to `seen k` whenever component `k`'s tag strictly increased
relative to the previous collect `prev`. -/
def updateSeen {V : Type} {m : Nat}
    (prev curr : Fin m → RegVal V m)
    (seen : Fin m → List (RegVal V m)) : Fin m → List (RegVal V m) :=
  fun k =>
    if (prev k).tag < (curr k).tag then
      seen k ++ [curr k]
    else
      seen k

/-- Local phase of an update port. Acknowledgement (`readyAck → idle`) happens
strictly after the single publication write (`readyWrite → readyAck`). -/
inductive UpdPhase (V : Type) (m : Nat) where
  | idle
  | scanning (val : V) (scan : ScanState V m)
  | readyWrite (val : V) (view : Fin m → V)
  | readyAck

/-- Local phase of a snapshot port. -/
inductive SnapPhase (V : Type) (m : Nat) where
  | idle
  | scanning (scan : ScanState V m)
  | readyResp (view : Fin m → V)

/-- Concrete protocol state with `m` SWMR registers, `m` update ports, and `p` snapshot ports. -/
structure State (V : Type) (m p : Nat) where
  regs : Fin m → RegVal V m
  baseline : Fin m → RegVal V m
  upd : Fin m → UpdPhase V m
  snap : Fin p → SnapPhase V m

/-- Initial state: tags start at `0`, all ports idle. -/
def initState {V : Type} {m p : Nat} (init : Fin m → V) : State V m p where
  regs := fun k => { val := init k, tag := 0, view := init }
  baseline := fun k => { val := init k, tag := 0, view := init }
  upd := fun _ => .idle
  snap := fun _ => .idle

def State.getScan {V : Type} {m p : Nat} (s : State V m p) : Port m p → Option (ScanState V m)
  | .upd k =>
      match s.upd k with
      | .scanning _ sc => some sc
      | _ => none
  | .snap q =>
      match s.snap q with
      | .scanning sc => some sc
      | _ => none

def State.setScan {V : Type} {m p : Nat} (s : State V m p) (port : Port m p)
    (sc : ScanState V m) : State V m p :=
  match port with
  | .upd k =>
      match s.upd k with
      | .scanning v _ => { s with upd := setAt s.upd k (.scanning v sc) }
      | _ => s
  | .snap q =>
      match s.snap q with
      | .scanning _ => { s with snap := setAt s.snap q (.scanning sc) }
      | _ => s

def State.finishScan {V : Type} {m p : Nat} (s : State V m p) (port : Port m p)
    (view : Fin m → V) : State V m p :=
  match port with
  | .upd k =>
      match s.upd k with
      | .scanning v _ => { s with upd := setAt s.upd k (.readyWrite v view) }
      | _ => s
  | .snap q =>
      match s.snap q with
      | .scanning _ => { s with snap := setAt s.snap q (.readyResp view) }
      | _ => s

@[simp] theorem State.setScan_regs {V : Type} {m p : Nat} (s : State V m p)
    (port : Port m p) (sc : ScanState V m) : (s.setScan port sc).regs = s.regs := by
  cases port with
  | upd k => cases h : s.upd k <;> simp [State.setScan, h]
  | snap q => cases h : s.snap q <;> simp [State.setScan, h]

@[simp] theorem State.finishScan_regs {V : Type} {m p : Nat} (s : State V m p)
    (port : Port m p) (view : Fin m → V) : (s.finishScan port view).regs = s.regs := by
  cases port with
  | upd k => cases h : s.upd k <;> simp [State.finishScan, h]
  | snap q => cases h : s.snap q <;> simp [State.finishScan, h]

theorem State.getScan_setScan_self {V : Type} {m p : Nat} {s : State V m p}
    {port : Port m p} {sc sc' : ScanState V m}
    (h : s.getScan port = some sc) :
    (s.setScan port sc').getScan port = some sc' := by
  cases port with
  | upd k =>
    cases hupd : s.upd k <;> simp [State.getScan, State.setScan, hupd] at h ⊢
  | snap q =>
    cases hsnap : s.snap q <;> simp [State.getScan, State.setScan, hsnap] at h ⊢

theorem State.getScan_setScan_ne {V : Type} {m p : Nat} {s : State V m p}
    {port port' : Port m p} {sc' : ScanState V m}
    (hne : port' ≠ port) :
    (s.setScan port sc').getScan port' = s.getScan port' := by
  cases port with
  | upd k =>
    cases port' with
    | upd k' =>
      have hk : k' ≠ k := fun h => hne (by subst h; rfl)
      cases hupd : s.upd k <;> simp [State.getScan, State.setScan, hupd, hk]
    | snap q' =>
      cases hupd : s.upd k <;> simp [State.getScan, State.setScan, hupd]
  | snap q =>
    cases port' with
    | upd k' =>
      cases hsnap : s.snap q <;> simp [State.getScan, State.setScan, hsnap]
    | snap q' =>
      have hq : q' ≠ q := fun h => hne (by subst h; rfl)
      cases hsnap : s.snap q <;> simp [State.getScan, State.setScan, hsnap, hq]

theorem State.getScan_finishScan_self {V : Type} {m p : Nat} {s : State V m p}
    {port : Port m p} {sc : ScanState V m} {view : Fin m → V}
    (h : s.getScan port = some sc) :
    (s.finishScan port view).getScan port = none := by
  cases port with
  | upd k =>
    cases hupd : s.upd k <;> simp [State.getScan, State.finishScan, hupd] at h ⊢
  | snap q =>
    cases hsnap : s.snap q <;> simp [State.getScan, State.finishScan, hsnap] at h ⊢

theorem State.getScan_finishScan_ne {V : Type} {m p : Nat} {s : State V m p}
    {port port' : Port m p} {view : Fin m → V}
    (hne : port' ≠ port) :
    (s.finishScan port view).getScan port' = s.getScan port' := by
  cases port with
  | upd k =>
    cases port' with
    | upd k' =>
      have hk : k' ≠ k := fun h => hne (by subst h; rfl)
      cases hupd : s.upd k <;> simp [State.getScan, State.finishScan, hupd, hk]
    | snap q' =>
      cases hupd : s.upd k <;> simp [State.getScan, State.finishScan, hupd]
  | snap q =>
    cases port' with
    | upd k' =>
      cases hsnap : s.snap q <;> simp [State.getScan, State.finishScan, hsnap]
    | snap q' =>
      have hq : q' ≠ q := fun h => hne (by subst h; rfl)
      cases hsnap : s.snap q <;> simp [State.getScan, State.finishScan, hsnap, hq]

/-- Concrete protocol actions: per-component register reads/writes, scan decisions,
and high-level invocations/responses. -/
inductive Action (V : Type) (m p : Nat) where
  | updInvoke (k : Fin m) (val : V)
  | updWrite (k : Fin m)
  | updRespond (k : Fin m)
  | snapInvoke (q : Fin p)
  | snapRespond (q : Fin p) (view : Fin m → V)
  | scanRead (port : Port m p) (k : Fin m)
  | scanFirstPass (port : Port m p)
  | scanClean (port : Port m p)
  | scanDirtyRetry (port : Port m p)
  | scanBorrow (port : Port m p) (k : Fin m)

/-- Single-step transition relation. Update and snapshot ports execute the same
`scan*` transitions; `scanBorrow` fires after four strictly increasing tags at one
component and borrows the view stored with the third observed tag (`r2`). -/
inductive Step {V : Type} {m p : Nat} :
    State V m p → Action V m p → State V m p → Prop where
  | updInvoke {s : State V m p} {k : Fin m} {v : V} :
      s.upd k = .idle →
      Step s (.updInvoke k v)
        { s with upd := setAt s.upd k (.scanning v (ScanState.init s.baseline)) }
  | updWrite {s : State V m p} {k : Fin m} {v : V} {view : Fin m → V} :
      s.upd k = .readyWrite v view →
      Step s (.updWrite k)
        { s with
          regs := setAt s.regs k { val := v, tag := (s.regs k).tag + 1, view := view }
          upd := setAt s.upd k .readyAck }
  | updRespond {s : State V m p} {k : Fin m} :
      s.upd k = .readyAck →
      Step s (.updRespond k)
        { s with upd := setAt s.upd k .idle }
  | snapInvoke {s : State V m p} {q : Fin p} :
      s.snap q = .idle →
      Step s (.snapInvoke q)
        { s with snap := setAt s.snap q (.scanning (ScanState.init s.baseline)) }
  | snapRespond {s : State V m p} {q : Fin p} {view : Fin m → V} :
      s.snap q = .readyResp view →
      Step s (.snapRespond q view)
        { s with snap := setAt s.snap q .idle }
  | scanRead {s : State V m p} {port : Port m p} {k : Fin m} {sc : ScanState V m} :
      s.getScan port = some sc →
      sc.next = k.val →
      Step s (.scanRead port k)
        (s.setScan port { sc with next := sc.next + 1, curr := setAt sc.curr k (s.regs k) })
  | scanFirstPass {s : State V m p} {port : Port m p} {sc : ScanState V m} :
      s.getScan port = some sc →
      sc.next = m →
      sc.prev = none →
      Step s (.scanFirstPass port)
        (s.setScan port
          { next := 0
            curr := sc.curr
            prev := some sc.curr
            seen := fun k => [sc.curr k] })
  | scanClean {s : State V m p} {port : Port m p} {sc : ScanState V m}
      {prev : Fin m → RegVal V m} :
      s.getScan port = some sc →
      sc.next = m →
      sc.prev = some prev →
      (∀ k : Fin m, (prev k).tag = (sc.curr k).tag) →
      Step s (.scanClean port)
        (s.finishScan port (fun k => (sc.curr k).val))
  | scanDirtyRetry {s : State V m p} {port : Port m p} {sc : ScanState V m}
      {prev : Fin m → RegVal V m} :
      s.getScan port = some sc →
      sc.next = m →
      sc.prev = some prev →
      (∃ k : Fin m, (prev k).tag ≠ (sc.curr k).tag) →
      (∀ k : Fin m, (updateSeen prev sc.curr sc.seen k).length < 4) →
      Step s (.scanDirtyRetry port)
        (s.setScan port
          { next := 0
            curr := sc.curr
            prev := some sc.curr
            seen := updateSeen prev sc.curr sc.seen })
  | scanBorrow {s : State V m p} {port : Port m p} {k : Fin m} {sc : ScanState V m}
      {prev : Fin m → RegVal V m} {r0 r1 r2 r3 : RegVal V m} {rest : List (RegVal V m)} :
      s.getScan port = some sc →
      sc.next = m →
      sc.prev = some prev →
      (∃ j : Fin m, (prev j).tag ≠ (sc.curr j).tag) →
      updateSeen prev sc.curr sc.seen k = r0 :: r1 :: r2 :: r3 :: rest →
      Step s (.scanBorrow port k)
        (s.finishScan port r2.view)

inductive Action.Invokes {V : Type} {m p : Nat} : Action V m p → Port m p → Prop where
  | update (k : Fin m) (v : V) : Invokes (.updInvoke k v) (.upd k)
  | snapshot (q : Fin p) : Invokes (.snapInvoke q) (.snap q)

inductive Action.FinishesScan {V : Type} {m p : Nat} : Action V m p → Port m p → Prop where
  | clean (port : Port m p) : FinishesScan (.scanClean port) port
  | borrowed (port : Port m p) (k : Fin m) : FinishesScan (.scanBorrow port k) port

inductive WriterStage where
  | idle | collecting | ready | awaitingAck
  deriving DecidableEq

def UpdPhase.stage {V : Type} {m : Nat} : UpdPhase V m → WriterStage
  | .idle => .idle
  | .scanning .. => .collecting
  | .readyWrite .. => .ready
  | .readyAck => .awaitingAck

def UpdPhase.input {V : Type} {m : Nat} : UpdPhase V m → Option V
  | .scanning value _ | .readyWrite value _ => some value
  | .idle | .readyAck => none

private theorem UpdPhase.stage_has_input {V : Type} {m : Nat} {phase : UpdPhase V m}
    (active : phase.stage = .collecting ∨ phase.stage = .ready) :
    ∃ value, phase.input = some value := by
  cases phase <;> simp_all [UpdPhase.stage, UpdPhase.input]

/-- The four non-stuttering transitions of a single update port. -/
inductive WriterEdge {V : Type} {m p : Nat} (writer : Fin m) :
    WriterStage → Action V m p → WriterStage → Prop where
  | same (stage : WriterStage) (action : Action V m p) :
      WriterEdge writer stage action stage
  | invoke (value : V) : WriterEdge writer .idle (.updInvoke writer value) .collecting
  | collected {a} : a.FinishesScan (.upd writer) → WriterEdge writer .collecting a .ready
  | write : WriterEdge writer .ready (.updWrite writer) .awaitingAck
  | ack : WriterEdge writer .awaitingAck (.updRespond writer) .idle

private theorem State.setScan_preserves_writer_stage {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (sc : ScanState V m) (writer : Fin m) :
    ((s.setScan port sc).upd writer).stage = (s.upd writer).stage := by
  cases port with
  | snap q => cases h : s.snap q <;> simp [State.setScan, h]
  | upd k =>
    by_cases same : writer = k
    · subst writer
      cases h : s.upd k <;> simp [State.setScan, h, UpdPhase.stage]
    · cases h : s.upd k <;> simp [State.setScan, h, same]

private theorem State.finishScan_writer_edge {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (view : Fin m → V) (writer : Fin m)
    {a : Action V m p} (finished : a.FinishesScan port) :
    WriterEdge writer (s.upd writer).stage a ((s.finishScan port view).upd writer).stage := by
  cases port with
  | snap q =>
    cases h : s.snap q <;> simpa [State.finishScan, h] using WriterEdge.same (s.upd writer).stage a
  | upd k =>
    by_cases same : writer = k
    · subst writer
      cases h : s.upd k with
      | scanning value sc =>
        simpa [State.finishScan, h, UpdPhase.stage] using WriterEdge.collected finished
      | idle | readyWrite | readyAck =>
        simpa [State.finishScan, h] using WriterEdge.same (s.upd k).stage a
    · cases h : s.upd k <;>
        simpa [State.finishScan, h, same] using WriterEdge.same (s.upd writer).stage a

theorem Step.writer_edge {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (writer : Fin m) :
    WriterEdge writer (s.upd writer).stage a (t.upd writer).stage := by
  cases step with
  | @updInvoke k v idle =>
    by_cases same : writer = k
    · subst writer
      simpa [idle, UpdPhase.stage] using (WriterEdge.invoke v : WriterEdge k .idle (.updInvoke k v) .collecting)
    · simpa [same] using WriterEdge.same (s.upd writer).stage (.updInvoke k v)
  | @updWrite k _ _ ready =>
    by_cases same : writer = k
    · subst writer
      simpa [ready, UpdPhase.stage] using (WriterEdge.write : WriterEdge k .ready (.updWrite k) .awaitingAck)
    · simpa [same] using WriterEdge.same (s.upd writer).stage (.updWrite k)
  | @updRespond k pending =>
    by_cases same : writer = k
    · subst writer
      simpa [pending, UpdPhase.stage] using (WriterEdge.ack : WriterEdge k .awaitingAck (.updRespond k) .idle)
    · simpa [same] using WriterEdge.same (s.upd writer).stage (.updRespond k)
  | snapInvoke _ | snapRespond _ => exact .same _ _
  | scanRead _ _ | scanFirstPass _ _ _ | scanDirtyRetry _ _ _ _ _ =>
    rw [State.setScan_preserves_writer_stage]
    exact .same _ _
  | scanClean _ _ _ _ => exact s.finishScan_writer_edge _ _ writer (.clean _)
  | scanBorrow _ _ _ _ _ => exact s.finishScan_writer_edge _ _ writer (.borrowed _ _)

private theorem State.setScan_preserves_ready {V : Type} {m p : Nat}
    {s : State V m p} {writer : Fin m} {value : V} {view : Fin m → V}
    (port : Port m p) (sc : ScanState V m) (ready : s.upd writer = .readyWrite value view) :
    (s.setScan port sc).upd writer = .readyWrite value view := by
  cases port with
  | snap q => cases h : s.snap q <;> simp [State.setScan, h, ready]
  | upd k =>
    by_cases same : writer = k
    · subst writer
      simp [State.setScan, ready]
    · cases h : s.upd k <;> simp [State.setScan, h, same, ready]

private theorem State.finishScan_preserves_ready {V : Type} {m p : Nat}
    {s : State V m p} {writer : Fin m} {value : V} {view : Fin m → V}
    (port : Port m p) (result : Fin m → V) (ready : s.upd writer = .readyWrite value view) :
    (s.finishScan port result).upd writer = .readyWrite value view := by
  cases port with
  | snap q => cases h : s.snap q <;> simp [State.finishScan, h, ready]
  | upd k =>
    by_cases same : writer = k
    · subst writer
      simp [State.finishScan, ready]
    · cases h : s.upd k <;> simp [State.finishScan, h, same, ready]

private theorem Step.ready_unchanged {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {writer : Fin m} {value : V} {view : Fin m → V}
    (step : Step s a t) (ready : s.upd writer = .readyWrite value view)
    (stillReady : (t.upd writer).stage = .ready) :
    t.upd writer = .readyWrite value view := by
  cases step with
  | @updInvoke k _ idle =>
    by_cases same : writer = k
    · subst writer; rw [ready] at idle; cases idle
    · simpa [same] using ready
  | @updWrite k _ _ _ =>
    by_cases same : writer = k
    · subst writer; simp [UpdPhase.stage] at stillReady
    · simpa [same] using ready
  | @updRespond k ack =>
    by_cases same : writer = k
    · subst writer; rw [ready] at ack; cases ack
    · simpa [same] using ready
  | snapInvoke _ | snapRespond _ => exact ready
  | scanRead _ _ | scanFirstPass _ _ _ | scanDirtyRetry _ _ _ _ _ =>
    exact State.setScan_preserves_ready _ _ ready
  | scanClean _ _ _ _ | scanBorrow _ _ _ _ _ =>
    exact State.finishScan_preserves_ready _ _ ready

private theorem Step.write_uses_ready_view {V : Type} {m p : Nat} {s t : State V m p}
    {writer : Fin m} {value : V} {view : Fin m → V}
    (step : Step s (.updWrite writer) t) (ready : s.upd writer = .readyWrite value view) :
    (t.regs writer).view = view := by
  cases step with
  | updWrite source =>
    obtain ⟨rfl, rfl⟩ := UpdPhase.readyWrite.inj (source.symm.trans ready)
    simp

private theorem UpdPhase.ready_payload {V : Type} {m : Nat} {phase : UpdPhase V m}
    (ready : phase.stage = .ready) : ∃ value view, phase = .readyWrite value view := by
  cases phase <;> simp_all [UpdPhase.stage]

private theorem State.setScan_preserves_input {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (sc : ScanState V m) (writer : Fin m) :
    ((s.setScan port sc).upd writer).input = (s.upd writer).input := by
  cases port with
  | snap q => cases h : s.snap q <;> simp [State.setScan, h]
  | upd k =>
    by_cases same : writer = k
    · subst writer
      cases h : s.upd k <;> simp [State.setScan, h, UpdPhase.input]
    · cases h : s.upd k <;> simp [State.setScan, h, same]

private theorem State.finishScan_preserves_input {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (view : Fin m → V) (writer : Fin m) :
    ((s.finishScan port view).upd writer).input = (s.upd writer).input := by
  cases port with
  | snap q => cases h : s.snap q <;> simp [State.finishScan, h]
  | upd k =>
    by_cases same : writer = k
    · subst writer
      cases h : s.upd k <;> simp [State.finishScan, h, UpdPhase.input]
    · cases h : s.upd k <;> simp [State.finishScan, h, same]

private theorem Step.writer_input_unchanged {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {writer : Fin m} (step : Step s a t) {value : V}
    (input : (s.upd writer).input = some value) (retained : (t.upd writer).input.isSome) :
    (t.upd writer).input = some value := by
  cases step with
  | @updInvoke k _ idle =>
    by_cases same : writer = k
    · subst writer; simp [idle, UpdPhase.input] at input
    · simpa [same] using input
  | @updWrite k _ _ _ =>
    by_cases same : writer = k
    · subst writer; simp [UpdPhase.input] at retained
    · simpa [same] using input
  | @updRespond k ack =>
    by_cases same : writer = k
    · subst writer; simp [ack, UpdPhase.input] at input
    · simpa [same] using input
  | snapInvoke _ | snapRespond _ => exact input
  | scanRead _ _ | scanFirstPass _ _ _ | scanDirtyRetry _ _ _ _ _ =>
    rw [State.setScan_preserves_input]
    exact input
  | scanClean _ _ _ _ | scanBorrow _ _ _ _ _ =>
    rw [State.finishScan_preserves_input]
    exact input

private theorem Step.invoked_writer_input {V : Type} {m p : Nat} {s t : State V m p}
    {writer : Fin m} {value : V} (step : Step s (.updInvoke writer value) t) :
    (t.upd writer).input = some value := by
  cases step
  simp [UpdPhase.input]

private theorem Step.written_writer_value {V : Type} {m p : Nat} {s t : State V m p}
    {writer : Fin m} {value : V} (step : Step s (.updWrite writer) t)
    (input : (s.upd writer).input = some value) :
    t.regs writer = ⟨value, (s.regs writer).tag + 1, (t.regs writer).view⟩ := by
  cases step with
  | updWrite ready =>
    rw [ready] at input
    simp [UpdPhase.input] at input
    subst value
    simp

/-- A finite execution fragment. Suffixes preserve register and port states. -/
structure Trace (V : Type) (m p : Nat) where
  len : Nat
  state : Fin (len + 1) → State V m p
  act : Fin len → Action V m p
  valid : ∀ i : Fin len,
    Step (state ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)
         (act i)
         (state ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)

/-- Restrict the actual run to a boundary and all subsequent actions. -/
def Trace.suffix {V : Type} {m p : Nat} (tr : Trace V m p) (start : Nat)
    (bound : start ≤ tr.len) : Trace V m p where
  len := tr.len - start
  state i := tr.state ⟨start + i.val, by have := i.isLt; omega⟩
  act i := tr.act ⟨start + i.val, by have := i.isLt; omega⟩
  valid i := by
    have valid := tr.valid ⟨start + i.val, by have := i.isLt; omega⟩
    simpa only [Nat.add_assoc] using valid

theorem Step.inactive_before_invoke {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (invokes : a.Invokes port) :
    s.getScan port = none := by
  cases invokes with
  | update k v =>
    cases step with
    | updInvoke idle => simp [State.getScan, idle]
  | snapshot q =>
    cases step with
    | snapInvoke idle => simp [State.getScan, idle]

/-- The suffix starting immediately before an invocation contains no
initial observations from that port. -/
theorem Trace.suffix_inactive_of_invoke {V : Type} {m p : Nat} (tr : Trace V m p)
    {start : Nat} (bound : start < tr.len) {port : Port m p}
    (invokes : (tr.act ⟨start, bound⟩).Invokes port) :
    ((tr.suffix start (Nat.le_of_lt bound)).state ⟨0, Nat.zero_lt_succ _⟩).getScan port = none := by
  simpa only [Trace.suffix, Nat.add_zero] using
    (tr.valid ⟨start, bound⟩).inactive_before_invoke invokes

private def Trace.stageAt {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) (time : Nat) (bound : time ≤ tr.len) : WriterStage :=
  ((tr.state ⟨time, Nat.lt_succ_of_le bound⟩).upd writer).stage

/-- Recover the last entrance into a stage. Every following boundary
through the destination still belongs to that stage. -/
private theorem last_entrance {Stage : Type} {limit : Nat}
    (atStage : (t : Nat) → t ≤ limit → Stage)
    {a b : Nat} (ab : a ≤ b) (within : b ≤ limit) (stage : Stage)
    (before : atStage a (Nat.le_trans ab within) ≠ stage)
    (after : atStage b within = stage) :
    ∃ k : Nat, ∃ (_ : a ≤ k) (_ : k < b),
      atStage k (by omega) ≠ stage ∧
        (∀ (i : Nat) (_ : k < i) (_ : i ≤ b), atStage i (by omega) = stage) := by
  classical
  induction b with
  | zero =>
    have eq : a = 0 := by omega
    subst a
    exact (before after).elim
  | succ b ih =>
    have aBefore : a ≤ b := by
      by_cases yes : a ≤ b
      · exact yes
      · have eq : a = b + 1 := by omega
        subst a
        exact (before after).elim
    by_cases already : atStage b (by omega) = stage
    · obtain ⟨k, start, last, old, unchanged⟩ := ih aBefore (by omega) before already
      refine ⟨k, start, by omega, old, ?_⟩
      intro i later through
      by_cases earlier : i ≤ b
      · exact unchanged i later earlier
      · have eq : i = b + 1 := by omega
        subst i
        exact after
    · refine ⟨b, aBefore, by omega, already, ?_⟩
      intro i later through
      have eq : i = b + 1 := by omega
      subst i
      exact after

private theorem Trace.last_stage_entrance {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) {a b : Nat} (ab : a ≤ b) (within : b ≤ tr.len) (stage : WriterStage)
    (before : tr.stageAt writer a (Nat.le_trans ab within) ≠ stage)
    (after : tr.stageAt writer b within = stage) :
    ∃ k : Nat, ∃ (_ : a ≤ k) (_ : k < b),
      tr.stageAt writer k (by omega) ≠ stage ∧
        (∀ (i : Nat) (_ : k < i) (_ : i ≤ b), tr.stageAt writer i (by omega) = stage) :=
  last_entrance (tr.stageAt writer) ab within stage before after

private theorem WriterEdge.entered_collecting {V : Type} {m p : Nat} {k : Fin m}
    {stage : WriterStage} {a : Action V m p} (edge : WriterEdge k stage a .collecting)
    (changed : stage ≠ .collecting) :
    stage = .idle ∧ a.Invokes (.upd k) := by
  cases edge with
  | same => exact (changed rfl).elim
  | invoke v => exact ⟨rfl, .update k v⟩

private theorem WriterEdge.entered_ready {V : Type} {m p : Nat} {k : Fin m}
    {stage : WriterStage} {a : Action V m p} (edge : WriterEdge k stage a .ready)
    (changed : stage ≠ .ready) :
    stage = .collecting ∧ a.FinishesScan (.upd k) := by
  cases edge with
  | same => exact (changed rfl).elim
  | collected why => exact ⟨rfl, why⟩

private theorem WriterEdge.entered_idle {V : Type} {m p : Nat} {k : Fin m}
    {stage : WriterStage} {a : Action V m p} (edge : WriterEdge k stage a .idle)
    (changed : stage ≠ .idle) :
    stage = .awaitingAck ∧ a = .updRespond k := by
  cases edge with
  | same => exact (changed rfl).elim
  | ack => exact ⟨rfl, rfl⟩

private theorem Step.write_stages {V : Type} {m p : Nat} {s t : State V m p}
    {writer : Fin m} (step : Step s (.updWrite writer) t) :
    (s.upd writer).stage = .ready ∧ (t.upd writer).stage = .awaitingAck := by
  cases step with
  | updWrite ready => simp [ready, UpdPhase.stage]

private theorem Step.invokes_writer_idle {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {writer : Fin m} (step : Step s a t) (invokes : a.Invokes (.upd writer)) :
    (s.upd writer).stage = .idle := by
  cases invokes with
  | update _ _ =>
    cases step with
    | updInvoke idle => simp [idle, UpdPhase.stage]

private theorem Trace.write_stages {V : Type} {m p : Nat} (tr : Trace V m p) (writer : Fin m)
    {w : Nat} (bound : w < tr.len) (label : tr.act ⟨w, bound⟩ = .updWrite writer) :
    tr.stageAt writer w (Nat.le_of_lt bound) = .ready ∧
      tr.stageAt writer (w + 1) bound = .awaitingAck := by
  have step := tr.valid ⟨w, bound⟩
  rw [label] at step
  exact step.write_stages

/-- Two publications by the same writer have a fresh embedded scan between
them. The recovered invocation and finish belong to the second write. -/
theorem Trace.embedded_scan_between_writes {V : Type} {m p : Nat}
    (tr : Trace V m p) (writer : Fin m) {w1 w2 : Nat} (ordered : w1 < w2)
    (bound : w2 < tr.len)
    (first : tr.act ⟨w1, by omega⟩ = .updWrite writer)
    (second : tr.act ⟨w2, bound⟩ = .updWrite writer) :
    ∃ beg finish : Nat, ∃ (_ : w1 < beg) (_ : beg < finish) (_ : finish < w2),
      (tr.act ⟨beg, by omega⟩).Invokes (.upd writer) ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.upd writer) ∧
      (∀ (i : Nat) (_ : beg < i) (_ : i ≤ finish), tr.stageAt writer i (by omega) = .collecting) ∧
      (∀ (i : Nat) (_ : finish < i) (_ : i ≤ w2), tr.stageAt writer i (by omega) = .ready) := by
  have afterFirst := (tr.write_stages writer (by omega) first).2
  have ready := (tr.write_stages writer bound second).1
  obtain ⟨finish, firstBefore, finishBefore, changed, staysReady⟩ :=
    tr.last_stage_entrance writer (Nat.succ_le_of_lt ordered) (Nat.le_of_lt bound)
      .ready (by rw [afterFirst]; decide) ready
  have readyEdge := (tr.valid ⟨finish, by omega⟩).writer_edge writer
  change WriterEdge writer (tr.stageAt writer finish (by omega)) (tr.act ⟨finish, by omega⟩)
    (tr.stageAt writer (finish + 1) (by omega)) at readyEdge
  rw [staysReady (finish + 1) (by omega) (by omega)] at readyEdge
  obtain ⟨collecting, done⟩ := readyEdge.entered_ready changed
  obtain ⟨beg, begAfter, begBefore, changed, stayed⟩ :=
    tr.last_stage_entrance writer firstBefore (by omega)
      .collecting (by rw [afterFirst]; decide) collecting
  have invokeEdge := (tr.valid ⟨beg, by omega⟩).writer_edge writer
  change WriterEdge writer (tr.stageAt writer beg (by omega)) (tr.act ⟨beg, by omega⟩)
    (tr.stageAt writer (beg + 1) (by omega)) at invokeEdge
  rw [stayed (beg + 1) (by omega) (by omega)] at invokeEdge
  exact ⟨beg, finish, by omega, begBefore, finishBefore,
    (invokeEdge.entered_collecting changed).2, done, stayed, staysReady⟩

/-- The previous publication must be acknowledged before a later invocation
from the same writer's idle phase. -/
theorem Trace.ack_before_invocation {V : Type} {m p : Nat}
    (tr : Trace V m p) (writer : Fin m) {w beg : Nat} (ordered : w < beg)
    (bound : beg < tr.len)
    (write : tr.act ⟨w, by omega⟩ = .updWrite writer)
    (invokes : (tr.act ⟨beg, bound⟩).Invokes (.upd writer)) :
    ∃ done : Nat, ∃ (_ : w < done) (_ : done < beg),
      tr.act ⟨done, by omega⟩ = .updRespond writer := by
  have afterWrite := (tr.write_stages writer (by omega) write).2
  have idle : tr.stageAt writer beg (Nat.le_of_lt bound) = .idle :=
    (tr.valid ⟨beg, bound⟩).invokes_writer_idle invokes
  obtain ⟨done, after, before, changed, stays⟩ :=
    tr.last_stage_entrance writer (Nat.succ_le_of_lt ordered) (Nat.le_of_lt bound)
      .idle (by rw [afterWrite]; decide) idle
  have ackEdge := (tr.valid ⟨done, by omega⟩).writer_edge writer
  change WriterEdge writer (tr.stageAt writer done (by omega)) (tr.act ⟨done, by omega⟩)
    (tr.stageAt writer (done + 1) (by omega)) at ackEdge
  rw [stays (done + 1) (by omega) (by omega)] at ackEdge
  exact ⟨done, by omega, before, (ackEdge.entered_idle changed).2⟩

private theorem Trace.ready_unchanged {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) {a b : Nat} (ordered : a ≤ b) (bound : b ≤ tr.len)
    {value : V} {view : Fin m → V}
    (ready : (tr.state ⟨a, by omega⟩).upd writer = .readyWrite value view)
    (stays : ∀ (i : Nat) (_ : a ≤ i) (_ : i ≤ b), tr.stageAt writer i (by omega) = .ready) :
    (tr.state ⟨b, by omega⟩).upd writer = .readyWrite value view := by
  induction ordered with
  | refl => exact ready
  | @step j before ih =>
    have older := ih (by omega) ready (fun i after early => stays i after (by omega))
    exact (tr.valid ⟨j, by omega⟩).ready_unchanged older
      (stays (j + 1) (Nat.le_trans before (Nat.le_succ j)) (Nat.le_refl _))

/-- A later publication stores exactly the view returned by its embedded
scan. Interleaving other ports cannot replace the ready-to-write payload. -/
theorem Trace.embedded_view_between_writes {V : Type} {m p : Nat}
    (tr : Trace V m p) (writer : Fin m) {w1 w2 : Nat} (ordered : w1 < w2)
    (bound : w2 < tr.len)
    (first : tr.act ⟨w1, by omega⟩ = .updWrite writer)
    (second : tr.act ⟨w2, bound⟩ = .updWrite writer) :
    ∃ beg finish : Nat, ∃ (_ : w1 < beg) (_ : beg < finish) (_ : finish < w2),
      (tr.act ⟨beg, by omega⟩).Invokes (.upd writer) ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.upd writer) ∧
      (∀ (i : Nat) (_ : beg < i) (_ : i ≤ finish), tr.stageAt writer i (by omega) = .collecting) ∧
      ∃ value, (tr.state ⟨finish + 1, by omega⟩).upd writer =
        .readyWrite value (((tr.state ⟨w2 + 1, by omega⟩).regs writer).view) := by
  obtain ⟨beg, finish, after, invokedBefore, finishedBefore, invoke, finished, collecting, stays⟩ :=
    tr.embedded_scan_between_writes writer ordered bound first second
  have readyAtFinish : ((tr.state ⟨finish + 1, by omega⟩).upd writer).stage = .ready :=
    stays (finish + 1) (by omega) (by omega)
  obtain ⟨value, view, returned⟩ := UpdPhase.ready_payload readyAtFinish
  have readyAtWrite := tr.ready_unchanged writer (Nat.succ_le_of_lt finishedBefore)
    (Nat.le_of_lt bound) returned (fun i later through => stays i (by omega) through)
  have writeStep := tr.valid ⟨w2, bound⟩
  rw [second] at writeStep
  have stored := writeStep.write_uses_ready_view readyAtWrite
  exact ⟨beg, finish, after, invokedBefore, finishedBefore, invoke, finished, collecting,
    value, stored.symm ▸ returned⟩

private theorem Trace.writer_input_unchanged {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) {a b : Nat} (ordered : a ≤ b) (bound : b ≤ tr.len)
    {value : V} (input : ((tr.state ⟨a, by omega⟩).upd writer).input = some value)
    (stays : ∀ (i : Nat) (_ : a ≤ i) (_ : i ≤ b),
      tr.stageAt writer i (by omega) = .collecting ∨ tr.stageAt writer i (by omega) = .ready) :
    ((tr.state ⟨b, by omega⟩).upd writer).input = some value := by
  induction ordered with
  | refl => exact input
  | @step j before ih =>
    have earlier := ih (by omega) input (fun i lo hi => stays i lo (by omega))
    have after := stays (j + 1) (Nat.le_trans before (Nat.le_succ j)) (Nat.le_refl _)
    obtain ⟨x, defined⟩ := UpdPhase.stage_has_input after
    exact (tr.valid ⟨j, by omega⟩).writer_input_unchanged earlier (by rw [defined]; rfl)

private theorem Trace.write_entered_ack {V : Type} {m p : Nat}
    (tr : Trace V m p) (writer : Fin m) {t : Nat} (bound : t < tr.len)
    (acks : tr.act ⟨t, bound⟩ = .updRespond writer) :
    tr.stageAt writer t (Nat.le_of_lt bound) = .awaitingAck := by
  have step := tr.valid ⟨t, bound⟩
  rw [acks] at step
  have realAck {s t : State V m p} (reply : Step s (.updRespond writer) t) :
      (s.upd writer).stage = .awaitingAck := by
    cases reply with
    | updRespond ready => simp [ready, UpdPhase.stage]
  exact realAck step

/-- Recover the actual pending update at every publication. This theorem
also applies when the trace ends before the update acknowledges. -/
theorem Trace.write_matches_invocation {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) {w : Nat} (bound : w < tr.len)
    (initial : (tr.state ⟨0, by omega⟩).upd writer = .idle)
    (publication : tr.act ⟨w, bound⟩ = .updWrite writer) :
    ∃ beg finish : Nat, ∃ (_ : beg < finish) (_ : finish < w), ∃ value,
      tr.act ⟨beg, by omega⟩ = .updInvoke writer value ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.upd writer) ∧
      ((tr.state ⟨w + 1, by omega⟩).regs writer).val = value ∧
      (∀ (i : Nat) (_ : beg < i) (_ : i ≤ finish), tr.stageAt writer i (by omega) = .collecting) ∧
      (∀ (i : Nat) (_ : finish < i) (_ : i ≤ w), tr.stageAt writer i (by omega) = .ready) := by
  have ready := (tr.write_stages writer bound publication).1
  have startStage : tr.stageAt writer 0 (by omega) = .idle := by
    unfold Trace.stageAt
    rw [initial]
    rfl
  obtain ⟨finish, _, finishBefore, changed, staysReady⟩ :=
    tr.last_stage_entrance writer (Nat.zero_le w) (Nat.le_of_lt bound)
      .ready (by rw [startStage]; decide) ready
  have readyEdge := (tr.valid ⟨finish, by omega⟩).writer_edge writer
  change WriterEdge writer (tr.stageAt writer finish (by omega)) (tr.act ⟨finish, by omega⟩)
    (tr.stageAt writer (finish + 1) (by omega)) at readyEdge
  rw [staysReady (finish + 1) (by omega) (by omega)] at readyEdge
  obtain ⟨collecting, done⟩ := readyEdge.entered_ready changed
  obtain ⟨beg, _, begBefore, changed, staysCollecting⟩ :=
    tr.last_stage_entrance writer (Nat.zero_le finish) (by omega)
      .collecting (by rw [startStage]; decide) collecting
  have beginEdge := (tr.valid ⟨beg, by omega⟩).writer_edge writer
  change WriterEdge writer (tr.stageAt writer beg (by omega)) (tr.act ⟨beg, by omega⟩)
    (tr.stageAt writer (beg + 1) (by omega)) at beginEdge
  rw [staysCollecting (beg + 1) (by omega) (by omega)] at beginEdge
  have invoked := (beginEdge.entered_collecting changed).2
  have form : ∀ {a : Action V m p}, a.Invokes (.upd writer) →
      ∃ value, a = .updInvoke writer value := by
    intro _ a
    cases a with
    | update _ v => exact ⟨v, rfl⟩
  obtain ⟨value, invoke⟩ := form invoked
  have beginStep := tr.valid ⟨beg, by omega⟩
  rw [invoke] at beginStep
  have preserved := tr.writer_input_unchanged writer (a := beg + 1) (b := w)
    (by omega) (Nat.le_of_lt bound) beginStep.invoked_writer_input (fun i lo hi => by
      by_cases before : i ≤ finish
      · exact Or.inl (staysCollecting i (by omega) before)
      · exact Or.inr (staysReady i (by omega) hi))
  have writeStep := tr.valid ⟨w, bound⟩
  rw [publication] at writeStep
  exact ⟨beg, finish, begBefore, finishBefore, value, invoke, done,
    congrArg RegVal.val (writeStep.written_writer_value preserved), staysCollecting, staysReady⟩

/-- A completed update acknowledges its own publication, as certified by
the uninterrupted awaiting-acknowledgement interval. -/
theorem Trace.ack_matches_publication {V : Type} {m p : Nat} (tr : Trace V m p)
    (writer : Fin m) {t : Nat} (bound : t < tr.len)
    (initial : (tr.state ⟨0, by omega⟩).upd writer = .idle)
    (acks : tr.act ⟨t, bound⟩ = .updRespond writer) :
    ∃ w : Nat, ∃ (_ : w < t), tr.act ⟨w, by omega⟩ = .updWrite writer ∧
      (∀ (i : Nat) (_ : w < i) (_ : i ≤ t), tr.stageAt writer i (by omega) = .awaitingAck) := by
  have pre := tr.write_entered_ack writer bound acks
  have startStage : tr.stageAt writer 0 (by omega) = .idle := by
    unfold Trace.stageAt
    rw [initial]
    rfl
  obtain ⟨w, _, before, changed, waiting⟩ :=
    tr.last_stage_entrance writer (Nat.zero_le t) (Nat.le_of_lt bound)
      .awaitingAck (by rw [startStage]; decide) pre
  have edge := (tr.valid ⟨w, by omega⟩).writer_edge writer
  have identifies : ∀ {s r : WriterStage} {a : Action V m p}, WriterEdge writer s a r →
      s ≠ .awaitingAck → r = .awaitingAck → a = .updWrite writer := by
    intro _ _ _ e different target
    cases e with
    | same => exact (different target).elim
    | write => rfl
    | invoke | collected | ack => cases target
  exact ⟨w, before, identifies edge changed (waiting (w + 1) (by omega) (by omega)), waiting⟩

/-! ### 1. Register and Tag Monotonicity -/

theorem step_regs_eq_or_updWrite {V : Type} {m p : Nat} {s s' : State V m p}
    {a : Action V m p} (hstep : Step s a s') (k : Fin m) :
    s'.regs k = s.regs k ∨ (a = .updWrite k ∧ (s'.regs k).tag = (s.regs k).tag + 1) := by
  cases hstep with
  | updWrite =>
    rename_i k0 _ _ _
    by_cases hk : k = k0
    · subst hk
      right
      exact ⟨rfl, by simp⟩
    · left
      simp [hk]
  | updInvoke | updRespond | snapInvoke | snapRespond =>
    left; rfl
  | scanRead | scanFirstPass | scanClean | scanDirtyRetry | scanBorrow =>
    left; simp

theorem step_tag_mono {V : Type} {m p : Nat} {s s' : State V m p}
    {a : Action V m p} (hstep : Step s a s') (k : Fin m) :
    (s.regs k).tag ≤ (s'.regs k).tag := by
  rcases step_regs_eq_or_updWrite hstep k with h | ⟨_, h⟩
  · rw [h]
  · omega

theorem step_regs_eq_of_tag_eq {V : Type} {m p : Nat} {s s' : State V m p}
    {a : Action V m p} (hstep : Step s a s') (k : Fin m)
    (htag : (s.regs k).tag = (s'.regs k).tag) :
    s'.regs k = s.regs k := by
  rcases step_regs_eq_or_updWrite hstep k with h | ⟨_, h⟩
  · exact h
  · omega

theorem trace_tag_mono {V : Type} {m p : Nat} (tr : Trace V m p) (k : Fin m)
    {i j : Nat} (hij : i ≤ j) (hj : j ≤ tr.len) :
    ((tr.state ⟨i, by omega⟩).regs k).tag ≤ ((tr.state ⟨j, by omega⟩).regs k).tag := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    exact Nat.le_refl _
  | succ j ih =>
    by_cases h : i = j + 1
    · subst h
      exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega) (by omega)) (step_tag_mono (tr.valid ⟨j, by omega⟩) k)

theorem trace_regs_eq_of_tag_eq {V : Type} {m p : Nat} (tr : Trace V m p) (k : Fin m)
    {i t j : Nat} (hit : i ≤ t) (htj : t ≤ j) (hj : j ≤ tr.len)
    (heq : ((tr.state ⟨i, by omega⟩).regs k).tag = ((tr.state ⟨j, by omega⟩).regs k).tag) :
    (tr.state ⟨t, by omega⟩).regs k = (tr.state ⟨i, by omega⟩).regs k := by
  induction t with
  | zero =>
    have hi : i = 0 := by omega
    subst hi
    rfl
  | succ t ih =>
    by_cases h : i = t + 1
    · subst h
      rfl
    · have h1 := trace_tag_mono tr k (i := i) (j := t) (by omega) (by omega)
      have h2 := trace_tag_mono tr k (i := t + 1) (j := j) (by omega) hj
      have h3 : ((tr.state ⟨t, by omega⟩).regs k).tag ≤
          ((tr.state ⟨t + 1, by omega⟩).regs k).tag :=
        step_tag_mono (tr.valid ⟨t, by omega⟩) k
      have same : ((tr.state ⟨t, by omega⟩).regs k).tag =
          ((tr.state ⟨t + 1, by omega⟩).regs k).tag := by omega
      have hstepEq :
          (tr.state ⟨t + 1, by omega⟩).regs k = (tr.state ⟨t, by omega⟩).regs k :=
        step_regs_eq_of_tag_eq (tr.valid ⟨t, by omega⟩) k same
      rw [hstepEq]
      exact ih (by omega) (by omega) heq

/-- Equal tags at times `r1 ≤ c ≤ r2` certify that the register at cut `c`
matches both endpoint observations. -/
theorem equal_collects_certify_cut {V : Type} {m p : Nat} (tr : Trace V m p)
    {c : Nat} (hc : c ≤ tr.len) (r1 r2 : Fin m → Nat)
    (hr1 : ∀ k : Fin m, r1 k ≤ c)
    (hr2c : ∀ k : Fin m, c ≤ r2 k)
    (hr2 : ∀ k : Fin m, r2 k ≤ tr.len)
    (heq : ∀ k : Fin m,
      ((tr.state ⟨r1 k, by have := hr1 k; omega⟩).regs k).tag =
      ((tr.state ⟨r2 k, by have := hr2 k; omega⟩).regs k).tag) :
    ∀ k : Fin m,
      (tr.state ⟨c, by omega⟩).regs k = (tr.state ⟨r1 k, by have := hr1 k; omega⟩).regs k ∧
      (tr.state ⟨c, by omega⟩).regs k = (tr.state ⟨r2 k, by have := hr2 k; omega⟩).regs k := by
  intro k
  have h1 := hr1 k
  have h2c := hr2c k
  have h2 := hr2 k
  have hcEq := trace_regs_eq_of_tag_eq tr k h1 h2c h2 (heq k)
  have hr2Eq := trace_regs_eq_of_tag_eq tr k (Nat.le_trans h1 h2c) (Nat.le_refl _) h2 (heq k)
  exact ⟨hcEq, hcEq.trans hr2Eq.symm⟩

/-! ### 2. Finite Trace Write Extraction for Strictly Increasing Tags -/

/-- Any strict tag increase at component `k` between `a` and `b` is witnessed by an
actual `updWrite k` step `w` (`a ≤ w < b`) that installs `(tr.state b).regs k`. -/
theorem exists_write_of_tag_lt {V : Type} {m p : Nat} (tr : Trace V m p) (k : Fin m)
    {a b : Nat} (hab : a ≤ b) (hb : b ≤ tr.len)
    (hlt : ((tr.state ⟨a, by omega⟩).regs k).tag < ((tr.state ⟨b, by omega⟩).regs k).tag) :
    ∃ w : Nat, ∃ (_ : a ≤ w) (_ : w < b),
      tr.act ⟨w, by omega⟩ = .updWrite k ∧
      (tr.state ⟨w + 1, by omega⟩).regs k = (tr.state ⟨b, by omega⟩).regs k := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha
    omega
  | succ b ih =>
    rcases step_regs_eq_or_updWrite (tr.valid ⟨b, by omega⟩) k with hreg | ⟨hact, _⟩
    · change (tr.state ⟨b + 1, by omega⟩).regs k = (tr.state ⟨b, by omega⟩).regs k at hreg
      have hab' : a ≤ b := by
        by_cases before : a ≤ b
        · exact before
        · have ha : a = b + 1 := by omega
          subst ha
          omega
      have hlt' :
          ((tr.state ⟨a, by omega⟩).regs k).tag < ((tr.state ⟨b, by omega⟩).regs k).tag := by
        rw [← hreg]
        exact hlt
      obtain ⟨w, haw, hwb, hactw, hregw⟩ := ih hab' (by omega) hlt'
      exact ⟨w, haw, by omega, hactw, hregw.trans hreg.symm⟩
    · have hab' : a ≤ b := by
        by_cases before : a ≤ b
        · exact before
        · have ha : a = b + 1 := by omega
          subst ha
          omega
      exact ⟨b, hab', by omega, hact, rfl⟩

/-- Four strictly increasing tags observed at component `k` at times `t0 ≤ t1 ≤ t2 ≤ t3`
yield three intervening publication writes `t0 ≤ w1 < t1 ≤ w2 < t2 ≤ w3 < t3`, with `w2`
installing the third observed record `(tr.state t2).regs k`. -/
theorem four_tag_writes {V : Type} {m p : Nat} (tr : Trace V m p) (k : Fin m)
    {t0 t1 t2 t3 : Nat}
    (h01 : t0 ≤ t1) (h12 : t1 ≤ t2) (h23 : t2 ≤ t3) (h3 : t3 ≤ tr.len)
    (htag01 : ((tr.state ⟨t0, by omega⟩).regs k).tag < ((tr.state ⟨t1, by omega⟩).regs k).tag)
    (htag12 : ((tr.state ⟨t1, by omega⟩).regs k).tag < ((tr.state ⟨t2, by omega⟩).regs k).tag)
    (htag23 : ((tr.state ⟨t2, by omega⟩).regs k).tag < ((tr.state ⟨t3, by omega⟩).regs k).tag) :
    ∃ w1 w2 w3 : Nat,
      ∃ (_ : t0 ≤ w1) (_ : w1 < t1) (_ : t1 ≤ w2) (_ : w2 < t2)
        (_ : t2 ≤ w3) (_ : w3 < t3),
      tr.act ⟨w1, by omega⟩ = .updWrite k ∧
      tr.act ⟨w2, by omega⟩ = .updWrite k ∧
      tr.act ⟨w3, by omega⟩ = .updWrite k ∧
      (tr.state ⟨w1 + 1, by omega⟩).regs k = (tr.state ⟨t1, by omega⟩).regs k ∧
      (tr.state ⟨w2 + 1, by omega⟩).regs k = (tr.state ⟨t2, by omega⟩).regs k ∧
      (tr.state ⟨w3 + 1, by omega⟩).regs k = (tr.state ⟨t3, by omega⟩).regs k := by
  obtain ⟨w1, h0w1, hw11, hact1, hreg1⟩ :=
    exists_write_of_tag_lt tr k h01 (by omega) htag01
  obtain ⟨w2, h1w2, hw22, hact2, hreg2⟩ :=
    exists_write_of_tag_lt tr k h12 (by omega) htag12
  obtain ⟨w3, h2w3, hw33, hact3, hreg3⟩ :=
    exists_write_of_tag_lt tr k h23 h3 htag23
  exact ⟨w1, w2, w3, h0w1, hw11, h1w2, hw22, h2w3, hw33,
    hact1, hact2, hact3, hreg1, hreg2, hreg3⟩

/-! ### 3. Concrete Scan Invariant, Clean-Collect Cut, and Four-Tag Borrow Certification -/

/-- Witness chain tying a scan's `seen k` list to strictly increasing `scanRead` times
`< bound` and strictly increasing tags in `tr`. -/
inductive SeenChain {V : Type} {m p : Nat} (tr : Trace V m p) (port : Port m p) (k : Fin m)
    (bound : Nat) (hb : bound ≤ tr.len) : List (RegVal V m) → List Nat → Prop where
  | nil : SeenChain tr port k bound hb [] []
  | cons {r : RegVal V m} {t : Nat} {rs : List (RegVal V m)} {ts : List Nat} :
      (ht : t < bound) →
      tr.act ⟨t, Nat.lt_of_lt_of_le ht hb⟩ = .scanRead port k →
      r = (tr.state ⟨t, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le ht hb)⟩).regs k →
      (∀ r' ∈ rs, r.tag < r'.tag) →
      (∀ t' ∈ ts, t < t') →
      SeenChain tr port k bound hb rs ts →
      SeenChain tr port k bound hb (r :: rs) (t :: ts)

theorem SeenChain.weaken {V : Type} {m p : Nat} {tr : Trace V m p}
    {port : Port m p} {k : Fin m} {b1 b2 : Nat} {hb1 : b1 ≤ tr.len} {hb2 : b2 ≤ tr.len}
    {rs : List (RegVal V m)} {ts : List Nat}
    (hle : b1 ≤ b2) (h : SeenChain tr port k b1 hb1 rs ts) :
    SeenChain tr port k b2 hb2 rs ts := by
  induction h with
  | nil => exact .nil
  | cons ht hact hr htags htimes _ ih =>
    exact .cons (Nat.lt_of_lt_of_le ht hle) hact hr htags htimes ih

theorem SeenChain.snoc {V : Type} {m p : Nat} {tr : Trace V m p}
    {port : Port m p} {k : Fin m} {b1 b2 : Nat} {hb1 : b1 ≤ tr.len} {hb2 : b2 ≤ tr.len}
    {rs : List (RegVal V m)} {ts : List Nat} {rNew : RegVal V m} {tNew : Nat}
    (h : SeenChain tr port k b1 hb1 rs ts)
    (hge : b1 ≤ tNew) (hlt : tNew < b2)
    (hact : tr.act ⟨tNew, Nat.lt_of_lt_of_le hlt hb2⟩ = .scanRead port k)
    (hr : rNew = (tr.state ⟨tNew, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hlt hb2)⟩).regs k)
    (htags : ∀ r ∈ rs, r.tag < rNew.tag) :
    SeenChain tr port k b2 hb2 (rs ++ [rNew]) (ts ++ [tNew]) := by
  induction h with
  | nil =>
    exact .cons hlt hact hr (by simp) (by simp) .nil
  | @cons r t rs ts ht hact0 hr0 htag0 htime0 _ ih =>
    refine .cons (by omega) hact0 hr0 ?_ ?_ (ih (fun r' hr' => htags r' (by simp [hr'])))
    · intro r' hr'
      simp at hr'
      rcases hr' with hr' | rfl
      · exact htag0 r' hr'
      · exact htags r (by simp)
    · intro t' ht'
      simp at ht'
      rcases ht' with ht' | rfl
      · exact htime0 t' ht'
      · omega

/-- The scan port has no saved reads at the starting boundary. Other ports
can already be active, so this predicate applies to an actual suffix. -/
def Trace.ScanInactiveAtStart {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) : Prop :=
  (tr.state ⟨0, Nat.zero_lt_succ _⟩).getScan port = none

/-- Core trace invariant connecting every active scan's buffers and `seen` lists to
concrete earlier `scanRead` actions in `tr`, with a cut time `c` between `prev` and `curr`. -/
def ScanInv {V : Type} {m p : Nat} (tr : Trace V m p) (t : Nat) (ht : t ≤ tr.len) : Prop :=
  ∀ (port : Port m p), tr.ScanInactiveAtStart port → ∀ (sc : ScanState V m),
    (tr.state ⟨t, Nat.lt_succ_of_le ht⟩).getScan port = some sc →
    sc.next ≤ m ∧
    match sc.prev with
    | none =>
        ∀ k : Fin m, k.val < sc.next →
          ∃ r : Nat, ∃ hr : r < t,
            tr.act ⟨r, Nat.lt_of_lt_of_le hr ht⟩ = .scanRead port k ∧
            sc.curr k = (tr.state ⟨r, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hr ht)⟩).regs k
    | some prev =>
        ∃ c : Nat, ∃ hc : c ≤ t,
          (∀ k : Fin m, ∃ r1 : Nat, ∃ hr1 : r1 < c,
            tr.act ⟨r1, by omega⟩ = .scanRead port k ∧
            prev k = (tr.state ⟨r1, by omega⟩).regs k) ∧
          (∀ k : Fin m, k.val < sc.next →
            ∃ r2 : Nat, ∃ hr2 : r2 < t, c ≤ r2 ∧
              tr.act ⟨r2, by omega⟩ = .scanRead port k ∧
              sc.curr k = (tr.state ⟨r2, by omega⟩).regs k) ∧
          (∀ k : Fin m,
            (∃ ts : List Nat, SeenChain tr port k c (Nat.le_trans hc ht) (sc.seen k) ts) ∧
            (∀ r ∈ sc.seen k, r.tag ≤ (prev k).tag))

private theorem scanInv_lift {V : Type} {m p : Nat} {tr : Trace V m p}
    {t : Nat} {ht : t + 1 ≤ tr.len} {port : Port m p} {sc : ScanState V m}
    (hinv : ScanInv tr t (Nat.le_of_succ_le ht))
    (inactive : tr.ScanInactiveAtStart port)
    (hget : (tr.state ⟨t, by omega⟩).getScan port = some sc) :
    sc.next ≤ m ∧
    match sc.prev with
    | none =>
        ∀ k : Fin m, k.val < sc.next →
          ∃ r : Nat, ∃ hr : r < t + 1,
            tr.act ⟨r, Nat.lt_of_lt_of_le hr ht⟩ = .scanRead port k ∧
            sc.curr k = (tr.state ⟨r, Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le hr ht)⟩).regs k
    | some prev =>
        ∃ c : Nat, ∃ hc : c ≤ t + 1,
          (∀ k : Fin m, ∃ r1 : Nat, ∃ hr1 : r1 < c,
            tr.act ⟨r1, by omega⟩ = .scanRead port k ∧
            prev k = (tr.state ⟨r1, by omega⟩).regs k) ∧
          (∀ k : Fin m, k.val < sc.next →
            ∃ r2 : Nat, ∃ hr2 : r2 < t + 1, c ≤ r2 ∧
              tr.act ⟨r2, by omega⟩ = .scanRead port k ∧
              sc.curr k = (tr.state ⟨r2, by omega⟩).regs k) ∧
          (∀ k : Fin m,
            (∃ ts : List Nat, SeenChain tr port k c (Nat.le_trans hc ht) (sc.seen k) ts) ∧
            (∀ r ∈ sc.seen k, r.tag ≤ (prev k).tag)) := by
  have ⟨hnext, hbody⟩ := hinv port inactive sc hget
  refine ⟨hnext, ?_⟩
  cases hprev : sc.prev with
  | none =>
    simp only [hprev] at hbody
    intro k hk
    obtain ⟨r, hr, hact, hreg⟩ := hbody k hk
    exact ⟨r, by omega, hact, hreg⟩
  | some prev =>
    simp only [hprev] at hbody
    obtain ⟨c, hc, h1, h2, h3⟩ := hbody
    refine ⟨c, by omega, h1, ?_, h3⟩
    intro k hk
    obtain ⟨r2, hr2, hcr2, hact, hreg⟩ := h2 k hk
    exact ⟨r2, by omega, hcr2, hact, hreg⟩

private theorem seenChain_updateSeen {V : Type} {m p : Nat} {tr : Trace V m p}
    {port : Port m p} {k : Fin m} {c t : Nat} {hc : c ≤ t} {ht : t ≤ tr.len}
    {prev curr : Fin m → RegVal V m} {seen : Fin m → List (RegVal V m)}
    {r1 r2 : Nat} (hr1 : r1 < c) (hr2 : r2 < t) (hcr2 : c ≤ r2)
    (hprev : prev k = (tr.state ⟨r1, by omega⟩).regs k)
    (hact2 : tr.act ⟨r2, by omega⟩ = .scanRead port k)
    (hcurr : curr k = (tr.state ⟨r2, by omega⟩).regs k)
    (hseen : ∃ ts : List Nat, SeenChain tr port k c (Nat.le_trans hc ht) (seen k) ts)
    (hmax : ∀ r ∈ seen k, r.tag ≤ (prev k).tag) :
    (∃ ts : List Nat, SeenChain tr port k t ht (updateSeen prev curr seen k) ts) ∧
    (∀ r ∈ updateSeen prev curr seen k, r.tag ≤ (curr k).tag) := by
  obtain ⟨ts, hchain⟩ := hseen
  have hmono : (prev k).tag ≤ (curr k).tag := by
    rw [hprev, hcurr]
    exact trace_tag_mono tr k (by omega) (by omega)
  by_cases hlt : (prev k).tag < (curr k).tag
  · simp only [updateSeen, ite_eq_left hlt]
    refine ⟨⟨ts ++ [r2], hchain.snoc hcr2 hr2 hact2 hcurr ?_⟩, ?_⟩
    · intro r hr
      exact Nat.lt_of_le_of_lt (hmax r hr) hlt
    · intro r hr
      simp at hr
      rcases hr with hr | rfl
      · have := hmax r hr; omega
      · exact Nat.le_refl _
  · simp only [updateSeen, ite_eq_right hlt]
    refine ⟨⟨ts, hchain.weaken hc⟩, ?_⟩
    intro r hr
    have := hmax r hr
    omega

theorem trace_scanInv {V : Type} {m p : Nat} (tr : Trace V m p) :
    ∀ (t : Nat) (ht : t ≤ tr.len), ScanInv tr t ht := by
  intro t
  induction t with
  | zero =>
    intro ht port inactive sc hget
    rw [inactive] at hget
    cases hget
  | succ t ih =>
    intro ht port inactive sc hget
    have ih' := ih (Nat.le_of_succ_le ht)
    have hstep := tr.valid ⟨t, by omega⟩
    generalize hs0 : tr.state ⟨t, Nat.lt_succ_of_lt (by omega)⟩ = s0 at hstep
    generalize ha0 : tr.act ⟨t, by omega⟩ = a0 at hstep
    generalize hs1 : tr.state ⟨t + 1, Nat.lt_succ_of_le ht⟩ = s1 at hstep
    rw [hs1] at hget
    cases hstep with
    | updInvoke hidle =>
      rename_i k0 v0
      cases port with
      | upd k =>
        by_cases hk : k = k0
        · subst hk
          simp [State.getScan] at hget
          subst hget
          exact ⟨Nat.zero_le m, fun _ hlt => by exact (Nat.not_lt_zero _ hlt).elim⟩
        · simp [State.getScan, hk] at hget
          exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; simp [State.getScan, hget])
      | snap q =>
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | updWrite hready =>
      rename_i k0 _ _
      cases port with
      | upd k =>
        by_cases hk : k = k0
        · subst hk
          simp [State.getScan] at hget
        · simp [State.getScan, hk] at hget
          exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; simp [State.getScan, hget])
      | snap q =>
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | updRespond hack =>
      rename_i k0
      cases port with
      | upd k =>
        by_cases hk : k = k0
        · subst hk
          simp [State.getScan] at hget
        · simp [State.getScan, hk] at hget
          exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; simp [State.getScan, hget])
      | snap q =>
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | snapInvoke hidle =>
      rename_i q0
      cases port with
      | upd k =>
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
      | snap q =>
        by_cases hq : q = q0
        · subst hq
          simp [State.getScan] at hget
          subst hget
          exact ⟨Nat.zero_le m, fun _ hlt => by exact (Nat.not_lt_zero _ hlt).elim⟩
        · simp [State.getScan, hq] at hget
          exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; simp [State.getScan, hget])
    | snapRespond hready =>
      rename_i q0 _
      cases port with
      | upd k =>
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
      | snap q =>
        by_cases hq : q = q0
        · subst hq
          simp [State.getScan] at hget
        · simp [State.getScan, hq] at hget
          exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; simp [State.getScan, hget])
    | scanRead hget0 hnext0 =>
      rename_i port0 k0 sc0
      by_cases hp : port = port0
      · subst port
        rw [State.getScan_setScan_self hget0] at hget
        cases hget
        have ⟨_, hbody⟩ := ih' port0 inactive sc0 (by rw [hs0]; exact hget0)
        refine ⟨by change sc0.next + 1 ≤ m; rw [hnext0]; exact k0.isLt, ?_⟩
        cases hprev : sc0.prev with
        | none =>
          simp only [hprev] at hbody ⊢
          intro k hk
          by_cases hk0 : k = k0
          · subst hk0
            exact ⟨t, by omega, ha0, by simp [hs0]⟩
          · have hlt : k.val < sc0.next := by
              have hne : k.val ≠ k0.val := fun h => hk0 (Fin.ext h)
              omega
            obtain ⟨r, hr, hact, hreg⟩ := hbody k hlt
            exact ⟨r, by omega, hact, by simp [hk0, hreg]⟩
        | some prev0 =>
          simp only [hprev] at hbody ⊢
          obtain ⟨c, hc, h1, h2, h3⟩ := hbody
          refine ⟨c, by omega, h1, ?_, h3⟩
          intro k hk
          by_cases hk0 : k = k0
          · subst hk0
            exact ⟨t, by omega, hc, ha0, by simp [hs0]⟩
          · have hlt : k.val < sc0.next := by
              have hne : k.val ≠ k0.val := fun h => hk0 (Fin.ext h)
              omega
            obtain ⟨r2, hr2, hcr2, hact, hreg⟩ := h2 k hlt
            exact ⟨r2, by omega, hcr2, hact, by simp [hk0, hreg]⟩
      · rw [State.getScan_setScan_ne hp] at hget
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | scanFirstPass hget0 hnext0 hprev0 =>
      rename_i port0 sc0
      by_cases hp : port = port0
      · subst port
        rw [State.getScan_setScan_self hget0] at hget
        cases hget
        have ⟨_, hbody⟩ := ih' port0 inactive sc0 (by rw [hs0]; exact hget0)
        simp only [hprev0] at hbody
        refine ⟨Nat.zero_le m, t, by omega, ?_, fun _ hlt => by exact (Nat.not_lt_zero _ hlt).elim, ?_⟩
        · intro k
          exact hbody k (by have := k.isLt; omega)
        · intro k
          obtain ⟨r1, hr1, hact1, hreg1⟩ := hbody k (by have := k.isLt; omega)
          exact ⟨⟨[r1], .cons hr1 hact1 hreg1 (by simp) (by simp) .nil⟩, by simp⟩
      · rw [State.getScan_setScan_ne hp] at hget
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | @scanClean port0 _ _ hget0 _ _ _ =>
      by_cases hp : port = port0
      · subst port
        rw [State.getScan_finishScan_self hget0] at hget
        cases hget
      · rw [State.getScan_finishScan_ne hp] at hget
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | @scanDirtyRetry port0 sc0 prev0 hget0 hnext0 hprev0 _ _ =>
      by_cases hp : port = port0
      · subst port
        rw [State.getScan_setScan_self hget0] at hget
        cases hget
        have ⟨_, hbody⟩ := ih' port0 inactive sc0 (by rw [hs0]; exact hget0)
        simp only [hprev0] at hbody
        obtain ⟨c0, hc0, h1, h2, h3⟩ := hbody
        refine ⟨Nat.zero_le m, t, by omega, ?_, fun _ hlt => by exact (Nat.not_lt_zero _ hlt).elim, ?_⟩
        · intro k
          obtain ⟨r2, hr2, _, hact2, hreg2⟩ := h2 k (by have := k.isLt; omega)
          exact ⟨r2, hr2, hact2, hreg2⟩
        · intro k
          obtain ⟨r1, hr1, _, hreg1⟩ := h1 k
          obtain ⟨r2, hr2, hcr2, hact2, hreg2⟩ := h2 k (by have := k.isLt; omega)
          obtain ⟨hseen, hmax⟩ := h3 k
          exact seenChain_updateSeen (hc := hc0) (ht := Nat.le_of_succ_le ht)
            hr1 hr2 hcr2 hreg1 hact2 hreg2 hseen hmax
      · rw [State.getScan_setScan_ne hp] at hget
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)
    | @scanBorrow port0 _ _ _ _ _ _ _ _ hget0 _ _ _ _ =>
      by_cases hp : port = port0
      · subst port
        rw [State.getScan_finishScan_self hget0] at hget
        cases hget
      · rw [State.getScan_finishScan_ne hp] at hget
        exact scanInv_lift (ht := ht) ih' inactive (by rw [hs0]; exact hget)

/-- Any `scanClean` transition certifies a concrete cut time `c ≤ t` between the two
collect passes where the actual register vector `(tr.state c).regs` equals both
collected vectors `prev` and `sc.curr`. -/
theorem scanClean_certifies_cut {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (ht : t < tr.len) {port : Port m p} {sc : ScanState V m}
    {prev : Fin m → RegVal V m}
    (inactive : tr.ScanInactiveAtStart port)
    (hget : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (hnext : sc.next = m)
    (hprev : sc.prev = some prev)
    (heq : ∀ k : Fin m, (prev k).tag = (sc.curr k).tag) :
    ∃ c : Nat, ∃ _ : c ≤ t,
      (∀ k : Fin m, ∃ r1 : Nat, ∃ _ : r1 < c,
        tr.act ⟨r1, by omega⟩ = .scanRead port k ∧
        prev k = (tr.state ⟨r1, by omega⟩).regs k) ∧
      (∀ k : Fin m, ∃ r2 : Nat, ∃ _ : r2 < t, c ≤ r2 ∧
        tr.act ⟨r2, by omega⟩ = .scanRead port k ∧
        sc.curr k = (tr.state ⟨r2, by omega⟩).regs k) ∧
      (∀ k : Fin m,
        (tr.state ⟨c, by omega⟩).regs k = prev k ∧
        (tr.state ⟨c, by omega⟩).regs k = sc.curr k) := by
  have ⟨_, hbody⟩ := trace_scanInv tr t (Nat.le_of_lt ht) port inactive sc hget
  simp only [hprev] at hbody
  obtain ⟨c, hc, h1, h2, _⟩ := hbody
  refine ⟨c, hc, h1, fun k => h2 k (by have := k.isLt; omega), ?_⟩
  intro k
  obtain ⟨r1, hr1, _, hreg1⟩ := h1 k
  obtain ⟨r2, hr2, hcr2, _, hreg2⟩ := h2 k (by have := k.isLt; omega)
  have htagEq :
      ((tr.state ⟨r1, by omega⟩).regs k).tag = ((tr.state ⟨r2, by omega⟩).regs k).tag := by
    rw [← hreg1, ← hreg2]
    exact heq k
  have hcEq := trace_regs_eq_of_tag_eq tr k (i := r1) (t := c) (j := r2)
    (Nat.le_of_lt hr1) hcr2 (by omega) htagEq
  have hr2Eq := trace_regs_eq_of_tag_eq tr k (i := r1) (t := r2) (j := r2)
    (by omega) (Nat.le_refl r2) (by omega) htagEq
  exact ⟨hcEq.trans hreg1.symm, (hcEq.trans hr2Eq.symm).trans hreg2.symm⟩

/-- The four-tag test is justified by reads of the same register by this
scan port. Strict timestamps and tags follow from the seen-list invariant. -/
theorem borrowing_reads_four_tags {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (ht : t < tr.len) {port : Port m p} {k : Fin m} {sc : ScanState V m}
    {prev : Fin m → RegVal V m} {r0 r1 r2 r3 : RegVal V m} {rest : List (RegVal V m)}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (previous : sc.prev = some prev)
    (four : updateSeen prev sc.curr sc.seen k = r0 :: r1 :: r2 :: r3 :: rest) :
    ∃ t0 t1 t2 t3 : Nat, ∃ (_ : t0 < t1) (_ : t1 < t2) (_ : t2 < t3) (_ : t3 < t),
      tr.act ⟨t0, by omega⟩ = .scanRead port k ∧
      tr.act ⟨t1, by omega⟩ = .scanRead port k ∧
      tr.act ⟨t2, by omega⟩ = .scanRead port k ∧
      tr.act ⟨t3, by omega⟩ = .scanRead port k ∧
      r0 = (tr.state ⟨t0, by omega⟩).regs k ∧
      r1 = (tr.state ⟨t1, by omega⟩).regs k ∧
      r2 = (tr.state ⟨t2, by omega⟩).regs k ∧
      r3 = (tr.state ⟨t3, by omega⟩).regs k ∧
      r0.tag < r1.tag ∧ r1.tag < r2.tag ∧ r2.tag < r3.tag := by
  have ⟨_, body⟩ := trace_scanInv tr t (Nat.le_of_lt ht) port inactive sc scanning
  simp only [previous] at body
  obtain ⟨c, before, older, current, seen⟩ := body
  obtain ⟨old, oldBefore, _, oldRecord⟩ := older k
  obtain ⟨new, newBefore, nextPass, read, newRecord⟩ := current k (by rw [complete]; exact k.isLt)
  obtain ⟨times, chain⟩ := (seenChain_updateSeen (hc := before) (ht := Nat.le_of_lt ht)
    oldBefore newBefore nextPass oldRecord read newRecord (seen k).1 (seen k).2).1
  rw [four] at chain
  cases chain with
  | @cons _ t0 _ _ ht0 read0 record0 tags0 times0 tail0 =>
    cases tail0 with
    | @cons _ t1 _ _ ht1 read1 record1 tags1 times1 tail1 =>
      cases tail1 with
      | @cons _ t2 _ _ ht2 read2 record2 tags2 times2 tail2 =>
        cases tail2 with
        | @cons _ t3 _ _ ht3 read3 record3 _ _ _ =>
          exact ⟨t0, t1, t2, t3, times0 _ (by simp), times1 _ (by simp),
            times2 _ (by simp), ht3, read0, read1, read2, read3, record0, record1, record2,
            record3, tags0 _ (by simp), tags1 _ (by simp), tags2 _ (by simp)⟩

/-- The third observed view is the value of the middle of three concrete
publication writes by the same writer. No publication is inferred from
data equality, which may also occur when a writer writes the same value. -/
theorem borrowed_view_publication {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (ht : t < tr.len) {port : Port m p} {k : Fin m} {sc : ScanState V m}
    {prev : Fin m → RegVal V m} {r0 r1 r2 r3 : RegVal V m} {rest : List (RegVal V m)}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (previous : sc.prev = some prev)
    (four : updateSeen prev sc.curr sc.seen k = r0 :: r1 :: r2 :: r3 :: rest) :
    ∃ firstRead w1 w2 w3 : Nat, ∃ (_ : firstRead ≤ w1) (_ : w1 < w2) (_ : w2 < w3)
        (_ : w3 < t),
      tr.act ⟨firstRead, by omega⟩ = .scanRead port k ∧
      tr.act ⟨w1, by omega⟩ = .updWrite k ∧
      tr.act ⟨w2, by omega⟩ = .updWrite k ∧
      tr.act ⟨w3, by omega⟩ = .updWrite k ∧
      (tr.state ⟨w2 + 1, by omega⟩).regs k = r2 := by
  obtain ⟨a, b, c, d, ab, bc, cd, before, first, _, _, _, ea, eb, ec, ed, tAB, tBC, tCD⟩ :=
    borrowing_reads_four_tags tr ht inactive scanning complete previous four
  rw [ea, eb] at tAB
  rw [eb, ec] at tBC
  rw [ec, ed] at tCD
  obtain ⟨w1, w2, w3, aw1, w1b, bw2, w2c, cw3, w3d,
      h1, h2, h3, _, middle, _⟩ :=
    four_tag_writes tr k (Nat.le_of_lt ab) (Nat.le_of_lt bc) (Nat.le_of_lt cd)
      (by omega) tAB tBC tCD
  exact ⟨a, w1, w2, w3, aw1, by omega, by omega, by omega,
    first, h1, h2, h3, middle.trans ec.symm⟩

/-- The donor starts after the borrowing operation starts, completes its
embedded scan before writing, and is acknowledged before the borrowing
scan chooses the view. All boundaries come from actual writer steps. -/
theorem Trace.borrowed_donor {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (ht : t < tr.len) {port : Port m p} {writer : Fin m} {sc : ScanState V m}
    {prev : Fin m → RegVal V m} {r0 r1 r2 r3 : RegVal V m} {rest : List (RegVal V m)}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (previous : sc.prev = some prev)
    (four : updateSeen prev sc.curr sc.seen writer = r0 :: r1 :: r2 :: r3 :: rest) :
    ∃ beg finish write ack : Nat, ∃ (_ : 0 < beg) (_ : beg < finish) (_ : finish < write)
        (_ : write < ack) (_ : ack < t),
      (tr.act ⟨beg, by omega⟩).Invokes (.upd writer) ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.upd writer) ∧
      tr.act ⟨write, by omega⟩ = .updWrite writer ∧
      tr.act ⟨ack, by omega⟩ = .updRespond writer ∧
      (∀ (i : Nat) (_ : beg < i) (_ : i ≤ finish), tr.stageAt writer i (by omega) = .collecting) ∧
      ∃ value, (tr.state ⟨finish + 1, by omega⟩).upd writer = .readyWrite value r2.view := by
  obtain ⟨_, w1, w2, w3, _, w12, w23, wt, _, first, second, third, middle⟩ :=
    borrowed_view_publication tr ht inactive scanning complete previous four
  obtain ⟨beg, finish, begAfter, invBefore, doneBefore, invoked, done, collecting, payload⟩ :=
    tr.embedded_view_between_writes writer w12 (by omega) first second
  obtain ⟨next, nextDone, nextAfter, nextBefore, doneBeforeNext, nextInvokes, _, _, _⟩ :=
    tr.embedded_scan_between_writes writer w23 (by omega) second third
  obtain ⟨ack, ackAfter, ackBefore, acknowledges⟩ :=
    tr.ack_before_invocation writer nextAfter (by omega) second nextInvokes
  rw [middle] at payload
  exact ⟨beg, finish, w2, ack, by omega, invBefore, doneBefore, ackAfter,
    by omega, invoked, done, second, acknowledges, collecting, payload⟩

/-- In the full execution, the stable snapshot cut is no earlier than the
actual invocation. The suffix prevents reads from older calls being used. -/
theorem Trace.clean_cut_after_invocation {V : Type} {m p : Nat} (tr : Trace V m p)
    {start : Nat} (startBound : start < tr.len) {port : Port m p}
    (invokes : (tr.act ⟨start, startBound⟩).Invokes port)
    {offset : Nat} (offsetBound : offset < tr.len - start) {sc : ScanState V m}
    {prev : Fin m → RegVal V m}
    (scanning : (tr.state ⟨start + offset, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (previous : sc.prev = some prev)
    (same : ∀ k, (prev k).tag = (sc.curr k).tag) :
    ∃ c : Nat, ∃ (_ : start ≤ c) (_ : c ≤ start + offset),
      ∀ k, (tr.state ⟨c, by omega⟩).regs k = sc.curr k := by
  have inactive := tr.suffix_inactive_of_invoke startBound invokes
  obtain ⟨c, through, _, _, registers⟩ :=
    scanClean_certifies_cut (tr.suffix start (Nat.le_of_lt startBound))
      offsetBound inactive scanning complete previous same
  exact ⟨start + c, by omega, by omega, fun k => (registers k).2⟩

/-- Expand the suffix evidence to absolute action positions. In particular,
the scan whose response was borrowed finishes before the borrower returns. -/
theorem Trace.borrowed_donor_after_invocation {V : Type} {m p : Nat} (tr : Trace V m p)
    {start : Nat} (startBound : start < tr.len) {port : Port m p}
    (invokes : (tr.act ⟨start, startBound⟩).Invokes port)
    {offset : Nat} (offsetBound : offset < tr.len - start) {writer : Fin m} {sc : ScanState V m}
    {prev : Fin m → RegVal V m} {r0 r1 r2 r3 : RegVal V m} {rest : List (RegVal V m)}
    (scanning : (tr.state ⟨start + offset, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (previous : sc.prev = some prev)
    (four : updateSeen prev sc.curr sc.seen writer = r0 :: r1 :: r2 :: r3 :: rest) :
    ∃ beg finish write ack : Nat, ∃ (_ : start < beg) (_ : beg < finish) (_ : finish < write)
        (_ : write < ack) (_ : ack < start + offset),
      (tr.act ⟨beg, by omega⟩).Invokes (.upd writer) ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.upd writer) ∧
      tr.act ⟨write, by omega⟩ = .updWrite writer ∧
      tr.act ⟨ack, by omega⟩ = .updRespond writer ∧
      ∃ value, (tr.state ⟨finish + 1, by omega⟩).upd writer = .readyWrite value r2.view := by
  let suffix := tr.suffix start (Nat.le_of_lt startBound)
  have inactive : suffix.ScanInactiveAtStart port := tr.suffix_inactive_of_invoke startBound invokes
  obtain ⟨beg, finish, write, ack, begins, finishes, writes, acks, returns,
      donor, done, publish, reply, _, value, result⟩ :=
    suffix.borrowed_donor offsetBound inactive scanning complete previous four
  exact ⟨start + beg, start + finish, start + write, start + ack,
    by omega, by omega, by omega, by omega, by omega, donor, done, publish, reply, value,
    by simpa only [suffix, Trace.suffix, Nat.add_assoc] using result⟩

/-- A completed embedded scan stores its view in the pending update.
A completed external scan stores it in its reply buffer. -/
def State.scanResult {V : Type} {m p : Nat}
    (s : State V m p) : Port m p → Option (Fin m → V)
  | .upd k =>
    match s.upd k with
    | .readyWrite _ view => some view
    | _ => none
  | .snap q =>
    match s.snap q with
    | .readyResp view => some view
    | _ => none

private theorem State.finishScan_result {V : Type} {m p : Nat}
    {s : State V m p} {port : Port m p} {sc : ScanState V m} (view : Fin m → V)
    (scanning : s.getScan port = some sc) :
    (s.finishScan port view).scanResult port = some view := by
  cases port with
  | upd writer =>
    cases phase : s.upd writer <;>
      simp [State.getScan, phase] at scanning
    simp [State.finishScan, State.scanResult, phase]
  | snap reader =>
    cases phase : s.snap reader <;>
      simp [State.getScan, phase] at scanning
    simp [State.finishScan, State.scanResult, phase]

private theorem Step.finish_scan_cases {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (done : a.FinishesScan port) :
    (∃ sc previous, s.getScan port = some sc ∧ sc.next = m ∧ sc.prev = some previous ∧
      (∀ k, (previous k).tag = (sc.curr k).tag) ∧
        t.scanResult port = some (fun k => (sc.curr k).val)) ∨
      ∃ sc previous, s.getScan port = some sc ∧ sc.next = m ∧ sc.prev = some previous ∧
        ∃ writer r0 r1 r2 r3 rest,
          updateSeen previous sc.curr sc.seen writer = r0 :: r1 :: r2 :: r3 :: rest ∧
          t.scanResult port = some r2.view := by
  cases done with
  | clean port =>
    cases step with
    | scanClean scans count prev tags =>
      exact Or.inl ⟨_, _, scans, count, prev, tags, State.finishScan_result _ scans⟩
  | borrowed port writer =>
    cases step with
    | scanBorrow scans count prev _ seen =>
      exact Or.inr ⟨_, _, scans, count, prev, writer, _, _, _, _, _, seen,
        State.finishScan_result _ scans⟩

def SnapPhase.stage {V : Type} {m : Nat} : SnapPhase V m → WriterStage
  | .idle => .idle
  | .scanning _ => .collecting
  | .readyResp _ => .ready

private inductive ReaderEdge {V : Type} {m p : Nat} (reader : Fin p) :
    SnapPhase V m → Action V m p → SnapPhase V m → Prop where
  | same (phase : SnapPhase V m) (action : Action V m p) : ReaderEdge reader phase action phase
  | invoke (sc : ScanState V m) : ReaderEdge reader .idle (.snapInvoke reader) (.scanning sc)
  | collect (old next : ScanState V m) (action : Action V m p) :
      ReaderEdge reader (.scanning old) action (.scanning next)
  | finished {a} (sc : ScanState V m) (view : Fin m → V) (label : a.FinishesScan (.snap reader)) :
      ReaderEdge reader (.scanning sc) a (.readyResp view)
  | reply (view : Fin m → V) : ReaderEdge reader (.readyResp view) (.snapRespond reader view) .idle

private theorem State.reader_edge_setScan {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (next : ScanState V m) (reader : Fin p)
    (action : Action V m p) :
    ReaderEdge reader (s.snap reader) action ((s.setScan port next).snap reader) := by
  cases port with
  | upd k => cases h : s.upd k <;> simpa [State.setScan, h] using ReaderEdge.same (s.snap reader) action
  | snap q =>
    by_cases same : reader = q
    · subst reader
      cases h : s.snap q with
      | scanning sc =>
        simpa [State.setScan, h] using (ReaderEdge.collect sc next action : ReaderEdge q _ _ _)
      | idle | readyResp => simpa [State.setScan, h] using ReaderEdge.same (s.snap q) action
    · cases h : s.snap q <;>
        simpa [State.setScan, h, same] using ReaderEdge.same (s.snap reader) action

private theorem State.reader_edge_finishScan {V : Type} {m p : Nat}
    (s : State V m p) (port : Port m p) (view : Fin m → V) (reader : Fin p)
    {a : Action V m p} (finished : a.FinishesScan port) :
    ReaderEdge reader (s.snap reader) a ((s.finishScan port view).snap reader) := by
  cases port with
  | upd k =>
    cases h : s.upd k <;> simpa [State.finishScan, h] using ReaderEdge.same (s.snap reader) a
  | snap q =>
    by_cases same : reader = q
    · subst reader
      cases h : s.snap q with
      | scanning sc => simpa [State.finishScan, h] using ReaderEdge.finished sc view finished
      | idle | readyResp =>
        simpa [State.finishScan, h] using ReaderEdge.same (s.snap q) a
    · cases h : s.snap q <;>
        simpa [State.finishScan, h, same] using ReaderEdge.same (s.snap reader) a

private theorem Step.reader_edge {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (reader : Fin p) :
    ReaderEdge reader (s.snap reader) a (t.snap reader) := by
  cases step with
  | updInvoke | updWrite | updRespond => exact .same _ _
  | @snapInvoke q idle =>
    by_cases same : reader = q
    · subst reader
      simpa [idle] using ReaderEdge.invoke (reader := q) (ScanState.init s.baseline)
    · simpa [same] using ReaderEdge.same (s.snap reader) (.snapInvoke q)
  | @snapRespond q view ready =>
    by_cases same : reader = q
    · subst reader
      simpa [ready] using (ReaderEdge.reply view : ReaderEdge q _ _ _)
    · simpa [same] using ReaderEdge.same (s.snap reader) (.snapRespond q view)
  | scanRead _ _ | scanFirstPass _ _ _ | scanDirtyRetry _ _ _ _ _ =>
    exact s.reader_edge_setScan _ _ reader _
  | scanClean _ _ _ _ => exact s.reader_edge_finishScan _ _ reader (.clean _)
  | scanBorrow _ _ _ _ _ => exact s.reader_edge_finishScan _ _ reader (.borrowed _ _)

private theorem ReaderEdge.entered_ready {V : Type} {m p : Nat} {q : Fin p}
    {s t : SnapPhase V m} {a : Action V m p} (move : ReaderEdge q s a t)
    (before : s.stage ≠ .ready) (after : t.stage = .ready) :
    s.stage = .collecting ∧ a.FinishesScan (.snap q) := by
  cases move with
  | same => exact (before after).elim
  | finished _ _ why => exact ⟨rfl, why⟩
  | invoke | collect | reply => cases after

private theorem ReaderEdge.entered_collecting {V : Type} {m p : Nat} {q : Fin p}
    {s t : SnapPhase V m} {a : Action V m p} (move : ReaderEdge q s a t)
    (before : s.stage ≠ .collecting) (after : t.stage = .collecting) :
    s.stage = .idle ∧ a = .snapInvoke q := by
  cases move with
  | same => exact (before after).elim
  | invoke => exact ⟨rfl, rfl⟩
  | collect => exact (before rfl).elim
  | finished | reply => cases after

private theorem ReaderEdge.ready_payload {V : Type} {m p : Nat} {q : Fin p}
    {s t : SnapPhase V m} {a : Action V m p} (move : ReaderEdge q s a t)
    {view : Fin m → V} (after : t = .readyResp view) (before : s.stage = .ready) :
    s = .readyResp view := by
  cases move with
  | same => exact after
  | finished => cases before
  | invoke | collect | reply => cases after

private theorem Step.snapshot_response_ready {V : Type} {m p : Nat} {s t : State V m p}
    {q : Fin p} {view : Fin m → V} (step : Step s (.snapRespond q view) t) :
    s.snap q = .readyResp view := by
  cases step with
  | snapRespond ready => exact ready

private def Trace.readerStageAt {V : Type} {m p : Nat} (tr : Trace V m p)
    (reader : Fin p) (time : Nat) (bound : time ≤ tr.len) : WriterStage :=
  ((tr.state ⟨time, Nat.lt_succ_of_le bound⟩).snap reader).stage

private theorem Trace.reader_payload_unchanged {V : Type} {m p : Nat} (tr : Trace V m p)
    (reader : Fin p) {a b : Nat} (ordered : a ≤ b) (bound : b ≤ tr.len)
    {view : Fin m → V} (ready : (tr.state ⟨b, by omega⟩).snap reader = .readyResp view)
    (stays : ∀ (i : Nat) (_ : a ≤ i) (_ : i ≤ b), tr.readerStageAt reader i (by omega) = .ready) :
    (tr.state ⟨a, by omega⟩).snap reader = .readyResp view := by
  induction ordered with
  | refl => exact ready
  | @step j before ih =>
    have previous := ((tr.valid ⟨j, by omega⟩).reader_edge reader).ready_payload ready
      (stays j before (Nat.le_succ j))
    exact ih (by omega) previous (fun i lo hi => stays i lo (by omega))

/-- Recover the buffered view and its own invocation from an actual external
scan response. Earlier operations of the same reader cannot supply it. -/
theorem Trace.scan_response_interval {V : Type} {m p : Nat} (tr : Trace V m p)
    (reader : Fin p) {t : Nat} (bound : t < tr.len)
    (initial : (tr.state ⟨0, by omega⟩).snap reader = .idle)
    {view : Fin m → V} (responds : tr.act ⟨t, bound⟩ = .snapRespond reader view) :
    ∃ beg finish : Nat, ∃ (_ : beg < finish) (_ : finish < t),
      tr.act ⟨beg, by omega⟩ = .snapInvoke reader ∧
      (tr.act ⟨finish, by omega⟩).FinishesScan (.snap reader) ∧
      (tr.state ⟨finish + 1, by omega⟩).scanResult (.snap reader) = some view ∧
      (∀ (i : Nat) (_ : beg < i) (_ : i ≤ finish), tr.readerStageAt reader i (by omega) = .collecting) ∧
      (∀ (i : Nat) (_ : finish < i) (_ : i ≤ t), tr.readerStageAt reader i (by omega) = .ready) := by
  have responseStep := tr.valid ⟨t, bound⟩
  rw [responds] at responseStep
  have buffered := responseStep.snapshot_response_ready
  have startStage : tr.readerStageAt reader 0 (by omega) = .idle := by
    unfold Trace.readerStageAt
    rw [initial]
    rfl
  have ready : tr.readerStageAt reader t (by omega) = .ready := by
    change ((tr.state ⟨t, by omega⟩).snap reader).stage = .ready
    rw [buffered]
    rfl
  obtain ⟨finish, _, finishBefore, different, staysReady⟩ :=
    last_entrance (tr.readerStageAt reader) (Nat.zero_le t) (Nat.le_of_lt bound)
      .ready (by rw [startStage]; decide) ready
  have finishEdge := (tr.valid ⟨finish, by omega⟩).reader_edge reader
  obtain ⟨collecting, done⟩ := finishEdge.entered_ready different
    (staysReady (finish + 1) (by omega) (by omega))
  obtain ⟨beg, _, begBefore, different, staysCollecting⟩ :=
    last_entrance (tr.readerStageAt reader) (Nat.zero_le finish) (by omega)
      .collecting (by rw [startStage]; decide) collecting
  have invokeEdge := (tr.valid ⟨beg, by omega⟩).reader_edge reader
  obtain ⟨_, invoke⟩ := invokeEdge.entered_collecting different
    (staysCollecting (beg + 1) (by omega) (by omega))
  have same := tr.reader_payload_unchanged reader (Nat.succ_le_of_lt finishBefore)
    (Nat.le_of_lt bound) buffered (fun i lower upper => staysReady i (by omega) upper)
  exact ⟨beg, finish, begBefore, finishBefore, invoke, done,
    by simp [State.scanResult, same], staysCollecting, staysReady⟩

/-- Every completed scan, including an embedded scan, returns a vector that
occurs at a real register boundary between its invocation and completion. -/
theorem Trace.completed_scan_has_cut {V : Type} {m p : Nat} (tr : Trace V m p)
    (finish : Nat) (finishBound : finish < tr.len)
    {start : Nat} (ordered : start < finish) {port : Port m p}
    (invokes : (tr.act ⟨start, by omega⟩).Invokes port)
    (done : (tr.act ⟨finish, finishBound⟩).FinishesScan port)
    {view : Fin m → V} (observed : (tr.state ⟨finish + 1, by omega⟩).scanResult port = some view) :
    ∃ cut : Nat, ∃ (_ : start ≤ cut) (_ : cut ≤ finish),
      view = fun k => ((tr.state ⟨cut, by omega⟩).regs k).val := by
  induction finish using Nat.strongRecOn generalizing start port view with
  | ind finish earlier =>
    let offset := finish - start
    have offsetBound : offset < tr.len - start := by dsimp [offset]; omega
    have clock : start + offset = finish := by dsimp [offset]; omega
    have startBound : start < tr.len := by omega
    rcases (tr.valid ⟨finish, finishBound⟩).finish_scan_cases done with
      ⟨sc, prev, scans, count, prevHit, equal, buffer⟩ |
      ⟨sc, prev, scans, count, prevHit, writer, r0, r1, r2, r3, tail, seen, buffer⟩
    · have atOffset : (tr.state ⟨start + offset, by omega⟩).getScan port = some sc := by
        simpa only [clock] using scans
      obtain ⟨cut, after, before, registers⟩ :=
        tr.clean_cut_after_invocation startBound invokes offsetBound atOffset count prevHit equal
      have result := Option.some.inj (observed.symm.trans buffer)
      refine ⟨cut, after, by omega, ?_⟩
      rw [result]
      funext k
      exact (congrArg RegVal.val (registers k)).symm
    · have atOffset : (tr.state ⟨start + offset, by omega⟩).getScan port = some sc := by
        simpa only [clock] using scans
      obtain ⟨donor, donorFinish, _, ack, donorAfter, donorBefore, _, _,
        ackBefore, donorInvokes, donorDone, _, _, value, returned⟩ :=
        tr.borrowed_donor_after_invocation startBound invokes offsetBound atOffset count prevHit seen
      have payload : (tr.state ⟨donorFinish + 1, by omega⟩).scanResult (.upd writer) = some r2.view := by
        simp [State.scanResult, returned]
      obtain ⟨cut, after, before, atCut⟩ :=
        earlier donorFinish (by omega) (by omega) donorBefore donorInvokes donorDone payload
      exact ⟨cut, by omega, by omega, (Option.some.inj (observed.symm.trans buffer)).trans atCut⟩

/-- Every external scan response equals the snapshot vector at a cut
between the matching invocation and the actual response. -/
theorem Trace.scan_response_has_cut {V : Type} {m p : Nat} (tr : Trace V m p)
    (reader : Fin p) {t : Nat} (bound : t < tr.len) {view : Fin m → V}
    (initial : (tr.state ⟨0, by omega⟩).snap reader = .idle)
    (responds : tr.act ⟨t, bound⟩ = .snapRespond reader view) :
    ∃ beg cut : Nat, ∃ (_ : beg < cut) (_ : cut ≤ t),
      tr.act ⟨beg, by omega⟩ = .snapInvoke reader ∧
        (view = fun k => ((tr.state ⟨cut, by omega⟩).regs k).val) ∧
        (∀ (i : Nat) (_ : beg < i) (_ : i ≤ t), tr.readerStageAt reader i (by omega) ≠ .idle) := by
  obtain ⟨beg, finish, ordered, finishesBefore, invokes, done, result, collects, buffered⟩ :=
    tr.scan_response_interval reader bound initial responds
  have invoke : (tr.act ⟨beg, by omega⟩).Invokes (.snap reader) :=
    invokes.symm ▸ Action.Invokes.snapshot reader
  obtain ⟨cut, after, before, payload⟩ :=
    tr.completed_scan_has_cut finish (by omega) ordered invoke done result
  have occupied (i : Nat) (after : beg < i) (before : i ≤ t) :
      tr.readerStageAt reader i (by omega) ≠ .idle := by
    by_cases collecting : i ≤ finish
    · rw [collects i after collecting]
      decide
    · rw [buffered i (by omega) before]
      decide
  by_cases later : beg < cut
  · exact ⟨beg, cut, later, by omega, invokes, payload, occupied⟩
  · have same : cut = beg := by omega
    subst cut
    refine ⟨beg, beg + 1, by omega, by omega, invokes, ?_, occupied⟩
    funext k
    have noWrite := step_regs_eq_or_updWrite (tr.valid ⟨beg, by omega⟩) k
    rcases noWrite with unchanged | ⟨act, _⟩
    · exact congrFun payload k |>.trans (congrArg RegVal.val unchanged).symm
    · rw [invokes] at act
      cases act

section ScanBudget

open scoped BigOperators

private def seenSize {V : Type} {m : Nat} (seen : Fin m → List (RegVal V m)) : Nat :=
  ∑ k, (seen k).length

/-- Maximum remaining full-pass slots, including the current pass. -/
def ScanState.collectsLeft {V : Type} {m : Nat} (sc : ScanState V m) : Nat :=
  match sc.prev with
  | none => 2 * m + 2
  | some _ => 3 * m - seenSize sc.seen + 1

/-- Credit for primitive register reads in the current or later passes. -/
def ScanState.readCredit {V : Type} {m : Nat} (sc : ScanState V m) : Nat :=
  sc.collectsLeft * m - sc.next

/-- Credit for scanner steps includes one local decision at the end of each pass. -/
def ScanState.stepCredit {V : Type} {m : Nat} (sc : ScanState V m) : Nat :=
  sc.collectsLeft * (m + 1) - sc.next

private theorem dirty_collect_charges {V : Type} {m : Nat}
    (prev curr : Fin m → RegVal V m) (seen : Fin m → List (RegVal V m))
    (mono : ∀ k, (prev k).tag ≤ (curr k).tag)
    (different : ∃ k, (prev k).tag ≠ (curr k).tag) :
    seenSize seen + 1 ≤ seenSize (updateSeen prev curr seen) := by
  classical
  have counts : seenSize (updateSeen prev curr seen) = seenSize seen +
      ∑ k : Fin m, if (prev k).tag < (curr k).tag then 1 else 0 := by
    simp only [seenSize, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    by_cases increases : (prev k).tag < (curr k).tag <;> simp [updateSeen, increases]
  obtain ⟨k, different⟩ := different
  have strict := Nat.lt_of_le_of_ne (mono k) different
  have one : (if (prev k).tag < (curr k).tag then 1 else 0) ≤
      ∑ j : Fin m, if (prev j).tag < (curr j).tag then 1 else 0 :=
    Finset.single_le_sum
      (f := fun j : Fin m => if (prev j).tag < (curr j).tag then 1 else 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  simp only [ite_eq_left strict] at one
  omega

private theorem bounded_seen_size {V : Type} {m : Nat}
    (seen : Fin m → List (RegVal V m)) (waiting : ∀ k, (seen k).length < 4) :
    seenSize seen ≤ 3 * m := by
  have sumBound : seenSize seen ≤ ∑ _ : Fin m, 3 :=
    Finset.sum_le_sum (fun k _ => Nat.le_of_lt_succ (waiting k))
  simpa [Finset.sum_const, Nat.mul_comm] using sumBound

/-- The decoder compares two real observations of the same register, so its
tag difference can only be a strict increase. -/
theorem Trace.complete_collect_monotone {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (bound : t < tr.len) {port : Port m p} {sc : ScanState V m}
    {prev : Fin m → RegVal V m}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (earlier : sc.prev = some prev) :
    ∀ k, (prev k).tag ≤ (sc.curr k).tag := by
  intro k
  have ⟨_, body⟩ := trace_scanInv tr t (Nat.le_of_lt bound) port inactive sc scanning
  simp only [earlier] at body
  obtain ⟨c, before, old, new, _⟩ := body
  obtain ⟨r1, r1Before, _, first⟩ := old k
  obtain ⟨r2, r2Before, later, _, second⟩ := new k (by rw [complete]; exact k.isLt)
  rw [first, second]
  exact trace_tag_mono tr k (by omega) (by omega)

/-- Each permitted dirty retry spends a pass slot, derived from the actual
reads and the seen-list lengths checked by the transition guard. -/
theorem Trace.dirty_retry_spends_slot {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (bound : t < tr.len) {port : Port m p} {sc : ScanState V m}
    {prev : Fin m → RegVal V m}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (earlier : sc.prev = some prev)
    (different : ∃ k, (prev k).tag ≠ (sc.curr k).tag)
    (waiting : ∀ k, (updateSeen prev sc.curr sc.seen k).length < 4) :
    3 * m - seenSize (updateSeen prev sc.curr sc.seen) + 1 < sc.collectsLeft := by
  have grows := dirty_collect_charges prev sc.curr sc.seen
    (tr.complete_collect_monotone bound inactive scanning complete earlier) different
  have after := bounded_seen_size _ waiting
  simp only [ScanState.collectsLeft, earlier]
  omega

private theorem ScanState.collectsLeft_pos {V : Type} {m : Nat} (sc : ScanState V m) :
    1 ≤ sc.collectsLeft := by
  cases earlier : sc.prev <;> simp [ScanState.collectsLeft, earlier]

/-- Reading one register spends one primitive-access credit and one
scanner-step credit, including on the last read of a collect. -/
theorem scan_read_spends_credit {V : Type} {m : Nat} (sc : ScanState V m)
    (k : Fin m) (reading : sc.next = k.val) (sample : RegVal V m) :
    let next := { sc with next := sc.next + 1, curr := setAt sc.curr k sample }
    next.readCredit + 1 = sc.readCredit ∧ next.stepCredit + 1 = sc.stepCredit := by
  have first : m ≤ sc.collectsLeft * m := by
    simpa using Nat.mul_le_mul_right m sc.collectsLeft_pos
  have second : m + 1 ≤ sc.collectsLeft * (m + 1) := by
    simpa using Nat.mul_le_mul_right (m + 1) sc.collectsLeft_pos
  have inside := k.isLt
  change sc.collectsLeft * m - (sc.next + 1) + 1 = sc.collectsLeft * m - sc.next ∧
    sc.collectsLeft * (m + 1) - (sc.next + 1) + 1 = sc.collectsLeft * (m + 1) - sc.next
  omega

private theorem ScanState.reset_spends_check {V : Type} {m : Nat}
    (sc next : ScanState V m) (completed : sc.next = m) (reset : next.next = 0)
    (slot : next.collectsLeft < sc.collectsLeft) :
    next.readCredit ≤ sc.readCredit ∧ next.stepCredit + 1 ≤ sc.stepCredit := by
  have reads := Nat.mul_le_mul_right m (Nat.succ_le_of_lt slot)
  have steps := Nat.mul_le_mul_right (m + 1) (Nat.succ_le_of_lt slot)
  rw [Nat.succ_mul] at reads steps
  simp only [ScanState.readCredit, ScanState.stepCredit, completed, reset, Nat.sub_zero]
  omega

/-- Completing the first pass installs exactly one observed tag per writer
and spends one local comparison step. -/
theorem first_pass_spends_check {V : Type} {m : Nat} (sc : ScanState V m)
    (completed : sc.next = m) (first : sc.prev = none) :
    let next : ScanState V m :=
      ⟨0, sc.curr, some sc.curr, fun k => [sc.curr k]⟩
    next.readCredit ≤ sc.readCredit ∧ next.stepCredit + 1 ≤ sc.stepCredit := by
  apply sc.reset_spends_check _ completed rfl
  simp only [ScanState.collectsLeft, first, seenSize, List.length_singleton,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]
  omega

/-- A dirty retry can continue computing, but its new collect cannot exceed
the remaining access budget. The local comparison costs a scanner step. -/
theorem Trace.dirty_retry_spends_check {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (bound : t < tr.len) {port : Port m p} {sc : ScanState V m}
    {prev : Fin m → RegVal V m}
    (inactive : tr.ScanInactiveAtStart port)
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (complete : sc.next = m) (earlier : sc.prev = some prev)
    (different : ∃ k, (prev k).tag ≠ (sc.curr k).tag)
    (waiting : ∀ k, (updateSeen prev sc.curr sc.seen k).length < 4) :
    let next : ScanState V m := ⟨0, sc.curr, some sc.curr, updateSeen prev sc.curr sc.seen⟩
    next.readCredit ≤ sc.readCredit ∧ next.stepCredit + 1 ≤ sc.stepCredit :=
  sc.reset_spends_check _ complete rfl
    (tr.dirty_retry_spends_slot bound inactive scanning complete earlier different waiting)

def Action.readCost {V : Type} {m p : Nat} (port : Port m p) : Action V m p → Nat
  | .scanRead reader _ => if reader = port then 1 else 0
  | _ => 0

def Action.scanWorkCost {V : Type} {m p : Nat} (port : Port m p) : Action V m p → Nat
  | .scanRead reader _ | .scanFirstPass reader | .scanDirtyRetry reader
  | .scanClean reader | .scanBorrow reader _ => if reader = port then 1 else 0
  | _ => 0

private inductive ScanMove {V : Type} {m p : Nat} (port : Port m p) (sc : ScanState V m) :
    Action V m p → ScanState V m → Prop where
  | unchanged {a} (notRead : a.readCost port = 0) (notWork : a.scanWorkCost port = 0) :
      ScanMove port sc a sc
  | read (k : Fin m) (correct : sc.next = k.val) (sample : RegVal V m) :
      ScanMove port sc (.scanRead port k)
        { sc with next := sc.next + 1, curr := setAt sc.curr k sample }
  | first (done : sc.next = m) (first : sc.prev = none) :
      ScanMove port sc (.scanFirstPass port) ⟨0, sc.curr, some sc.curr, fun k => [sc.curr k]⟩
  | retry {prev} (done : sc.next = m) (previous : sc.prev = some prev)
      (different : ∃ k, (prev k).tag ≠ (sc.curr k).tag)
      (waiting : ∀ k, (updateSeen prev sc.curr sc.seen k).length < 4) :
      ScanMove port sc (.scanDirtyRetry port) ⟨0, sc.curr, some sc.curr, updateSeen prev sc.curr sc.seen⟩

private theorem Step.scan_move {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} {sc next : ScanState V m}
    (step : Step s a t) (scanning : s.getScan port = some sc)
    (stillScanning : t.getScan port = some next) : ScanMove port sc a next := by
  have unchanged (same : t.getScan port = s.getScan port)
      (notRead : a.readCost port = 0) (notWork : a.scanWorkCost port = 0) :
      ScanMove port sc a next := by
    rw [same, scanning] at stillScanning
    cases stillScanning
    exact .unchanged notRead notWork
  cases step with
  | @updInvoke k _ idle | @updWrite k _ _ idle | @updRespond k idle =>
    cases port with
    | upd j =>
      by_cases same : j = k
      · subst j
        simp [State.getScan, idle] at scanning
      · apply unchanged (by simp [State.getScan, same]) rfl rfl
    | snap _ => exact unchanged rfl rfl rfl
  | @snapInvoke q idle | @snapRespond q _ idle =>
    cases port with
    | upd _ => exact unchanged rfl rfl rfl
    | snap j =>
      by_cases same : j = q
      · subst j
        simp [State.getScan, idle] at scanning
      · apply unchanged (by simp [State.getScan, same]) rfl rfl
  | @scanRead reader k current before correct =>
    by_cases same : port = reader
    · subst port
      rw [before] at scanning
      cases scanning
      rw [State.getScan_setScan_self before] at stillScanning
      cases stillScanning
      exact .read k correct _
    · exact unchanged (State.getScan_setScan_ne same)
        (by simp [Action.readCost, Ne.symm same]) (by simp [Action.scanWorkCost, Ne.symm same])
  | @scanFirstPass reader current before done first =>
    by_cases same : port = reader
    · subst port
      rw [before] at scanning
      cases scanning
      rw [State.getScan_setScan_self before] at stillScanning
      cases stillScanning
      exact .first done first
    · exact unchanged (State.getScan_setScan_ne same) rfl (by simp [Action.scanWorkCost, Ne.symm same])
  | @scanDirtyRetry reader current prev before done previous different waiting =>
    by_cases same : port = reader
    · subst port
      rw [before] at scanning
      cases scanning
      rw [State.getScan_setScan_self before] at stillScanning
      cases stillScanning
      exact .retry done previous different waiting
    · exact unchanged (State.getScan_setScan_ne same) rfl (by simp [Action.scanWorkCost, Ne.symm same])
  | @scanClean reader _ _ before _ _ _ | @scanBorrow reader _ _ _ _ _ _ _ _ before _ _ _ _ =>
    by_cases same : port = reader
    · subst port
      rw [State.getScan_finishScan_self before] at stillScanning
      cases stillScanning
    · exact unchanged (State.getScan_finishScan_ne same) rfl (by simp [Action.scanWorkCost, Ne.symm same])

/-- On an actual step during a scan, one read costs one credit. State-machine
bookkeeping and interleaving peers cannot replenish the budget. -/
theorem Trace.active_scan_credits {V : Type} {m p : Nat} (tr : Trace V m p)
    (port : Port m p) (inactive : tr.ScanInactiveAtStart port)
    {t : Nat} (bound : t < tr.len) {sc next : ScanState V m}
    (scanning : (tr.state ⟨t, by omega⟩).getScan port = some sc)
    (stillScanning : (tr.state ⟨t + 1, by omega⟩).getScan port = some next) :
    next.readCredit + (tr.act ⟨t, bound⟩).readCost port ≤ sc.readCredit ∧
    next.stepCredit + (tr.act ⟨t, bound⟩).scanWorkCost port ≤ sc.stepCredit := by
  generalize label : tr.act ⟨t, bound⟩ = a
  have step := tr.valid ⟨t, bound⟩
  rw [label] at step
  have localMove := step.scan_move scanning stillScanning
  cases localMove with
  | unchanged notRead notWork => simp [notRead, notWork]
  | read k correct sample =>
    obtain ⟨reads, steps⟩ := scan_read_spends_credit sc k correct sample
    simpa [Action.readCost, Action.scanWorkCost] using
      And.intro (Nat.le_of_eq reads) (Nat.le_of_eq steps)
  | first done first =>
    obtain ⟨reads, steps⟩ := first_pass_spends_check sc done first
    simpa [Action.readCost, Action.scanWorkCost] using And.intro reads steps
  | retry done previous different waiting =>
    obtain ⟨reads, steps⟩ := tr.dirty_retry_spends_check bound inactive scanning done previous different waiting
    simpa [Action.readCost, Action.scanWorkCost] using And.intro reads steps

/-- Count a specified cost on actual action labels in a finite interval. -/
def Trace.costFrom {V : Type} {m p : Nat} (tr : Trace V m p)
    (cost : Action V m p → Nat) (start : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => tr.costFrom cost start d +
    if present : start + d < tr.len then cost (tr.act ⟨start + d, present⟩) else 0

private theorem Step.scan_initial_credits {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (invokes : a.Invokes port) :
    ∃ sc, t.getScan port = some sc ∧
      sc.readCredit = (2 * m + 2) * m ∧ sc.stepCredit = (2 * m + 2) * (m + 1) := by
  cases invokes with
  | update k input =>
    cases step
    exact ⟨ScanState.init s.baseline, by simp [State.getScan], rfl, rfl⟩
  | snapshot q =>
    cases step
    exact ⟨ScanState.init s.baseline, by simp [State.getScan], rfl, rfl⟩

/-- For every active prefix of a scan that began with the very first action
of this fragment, count the reads and local instructions on the actual
trace. The bounds exclude a possible final decision action. -/
private theorem Trace.active_scan_remaining {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) (nonempty : 0 < tr.len)
    (invokes : (tr.act ⟨0, nonempty⟩).Invokes port)
    {d : Nat} (bound : 1 + d ≤ tr.len)
    (active : ∀ (i : Nat) (_ : 1 ≤ i) (_ : i ≤ 1 + d),
      ∃ sc, (tr.state ⟨i, by omega⟩).getScan port = some sc) :
    ∃ sc, (tr.state ⟨1 + d, by omega⟩).getScan port = some sc ∧
      tr.costFrom (Action.readCost port) 1 d + sc.readCredit ≤ (2 * m + 2) * m ∧
      tr.costFrom (Action.scanWorkCost port) 1 d + sc.stepCredit ≤ (2 * m + 2) * (m + 1) := by
  have inactive : tr.ScanInactiveAtStart port := (tr.valid ⟨0, nonempty⟩).inactive_before_invoke invokes
  have remaining : ∀ (d : Nat) (within : 1 + d ≤ tr.len),
      (∀ (i : Nat) (_ : 1 ≤ i) (_ : i ≤ 1 + d),
        ∃ sc, (tr.state ⟨i, by omega⟩).getScan port = some sc) →
      ∃ sc, (tr.state ⟨1 + d, by omega⟩).getScan port = some sc ∧
        tr.costFrom (Action.readCost port) 1 d + sc.readCredit ≤ (2 * m + 2) * m ∧
        tr.costFrom (Action.scanWorkCost port) 1 d + sc.stepCredit ≤ (2 * m + 2) * (m + 1) := by
    intro k
    induction k with
    | zero =>
      intro _ _
      obtain ⟨sc, ready, reads, steps⟩ := (tr.valid ⟨0, nonempty⟩).scan_initial_credits invokes
      exact ⟨sc, ready, by simpa [Trace.costFrom] using Nat.le_of_eq reads,
        by simpa [Trace.costFrom] using Nat.le_of_eq steps⟩
    | succ k ih =>
      intro within allActive
      obtain ⟨sc, ready, reads, steps⟩ :=
        ih (by omega) (fun i lower upper => allActive i lower (by omega))
      obtain ⟨next, running⟩ := allActive (1 + (k + 1)) (by omega) (Nat.le_refl _)
      have atNext : (tr.state ⟨(1 + k) + 1, by omega⟩).getScan port = some next := running
      have present : 1 + k < tr.len := by omega
      obtain ⟨readSpent, stepSpent⟩ :=
        tr.active_scan_credits port inactive present ready atNext
      refine ⟨next, running, ?_, ?_⟩
      · simp [Trace.costFrom, present]
        omega
      · simp [Trace.costFrom, present]
        omega
  exact remaining d bound active

private theorem List.four_head_of_length {α : Type} (xs : List α) (enough : 4 ≤ xs.length) :
    ∃ a b c d tail, xs = a :: b :: c :: d :: tail := by
  cases xs with
  | nil => simp at enough
  | cons a xs =>
    cases xs with
    | nil => simp at enough
    | cons b xs =>
      cases xs with
      | nil => simp at enough
      | cons c xs =>
        cases xs with
        | nil => simp at enough
        | cons d tail => exact ⟨a, b, c, d, tail, rfl⟩

/-- A scan with an unfinished pass has a read enabled. At the end of a pass,
one of the algorithm's bookkeeping or return transitions is enabled. -/
theorem scan_enabled {V : Type} {m p : Nat} (s : State V m p) (port : Port m p)
    (sc : ScanState V m) (scans : s.getScan port = some sc) (bounded : sc.next ≤ m) :
    ∃ action state, action.scanWorkCost port = 1 ∧ Step s action state := by
  classical
  by_cases collecting : sc.next < m
  · let k : Fin m := ⟨sc.next, collecting⟩
    exact ⟨.scanRead port k, _, by simp [Action.scanWorkCost], .scanRead scans rfl⟩
  · have completed : sc.next = m := by omega
    cases earlier : sc.prev with
    | none => exact ⟨.scanFirstPass port, _, by simp [Action.scanWorkCost],
        .scanFirstPass scans completed earlier⟩
    | some prev =>
      by_cases stable : ∀ k, (prev k).tag = (sc.curr k).tag
      · exact ⟨.scanClean port, _, by simp [Action.scanWorkCost],
          .scanClean scans completed earlier stable⟩
      · obtain ⟨k, different⟩ := not_forall.mp stable
        by_cases waiting : ∀ i, (updateSeen prev sc.curr sc.seen i).length < 4
        · exact ⟨.scanDirtyRetry port, _, by simp [Action.scanWorkCost],
            .scanDirtyRetry scans completed earlier ⟨k, different⟩ waiting⟩
        · obtain ⟨writer, enough⟩ := not_forall.mp waiting
          obtain ⟨_, _, _, _, _, entries⟩ :=
            List.four_head_of_length _ (Nat.le_of_not_gt enough)
          exact ⟨.scanBorrow port writer, _, by simp [Action.scanWorkCost],
            .scanBorrow scans completed earlier ⟨k, different⟩ entries⟩

/-- The final local decision is included in the same step budget. If the
invoked scan stays active throughout an observed prefix, it has strictly
less than the full budget in spent scan steps. -/
theorem Trace.active_scan_cost_bound {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) (nonempty : 0 < tr.len)
    (invokes : (tr.act ⟨0, nonempty⟩).Invokes port)
    {d : Nat} (bound : 1 + d ≤ tr.len)
    (active : ∀ (i : Nat) (_ : 1 ≤ i) (_ : i ≤ 1 + d),
      ∃ sc, (tr.state ⟨i, by omega⟩).getScan port = some sc) :
    tr.costFrom (Action.readCost port) 1 d ≤ (2 * m + 2) * m ∧
    tr.costFrom (Action.scanWorkCost port) 1 d < (2 * m + 2) * (m + 1) := by
  have inactive : tr.ScanInactiveAtStart port := (tr.valid ⟨0, nonempty⟩).inactive_before_invoke invokes
  obtain ⟨sc, ready, reads, total⟩ := tr.active_scan_remaining port nonempty invokes bound active
  have cursor := (trace_scanInv tr (1 + d) bound port inactive sc ready).1
  have credits : 0 < sc.stepCredit := by
    have passes : m + 1 ≤ sc.collectsLeft * (m + 1) := by
      simpa using Nat.mul_le_mul_right (m + 1) sc.collectsLeft_pos
    unfold ScanState.stepCredit
    omega
  exact ⟨by omega, by omega⟩

private theorem Trace.suffix_cost {V : Type} {m p : Nat} (tr : Trace V m p)
    (start : Nat) (bound : start ≤ tr.len) (cost : Action V m p → Nat)
    (offset length : Nat) :
    (tr.suffix start bound).costFrom cost offset length =
      tr.costFrom cost (start + offset) length := by
  induction length with
  | zero => rfl
  | succ n ih =>
    simp only [Trace.costFrom, ih]
    have equivalent : offset + n < tr.len - start ↔ start + offset + n < tr.len := by omega
    by_cases present : offset + n < tr.len - start
    · have original : start + offset + n < tr.len := equivalent.mp present
      rw [Nat.add_assoc] at original
      simp [Trace.suffix, present, original, Nat.add_assoc]
    · have original : ¬ start + offset + n < tr.len := fun h => present (equivalent.mpr h)
      simp [Trace.suffix, present, original]

/-- Count register reads and all scanner instructions in the active part of
an invoked scan, at its actual position in the full execution. -/
theorem Trace.scan_cost_bound_after_invocation {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) {start : Nat} (startBound : start < tr.len)
    (invokes : (tr.act ⟨start, startBound⟩).Invokes port)
    {d : Nat} (bound : start + 1 + d ≤ tr.len)
    (active : ∀ (i : Nat) (_ : start < i) (_ : i ≤ start + 1 + d),
      ∃ sc, (tr.state ⟨i, by omega⟩).getScan port = some sc) :
    tr.costFrom (Action.readCost port) (start + 1) d ≤ (2 * m + 2) * m ∧
    tr.costFrom (Action.scanWorkCost port) (start + 1) d < (2 * m + 2) * (m + 1) := by
  let suffix := tr.suffix start (Nat.le_of_lt startBound)
  have nonempty : 0 < suffix.len := by change 0 < tr.len - start; omega
  have invoke : (suffix.act ⟨0, nonempty⟩).Invokes port := by
    simpa only [suffix, Trace.suffix, Nat.add_zero] using invokes
  have within : 1 + d ≤ suffix.len := by change 1 + d ≤ tr.len - start; omega
  have activeSuffix : ∀ (i : Nat) (_ : 1 ≤ i) (_ : i ≤ 1 + d),
      ∃ sc, (suffix.state ⟨i, by omega⟩).getScan port = some sc := by
    intro i lower upper
    exact active (start + i) (by omega) (by omega)
  have costs := suffix.active_scan_cost_bound port nonempty invoke within activeSuffix
  rw [tr.suffix_cost start (Nat.le_of_lt startBound) _ 1 d,
    tr.suffix_cost start (Nat.le_of_lt startBound) _ 1 d] at costs
  exact costs

end ScanBudget

/-! ### Ordered replay of primitive publications and placed scans -/

def State.values {V : Type} {m p : Nat} (s : State V m p) : Fin m → V :=
  fun k => (s.regs k).val

@[simp] theorem State.setScan_values {V : Type} {m p : Nat} (s : State V m p)
    (port : Port m p) (sc : ScanState V m) :
    (s.setScan port sc).values = s.values :=
  congrArg (fun regs : Fin m → RegVal V m => fun k => (regs k).val) (s.setScan_regs port sc)

@[simp] theorem State.finishScan_values {V : Type} {m p : Nat} (s : State V m p)
    (port : Port m p) (view : Fin m → V) :
    (s.finishScan port view).values = s.values :=
  congrArg (fun regs : Fin m → RegVal V m => fun k => (regs k).val) (s.finishScan_regs port view)

/-- A sequential effect retains its source port and typed argument and result.
Occurrences sharing a register-state boundary can be ordered arbitrarily
among the scans, which leave the state unchanged. -/
structure Effect (V : Type) (m p : Nat) where
  source : Nat
  cut : Nat
  port : Port m p
  input : OpInput V m
  output : OpOutput V m

private def Effect.scan {V : Type} {m p : Nat} (source cut : Nat) (reader : Fin p) (view : Fin m → V) :
    Effect V m p :=
  ⟨source, cut, .snap reader, .scan, .view view⟩

private def Effect.publish {V : Type} {m p : Nat} (source : Nat) (writer : Fin m) (value : V) :
    Effect V m p :=
  ⟨source, source + 1, .upd writer, .update writer value, .ack⟩

inductive EffectReplay {V : Type} {m p : Nat} :
    (Fin m → V) → List (Effect V m p) → (Fin m → V) → Prop where
  | nil (state) : EffectReplay state [] state
  | cons {before middle after effect rest} :
      seqStep before effect.input effect.output middle →
      EffectReplay middle rest after →
      EffectReplay before (effect :: rest) after

theorem EffectReplay.append {V : Type} {m p : Nat}
    {before middle after : Fin m → V} {left right : List (Effect V m p)}
    (prefixReplay : EffectReplay before left middle)
    (suffixReplay : EffectReplay middle right after) :
    EffectReplay before (left ++ right) after := by
  induction prefixReplay with
  | nil => exact suffixReplay
  | cons step _ ih => exact .cons step (ih suffixReplay)

private def Action.publicationEffect {V : Type} {m p : Nat} (s : State V m p) (source : Nat) :
    Action V m p → Option (Effect V m p)
  | .updWrite k => (s.upd k).input.map (Effect.publish source k)
  | _ => none

private theorem Step.publication_replay {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (source : Nat) :
    EffectReplay s.values (a.publicationEffect s source).toList t.values := by
  cases step with
  | @updWrite k v view ready =>
    have stateUpdate : (State.values { s with
        regs := setAt s.regs k ⟨v, (s.regs k).tag + 1, view⟩,
        upd := setAt s.upd k .readyAck }) = (fun j => if j = k then v else s.values j) := by
      funext j
      by_cases same : j = k
      · subst j; simp [State.values]
      · simp [State.values, same]
    simp only [Action.publicationEffect, ready, UpdPhase.input, Option.map_some, Option.toList]
    exact .cons stateUpdate (.nil _)
  | updInvoke | updRespond | snapInvoke | snapRespond => exact .nil _
  | scanRead | scanFirstPass | scanDirtyRetry =>
    simp only [Action.publicationEffect, Option.toList, State.setScan_values]
    exact .nil _
  | scanClean | scanBorrow =>
    simp only [Action.publicationEffect, Option.toList, State.finishScan_values]
    exact .nil _

/-- External scan results placed at one register state boundary. -/
abbrev PlacedScans (V : Type) (m p : Nat) := List (Nat × Fin p × (Fin m → V))

private def readEffects {V : Type} {m p : Nat} (cut : Nat) (reads : PlacedScans V m p) :
    List (Effect V m p) :=
  reads.map fun (response, port, view) => Effect.scan response cut port view

private theorem reads_replay {V : Type} {m p : Nat} (values : Fin m → V)
    (cut : Nat) (reads : PlacedScans V m p) (valid : ∀ r ∈ reads, r.2.2 = values) :
    EffectReplay values (readEffects cut reads) values := by
  induction reads with
  | nil => exact .nil _
  | cons head tail ih =>
    have headEq := valid head (List.mem_cons_self)
    exact .cons ⟨headEq, rfl⟩ (ih (fun r member => valid r (List.mem_cons_of_mem _ member)))

private def Trace.publicationsAt {V : Type} {m p : Nat} (tr : Trace V m p)
    (t : Nat) : List (Effect V m p) :=
  if bound : t < tr.len then
    ((tr.act ⟨t, bound⟩).publicationEffect (tr.state ⟨t, by omega⟩) t).toList
  else []

/-- Each block first inserts the scans placed at the existing register
boundary, then performs the concrete publication (if that boundary's next
primitive action is a writer step). Trailing scans can use the final state. -/
def Trace.effectPrefix {V : Type} {m p : Nat} (tr : Trace V m p)
    (reads : Nat → PlacedScans V m p) : Nat → List (Effect V m p)
  | 0 => []
  | t + 1 => tr.effectPrefix reads t ++ readEffects t (reads t) ++ tr.publicationsAt t

/-- Register operations need no guessed global order: their replay follows
the primitive writes. Scans reuse the vector at their assigned cuts and can
share a boundary without affecting later operations. -/
theorem Trace.ordered_effect_replay {V : Type} {m p : Nat} (tr : Trace V m p)
    (reads : Nat → PlacedScans V m p)
    (valid : ∀ t (bound : t ≤ tr.len), ∀ r ∈ reads t,
      r.2.2 = (tr.state ⟨t, by omega⟩).values) :
    EffectReplay (tr.state ⟨0, by omega⟩).values
      (tr.effectPrefix reads tr.len ++ readEffects tr.len (reads tr.len))
      (tr.state ⟨tr.len, by omega⟩).values := by
  have byPrefix (t : Nat) (bound : t ≤ tr.len) :
      EffectReplay (tr.state ⟨0, by omega⟩).values (tr.effectPrefix reads t)
        (tr.state ⟨t, by omega⟩).values := by
    induction t with
    | zero => exact .nil _
    | succ t ih =>
      have stepBound : t < tr.len := by omega
      have earlier := ih (Nat.le_of_lt stepBound)
      have scans := reads_replay _ t (reads t) (valid t (Nat.le_of_lt stepBound))
      have publication := (tr.valid ⟨t, stepBound⟩).publication_replay t
      simpa only [Trace.effectPrefix, Trace.publicationsAt, dite_eq_left stepBound] using (earlier.append scans).append publication
  exact (byPrefix tr.len (Nat.le_refl _)).append (reads_replay _ tr.len _ (valid tr.len (Nat.le_refl _)))

/-- Assignment for one concrete exterior response. The payload is validated
against the memory at the selected boundary. -/
structure ScanPlacement {V : Type} {m p : Nat} (tr : Trace V m p) where
  reader : Fin p
  starts : Fin tr.len
  ends : Fin tr.len
  cut : Fin (tr.len + 1)
  view : Fin m → V
  invoked : tr.act starts = .snapInvoke reader
  responded : tr.act ends = .snapRespond reader view
  afterCall : starts.val < cut.val
  beforeReply : cut.val ≤ ends.val
  matchesMemory : view = (tr.state cut).values
  occupied : ∀ (i : Nat) (_ : starts.val < i) (_ : i ≤ ends.val),
    tr.readerStageAt reader i (by have := ends.isLt; omega) ≠ .idle

private noncomputable def Trace.pick_scan {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (reply : Fin tr.len) {q : Fin p} {view : Fin m → V}
    (event : tr.act reply = .snapRespond q view) : ScanPlacement tr := by
  have valid := tr.scan_response_has_cut q reply.isLt (initial q) event
  let beg := Classical.choose valid
  have returned := Classical.choose_spec valid
  let cut := Classical.choose returned
  have facts := Classical.choose_spec returned
  have after : beg < cut := Classical.choose facts
  have second := Classical.choose_spec facts
  have before : cut ≤ reply.val := Classical.choose second
  have results := Classical.choose_spec second
  exact ⟨q, ⟨beg, by have := reply.isLt; omega⟩, reply,
    ⟨cut, by have := reply.isLt; omega⟩, view, results.1, event, after, before, results.2.1, results.2.2⟩

private noncomputable def Trace.select_scan {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (event : Fin tr.len) : Option (ScanPlacement tr) :=
  match actual : tr.act event with
  | .snapRespond q view => some (tr.pick_scan initial event (q := q) (view := view) actual)
  | _ => none

/-- Exactly the completed exterior scans of a finite trace are eligible
for a scan effect. Their positions are chosen by the verified cut theorem. -/
noncomputable def Trace.scanPlacements {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) : List (ScanPlacement tr) :=
  (List.finRange tr.len).filterMap (tr.select_scan initial)

theorem Trace.resp_has_scan_placement {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (reply : Fin tr.len) {q : Fin p} {view : Fin m → V}
    (event : tr.act reply = .snapRespond q view) :
    ∃ placed ∈ tr.scanPlacements initial,
      placed.ends = reply ∧ placed.reader = q ∧ placed.view = view := by
  let placed := tr.pick_scan initial reply event
  refine ⟨placed, ?_, rfl, rfl, rfl⟩
  apply List.mem_filterMap.mpr
  refine ⟨reply, by simp, ?_⟩
  unfold Trace.select_scan
  split
  next other response hit =>
    obtain ⟨rfl, rfl⟩ := Action.snapRespond.inj (event.symm.trans hit)
    rfl
  next notReply =>
    exact (notReply q view event).elim

noncomputable def Trace.actualReads {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) (boundary : Nat) :
    PlacedScans V m p :=
  ((tr.scanPlacements initial).filter fun placed => placed.cut.val == boundary).map
    fun place => (place.ends.val, place.reader, place.view)

/-- A complete sequential replay of the primitive publications and
the externally returned snapshots, selected directly from the execution.
Each effect's source is its original publication or response index. -/
theorem Trace.actual_effect_replay {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) :
    EffectReplay (tr.state ⟨0, by omega⟩).values
      (tr.effectPrefix (tr.actualReads initial) tr.len ++ readEffects tr.len (tr.actualReads initial tr.len))
      (tr.state ⟨tr.len, by omega⟩).values := by
  apply tr.ordered_effect_replay
  intro boundary within r included
  obtain ⟨placed, selected, rfl⟩ := List.mem_map.mp included
  have align : placed.cut.val = boundary := beq_iff_eq.mp (List.mem_filter.mp selected).2
  have exactCut : placed.cut = ⟨boundary, by omega⟩ := Fin.ext align
  simpa only [exactCut] using placed.matchesMemory

private theorem read_effect_cut {V : Type} {m p : Nat} (cut : Nat)
    (reads : PlacedScans V m p) {e : Effect V m p} (member : e ∈ readEffects cut reads) :
    e.cut = cut := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

private theorem publication_cut {V : Type} {m p : Nat} (s : State V m p)
    (a : Action V m p) (time : Nat) {e : Effect V m p}
    (member : e ∈ (a.publicationEffect s time).toList) : e.cut = time + 1 := by
  cases a <;> simp [Action.publicationEffect] at member
  case updWrite writer =>
    cases input : (s.upd writer).input <;> simp [input] at member
    subst e
    rfl

private theorem read_effects_ordered {V : Type} {m p : Nat} (cut : Nat)
    (reads : PlacedScans V m p) : (readEffects cut reads).Pairwise (fun a b => a.cut ≤ b.cut) := by
  apply List.pairwise_of_forall_mem_list
  intro a ha b hb
  rw [read_effect_cut cut reads ha, read_effect_cut cut reads hb]

/-- The cut tags of the sequential witness follow actual execution order.
At each boundary the scans can share a cut. A publication is at the next
register boundary, before scans at that next boundary. -/
theorem Trace.effect_prefix_ordered {V : Type} {m p : Nat} (tr : Trace V m p)
    (reads : Nat → PlacedScans V m p) (t : Nat) (bound : t ≤ tr.len) :
    (tr.effectPrefix reads t).Pairwise (fun a b => a.cut ≤ b.cut) ∧
      ∀ e ∈ tr.effectPrefix reads t, e.cut ≤ t := by
  induction t with
  | zero => exact ⟨.nil, by simp [Trace.effectPrefix]⟩
  | succ t ih =>
    have available : t < tr.len := by omega
    obtain ⟨ordered, earlier⟩ := ih (Nat.le_of_lt available)
    let publication := ((tr.act ⟨t, available⟩).publicationEffect (tr.state ⟨t, by omega⟩) t).toList
    have newAt e (member : e ∈ publication) : e.cut = t + 1 :=
      publication_cut _ _ _ member
    simp only [Trace.effectPrefix, Trace.publicationsAt, dite_eq_left available]
    change ((tr.effectPrefix reads t ++ readEffects t (reads t)) ++ publication).Pairwise _ ∧ _
    refine ⟨?_, ?_⟩
    · apply List.pairwise_append.mpr
      refine ⟨List.pairwise_append.mpr ⟨ordered, read_effects_ordered t (reads t), ?_⟩,
        ?_, ?_⟩
      · intro a first b second
        rw [read_effect_cut t (reads t) second]
        exact earlier a first
      · apply List.pairwise_of_forall_mem_list
        intro a first b second
        rw [newAt a first, newAt b second]
      · intro a first b second
        rw [newAt b second]
        rcases List.mem_append.mp first with old | scan
        · exact Nat.le_trans (earlier a old) (Nat.le_succ t)
        · rw [read_effect_cut t (reads t) scan]
          exact Nat.le_succ t
    · intro e member
      rcases List.mem_append.mp member with earlierBlock | new
      · rcases List.mem_append.mp earlierBlock with old | scan
        · exact Nat.le_trans (earlier e old) (Nat.le_succ t)
        · rw [read_effect_cut t (reads t) scan]
          exact Nat.le_succ t
      · exact Nat.le_of_eq (newAt e new)

theorem Trace.actual_effects_ordered {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) :
    (tr.effectPrefix (tr.actualReads initial) tr.len ++
      readEffects tr.len (tr.actualReads initial tr.len)).Pairwise (fun a b => a.cut ≤ b.cut) := by
  let reads := tr.actualReads initial
  obtain ⟨ordered, bounded⟩ := tr.effect_prefix_ordered reads tr.len (Nat.le_refl _)
  apply List.pairwise_append.mpr
  refine ⟨ordered, read_effects_ordered tr.len (reads tr.len), ?_⟩
  intro a earlier b trailing
  rw [read_effect_cut tr.len (reads tr.len) trailing]
  exact bounded a earlier

noncomputable def Trace.actualEffects {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) : List (Effect V m p) :=
  tr.effectPrefix (tr.actualReads initial) tr.len ++ readEffects tr.len (tr.actualReads initial tr.len)

private theorem Trace.mem_effectPrefix {V : Type} {m p : Nat} (tr : Trace V m p)
    (reads : Nat → PlacedScans V m p) (n : Nat) (e : Effect V m p) :
    e ∈ tr.effectPrefix reads n ↔
      ∃ k < n, e ∈ readEffects k (reads k) ∨ e ∈ tr.publicationsAt k := by
  induction n with
  | zero => simp [Trace.effectPrefix]
  | succ n ih =>
    rw [Trace.effectPrefix, List.mem_append, List.mem_append, ih]
    constructor
    · rintro ((⟨k, before, member⟩ | scan) | publish)
      · exact ⟨k, Nat.lt_trans before (Nat.lt_succ_self _), member⟩
      · exact ⟨n, Nat.lt_succ_self _, Or.inl scan⟩
      · exact ⟨n, Nat.lt_succ_self _, Or.inr publish⟩
    · rintro ⟨k, before, scan | publish⟩ <;> by_cases same : k = n
      · subst k; exact Or.inl (Or.inr scan)
      · exact Or.inl (Or.inl ⟨k, by omega, Or.inl scan⟩)
      · subst k; exact Or.inr publish
      · exact Or.inl (Or.inl ⟨k, by omega, Or.inr publish⟩)

/-- A scan effect may appear at the terminal boundary, but a publication
always comes from a primitive step strictly before it. -/
theorem Trace.mem_actualEffects {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) (e : Effect V m p) :
    e ∈ tr.actualEffects initial ↔
      (∃ placed ∈ tr.scanPlacements initial,
        e = Effect.scan placed.ends.val placed.cut.val placed.reader placed.view) ∨
      ∃ k < tr.len, e ∈ tr.publicationsAt k := by
  unfold Trace.actualEffects
  rw [List.mem_append, tr.mem_effectPrefix]
  have scan_iff (k : Nat) :
      e ∈ readEffects k (tr.actualReads initial k) ↔
        ∃ placed ∈ tr.scanPlacements initial, placed.cut.val = k ∧
          e = Effect.scan placed.ends.val k placed.reader placed.view := by
    constructor
    · intro membership
      obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp membership
      obtain ⟨placed, inPlacements, rfl⟩ := List.mem_map.mp inRows
      obtain ⟨fromScan, atCut⟩ := List.mem_filter.mp inPlacements
      exact ⟨placed, fromScan, beq_iff_eq.mp atCut, rfl⟩
    · rintro ⟨placed, fromScan, atCut, rfl⟩
      exact List.mem_map.mpr ⟨_, List.mem_map.mpr
        ⟨placed, List.mem_filter.mpr ⟨fromScan, beq_iff_eq.mpr atCut⟩, rfl⟩, rfl⟩
  constructor
  · rintro (⟨k, before, scan | publish⟩ | terminal)
    · obtain ⟨placed, found, rfl, equals⟩ := (scan_iff k).mp scan
      exact Or.inl ⟨placed, found, equals⟩
    · exact Or.inr ⟨k, before, publish⟩
    · obtain ⟨placed, found, atCut, equals⟩ := (scan_iff tr.len).mp terminal
      exact Or.inl ⟨placed, found, by simpa only [atCut] using equals⟩
  · rintro (⟨placed, member, rfl⟩ | ⟨k, before, publish⟩)
    · by_cases terminal : placed.cut.val = tr.len
      · exact Or.inr ((scan_iff tr.len).mpr ⟨placed, member, terminal, by rw [terminal]⟩)
      · have bound := placed.cut.isLt
        exact Or.inl ⟨placed.cut.val, by omega,
          Or.inl ((scan_iff placed.cut.val).mpr ⟨placed, member, rfl, rfl⟩)⟩
    · exact Or.inl ⟨k, before, Or.inr publish⟩

/-- Every external scan reply contributes its assigned read-only effect. -/
theorem Trace.actual_effects_cover_scan {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (reply : Fin tr.len) {q : Fin p} {view : Fin m → V}
    (event : tr.act reply = .snapRespond q view) :
    ∃ cut, Effect.scan reply.val cut q view ∈ tr.actualEffects initial := by
  obtain ⟨placed, member, ends, reader, contents⟩ := tr.resp_has_scan_placement initial reply event
  refine ⟨placed.cut.val, (tr.mem_actualEffects initial _).mpr (Or.inl ⟨placed, member, ?_⟩)⟩
  rw [ends, reader, contents]

private theorem Step.write_has_publication_effect {V : Type} {m p : Nat} {s t : State V m p}
    {k : Fin m} (step : Step s (.updWrite k) t) (w : Nat) :
    (.updWrite k : Action V m p).publicationEffect s w =
      some (Effect.publish w k (t.regs k).val) := by
  cases step with
  | updWrite ready => simp [Action.publicationEffect, ready, UpdPhase.input]

/-- Every actual publication appears in the effect replay, even when the
finite trace ends with its acknowledgement still pending. -/
theorem Trace.actual_effects_cover_write {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (w : Fin tr.len) {k : Fin m} (event : tr.act w = .updWrite k) :
    Effect.publish w.val k ((tr.state ⟨w.val + 1, by have := w.isLt; omega⟩).regs k).val ∈
      tr.actualEffects initial := by
  apply (tr.mem_actualEffects initial _).mpr
  refine Or.inr ⟨w.val, w.isLt, ?_⟩
  have step := tr.valid w
  rw [event] at step
  simp only [Trace.publicationsAt, dite_eq_left w.isLt, event,
    step.write_has_publication_effect w.val, Option.toList, List.mem_cons, List.not_mem_nil, or_false]

private theorem Trace.publication_event_of_member {V : Type} {m p : Nat} (tr : Trace V m p)
    {time : Nat} (bound : time < tr.len) {e : Effect V m p} (found : e ∈ tr.publicationsAt time) :
    ∃ writer : Fin m, tr.act ⟨time, bound⟩ = .updWrite writer ∧
      e = Effect.publish time writer ((tr.state ⟨time + 1, by omega⟩).regs writer).val := by
  simp only [Trace.publicationsAt, dite_eq_left bound] at found
  generalize actionEq : tr.act ⟨time, bound⟩ = a at found
  cases a <;> try simp [Action.publicationEffect] at found
  case updWrite writer =>
    have actual := tr.valid ⟨time, bound⟩
    rw [actionEq] at actual
    obtain ⟨value, input, rfl⟩ := found
    exact ⟨writer, rfl, congrArg (Effect.publish time writer)
      (congrArg RegVal.val (actual.written_writer_value input)).symm⟩

/-- Each replay effect belongs to a real invocation of its recorded port.
The write case includes a publication whose response is still pending. -/
theorem Trace.actual_effect_has_call {V : Type} {m p : Nat} (tr : Trace V m p)
    (readersIdle : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (writersIdle : ∀ k, (tr.state ⟨0, by omega⟩).upd k = .idle)
    {e : Effect V m p} (included : e ∈ tr.actualEffects readersIdle) :
    (∃ reader : Fin p, ∃ (beg reply : Fin tr.len) (view : Fin m → V),
      e = Effect.scan reply.val e.cut reader view ∧
      tr.act beg = .snapInvoke reader ∧ tr.act reply = .snapRespond reader view ∧
      beg.val < e.cut ∧ e.cut ≤ reply.val) ∨
    (∃ writer : Fin m, ∃ (beg write : Fin tr.len) (value : V),
      e = Effect.publish write.val writer value ∧
      tr.act beg = .updInvoke writer value ∧ tr.act write = .updWrite writer ∧
      beg.val < write.val) := by
  rcases (tr.mem_actualEffects readersIdle e).mp included with ⟨placed, _, rfl⟩ | ⟨time, bound, found⟩
  · exact Or.inl ⟨placed.reader, placed.starts, placed.ends, placed.view, rfl,
      placed.invoked, placed.responded, placed.afterCall, placed.beforeReply⟩
  · obtain ⟨writer, writes, rfl⟩ := tr.publication_event_of_member bound found
    obtain ⟨beg, finish, before, finishBefore, input, invokes, _, stored, _, _⟩ :=
      tr.write_matches_invocation writer bound (writersIdle writer) writes
    exact Or.inr ⟨writer, ⟨beg, by omega⟩, ⟨time, bound⟩, input,
      by rw [stored], invokes, writes, Nat.lt_trans before finishBefore⟩

/-- Acknowledgements refer to an actual, already interleaved publication,
and that publication was executed by the acknowledging writer. -/
theorem Trace.actual_effects_cover_ack {V : Type} {m p : Nat} (tr : Trace V m p)
    (readersIdle : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (writersIdle : ∀ k, (tr.state ⟨0, by omega⟩).upd k = .idle)
    (reply : Fin tr.len) {writer : Fin m} (event : tr.act reply = .updRespond writer) :
    ∃ w : Fin tr.len, w.val < reply.val ∧ tr.act w = .updWrite writer ∧
      Effect.publish w.val writer ((tr.state ⟨w.val + 1, by have := w.isLt; omega⟩).regs writer).val ∈
        tr.actualEffects readersIdle := by
  obtain ⟨w, wBefore, label, _⟩ :=
    tr.ack_matches_publication writer reply.isLt (writersIdle writer) event
  have bounded := reply.isLt
  exact ⟨⟨w, by omega⟩, wBefore, label, tr.actual_effects_cover_write readersIdle ⟨w, by omega⟩ label⟩

private theorem Trace.select_scan_source {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (i : Fin tr.len) {placement : ScanPlacement tr}
    (selected : tr.select_scan initial i = some placement) :
    placement.ends = i := by
  unfold Trace.select_scan at selected
  split at selected
  next q view actual =>
    obtain rfl := Option.some.inj selected
    rfl
  next notReply => cases selected

private theorem Trace.scan_placement_unique {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    {a b : ScanPlacement tr} (ha : a ∈ tr.scanPlacements initial)
    (hb : b ∈ tr.scanPlacements initial) (same : a.ends = b.ends) :
    a = b := by
  obtain ⟨i, _, selectedA⟩ := List.mem_filterMap.mp ha
  obtain ⟨j, _, selectedB⟩ := List.mem_filterMap.mp hb
  have ai := tr.select_scan_source initial i selectedA
  have bj := tr.select_scan_source initial j selectedB
  have equal : i = j := ai.symm.trans (same.trans bj)
  rw [← equal] at selectedB
  exact Option.some.inj (selectedA.symm.trans selectedB)

/-- The raw event index distinguishes effects even when ports return equal
values or different scans use the same memory boundary. -/
theorem Trace.actual_effect_by_source {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    {a b : Effect V m p} (ha : a ∈ tr.actualEffects initial)
    (hb : b ∈ tr.actualEffects initial) (same : a.source = b.source) :
    a = b := by
  rcases (tr.mem_actualEffects initial a).mp ha with ⟨first, firstMem, rfl⟩ | ⟨i, hi, first⟩
  · rcases (tr.mem_actualEffects initial b).mp hb with ⟨second, secondMem, rfl⟩ | ⟨j, hj, second⟩
    · have eq := tr.scan_placement_unique initial firstMem secondMem (Fin.ext same)
      cases eq
      rfl
    · obtain ⟨k, writes, rfl⟩ := tr.publication_event_of_member hj second
      have eq : first.ends = ⟨j, hj⟩ := Fin.ext same
      have reply := first.responded
      rw [eq, writes] at reply
      cases reply
  · obtain ⟨k, writes, rfl⟩ := tr.publication_event_of_member hi first
    rcases (tr.mem_actualEffects initial b).mp hb with ⟨second, _, rfl⟩ | ⟨j, hj, second⟩
    · have eq : second.ends = ⟨i, hi⟩ := Fin.ext same.symm
      have reply := second.responded
      rw [eq, writes] at reply
      cases reply
    · obtain ⟨q, writesQ, rfl⟩ := tr.publication_event_of_member hj second
      change i = j at same
      subst j
      obtain rfl := Action.updWrite.inj (writes.symm.trans writesQ)
      rfl

private theorem Trace.scan_sources_nodup {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) :
    ((tr.scanPlacements initial).map fun placement => placement.ends.val).Nodup := by
  unfold Trace.scanPlacements
  rw [List.map_filterMap]
  apply (List.nodup_finRange tr.len).filterMap
  intro i j source hi hj
  have sourceAt (idx : Fin tr.len)
      (sel : source ∈ (tr.select_scan initial idx).map (fun p => p.ends.val)) :
      source = idx.val := by
    cases eq : tr.select_scan initial idx with
    | none => simp [eq] at sel
    | some placement =>
      have ends := tr.select_scan_source initial idx eq
      have sourceEq : placement.ends.val = source := by simpa [eq] using sel
      exact sourceEq.symm.trans (congrArg Fin.val ends)
  exact Fin.ext ((sourceAt i hi).symm.trans (sourceAt j hj))

private theorem Trace.read_block_sources_nodup {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) (time : Nat) :
    ((readEffects time (tr.actualReads initial time)).map Effect.source).Nodup := by
  have sublist := (List.filter_sublist
    (p := fun s : ScanPlacement tr => s.cut.val == time) (l := tr.scanPlacements initial)).map
      (fun s => s.ends.val)
  exact by simpa [readEffects, Trace.actualReads, List.map_map, Effect.scan, Function.comp_def]
    using sublist.nodup (tr.scan_sources_nodup initial)

private theorem Trace.publication_sources_nodup {V : Type} {m p : Nat} (tr : Trace V m p) (t : Nat) :
    ((tr.publicationsAt t).map Effect.source).Nodup := by
  unfold Trace.publicationsAt
  split
  next active =>
    cases (tr.act ⟨t, active⟩).publicationEffect (tr.state ⟨t, by omega⟩) t <;> simp [Option.toList]
  next inactive => simp

private def Effect.block {V : Type} {m p : Nat} (e : Effect V m p) : Nat :=
  match e.input with
  | .update .. => e.source
  | .scan => e.cut

private theorem read_effect_block {V : Type} {m p : Nat} (time : Nat)
    (reads : PlacedScans V m p) {e : Effect V m p} (member : e ∈ readEffects time reads) :
    e.block = time := by
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp member
  rfl

private theorem Trace.publication_effect_block {V : Type} {m p : Nat} (tr : Trace V m p)
    {t : Nat} (bound : t < tr.len) {e : Effect V m p} (member : e ∈ tr.publicationsAt t) :
    e.block = t := by
  obtain ⟨_, _, rfl⟩ := tr.publication_event_of_member bound member
  rfl

private theorem nodup_append_sources {V : Type} {m p : Nat}
    {left right : List (Effect V m p)}
    (leftUnique : (left.map Effect.source).Nodup) (rightUnique : (right.map Effect.source).Nodup)
    (distinct : ∀ a ∈ left, ∀ b ∈ right, a.source ≠ b.source) :
    ((left ++ right).map Effect.source).Nodup := by
  rw [List.map_append]
  apply List.pairwise_append.mpr
  refine ⟨leftUnique, rightUnique, ?_⟩
  intro a inLeft b inRight
  obtain ⟨first, hasFirst, rfl⟩ := List.mem_map.mp inLeft
  obtain ⟨second, hasSecond, rfl⟩ := List.mem_map.mp inRight
  exact distinct first hasFirst second hasSecond

/-- Every physical publication or external scan response contributes at
most one entry to the interleaving, including at shared cuts. -/
theorem Trace.actual_effects_sources_nodup {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle) :
    ((tr.actualEffects initial).map Effect.source).Nodup := by
  let reads := tr.actualReads initial
  have scanInto (t : Nat) {e : Effect V m p} (has : e ∈ readEffects t (reads t)) :
      e ∈ tr.actualEffects initial := by
    obtain ⟨row, rowMem, rfl⟩ := List.mem_map.mp has
    obtain ⟨scan, selected, rfl⟩ := List.mem_map.mp rowMem
    obtain ⟨fromScan, atCut⟩ := List.mem_filter.mp selected
    apply (tr.mem_actualEffects initial _).mpr
    exact Or.inl ⟨scan, fromScan, by rw [beq_iff_eq.mp atCut]⟩
  have publicationInto (t : Nat) (bound : t < tr.len) {e : Effect V m p}
      (has : e ∈ tr.publicationsAt t) : e ∈ tr.actualEffects initial :=
    (tr.mem_actualEffects initial e).mpr (Or.inr ⟨t, bound, has⟩)
  have prefixInto (t : Nat) (bound : t ≤ tr.len) {e : Effect V m p}
      (has : e ∈ tr.effectPrefix reads t) : e ∈ tr.actualEffects initial ∧ e.block < t := by
    obtain ⟨k, before, read | write⟩ := (tr.mem_effectPrefix reads t e).mp has
    · exact ⟨scanInto k read, read_effect_block k (reads k) read ▸ before⟩
    · have valid := Nat.lt_of_lt_of_le before bound
      exact ⟨publicationInto k valid write, tr.publication_effect_block valid write ▸ before⟩
  have prefixUnique (t : Nat) (bound : t ≤ tr.len) :
      ((tr.effectPrefix reads t).map Effect.source).Nodup := by
    induction t with
    | zero => simp [Trace.effectPrefix]
    | succ t ih =>
      have before : t < tr.len := by omega
      rw [Trace.effectPrefix]
      apply nodup_append_sources
      · apply nodup_append_sources (ih (Nat.le_of_lt before)) (tr.read_block_sources_nodup initial t)
        intro a old b scan eq
        have ⟨member, earlier⟩ := prefixInto t (Nat.le_of_lt before) old
        have same := tr.actual_effect_by_source initial member (scanInto t scan) eq
        rw [same, read_effect_block t (reads t) scan] at earlier
        exact (Nat.lt_irrefl _) earlier
      · exact tr.publication_sources_nodup t
      · intro a first b write eq
        have member := publicationInto t before write
        rcases List.mem_append.mp first with old | scan
        · have ⟨prior, earlier⟩ := prefixInto t (Nat.le_of_lt before) old
          have same := tr.actual_effect_by_source initial prior member eq
          rw [same, tr.publication_effect_block before write] at earlier
          exact (Nat.lt_irrefl _) earlier
        · obtain ⟨row, inRows, rfl⟩ := List.mem_map.mp scan
          obtain ⟨placed, _, rfl⟩ := List.mem_map.mp inRows
          obtain ⟨writer, wrote, rfl⟩ := tr.publication_event_of_member before write
          have same : placed.ends = ⟨t, before⟩ := Fin.ext eq
          have replied := placed.responded
          rw [same, wrote] at replied
          cases replied
  change ((tr.effectPrefix reads tr.len ++ readEffects tr.len (reads tr.len)).map Effect.source).Nodup
  apply nodup_append_sources (prefixUnique tr.len (Nat.le_refl _)) (tr.read_block_sources_nodup initial tr.len)
  intro a old b scan eq
  have ⟨member, earlier⟩ := prefixInto tr.len (Nat.le_refl _) old
  have same := tr.actual_effect_by_source initial member (scanInto tr.len scan) eq
  rw [same, read_effect_block tr.len (reads tr.len) scan] at earlier
  exact (Nat.lt_irrefl _) earlier

/-! ### Observable history and call identities -/

open AtomicHistory

/-- The disjoint numbering keeps update ports below scan ports. -/
def Port.number {m p : Nat} : Port m p → Nat
  | .upd k => k.val
  | .snap q => m + q.val

theorem Port.number_injective {m p : Nat} {a b : Port m p}
    (same : a.number = b.number) : a = b := by
  cases a <;> cases b <;> simp only [Port.number] at same
  case upd.upd first second => exact congrArg Port.upd (Fin.ext same)
  case upd.snap first second => have := first.isLt; omega
  case snap.upd first second => have := second.isLt; omega
  case snap.snap first second => exact congrArg Port.snap (Fin.ext (by omega))

inductive Action.Replies {V : Type} {m p : Nat} : Action V m p → Port m p → Prop where
  | update (k : Fin m) : Replies (.updRespond k) (.upd k)
  | snapshot (q : Fin p) (view : Fin m → V) : Replies (.snapRespond q view) (.snap q)

def State.busy {V : Type} {m p : Nat} (s : State V m p) : Port m p → Bool
  | .upd k => decide ((s.upd k).stage ≠ .idle)
  | .snap q => decide ((s.snap q).stage ≠ .idle)

private theorem Step.invocation_busy {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (invoke : a.Invokes port) :
    s.busy port = false ∧ t.busy port = true := by
  cases invoke with
  | update k value =>
    cases step with
    | updInvoke idle => simp [State.busy, idle, UpdPhase.stage]
  | snapshot q =>
    cases step with
    | snapInvoke idle => simp [State.busy, idle, SnapPhase.stage]

private theorem Step.response_busy {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (reply : a.Replies port) :
    s.busy port = true ∧ t.busy port = false := by
  cases reply with
  | update k =>
    cases step with
    | updRespond pending => simp [State.busy, pending, UpdPhase.stage]
  | snapshot q view =>
    cases step with
    | snapRespond ready => simp [State.busy, ready, SnapPhase.stage]

private theorem WriterEdge.busy_enters {V : Type} {m p : Nat} {k : Fin m}
    {a : Action V m p} {s t : WriterStage} (move : WriterEdge k s a t)
    (idle : s = .idle) (active : t ≠ .idle) : a.Invokes (.upd k) := by
  cases move with
  | same => exact (active idle).elim
  | invoke value => exact .update k value
  | collected | write | ack => cases idle

private theorem WriterEdge.busy_exits {V : Type} {m p : Nat} {k : Fin m}
    {a : Action V m p} {s t : WriterStage} (move : WriterEdge k s a t)
    (active : s ≠ .idle) (idle : t = .idle) : a.Replies (.upd k) := by
  cases move with
  | same => exact (active idle).elim
  | ack => exact .update k
  | invoke | collected | write => cases idle

private theorem ReaderEdge.busy_enters {V : Type} {m p : Nat} {q : Fin p}
    {a : Action V m p} {s t : SnapPhase V m} (move : ReaderEdge q s a t)
    (idle : s.stage = .idle) (active : t.stage ≠ .idle) : a.Invokes (.snap q) := by
  cases move with
  | same => exact (active idle).elim
  | invoke => exact .snapshot q
  | collect | finished | reply => cases idle

private theorem ReaderEdge.busy_exits {V : Type} {m p : Nat} {q : Fin p}
    {a : Action V m p} {s t : SnapPhase V m} (move : ReaderEdge q s a t)
    (active : s.stage ≠ .idle) (idle : t.stage = .idle) : a.Replies (.snap q) := by
  cases move with
  | same => exact (active idle).elim
  | reply view => exact .snapshot q view
  | invoke | collect | finished => cases idle

private theorem Step.busy_enters {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (port : Port m p)
    (idle : s.busy port = false) (active : t.busy port = true) : a.Invokes port := by
  cases port with
  | upd k =>
    exact (step.writer_edge k).busy_enters
      (by simpa [State.busy] using idle) (by simpa [State.busy] using active)
  | snap q =>
    exact (step.reader_edge q).busy_enters
      (by simpa [State.busy] using idle) (by simpa [State.busy] using active)

private theorem Step.busy_exits {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (port : Port m p)
    (active : s.busy port = true) (idle : t.busy port = false) : a.Replies port := by
  cases port with
  | upd k =>
    exact (step.writer_edge k).busy_exits
      (by simpa [State.busy] using active) (by simpa [State.busy] using idle)
  | snap q =>
    exact (step.reader_edge q).busy_exits
      (by simpa [State.busy] using active) (by simpa [State.busy] using idle)

def Trace.IdleAtStart {V : Type} {m p : Nat} (tr : Trace V m p) : Prop :=
  ∀ port, (tr.state ⟨0, Nat.zero_lt_succ _⟩).busy port = false

private def Trace.busyAt {V : Type} {m p : Nat} (tr : Trace V m p)
    (port : Port m p) (t : Nat) (bound : t ≤ tr.len) : Bool :=
  (tr.state ⟨t, Nat.lt_succ_of_le bound⟩).busy port

/-- The operation starting at this invocation is still active at the
specified boundary. Intermediate boundaries cannot contain a second call. -/
structure ActiveCall {V : Type} {m p : Nat} (tr : Trace V m p)
    (port : Port m p) (limit : Fin (tr.len + 1)) (start : Fin tr.len) : Prop where
  before : start.val < limit.val
  invoked : (tr.act start).Invokes port
  stays : ∀ (i : Nat) (_ : start.val < i) (_ : i ≤ limit.val), tr.busyAt port i (by omega) = true

private theorem Trace.active_call_unique {V : Type} {m p : Nat} (tr : Trace V m p)
    {port : Port m p} {limit : Fin (tr.len + 1)} {a b : Fin tr.len}
    (first : ActiveCall tr port limit a) (second : ActiveCall tr port limit b) : a = b := by
  have cannot {i j : Fin tr.len} (older : ActiveCall tr port limit i)
      (newer : ActiveCall tr port limit j) (ordered : i < j) : False := by
    have idle := ((tr.valid j).invocation_busy newer.invoked).1
    have active := older.stays j.val ordered (Nat.le_of_lt newer.before)
    exact Bool.false_ne_true (idle.symm.trans active)
  exact Fin.ext (by
    rcases Nat.lt_trichotomy a.val b.val with ordered | same | ordered
    · exact (cannot first second ordered).elim
    · exact same
    · exact (cannot second first ordered).elim)

private theorem Trace.active_call_exists {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) (port : Port m p) {limit : Fin (tr.len + 1)}
    (busy : (tr.state limit).busy port = true) : ∃ start, ActiveCall tr port limit start := by
  obtain ⟨start, _, before, idle, stays⟩ :=
    last_entrance (tr.busyAt port) (Nat.zero_le limit.val) (Nat.le_of_lt_succ limit.isLt)
      true (by rw [show tr.busyAt port 0 (by omega) = false from initial port]; decide) busy
  let inv : Fin tr.len := ⟨start, by have := limit.isLt; omega⟩
  have inactive : (tr.state ⟨start, by omega⟩).busy port = false := by
    cases isBusy : (tr.state ⟨start, by omega⟩).busy port
    · rfl
    · exact (idle isBusy).elim
  have became := stays (start + 1) (Nat.lt_succ_self _) (Nat.succ_le_of_lt before)
  exact ⟨inv, before, (tr.valid inv).busy_enters port inactive became, stays⟩

private theorem Trace.response_has_active_call {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) (port : Port m p) (r : Fin tr.len)
    (responds : (tr.act r).Replies port) :
    ∃ start, ActiveCall tr port ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ start :=
  tr.active_call_exists initial port ((tr.valid r).response_busy responds).1

noncomputable def Trace.responseCallStart {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) (port : Port m p) (r : Fin tr.len)
    (responds : (tr.act r).Replies port) : Fin tr.len :=
  Classical.choose (tr.response_has_active_call initial port r responds)

theorem Trace.responseCall_active {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) (port : Port m p) (r : Fin tr.len)
    (responds : (tr.act r).Replies port) :
    ActiveCall tr port ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩
      (tr.responseCallStart initial port r responds) :=
  Classical.choose_spec (tr.response_has_active_call initial port r responds)

/-- Only the external invocation and response actions appear in a history. -/
def Action.boundary {V : Type} {m p : Nat} :
    Action V m p → Option (Port m p × (OpInput V m ⊕ OpOutput V m))
  | .updInvoke k value => some (.upd k, .inl (.update k value))
  | .snapInvoke q => some (.snap q, .inl .scan)
  | .updRespond k => some (.upd k, .inr .ack)
  | .snapRespond q view => some (.snap q, .inr (.view view))
  | _ => none

private theorem Action.boundary_invokes {V : Type} {m p : Nat} {a : Action V m p}
    {port : Port m p} {input : OpInput V m}
    (label : a.boundary = some (port, .inl input)) : a.Invokes port := by
  cases a <;> simp [Action.boundary] at label
  case updInvoke k v => rw [← label.1]; exact .update k v
  case snapInvoke q => rw [← label.1]; exact .snapshot q

private theorem Action.boundary_replies {V : Type} {m p : Nat} {a : Action V m p}
    {port : Port m p} {out : OpOutput V m}
    (label : a.boundary = some (port, .inr out)) : a.Replies port := by
  cases a <;> simp [Action.boundary] at label
  case updRespond k => rw [← label.1]; exact .update k
  case snapRespond q view => rw [← label.1]; exact .snapshot q view

private theorem Action.invokes_boundary {V : Type} {m p : Nat} {a : Action V m p}
    {port : Port m p} (invokes : a.Invokes port) :
    ∃ input, a.boundary = some (port, .inl input) := by
  cases invokes <;> exact ⟨_, rfl⟩

private theorem Action.replies_boundary {V : Type} {m p : Nat} {a : Action V m p}
    {port : Port m p} (replies : a.Replies port) :
    ∃ out, a.boundary = some (port, .inr out) := by
  cases replies <;> exact ⟨_, rfl⟩

/-- Invocation index is used as a call key. It is observed only by the proof. -/
def Port.callKey {m p n : Nat} (port : Port m p) (start : Fin n) : Key :=
  ⟨port.number, start.val⟩

/-- Decode actual external events. Each response gets the key of the active
operation at its own physical response boundary. -/
noncomputable def Trace.visible {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) : TimedHistory.Visibility tr.len (OpInput V m) (OpOutput V m) :=
  fun i => match label : (tr.act i).boundary with
    | none => none
    | some (port, .inl input) => some (.invoke (port.callKey i) input)
    | some (port, .inr out) => some (.respond
        (port.callKey (tr.responseCallStart initial port i (Action.boundary_replies label))) out)

private theorem Trace.visible_invoke {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {i : Fin tr.len} {port : Port m p} {input : OpInput V m}
    (label : (tr.act i).boundary = some (port, .inl input)) :
    tr.visible initial i = some (.invoke (port.callKey i) input) := by
  unfold Trace.visible
  split <;> rename_i actual <;> rw [label] at actual
  · cases actual
  · cases actual
    rfl
  · cases actual

private theorem Trace.visible_response {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {i : Fin tr.len} {port : Port m p} {out : OpOutput V m}
    (label : (tr.act i).boundary = some (port, .inr out))
    {start : Fin tr.len} (active : ActiveCall tr port ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ start) :
    tr.visible initial i = some (.respond (port.callKey start) out) := by
  have same := tr.active_call_unique (tr.responseCall_active initial port i (Action.boundary_replies label)) active
  unfold Trace.visible
  split <;> rename_i actual
  · rw [label] at actual; cases actual
  · rw [label] at actual; cases actual
  · have hits := actual
    rw [label] at hits
    cases hits
    rw [same]

private theorem Trace.visible_cases {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {i : Fin tr.len} {e : Event (OpInput V m) (OpOutput V m)}
    (observed : tr.visible initial i = some e) :
    (∃ port input, (tr.act i).boundary = some (port, .inl input) ∧
      e = .invoke (port.callKey i) input) ∨
    (∃ port out start, (tr.act i).boundary = some (port, .inr out) ∧
      ActiveCall tr port ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ start ∧
      e = .respond (port.callKey start) out) := by
  cases label : (tr.act i).boundary with
  | none =>
    unfold Trace.visible at observed
    split at observed <;> rename_i actual
    · cases observed
    · rw [label] at actual; cases actual
    · rw [label] at actual; cases actual
  | some entry =>
    obtain ⟨port, kind⟩ := entry
    cases kind with
    | inl input =>
      exact Or.inl ⟨port, input, rfl,
        Option.some.inj (observed.symm.trans (tr.visible_invoke initial label))⟩
    | inr out =>
      let start := tr.responseCallStart initial port i (Action.boundary_replies label)
      have active := tr.responseCall_active initial port i (Action.boundary_replies label)
      exact Or.inr ⟨port, out, start, rfl, active,
        Option.some.inj (observed.symm.trans (tr.visible_response initial label active))⟩

private theorem Trace.reply_call_unique {V : Type} {m p : Nat} (tr : Trace V m p)
    {port : Port m p} {start a b : Fin tr.len}
    (first : (tr.act a).Replies port) (second : (tr.act b).Replies port)
    (atA : ActiveCall tr port ⟨a.val, Nat.lt_succ_of_lt a.isLt⟩ start)
    (atB : ActiveCall tr port ⟨b.val, Nat.lt_succ_of_lt b.isLt⟩ start) : a = b := by
  have tooSoon {i j : Fin tr.len} (reply : (tr.act i).Replies port)
      (activeI : ActiveCall tr port ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ start)
      (activeJ : ActiveCall tr port ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ start)
      (before : i < j) : False := by
    have idle := ((tr.valid i).response_busy reply).2
    have busy := activeJ.stays (i.val + 1) (Nat.lt_trans activeI.before (Nat.lt_succ_self _))
      (Nat.succ_le_of_lt before)
    exact Bool.false_ne_true (idle.symm.trans busy)
  apply Fin.ext
  rcases Nat.lt_trichotomy a.val b.val with before | same | before
  · exact (tooSoon first atA atB before).elim
  · exact same
  · exact (tooSoon second atB atA before).elim

private theorem first_false {limit : Nat} (busy : (t : Nat) → t ≤ limit → Bool)
    {a b : Nat} (ab : a ≤ b) (within : b ≤ limit)
    (first : busy a (Nat.le_trans ab within) = true) (last : busy b within = false) :
    ∃ r : Nat, ∃ (_ : a ≤ r) (_ : r < b),
      busy (r + 1) (by omega) = false ∧
      ∀ i (_ : a ≤ i) (_ : i ≤ r), busy i (by omega) = true := by
  induction b using Nat.strongRecOn with
  | ind b previous =>
    have strict : a < b := by
      by_cases h : a < b
      · exact h
      · have same : a = b := by omega
        subst a
        exact nomatch first.symm.trans last
    classical
    by_cases stayed : ∀ i (_ : a ≤ i) (_ : i < b), busy i (by omega) = true
    · refine ⟨b - 1, by omega, by omega, ?_, ?_⟩
      · have eq : b - 1 + 1 = b := by omega
        simpa only [eq] using last
      · intro i after before
        exact stayed i after (by omega)
    · push Not at stayed
      obtain ⟨i, after, before, halted⟩ := stayed
      have stopped : busy i (by omega) = false := Bool.eq_false_iff.mpr halted
      obtain ⟨r, ra, rb, off, on⟩ := previous i before after (by omega) first stopped
      exact ⟨r, ra, by omega, off, on⟩

/-- Two actual invocations at the same port must be separated by an actual
response of its first call. -/
private theorem Trace.response_before_next_call {V : Type} {m p : Nat} (tr : Trace V m p)
    {port : Port m p} {i j : Fin tr.len} (before : i < j)
    (first : (tr.act i).Invokes port) (second : (tr.act j).Invokes port) :
    ∃ r : Fin tr.len, i < r ∧ r < j ∧ (tr.act r).Replies port ∧
      ActiveCall tr port ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ i := by
  have active := ((tr.valid i).invocation_busy first).2
  have idle := ((tr.valid j).invocation_busy second).1
  obtain ⟨r, after, prior, off, on⟩ :=
    first_false (tr.busyAt port) (Nat.succ_le_of_lt before) (Nat.le_of_lt j.isLt) active idle
  let reply : Fin tr.len := ⟨r, by have := j.isLt; omega⟩
  have edge := (tr.valid reply).busy_exits port (on r after (Nat.le_refl _)) off
  have ordered : i.val < reply.val := after
  exact ⟨reply, ordered, prior, edge, ⟨ordered, first, fun t lower upper =>
    on t (Nat.succ_le_of_lt lower) upper⟩⟩

private theorem Trace.visible_invocation_origin {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {i : Fin tr.len} {key : Key} {input : OpInput V m}
    (seen : tr.visible initial i = some (.invoke key input)) :
    ∃ port, (tr.act i).boundary = some (port, .inl input) ∧ key = port.callKey i := by
  rcases tr.visible_cases initial seen with ⟨port, _, label, eq⟩ | ⟨_, _, _, _, _, eq⟩
  · obtain ⟨rfl, rfl⟩ := Event.invoke.inj eq
    exact ⟨port, label, rfl⟩
  · cases eq

private theorem Trace.visible_response_origin {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {i : Fin tr.len} {key : Key} {out : OpOutput V m}
    (seen : tr.visible initial i = some (.respond key out)) :
    ∃ port start, (tr.act i).boundary = some (port, .inr out) ∧
      ActiveCall tr port ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ start ∧ key = port.callKey start := by
  rcases tr.visible_cases initial seen with ⟨_, _, _, eq⟩ | ⟨port, _, start, label, active, eq⟩
  · cases eq
  · obtain ⟨rfl, rfl⟩ := Event.respond.inj eq
    exact ⟨port, start, label, active, rfl⟩

/-- Every emitted reply refers to the unique invocation still in progress
at its port. The next invocation cannot occur until that reply. -/
theorem Trace.visible_well_formed {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) : TimedHistory.RawWellFormed (tr.visible initial) where
  unique := by
    intro _ _ _ _ emitA emitB keys kinds
    rcases tr.visible_cases initial emitA with ⟨p, _, _, rfl⟩ | ⟨p, _, first, labelA, activeA, rfl⟩
    · rcases tr.visible_cases initial emitB with ⟨q, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
      · exact Fin.ext (congrArg Key.id keys)
      · cases kinds
    · rcases tr.visible_cases initial emitB with ⟨_, _, _, rfl⟩ | ⟨q, _, second, labelB, activeB, rfl⟩
      · cases kinds
      · have samePort : p = q := Port.number_injective (congrArg Key.process keys)
        have sameStart : first = second := Fin.ext (congrArg Key.id keys)
        subst q
        subst second
        exact tr.reply_call_unique (Action.boundary_replies labelA) (Action.boundary_replies labelB)
          activeA activeB
  response := by
    intro raw key out emitted
    obtain ⟨port, start, _, active, rfl⟩ := tr.visible_response_origin initial emitted
    obtain ⟨input, label⟩ := Action.invokes_boundary active.invoked
    exact ⟨start, active.before, input, tr.visible_invoke initial label⟩
  serialized := by
    intro i j first second x y before callA callB same
    obtain ⟨p, labelA, rfl⟩ := tr.visible_invocation_origin initial callA
    obtain ⟨q, labelB, rfl⟩ := tr.visible_invocation_origin initial callB
    have samePort := Port.number_injective same
    subst q
    obtain ⟨r, after, prior, responds, active⟩ := tr.response_before_next_call before
      (Action.boundary_invokes labelA) (Action.boundary_invokes labelB)
    obtain ⟨out, label⟩ := Action.replies_boundary responds
    exact ⟨r, after, prior, out, tr.visible_response initial label active⟩

def Trace.Initialized {V : Type} {m p : Nat} (tr : Trace V m p) : Prop :=
  ∃ init : Fin m → V, tr.state ⟨0, Nat.zero_lt_succ _⟩ = initState init

theorem Trace.Initialized.idle {V : Type} {m p : Nat} {tr : Trace V m p}
    (initialized : tr.Initialized) : tr.IdleAtStart := by
  obtain ⟨init, start⟩ := initialized
  intro port
  rw [start]
  cases port <;> rfl

private theorem Trace.snapshot_call_active {V : Type} {m p : Nat} (tr : Trace V m p)
    (placement : ScanPlacement tr) :
    ActiveCall tr (.snap placement.reader)
      ⟨placement.ends.val, Nat.lt_succ_of_lt placement.ends.isLt⟩ placement.starts where
  before := Nat.lt_of_lt_of_le placement.afterCall placement.beforeReply
  invoked := placement.invoked.symm ▸ Action.Invokes.snapshot placement.reader
  stays i lower upper := by
    simpa only [Trace.busyAt, State.busy, Trace.readerStageAt, decide_eq_true_eq] using placement.occupied i lower upper

private theorem Trace.writer_reply_shape {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {writer : Fin m} {start r : Fin tr.len} {out : OpOutput V m}
    (reply : tr.visible initial r = some (.respond ((Port.upd (p := p) writer).callKey start) out)) :
    out = .ack ∧ (tr.act r).Replies (.upd writer) := by
  obtain ⟨port, called, label, _, key⟩ := tr.visible_response_origin initial reply
  have same : Port.upd writer = port := Port.number_injective (congrArg Key.process key)
  subst port
  have kind := Action.boundary_replies label
  have result : ∀ {a : Action V m p}, a.Replies (.upd writer) →
      a.boundary = some (.upd writer, .inr out) → out = .ack := by
    intro a responds h
    cases responds
    simp [Action.boundary] at h
    exact h.symm
  exact ⟨result kind label, kind⟩

private theorem Trace.same_key_replies_unique {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {a b : Fin tr.len} {key : Key} {outA outB : OpOutput V m}
    (first : tr.visible initial a = some (.respond key outA))
    (second : tr.visible initial b = some (.respond key outB)) : a = b :=
  (tr.visible_well_formed initial).unique first second rfl rfl

private theorem Trace.writer_reply_after_write {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) {writer : Fin m} {start w r : Fin tr.len} {out : OpOutput V m}
    (writes : tr.act w = .updWrite writer)
    (active : ActiveCall tr (.upd writer) ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ start)
    (reply : tr.visible initial r = some (.respond ((Port.upd (p := p) writer).callKey start) out)) :
    w.val + 1 ≤ r.val := by
  have shape := (tr.writer_reply_shape initial reply).2
  obtain ⟨_, called, _, activeReply, key⟩ := tr.visible_response_origin initial reply
  have same : called = start := Fin.ext (congrArg Key.id key).symm
  subst called
  rcases Nat.lt_trichotomy r.val w.val with before | same | after
  · have idle := ((tr.valid r).response_busy shape).2
    have afterStart : start.val < r.val + 1 := Nat.lt_trans activeReply.before (Nat.lt_succ_self _)
    have busy := active.stays (r.val + 1) afterStart (Nat.succ_le_of_lt before)
    exact (Bool.false_ne_true (idle.symm.trans busy)).elim
  · have indices : r = w := Fin.ext same
    subst r
    rw [writes] at shape
    cases shape
  · exact Nat.succ_le_of_lt after

/-- Link one effect of the actual replay to the operation in the observable
history. The writer interval is retained until its publication, so an
acknowledgement can be matched without guessing which write it returns. -/
private structure LinkedEffect {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart) (e : Effect V m p) where
  raw : TimedHistory.PhysicalCall (tr.visible initial)
  input : raw.input = e.input
  output : raw.output = e.output
  cut : raw.effectCut = e.cut
  origin :
    (∃ placed : ScanPlacement tr,
       e = Effect.scan placed.ends.val placed.cut.val placed.reader placed.view ∧
       raw.invoke = placed.starts ∧ raw.reply = some placed.ends) ∨
    (∃ (writer : Fin m) (w : Fin tr.len) (value : V),
       e = Effect.publish w.val writer value ∧ tr.act w = .updWrite writer ∧
       raw.key = (Port.upd (p := p) writer).callKey raw.invoke ∧
       ActiveCall tr (.upd writer) ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ raw.invoke ∧
       (∀ (i : Nat) (_ : raw.invoke.val < i) (_ : i ≤ w.val),
         tr.stageAt writer i (by have := w.isLt; omega) = .collecting ∨
           tr.stageAt writer i (by have := w.isLt; omega) = .ready) ∧
       ∀ r : Fin tr.len, tr.visible initial r = some (.respond raw.key .ack) →
         raw.reply = some r)

private theorem Trace.link_actual_effect {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart)
    (readersIdle : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (writersIdle : ∀ k, (tr.state ⟨0, by omega⟩).upd k = .idle)
    {e : Effect V m p} (included : e ∈ tr.actualEffects readersIdle) :
    Nonempty (LinkedEffect tr initial e) := by
  rcases (tr.mem_actualEffects readersIdle e).mp included with ⟨p, _, rfl⟩ | ⟨i, within, effect⟩
  · let raw : TimedHistory.PhysicalCall (tr.visible initial) :=
      ⟨(Port.snap (m := m) p.reader).callKey p.starts, .scan, .view p.view,
        p.starts, some p.ends, p.cut.val,
        tr.visible_invoke initial (by rw [p.invoked]; rfl), p.afterCall,
        ⟨p.beforeReply, tr.visible_response initial (by rw [p.responded]; rfl)
          (tr.snapshot_call_active p)⟩⟩
    exact ⟨⟨raw, rfl, rfl, rfl, Or.inl ⟨p, rfl, rfl, rfl⟩⟩⟩
  · obtain ⟨writer, writes, rfl⟩ := tr.publication_event_of_member within effect
    obtain ⟨beg, finish, begins, finishes, value, invokes, _, stored, collecting, ready⟩ :=
      tr.write_matches_invocation writer within (writersIdle writer) writes
    let start : Fin tr.len := ⟨beg, by omega⟩
    let w : Fin tr.len := ⟨i, within⟩
    have stages (j : Nat) (lo : start.val < j) (hi : j ≤ w.val) :
        tr.stageAt writer j (by omega) = .collecting ∨ tr.stageAt writer j (by omega) = .ready := by
      by_cases interior : j ≤ finish
      · exact Or.inl (collecting j lo interior)
      · exact Or.inr (ready j (by omega) hi)
    have active : ActiveCall tr (.upd writer) ⟨w.val, Nat.lt_succ_of_lt w.isLt⟩ start := by
      refine ⟨Nat.lt_trans begins finishes, invokes.symm ▸ Action.Invokes.update writer value, ?_⟩
      intro j lo hi
      change decide (tr.stageAt writer j (by omega) ≠ .idle) = true
      rcases stages j lo hi with collecting | ready
      · rw [collecting]; rfl
      · rw [ready]; rfl
    let key := (Port.upd (p := p) writer).callKey start
    have invocation : tr.visible initial start = some (.invoke key (.update writer value)) :=
      tr.visible_invoke initial (by change (tr.act ⟨beg, by omega⟩).boundary = _; rw [invokes]; rfl)
    classical
    by_cases returns : ∃ r, tr.visible initial r = some (.respond key .ack)
    · obtain ⟨r, returns⟩ := returns
      let raw : TimedHistory.PhysicalCall (tr.visible initial) :=
        ⟨key, .update writer value, .ack, start, some r, w.val + 1,
          invocation, Nat.lt_trans active.before (Nat.lt_succ_self _),
          ⟨tr.writer_reply_after_write initial writes active returns, returns⟩⟩
      have selected (r' : Fin tr.len) (seen : tr.visible initial r' = some (.respond key .ack)) :
          raw.reply = some r' := congrArg some (tr.same_key_replies_unique initial returns seen)
      exact ⟨⟨raw, by rw [stored]; rfl, rfl, rfl,
        Or.inr ⟨writer, w, value, by rw [stored], writes, rfl, active, stages, selected⟩⟩⟩
    · have absent (r : Fin tr.len) (out : OpOutput V m)
          (emits : tr.visible initial r = some (.respond key out)) : False := by
        have ack := (tr.writer_reply_shape initial emits).1
        rw [ack] at emits
        exact returns ⟨r, emits⟩
      let raw : TimedHistory.PhysicalCall (tr.visible initial) :=
        ⟨key, .update writer value, .ack, start, none, w.val + 1,
          invocation, Nat.lt_trans active.before (Nat.lt_succ_self _), absent⟩
      exact ⟨⟨raw, by rw [stored]; rfl, rfl, rfl,
        Or.inr ⟨writer, w, value, by rw [stored], writes, rfl, active, stages,
          fun r seen => (returns ⟨r, seen⟩).elim⟩⟩⟩

private theorem Action.invokes_unique_port {V : Type} {m p : Nat} {a : Action V m p}
    {first second : Port m p} (one : a.Invokes first) (two : a.Invokes second) : first = second := by
  cases one <;> cases two <;> rfl

private theorem LinkedEffect.same_invocation {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {a b : Effect V m p}
    (first : LinkedEffect tr initial a) (second : LinkedEffect tr initial b)
    (same : first.raw.invoke = second.raw.invoke) : a.source = b.source := by
  have cannot_write_twice {writer : Fin m} {start a b : Fin tr.len}
      (writesA : tr.act a = .updWrite writer) (opened : start.val < a.val)
      (stages : ∀ i (_ : start.val < i) (_ : i ≤ b.val),
        tr.stageAt writer i (by have := b.isLt; omega) = .collecting ∨
          tr.stageAt writer i (by have := b.isLt; omega) = .ready)
      (ordered : a.val < b.val) : False := by
    have waiting := (tr.write_stages writer a.isLt writesA).2
    have active := stages (a.val + 1) (Nat.lt_trans opened (Nat.lt_succ_self _))
      (Nat.succ_le_of_lt ordered)
    rw [waiting] at active
    rcases active with impossible | impossible <;> cases impossible
  rcases first.origin with ⟨x, rfl, invX, _⟩ | ⟨k, w, _, rfl, writes, _, active, stages, _⟩
  · rcases second.origin with ⟨y, rfl, invY, _⟩ | ⟨q, u, _, rfl, _, _, active, _, _⟩
    · have begin : x.starts = y.starts := invX.symm.trans (same.trans invY)
      have started := x.invoked
      rw [begin, y.invoked] at started
      have equal := Action.snapInvoke.inj started
      have e1 := tr.snapshot_call_active x
      have e2 := tr.snapshot_call_active y
      rw [begin, ← equal] at e1
      have label : (tr.act x.ends).Replies (.snap y.reader) := by
        rw [x.responded, ← equal]
        exact Action.Replies.snapshot y.reader x.view
      have other : (tr.act y.ends).Replies (.snap y.reader) :=
        y.responded.symm ▸ Action.Replies.snapshot y.reader y.view
      exact congrArg Fin.val (tr.reply_call_unique label other e1 e2)
    · have impossible := active.invoked
      rw [← same, invX, x.invoked] at impossible
      cases impossible
  · rcases second.origin with ⟨y, rfl, invY, _⟩ | ⟨q, u, _, rfl, other, _, activeQ, stagesQ, _⟩
    · have impossible := active.invoked
      rw [same, invY, y.invoked] at impossible
      cases impossible
    · have invoked := active.invoked
      rw [same] at invoked
      have portEq := Action.invokes_unique_port invoked activeQ.invoked
      obtain rfl := Port.upd.inj portEq
      rcases Nat.lt_trichotomy w.val u.val with before | eq | after
      · have opened := active.before
        rw [same] at opened
        exact (cannot_write_twice writes opened stagesQ before).elim
      · exact eq
      · have opened := activeQ.before
        rw [← same] at opened
        exact (cannot_write_twice other opened stages after).elim

private theorem LinkedEffect.scan_covers {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {r : Fin tr.len} {reader : Fin p} {view : Fin m → V}
    {cut : Nat} (linked : LinkedEffect tr initial (Effect.scan r.val cut reader view)) :
    linked.raw.reply = some r := by
  rcases linked.origin with ⟨placed, effect, _, returned⟩ | ⟨writer, w, value, effect, _⟩
  · have eq : r = placed.ends := Fin.ext (congrArg Effect.source effect)
    exact returned.trans (congrArg some eq.symm)
  · have impossible := congrArg Effect.input effect
    cases impossible

private theorem LinkedEffect.write_covers {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {writer : Fin m} {w r : Fin tr.len} {value : V}
    (linked : LinkedEffect tr initial (Effect.publish w.val writer value))
    (writes : tr.act w = .updWrite writer) (after : w.val < r.val)
    (waiting : ∀ i (_ : w.val < i) (_ : i ≤ r.val),
      tr.stageAt writer i (by have := r.isLt; omega) = .awaitingAck)
    (ack : tr.act r = .updRespond writer) :
    linked.raw.reply = some r := by
  rcases linked.origin with ⟨placed, effect, _⟩ | ⟨k, other, _, effect, label, key, active, _, selected⟩
  · have impossible := congrArg Effect.input effect
    cases impossible
  · have same : w = other := Fin.ext (congrArg Effect.source effect)
    subst other
    have samePort : writer = k := Action.updWrite.inj (writes.symm.trans label)
    subst k
    apply selected
    rw [key]
    have activeThrough : ActiveCall tr (.upd writer) ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ linked.raw.invoke := by
      refine ⟨Nat.lt_trans active.before after, active.invoked, ?_⟩
      intro i lo hi
      by_cases before : i ≤ w.val
      · exact active.stays i lo before
      · change decide (tr.stageAt writer i (by omega) ≠ .idle) = true
        rw [waiting i (by omega) hi]
        rfl
    exact tr.visible_response initial (by rw [ack]; rfl) activeThrough

private theorem Trace.effect_covers_visible_reply {V : Type} {m p : Nat} (tr : Trace V m p)
    (initial : tr.IdleAtStart)
    (readersIdle : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle)
    (writersIdle : ∀ k, (tr.state ⟨0, by omega⟩).upd k = .idle)
    {r : Fin tr.len} {key : Key} {out : OpOutput V m}
    (reply : tr.visible initial r = some (.respond key out)) :
    ∃ e ∈ tr.actualEffects readersIdle, ∀ link : LinkedEffect tr initial e, link.raw.reply = some r := by
  obtain ⟨port, _, label, _, _⟩ := tr.visible_response_origin initial reply
  have responds := Action.boundary_replies label
  have casesOfResponses {a : Action V m p} {port : Port m p} (reply : a.Replies port) :
      (∃ k, a = .updRespond k) ∨ ∃ q view, a = .snapRespond q view := by
    cases reply with
    | update k => exact Or.inl ⟨k, rfl⟩
    | snapshot q view => exact Or.inr ⟨q, view, rfl⟩
  rcases casesOfResponses responds with ⟨writer, ack⟩ | ⟨reader, view, scan⟩
  · obtain ⟨w, before, writes, waiting⟩ :=
      tr.ack_matches_publication writer r.isLt (writersIdle writer) ack
    let write : Fin tr.len := ⟨w, by have := r.isLt; omega⟩
    exact ⟨_, tr.actual_effects_cover_write readersIdle write writes, fun link =>
      link.write_covers writes before waiting ack⟩
  · obtain ⟨cut, included⟩ := tr.actual_effects_cover_scan readersIdle r scan
    exact ⟨Effect.scan r.val cut reader view, included, fun link => link.scan_covers⟩

/-! ### Packing actual effects into a linearization witness -/

private inductive MatchedEffects {V : Type} {m p : Nat} {tr : Trace V m p} (initial : tr.IdleAtStart) :
    List (Effect V m p) → List (TimedHistory.PhysicalCall (tr.visible initial)) → Prop
  | nil : MatchedEffects initial [] []
  | cons {e effects calls} (link : LinkedEffect tr initial e)
      (rest : MatchedEffects initial effects calls) :
      MatchedEffects initial (e :: effects) (link.raw :: calls)

private theorem MatchedEffects.exists_calls {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} (effects : List (Effect V m p))
    (linked : ∀ e ∈ effects, Nonempty (LinkedEffect tr initial e)) :
    ∃ calls, MatchedEffects initial effects calls := by
  induction effects with
  | nil => exact ⟨[], .nil⟩
  | cons e effects ih =>
    obtain ⟨link⟩ := linked e List.mem_cons_self
    obtain ⟨calls, rest⟩ := ih (fun e member => linked e (List.mem_cons_of_mem _ member))
    exact ⟨link.raw :: calls, .cons link rest⟩

private theorem MatchedEffects.left_match {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {effects calls} (matched : MatchedEffects initial effects calls)
    {e} (member : e ∈ effects) :
    ∃ link : LinkedEffect tr initial e, link.raw ∈ calls := by
  induction matched with
  | nil => simp at member
  | cons link _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨link, List.mem_cons_self⟩
    · obtain ⟨other, found⟩ := ih tail
      exact ⟨other, List.mem_cons_of_mem _ found⟩

private theorem MatchedEffects.right_match {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {effects calls} (matched : MatchedEffects initial effects calls)
    {call} (member : call ∈ calls) :
    ∃ e ∈ effects, ∃ link : LinkedEffect tr initial e, link.raw = call := by
  induction matched with
  | nil => simp at member
  | cons link _ ih =>
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨_, List.mem_cons_self, link, rfl⟩
    · obtain ⟨e, listed, other, found⟩ := ih tail
      exact ⟨e, List.mem_cons_of_mem _ listed, other, found⟩

private theorem MatchedEffects.nodup_invocations {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {effects calls} (matched : MatchedEffects initial effects calls)
    (unique : (effects.map Effect.source).Nodup) :
    (calls.map TimedHistory.PhysicalCall.invoke).Nodup := by
  induction matched with
  | nil => simp
  | cons first rest ih =>
    obtain ⟨distinct, tail⟩ := List.nodup_cons.mp unique
    apply List.nodup_cons.mpr
    refine ⟨?_, ih tail⟩
    intro member
    obtain ⟨call, listed, same⟩ := List.mem_map.mp member
    obtain ⟨e, found, link, rfl⟩ := rest.right_match listed
    exact distinct (List.mem_map.mpr ⟨e, found, (first.same_invocation link same.symm).symm⟩)

private theorem MatchedEffects.replay {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {effects calls} {start finish : Fin m → V}
    (matched : MatchedEffects initial effects calls) (run : EffectReplay start effects finish) :
    AtomicHistory.Replay seqStep start (calls.map (fun call => call.toPlaced.1)) := by
  induction run generalizing calls with
  | nil => cases matched; trivial
  | @cons first middle last e tail move rest ih =>
    cases matched with
    | cons link remaining =>
      refine ⟨middle, ?_, ih remaining⟩
      change seqStep first link.raw.input link.raw.output middle
      rw [link.input, link.output]
      exact move

private theorem MatchedEffects.placement {V : Type} {m p : Nat} {tr : Trace V m p}
    {initial : tr.IdleAtStart} {effects calls} (matched : MatchedEffects initial effects calls)
    (ordered : effects.Pairwise (fun a b => a.cut ≤ b.cut)) :
    AtomicHistory.Placement (calls.map TimedHistory.PhysicalCall.toPlaced) := by
  refine ⟨?_, ?_⟩
  · intro point member
    obtain ⟨call, _, rfl⟩ := List.mem_map.mp member
    exact call.toPlaced_valid.2
  · apply List.pairwise_map.mpr
    induction matched with
    | nil => exact .nil
    | cons link rest ih =>
      obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
      apply List.pairwise_cons.mpr
      refine ⟨?_, ih tail⟩
      intro call member
      obtain ⟨other, listed, next, rfl⟩ := rest.right_match member
      change TimedHistory.cut _ link.raw.effectCut ≤ TimedHistory.cut _ next.raw.effectCut
      rw [link.cut, next.cut]
      exact TimedHistory.cut_mono _ (head other listed)

/-- The history consists precisely of the invocation and response events
emitted by the execution. Keys are determined by the original invocation. -/
noncomputable def Trace.observedHistory {V : Type} {m p : Nat} (tr : Trace V m p)
    (initialized : tr.Initialized) : AtomicHistory.History (OpInput V m) (OpOutput V m) :=
  TimedHistory.history (tr.visible initialized.idle)

/-- Construct a placement witness from the actual protocol execution. Every
observed response is represented. A published update with no reply can also
appear in the witness as a pending call. -/
theorem Trace.finite_interval_witness {V : Type} {m p : Nat} (tr : Trace V m p)
    (initialized : tr.Initialized) :
    ∃ points : List (AtomicHistory.Placed (tr.observedHistory initialized)),
      AtomicHistory.IntervalWitness seqStep (tr.state ⟨0, by omega⟩).values
        (tr.observedHistory initialized) points := by
  let idle := initialized.idle
  have readersIdle : ∀ q, (tr.state ⟨0, by omega⟩).snap q = .idle := by
    intro q
    obtain ⟨init, start⟩ := initialized
    rw [start]
    rfl
  have writersIdle : ∀ k, (tr.state ⟨0, by omega⟩).upd k = .idle := by
    intro k
    obtain ⟨init, start⟩ := initialized
    rw [start]
    rfl
  obtain ⟨calls, matched⟩ :=
    MatchedEffects.exists_calls (tr.actualEffects readersIdle) (fun _ member => tr.link_actual_effect idle readersIdle writersIdle member)
  refine ⟨calls.map TimedHistory.PhysicalCall.toPlaced, ?_⟩
  have coverage : ∀ t key out, tr.visible idle t = some (.respond key out) →
      ∃ call ∈ calls, call.reply = some t := by
    intro t key out reply
    obtain ⟨e, found, covers⟩ := tr.effect_covers_visible_reply idle readersIdle writersIdle reply
    obtain ⟨link, listed⟩ := matched.left_match found
    exact ⟨link.raw, listed, covers link⟩
  refine ⟨?_, ?_, matched.placement (tr.actual_effects_ordered readersIdle)⟩
  · simpa only [Trace.observedHistory, List.map_map, Function.comp_def] using
      TimedHistory.selection_from_physical_calls (tr.visible_well_formed idle).compressed calls
        (matched.nodup_invocations (tr.actual_effects_sources_nodup readersIdle)) coverage
  · change AtomicHistory.Replay seqStep _ ((calls.map TimedHistory.PhysicalCall.toPlaced).map Prod.fst)
    rw [List.map_map]
    exact matched.replay (tr.actual_effect_replay readersIdle)

theorem Trace.finite_linearizable {V : Type} {m p : Nat} (tr : Trace V m p)
    (initialized : tr.Initialized) :
    ∃ ops : List (AtomicHistory.Chosen (tr.observedHistory initialized)),
      AtomicHistory.Linearization seqStep (tr.state ⟨0, by omega⟩).values
        (tr.observedHistory initialized) ops := by
  obtain ⟨points, witness⟩ := tr.finite_interval_witness initialized
  exact ⟨points.map Prod.fst, AtomicHistory.interval_sound witness⟩

/-- Every reachable scanner can take a next instruction. At a full collect,
the actual observations enable a first pass, a clean finish, a retry, or a
borrow. -/
theorem Trace.scan_instruction_enabled {V : Type} {m p : Nat} (tr : Trace V m p)
    (initialized : tr.Initialized) (atState : Fin (tr.len + 1)) (port : Port m p)
    {sc : ScanState V m} (scanning : (tr.state atState).getScan port = some sc) :
    ∃ a t, Step (tr.state atState) a t ∧ a.scanWorkCost port = 1 := by
  have inactive : tr.ScanInactiveAtStart port := by
    obtain ⟨init, start⟩ := initialized
    unfold Trace.ScanInactiveAtStart
    rw [start]
    cases port <;> rfl
  have cursor := (trace_scanInv tr atState.val (by have := atState.isLt; omega)
    port inactive sc scanning).1
  obtain ⟨a, t, works, step⟩ := scan_enabled _ port sc scanning cursor
  exact ⟨a, t, step, works⟩

/-- A scanner that has spent its entire instruction budget since invocation
has finished its collect phase at some physical state within that prefix. -/
theorem Trace.scan_leaves_collecting_within_budget {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) {start d : Nat} (within : start < tr.len)
    (invokes : (tr.act ⟨start, within⟩).Invokes port)
    (bound : start + 1 + d ≤ tr.len)
    (spent : (2 * m + 2) * (m + 1) ≤ tr.costFrom (Action.scanWorkCost port) (start + 1) d) :
    ∃ (i : Fin (tr.len + 1)), start < i.val ∧ i.val ≤ start + 1 + d ∧
      (tr.state i).getScan port = none := by
  by_contra! stalled
  have active : ∀ (i : Nat) (_ : start < i) (_ : i ≤ start + 1 + d),
      ∃ sc, (tr.state ⟨i, by omega⟩).getScan port = some sc := by
    intro i lower upper
    have present := stalled ⟨i, by omega⟩ lower upper
    cases h : (tr.state ⟨i, by omega⟩).getScan port with
    | none => exact (present h).elim
    | some sc => exact ⟨sc, rfl⟩
  have bound := (tr.scan_cost_bound_after_invocation port within invokes bound active).2
  omega

/-- Internal actions and replies that advance a port's current operation.
External invocations never count toward that operation's work. -/
def Action.operationWorkCost {V : Type} {m p : Nat} (port : Port m p) (a : Action V m p) : Nat :=
  match a with
  | .updWrite k | .updRespond k => if port = .upd k then 1 else 0
  | .snapRespond q _ => if port = .snap q then 1 else 0
  | _ => a.scanWorkCost port

/-- Every outstanding operation can take an own step in every reachable
state, including the update publication and both response stages. -/
theorem Trace.operation_instruction_enabled {V : Type} {m p : Nat} (tr : Trace V m p)
    (initialized : tr.Initialized) (i : Fin (tr.len + 1)) (port : Port m p)
    (busy : (tr.state i).busy port = true) :
    ∃ a t, Step (tr.state i) a t ∧ a.operationWorkCost port = 1 := by
  have scanner {sc} (active : (tr.state i).getScan port = some sc) :
      ∃ a t, Step (tr.state i) a t ∧ a.operationWorkCost port = 1 := by
    obtain ⟨a, t, step, one⟩ := tr.scan_instruction_enabled initialized i port active
    refine ⟨a, t, step, ?_⟩
    cases a <;> (first | exact one | simp [Action.scanWorkCost] at one)
  cases port with
  | upd k =>
    cases stage : (tr.state i).upd k with
    | idle => simp [State.busy, UpdPhase.stage, stage] at busy
    | scanning v sc => exact scanner (sc := sc) (by simp [State.getScan, stage])
    | readyWrite v view => exact ⟨.updWrite k, _, .updWrite stage, by simp [Action.operationWorkCost]⟩
    | readyAck => exact ⟨.updRespond k, _, .updRespond stage, by simp [Action.operationWorkCost]⟩
  | snap q =>
    cases stage : (tr.state i).snap q with
    | idle => simp [State.busy, SnapPhase.stage, stage] at busy
    | scanning sc => exact scanner (sc := sc) (by simp [State.getScan, stage])
    | readyResp view => exact ⟨.snapRespond q view, _, .snapRespond stage, by simp [Action.operationWorkCost]⟩

/-! ### Operation budgets through publication and reply -/

/-- Every physical action acts on the local state of exactly one port. -/
def Action.owner {V : Type} {m p : Nat} : Action V m p → Port m p
  | .updInvoke k _ | .updWrite k | .updRespond k => .upd k
  | .snapInvoke q | .snapRespond q _ => .snap q
  | .scanRead port _ | .scanFirstPass port | .scanClean port
  | .scanDirtyRetry port | .scanBorrow port _ => port

private theorem Step.other_upd_phase {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (k : Fin m) (other : a.owner ≠ .upd k) :
    t.upd k = s.upd k := by
  have set (port : Port m p) (sc : ScanState V m) (different : port ≠ .upd k) :
      (s.setScan port sc).upd k = s.upd k := by
    cases port with
    | upd writer =>
      have ne : k ≠ writer := fun same => different (congrArg Port.upd same.symm)
      cases phase : s.upd writer <;> simp [State.setScan, phase, ne]
    | snap reader => cases phase : s.snap reader <;> simp [State.setScan, phase]
  have finish (port : Port m p) (view : Fin m → V) (different : port ≠ .upd k) :
      (s.finishScan port view).upd k = s.upd k := by
    cases port with
    | upd writer =>
      have ne : k ≠ writer := fun same => different (congrArg Port.upd same.symm)
      cases phase : s.upd writer <;> simp [State.finishScan, phase, ne]
    | snap reader => cases phase : s.snap reader <;> simp [State.finishScan, phase]
  cases step <;> simp only [Action.owner] at other
  all_goals first | exact set _ _ other | exact finish _ _ other | simp_all [Ne.symm]

private theorem Step.other_snap_phase {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (k : Fin p) (other : a.owner ≠ .snap k) :
    t.snap k = s.snap k := by
  have set (port : Port m p) (sc : ScanState V m) (different : port ≠ .snap k) :
      (s.setScan port sc).snap k = s.snap k := by
    cases port with
    | upd writer => cases phase : s.upd writer <;> simp [State.setScan, phase]
    | snap reader =>
      have ne : k ≠ reader := fun same => different (congrArg Port.snap same.symm)
      cases phase : s.snap reader <;> simp [State.setScan, phase, ne]
  have finish (port : Port m p) (view : Fin m → V) (different : port ≠ .snap k) :
      (s.finishScan port view).snap k = s.snap k := by
    cases port with
    | upd writer => cases phase : s.upd writer <;> simp [State.finishScan, phase]
    | snap reader =>
      have ne : k ≠ reader := fun same => different (congrArg Port.snap same.symm)
      cases phase : s.snap reader <;> simp [State.finishScan, phase, ne]
  cases step <;> simp only [Action.owner] at other
  all_goals first | exact set _ _ other | exact finish _ _ other | simp_all [Ne.symm]

/-- A scanner's budget is followed by at most one scan response or an
update publication and acknowledgement. -/
def Port.tailWork {m p : Nat} : Port m p → Nat
  | .upd _ => 2
  | .snap _ => 1

private def State.tailWork {V : Type} {m p : Nat} (s : State V m p) : Port m p → Nat
  | .upd k =>
    match s.upd k with
    | .idle => 0
    | .scanning .. | .readyWrite .. => 2
    | .readyAck => 1
  | .snap q =>
    match s.snap q with
    | .idle => 0
    | .scanning .. | .readyResp .. => 1

private def State.workCredit {V : Type} {m p : Nat} (s : State V m p) (port : Port m p) : Nat :=
  ((s.getScan port).map ScanState.stepCredit).getD 0 + s.tailWork port

private def State.accessCredit {V : Type} {m p : Nat} (s : State V m p) (port : Port m p) : Nat :=
  ((s.getScan port).map ScanState.readCredit).getD 0 +
    match port with
    | .upd k => match s.upd k with
      | .scanning .. | .readyWrite .. => 1
      | _ => 0
    | .snap _ => 0

/-- An update publication is one primitive write. The other accesses are
the scanner's reads. Decision actions and high-level events cost no access. -/
def Action.accessCost {V : Type} {m p : Nat} (port : Port m p) (a : Action V m p) : Nat :=
  match a with
  | .updWrite k => if port = .upd k then 1 else 0
  | _ => a.readCost port

def Port.writeAllowance {m p : Nat} : Port m p → Nat
  | .upd _ => 1
  | .snap _ => 0

private theorem State.workCredit_pos {V : Type} {m p : Nat} {s : State V m p} {port : Port m p}
    (busy : s.busy port = true) : 0 < s.workCredit port := by
  cases port with
  | upd k => cases phase : s.upd k <;>
      simp [State.busy, UpdPhase.stage, State.workCredit, State.tailWork, phase] at busy ⊢
  | snap q => cases phase : s.snap q <;>
      simp [State.busy, SnapPhase.stage, State.workCredit, State.tailWork, phase] at busy ⊢

private theorem Step.credits_after_invoke {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} {port : Port m p} (step : Step s a t) (invokes : a.Invokes port) :
    t.workCredit port = (2 * m + 2) * (m + 1) + port.tailWork ∧
    t.accessCredit port = (2 * m + 2) * m + port.writeAllowance := by
  cases invokes <;> cases step <;>
    simp [State.workCredit, State.accessCredit, State.getScan, State.tailWork, Port.tailWork,
      Port.writeAllowance, ScanState.init, ScanState.stepCredit, ScanState.readCredit,
      ScanState.collectsLeft]

private theorem Step.other_credits {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) {port : Port m p} (other : a.owner ≠ port) :
    t.workCredit port + a.operationWorkCost port = s.workCredit port ∧
    t.accessCredit port + a.accessCost port = s.accessCredit port := by
  have freeWork : a.operationWorkCost port = 0 := by
    cases a <;> simp_all [Action.owner, Action.operationWorkCost, Action.scanWorkCost, Ne.symm]
  have freeAccess : a.accessCost port = 0 := by
    cases a <;> simp_all [Action.owner, Action.accessCost, Action.readCost, Ne.symm]
  rw [freeWork, freeAccess, Nat.add_zero, Nat.add_zero]
  cases port with
  | upd k => simp [State.workCredit, State.accessCredit, State.getScan, State.tailWork,
      step.other_upd_phase k other]
  | snap q => simp [State.workCredit, State.accessCredit, State.getScan, State.tailWork,
      step.other_snap_phase q other]

private theorem State.scanner_credits {V : Type} {m p : Nat} {s : State V m p}
    {port : Port m p} {sc : ScanState V m} (scan : s.getScan port = some sc) :
    s.workCredit port = sc.stepCredit + port.tailWork ∧
    s.accessCredit port = sc.readCredit + port.writeAllowance := by
  cases port with
  | upd k =>
    cases phase : s.upd k <;>
      simp [State.getScan, phase] at scan
    subst sc
    exact ⟨by simp [State.workCredit, State.getScan, State.tailWork, Port.tailWork, phase],
      by simp [State.accessCredit, State.getScan, Port.writeAllowance, phase]⟩
  | snap q =>
    cases phase : s.snap q <;>
      simp [State.getScan, phase] at scan
    subst sc
    exact ⟨by simp [State.workCredit, State.getScan, State.tailWork, Port.tailWork, phase],
      by simp [State.accessCredit, State.getScan, Port.writeAllowance, phase]⟩

private theorem State.credits_after_finishScan {V : Type} {m p : Nat} {s : State V m p}
    {port : Port m p} {sc : ScanState V m} (scan : s.getScan port = some sc) (view : Fin m → V) :
    (s.finishScan port view).workCredit port = port.tailWork ∧
    (s.finishScan port view).accessCredit port = port.writeAllowance := by
  cases port with
  | upd k =>
    cases phase : s.upd k <;> simp [State.getScan, phase] at scan
    simp [State.finishScan, State.workCredit, State.accessCredit, State.getScan, State.tailWork,
      Port.tailWork, Port.writeAllowance, phase]
  | snap q =>
    cases phase : s.snap q <;> simp [State.getScan, phase] at scan
    simp [State.finishScan, State.workCredit, State.accessCredit, State.getScan, State.tailWork,
      Port.tailWork, Port.writeAllowance, phase]

private theorem Step.own_credits {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (busy : s.busy a.owner = true)
    (runningCost : ∀ sc next, s.getScan a.owner = some sc → t.getScan a.owner = some next →
      next.readCredit + a.readCost a.owner ≤ sc.readCredit ∧
      next.stepCredit + a.scanWorkCost a.owner ≤ sc.stepCredit) :
    t.workCredit a.owner + a.operationWorkCost a.owner ≤ s.workCredit a.owner ∧
    t.accessCredit a.owner + a.accessCost a.owner ≤ s.accessCredit a.owner := by
  have running {sc next} (before : s.getScan a.owner = some sc) (after : t.getScan a.owner = some next)
      (work : a.operationWorkCost a.owner = a.scanWorkCost a.owner)
      (access : a.accessCost a.owner = a.readCost a.owner) :
      t.workCredit a.owner + a.operationWorkCost a.owner ≤ s.workCredit a.owner ∧
      t.accessCredit a.owner + a.accessCost a.owner ≤ s.accessCredit a.owner := by
    obtain ⟨w0, r0⟩ := State.scanner_credits before
    obtain ⟨w1, r1⟩ := State.scanner_credits after
    obtain ⟨reads, works⟩ := runningCost sc next before after
    rw [w0, r0, w1, r1, work, access]
    constructor <;> omega
  have finished {sc view} (before : s.getScan a.owner = some sc) (cursor : sc.next = m)
      (after : t = s.finishScan a.owner view) (work : a.operationWorkCost a.owner = 1)
      (access : a.accessCost a.owner = 0) :
      t.workCredit a.owner + a.operationWorkCost a.owner ≤ s.workCredit a.owner ∧
      t.accessCredit a.owner + a.accessCost a.owner ≤ s.accessCredit a.owner := by
    obtain ⟨w0, r0⟩ := State.scanner_credits before
    obtain ⟨w1, r1⟩ := State.credits_after_finishScan before view
    have moves : 1 ≤ sc.stepCredit := by
      have total := Nat.mul_le_mul_right (m + 1) sc.collectsLeft_pos
      simp only [Nat.one_mul] at total
      unfold ScanState.stepCredit
      omega
    rw [after, work, access, w0, r0, w1, r1]
    constructor <;> omega
  clear runningCost
  cases step with
  | updInvoke idle => simp [Action.owner, State.busy, UpdPhase.stage, idle] at busy
  | snapInvoke idle => simp [Action.owner, State.busy, SnapPhase.stage, idle] at busy
  | updWrite ready =>
    simp [Action.owner, Action.operationWorkCost, Action.accessCost, State.workCredit,
      State.accessCredit, State.getScan, State.tailWork, ready]
  | updRespond ready =>
    simp [Action.owner, Action.operationWorkCost, Action.accessCost, Action.readCost,
      State.workCredit, State.accessCredit, State.getScan, State.tailWork, ready]
  | snapRespond ready =>
    simp [Action.owner, Action.operationWorkCost, Action.accessCost, Action.readCost,
      State.workCredit, State.accessCredit, State.getScan, State.tailWork, ready]
  | scanRead scans _ | scanFirstPass scans _ _ | scanDirtyRetry scans _ _ _ _ =>
    exact running scans (State.getScan_setScan_self scans) rfl rfl
  | scanClean scans cursor _ _ | scanBorrow scans cursor _ _ _ =>
    exact finished scans cursor rfl (by simp [Action.owner, Action.operationWorkCost, Action.scanWorkCost]) rfl

private theorem Trace.operation_step_credits {V : Type} {m p : Nat} (tr : Trace V m p)
    (port : Port m p) (inactive : tr.ScanInactiveAtStart port) {i : Nat} (bound : i < tr.len)
    (busy : tr.busyAt port i (by omega) = true) :
    (tr.state ⟨i + 1, by omega⟩).workCredit port + (tr.act ⟨i, bound⟩).operationWorkCost port ≤
      (tr.state ⟨i, by omega⟩).workCredit port ∧
    (tr.state ⟨i + 1, by omega⟩).accessCredit port + (tr.act ⟨i, bound⟩).accessCost port ≤
      (tr.state ⟨i, by omega⟩).accessCredit port := by
  by_cases own : (tr.act ⟨i, bound⟩).owner = port
  · have spends := (tr.valid ⟨i, bound⟩).own_credits (own.symm ▸ busy) (by
      intro sc next before after
      rw [own] at before after ⊢
      exact tr.active_scan_credits port inactive bound before after)
    simpa only [own] using spends
  · obtain ⟨work, access⟩ := (tr.valid ⟨i, bound⟩).other_credits own
    exact ⟨work.le, access.le⟩

/-- Budget and remaining credit throughout the first operation that starts
at action zero. The prefix can end at the response but cannot cross it. -/
private theorem Trace.invoked_operation_credits {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) (nonempty : 0 < tr.len)
    (invokes : (tr.act ⟨0, nonempty⟩).Invokes port)
    (d : Nat) (within : 1 + d ≤ tr.len)
    (active : ∀ (i : Nat) (_ : 1 ≤ i) (_ : i < 1 + d), tr.busyAt port i (by omega) = true) :
    tr.costFrom (Action.operationWorkCost port) 1 d +
      (tr.state ⟨1 + d, by omega⟩).workCredit port ≤ (2 * m + 2) * (m + 1) + port.tailWork ∧
    tr.costFrom (Action.accessCost port) 1 d +
      (tr.state ⟨1 + d, by omega⟩).accessCredit port ≤ (2 * m + 2) * m + port.writeAllowance := by
  have inactive : tr.ScanInactiveAtStart port := (tr.valid ⟨0, nonempty⟩).inactive_before_invoke invokes
  induction d with
  | zero =>
    obtain ⟨work, accesses⟩ := (tr.valid ⟨0, nonempty⟩).credits_after_invoke invokes
    simpa only [Trace.costFrom, Nat.zero_add] using And.intro work.le accesses.le
  | succ d ih =>
    obtain ⟨work, accesses⟩ := ih (by omega) (fun i lower upper => active i lower (by omega))
    have current : 1 + d < tr.len := by omega
    have busy := active (1 + d) (by omega) (by omega)
    obtain ⟨w, r⟩ := tr.operation_step_credits port inactive current busy
    constructor <;> rw [Trace.costFrom, dite_eq_left current] <;>
      simp only [Nat.add_assoc] at w r work accesses ⊢ <;> omega

/-- An active operation cannot exhaust its full own-step budget without
responding. The access bound also holds when the final action is its reply. -/
private theorem Trace.operation_budget_after_invocation {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) {start d : Nat} (within : start < tr.len)
    (invokes : (tr.act ⟨start, within⟩).Invokes port) (bound : start + 1 + d ≤ tr.len)
    (active : ∀ (i : Nat) (_ : start < i) (_ : i < start + 1 + d),
      tr.busyAt port i (by omega) = true) :
    tr.costFrom (Action.operationWorkCost port) (start + 1) d +
      (tr.state ⟨start + 1 + d, by omega⟩).workCredit port ≤ (2 * m + 2) * (m + 1) + port.tailWork ∧
    tr.costFrom (Action.accessCost port) (start + 1) d ≤ (2 * m + 2) * m + port.writeAllowance := by
  let suffix := tr.suffix start (Nat.le_of_lt within)
  have nonempty : 0 < suffix.len := by change 0 < tr.len - start; omega
  have invoke : (suffix.act ⟨0, nonempty⟩).Invokes port := by
    simpa only [suffix, Trace.suffix, Nat.add_zero] using invokes
  have size : 1 + d ≤ suffix.len := by change 1 + d ≤ tr.len - start; omega
  have stayed : ∀ (i : Nat) (_ : 1 ≤ i) (_ : i < 1 + d), suffix.busyAt port i (by omega) = true := by
    intro i lower upper
    exact active (start + i) (by omega) (by omega)
  obtain ⟨work, access⟩ := suffix.invoked_operation_credits port nonempty invoke d size stayed
  rw [tr.suffix_cost start (Nat.le_of_lt within) _ 1 d] at work access
  change _ + (tr.state ⟨start + (1 + d), by omega⟩).workCredit port ≤ _ at work
  exact ⟨by simpa only [Nat.add_assoc] using work, by omega⟩

private theorem Trace.stays_busy_without_reply {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) {start : Fin tr.len}
    (invokes : (tr.act start).Invokes port) :
    ∀ (i : Nat) (_ : start.val < i) (upper : i ≤ tr.len),
      (∀ (r : Fin tr.len), start.val < r.val → r.val < i → ¬ (tr.act r).Replies port) →
      tr.busyAt port i upper = true := by
  intro i
  induction i with
  | zero => omega
  | succ i ih =>
    intro lower upper noReply
    by_cases first : i = start.val
    · subst i
      exact ((tr.valid start).invocation_busy invokes).2
    have current : i < tr.len := by omega
    have before : tr.busyAt port i (by omega) = true :=
      ih (by omega) (by omega) (fun r lo hi => noReply r lo (by omega))
    cases after : tr.busyAt port (i + 1) upper with
    | false => exact (noReply ⟨i, current⟩ (show start.val < i by omega) (Nat.lt_succ_self i)
        ((tr.valid ⟨i, current⟩).busy_exits port before after)).elim
    | true => rfl

/-- Wait-freedom in own instructions: an invocation that takes its full
step budget has produced its own reply by the end of the prefix. -/
theorem Trace.reply_within_operation_budget {V : Type} {m p : Nat}
    (tr : Trace V m p) (port : Port m p) {start : Fin tr.len}
    (invokes : (tr.act start).Invokes port) {d : Nat} (bound : start.val + 1 + d ≤ tr.len)
    (spent : (2 * m + 2) * (m + 1) + port.tailWork ≤
      tr.costFrom (Action.operationWorkCost port) (start.val + 1) d) :
    ∃ r : Fin tr.len, r.val < start.val + 1 + d ∧ (tr.act r).Replies port ∧
      ActiveCall tr port ⟨r.val, Nat.lt_succ_of_lt r.isLt⟩ start := by
  have someReply : ∃ r : Fin tr.len,
      start.val < r.val ∧ r.val < start.val + 1 + d ∧ (tr.act r).Replies port := by
    by_contra! none
    have stayed (i : Nat) (lo : start.val < i) (hi : i ≤ start.val + 1 + d) :
        tr.busyAt port i (by omega) = true :=
      tr.stays_busy_without_reply port invokes i lo (by omega) (fun r lower earlier => none r lower (by omega))
    have credits := (tr.operation_budget_after_invocation port start.isLt invokes bound
      (fun i lo hi => stayed i lo (by omega))).1
    have positive := State.workCredit_pos (stayed (start.val + 1 + d) (by omega) (by omega))
    omega
  obtain ⟨last, later, within, replies⟩ := someReply
  have initiallyBusy := ((tr.valid start).invocation_busy invokes).2
  have finallyIdle := ((tr.valid last).response_busy replies).2
  obtain ⟨r, lo, hi, exits, stayed⟩ := first_false (tr.busyAt port)
    (show start.val + 1 ≤ last.val + 1 by omega) (show last.val + 1 ≤ tr.len from last.isLt)
    initiallyBusy finallyIdle
  have atReply : r < tr.len := by have := last.isLt; omega
  let reply : Fin tr.len := ⟨r, atReply⟩
  have busyBefore := stayed r lo (Nat.le_refl _)
  exact ⟨reply, show r < start.val + 1 + d by omega,
    (tr.valid reply).busy_exits port busyBefore exits,
    ⟨show start.val < r by omega, invokes, fun i lo hi => stayed i (by omega) hi⟩⟩

/-- Charge the exact prefix through an actual reply to the matching
invocation. A scan uses only register reads, and an update adds its single
publication write. -/
theorem Trace.completed_operation_access_bound {V : Type} {m p : Nat}
    (tr : Trace V m p) (initial : tr.IdleAtStart) (port : Port m p) (r : Fin tr.len)
    (reply : (tr.act r).Replies port) :
    let start := tr.responseCallStart initial port r reply
    tr.costFrom (Action.accessCost port) (start.val + 1) (r.val - start.val) ≤
      (2 * m + 2) * m + port.writeAllowance := by
  let start := tr.responseCallStart initial port r reply
  have active := tr.responseCall_active initial port r reply
  have before : start.val < r.val := active.before
  have within : start.val + 1 + (r.val - start.val) ≤ tr.len := by
    have := r.isLt
    omega
  exact (tr.operation_budget_after_invocation port start.isLt active.invoked within
    (fun i lo hi => active.stays i lo (show i ≤ r.val by omega))).2

/-- An infinite execution supplies one physical transition at each index. -/
structure InfiniteTrace (V : Type) (m p : Nat) where
  state : Nat → State V m p
  act : Nat → Action V m p
  valid : ∀ i, Step (state i) (act i) (state (i + 1))

def InfiniteTrace.prefix {V : Type} {m p : Nat} (tr : InfiniteTrace V m p) (length : Nat) :
    Trace V m p where
  len := length
  state i := tr.state i.val
  act i := tr.act i.val
  valid i := tr.valid i.val

/-- Count the own instructions after an invocation in an infinite trace. -/
def InfiniteTrace.ownSteps {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (port : Port m p) (start : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => tr.ownSteps port start d + (tr.act (start + d)).operationWorkCost port

private theorem InfiniteTrace.prefix_ownSteps {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (port : Port m p) (start length d : Nat) (within : start + d ≤ length) :
    (tr.prefix length).costFrom (Action.operationWorkCost port) start d = tr.ownSteps port start d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have present : start + d < (tr.prefix length).len := by change start + d < length; omega
    rw [Trace.costFrom, InfiniteTrace.ownSteps, dite_eq_left present, ih (by omega)]
    rfl

private theorem InfiniteTrace.ownSteps_mono {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (port : Port m p) (start : Nat) : Monotone (tr.ownSteps port start) := by
  apply monotone_nat_of_le_succ
  intro d
  exact Nat.le_add_right _ _

private theorem InfiniteTrace.unbounded_ownSteps {V : Type} {m p : Nat}
    (tr : InfiniteTrace V m p) (port : Port m p) (start : Nat)
    (scheduled : ∀ i, start ≤ i → ∃ j, i ≤ j ∧ (tr.act j).operationWorkCost port = 1) :
    ∀ count, ∃ d, count ≤ tr.ownSteps port start d := by
  intro count
  induction count with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ count ih =>
    obtain ⟨d, spent⟩ := ih
    obtain ⟨j, late, work⟩ := scheduled (start + d) (Nat.le_add_right _ _)
    let i := j - start
    have advanced := tr.ownSteps_mono port start (show d ≤ i by dsimp [i]; omega)
    have index : start + i = j := by dsimp [i]; omega
    refine ⟨i + 1, ?_⟩
    rw [InfiniteTrace.ownSteps, index, work]
    omega

/-- Weak fairness for a port's own instructions. Enabledness while busy
means an operation that stays pending cannot be ignored indefinitely. -/
def InfiniteTrace.WeaklyFairPort {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (port : Port m p) : Prop :=
  ∀ i, (∀ j, i ≤ j → (tr.state j).busy port = true) →
    ∃ j, i ≤ j ∧ (tr.act j).operationWorkCost port = 1

/-- A weakly fair port returns the reply to the given invocation. Fairness
places no scheduling demand on a port that becomes and remains idle. -/
theorem InfiniteTrace.wait_free {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (port : Port m p) {start : Nat} (invokes : (tr.act start).Invokes port)
    (fair : tr.WeaklyFairPort port) :
    ∃ r, start < r ∧ (tr.act r).Replies port ∧
      ∀ t, start < t → t < r → ¬ (tr.act t).Replies port := by
  have someReply : ∃ r, start < r ∧ (tr.act r).Replies port := by
    by_contra! noReply
    have busy (i : Nat) (later : start < i) : (tr.state i).busy port = true := by
      let run := tr.prefix i
      let call : Fin run.len := ⟨start, later⟩
      apply run.stays_busy_without_reply port (start := call) invokes i later (Nat.le_refl _)
      exact fun r after _ => noReply r.val after
    have scheduled (i : Nat) (later : start + 1 ≤ i) :
        ∃ j, i ≤ j ∧ (tr.act j).operationWorkCost port = 1 :=
      fair i (fun j after => busy j (by omega))
    obtain ⟨d, spent⟩ := tr.unbounded_ownSteps port (start + 1) scheduled
      ((2 * m + 2) * (m + 1) + port.tailWork)
    let fragment := tr.prefix (start + 1 + d)
    let call : Fin fragment.len := ⟨start, by change start < start + 1 + d; omega⟩
    have exactCost := tr.prefix_ownSteps port (start + 1) (start + 1 + d) d (Nat.le_refl _)
    have exhausted : (2 * m + 2) * (m + 1) + port.tailWork ≤
        fragment.costFrom (Action.operationWorkCost port) (call.val + 1) d := by
      change _ ≤ (tr.prefix (start + 1 + d)).costFrom _ (start + 1) d
      rwa [exactCost]
    obtain ⟨r, _, replied, active⟩ := fragment.reply_within_operation_budget port (start := call)
      invokes (by exact Nat.le_refl _) exhausted
    exact noReply r.val active.before replied
  classical
  exact ⟨Nat.find someReply, (Nat.find_spec someReply).1, (Nat.find_spec someReply).2,
    fun t later earlier reply => Nat.find_min someReply earlier ⟨later, reply⟩⟩

/-- The total sequential snapshot specification underlying the history limit. -/
def sequentialSnapshot {V : Type} {m : Nat} (state : Fin m → V) :
    OpInput V m → OpOutput V m × (Fin m → V)
  | .update k v => (.ack, fun j => if j = k then v else state j)
  | .scan => (.view state, state)

theorem seqStep_is_deterministic {V : Type} {m : Nat} :
    @seqStep V m = DeterministicStep sequentialSnapshot := by
  funext state input output next
  apply propext
  cases input <;> cases output <;> simp [seqStep, DeterministicStep, sequentialSnapshot, eq_comm, and_comm]

def InfiniteTrace.Initialized {V : Type} {m p : Nat} (tr : InfiniteTrace V m p) : Prop :=
  ∃ init : Fin m → V, tr.state 0 = initState init

private theorem InfiniteTrace.initialized_prefix {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) (length : Nat) : (tr.prefix length).Initialized := initialized

/-- Whenever a port is busy in an initialized infinite execution, an
own instruction is enabled at that state. -/
theorem InfiniteTrace.operation_instruction_enabled {V : Type} {m p : Nat}
    (tr : InfiniteTrace V m p) (initialized : tr.Initialized) (i : Nat) (port : Port m p)
    (busy : (tr.state i).busy port = true) :
    ∃ a t, Step (tr.state i) a t ∧ a.operationWorkCost port = 1 :=
  (tr.prefix i).operation_instruction_enabled (tr.initialized_prefix initialized i)
    ⟨i, Nat.lt_succ_self i⟩ port busy

/-! ### Observable history of an infinite execution -/

/-- A physical action's observable label, using only the execution up through
that action to recover its call identity. -/
noncomputable def InfiniteTrace.visibleAt {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) (i : Nat) : Option (Event (OpInput V m) (OpOutput V m)) :=
  (tr.prefix (i + 1)).visible (tr.initialized_prefix initialized _).idle ⟨i, Nat.lt_succ_self i⟩

/-- Later execution cannot change a previously visible label or its call key. -/
theorem InfiniteTrace.visible_prefix {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) {length : Nat} (i : Fin length) :
    (tr.prefix length).visible (tr.initialized_prefix initialized length).idle i =
      tr.visibleAt initialized i.val := by
  let long := tr.prefix length
  let short := tr.prefix (i.val + 1)
  let index : Fin short.len := ⟨i.val, Nat.lt_succ_self i.val⟩
  let longIdle := (tr.initialized_prefix initialized length).idle
  let shortIdle := (tr.initialized_prefix initialized (i.val + 1)).idle
  change long.visible longIdle i = short.visible shortIdle index
  cases label : (tr.act i.val).boundary with
  | none =>
    have silent {n : Nat} (j : Fin n) (h : (tr.act j.val).boundary = none) :
        (tr.prefix n).visible (tr.initialized_prefix initialized n).idle j = none := by
      cases found : (tr.prefix n).visible (tr.initialized_prefix initialized n).idle j with
      | none => rfl
      | some event =>
        rcases (tr.prefix n).visible_cases _ found with ⟨_, _, impossible, _⟩ | ⟨_, _, _, impossible, _⟩
        all_goals
          change (tr.act j.val).boundary = _ at impossible
          rw [h] at impossible
          cases impossible
    exact (silent i label).trans (silent index label).symm
  | some value =>
    obtain ⟨port, op⟩ := value
    cases op with
    | inl input =>
      exact (long.visible_invoke longIdle label).trans (short.visible_invoke shortIdle (i := index) label).symm
    | inr out =>
      let start := short.responseCallStart shortIdle port index (Action.boundary_replies label)
      have localCall := short.responseCall_active shortIdle port index (Action.boundary_replies label)
      have before : start.val < i.val := localCall.before
      let sameStart : Fin long.len := ⟨start.val, Nat.lt_trans before i.isLt⟩
      have kept : ActiveCall long port ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ sameStart :=
        ⟨before, localCall.invoked, fun t lo hi => localCall.stays t lo hi⟩
      exact (long.visible_response longIdle label kept).trans
        (short.visible_response shortIdle (i := index) label localCall).symm

/-- Ignore internal actions while retaining both payloads and call identity. -/
noncomputable def InfiniteTrace.visibleWord {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) : IOA.Word (Event (OpInput V m) (OpOutput V m)) :=
  (IOA.Word.ofStream (tr.visibleAt initialized)).filterMap id

private theorem InfiniteTrace.count_visible_prefix {V : Type} {m p : Nat}
    (tr : InfiniteTrace V m p) (initialized : tr.Initialized) {length : Nat} (i : Nat)
    (within : i ≤ length) :
    (IOA.Word.ofStream (tr.visibleAt initialized)).count id i =
      TimedHistory.cut ((tr.prefix length).visible (tr.initialized_prefix initialized length).idle) i := by
  let vis := (tr.prefix length).visible (tr.initialized_prefix initialized length).idle
  change (IOA.Word.ofStream (tr.visibleAt initialized)).count id i =
    (IOA.Word.ofList (List.ofFn vis)).count id i
  induction i with
  | zero => rfl
  | succ i ih =>
    have bound : i < length := by omega
    have position : (IOA.Word.ofList (List.ofFn vis)).get? i = some (vis ⟨i, bound⟩) := by
      change (List.ofFn vis)[i]? = _
      rw [List.getElem?_eq_getElem (by simp only [List.length_ofFn]; exact bound)]
      simp
    rw [IOA.Word.count_succ, IOA.Word.count_succ, ih (by omega), position]
    have same : vis ⟨i, bound⟩ = tr.visibleAt initialized i := tr.visible_prefix initialized ⟨i, bound⟩
    rw [same]
    rfl

private theorem InfiniteTrace.observed_event_in_word {V : Type} {m p : Nat}
    (tr : InfiniteTrace V m p) (initialized : tr.Initialized) (length : Nat)
    (j : Fin ((tr.prefix length).observedHistory (tr.initialized_prefix initialized length)).length) :
    (tr.visibleWord initialized).get? j.val =
      some (((tr.prefix length).observedHistory (tr.initialized_prefix initialized length)).get j) := by
  obtain ⟨i, rank, observed⟩ := TimedHistory.event_has_raw_position j
  have raw := tr.visible_prefix initialized i
  have count := tr.count_visible_prefix initialized i.val (Nat.le_of_lt i.isLt)
  unfold InfiniteTrace.visibleWord
  apply (IOA.Word.filterMap_get?_iff ..).mpr
  refine ⟨i.val, count.trans rank, ?_⟩
  exact raw.symm.trans observed

private theorem Step.silent_spends_own_step {V : Type} {m p : Nat} {s t : State V m p}
    {a : Action V m p} (step : Step s a t) (silent : a.boundary = none) :
    s.busy a.owner = true ∧ a.operationWorkCost a.owner = 1 := by
  have scanBusy {port : Port m p} {sc : ScanState V m} (scanning : s.getScan port = some sc) :
      s.busy port = true := by
    cases port with
    | upd k =>
      cases phase : s.upd k <;> simp [State.getScan, State.busy, UpdPhase.stage, phase] at scanning ⊢
    | snap q =>
      cases phase : s.snap q <;> simp [State.getScan, State.busy, SnapPhase.stage, phase] at scanning ⊢
  cases step with
  | updInvoke _ | updRespond _ | snapInvoke _ | snapRespond _ =>
    simp [Action.boundary] at silent
  | updWrite ready =>
    simp [Action.owner, Action.operationWorkCost, State.busy, UpdPhase.stage, ready]
  | scanRead scanning _ | scanFirstPass scanning _ _ | scanClean scanning _ _ _
  | scanDirtyRetry scanning _ _ _ _ | scanBorrow scanning _ _ _ _ =>
    exact ⟨scanBusy scanning, by simp [Action.owner, Action.operationWorkCost, Action.scanWorkCost]⟩

private def portEquiv {m p : Nat} : Port m p ≃ Fin m ⊕ Fin p where
  toFun
    | .upd k => .inl k
    | .snap q => .inr q
  invFun
    | .inl k => .upd k
    | .inr q => .snap q
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

private instance {m p : Nat} : Fintype (Port m p) :=
  Fintype.ofEquiv (Fin m ⊕ Fin p) portEquiv.symm

private theorem InfiniteTrace.silent_lowers_credit {V : Type} {m p : Nat}
    (tr : InfiniteTrace V m p) (initialized : tr.Initialized) (i : Nat)
    (silent : tr.visibleAt initialized i = none) :
    (∑ port : Port m p, (tr.state (i + 1)).workCredit port) <
      ∑ port : Port m p, (tr.state i).workCredit port := by
  have label : (tr.act i).boundary = none := by
    unfold InfiniteTrace.visibleAt Trace.visible at silent
    split at silent
    · assumption
    · cases silent
    · cases silent
  have ⟨busy, one⟩ := (tr.valid i).silent_spends_own_step label
  let port := (tr.act i).owner
  let run := tr.prefix (i + 1)
  have inactive : run.ScanInactiveAtStart port := by
    obtain ⟨init, starts⟩ := initialized
    change (tr.state 0).getScan port = none
    rw [starts]
    cases port <;> rfl
  have current : i < run.len := Nat.lt_succ_self i
  have own := (run.operation_step_credits port inactive current busy).1
  change (tr.state (i + 1)).workCredit port + (tr.act i).operationWorkCost port ≤
    (tr.state i).workCredit port at own
  rw [one] at own
  apply Finset.sum_lt_sum
  · intro other _
    by_cases same : port = other
    · rw [← same]
      omega
    · have unchanged := (tr.valid i).other_credits same
      omega
  · exact ⟨port, Finset.mem_univ _, by omega⟩

/-- An infinite physical execution cannot stay silent forever. In a silent
suffix each action spends a busy port's remaining work credit, and no
invocation can replenish credit. -/
theorem InfiniteTrace.visible_cofinal {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) (start : Nat) :
    ∃ i, start ≤ i ∧ (tr.visibleAt initialized i).isSome := by
  by_contra! noEvents
  let credit (i : Nat) := ∑ port : Port m p, (tr.state i).workCredit port
  have falling (i : Nat) (ge : start ≤ i) : credit (i + 1) < credit i := by
    apply tr.silent_lowers_credit initialized i
    cases event : tr.visibleAt initialized i with
    | none => rfl
    | some e => exact (noEvents i ge (by simp [event])).elim
  have payment : ∀ d, credit (start + d) + d ≤ credit start := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have lower := falling (start + d) (Nat.le_add_right _ _)
      change credit (start + d + 1) + (d + 1) ≤ credit start
      omega
  have impossible := payment (credit start + 1)
  omega

/-- An initialized infinite execution has an infinite observable history.
Its actual packed stream admits a single stream-wide linearization witness. -/
theorem InfiniteTrace.infinite_linearizable {V : Type} {m p : Nat} (tr : InfiniteTrace V m p)
    (initialized : tr.Initialized) :
    ∃ events : Nat → Event (OpInput V m) (OpOutput V m),
      tr.visibleWord initialized = IOA.Word.ofStream events ∧
      Nonempty (InfiniteIntervalWitness sequentialSnapshot (tr.state 0).values events) := by
  let physical := IOA.Word.ofStream (tr.visibleAt initialized)
  obtain ⟨events, packed⟩ := IOA.Word.filterMap_infinite_of_cofinal physical id (tr.visible_cofinal initialized)
  refine ⟨events, packed, ?_⟩
  apply infiniteIntervalWitness_of_prefixes
  intro n
  have existsEvent : (physical.filterMap id).get? n = some (events n) := by rw [packed]; rfl
  obtain ⟨i, atIndex, hit⟩ := (IOA.Word.filterMap_get?_iff ..).mp existsEvent
  let run := tr.prefix (i + 1)
  let starts := tr.initialized_prefix initialized (i + 1)
  let h := run.observedHistory starts
  have real : run.visible starts.idle ⟨i, Nat.lt_succ_self i⟩ = some (events n) :=
    (tr.visible_prefix initialized ⟨i, Nat.lt_succ_self i⟩).trans hit
  obtain ⟨j, atCut, _⟩ := TimedHistory.emitted_at_cut real
  have count := tr.count_visible_prefix initialized i (Nat.le_succ i)
  have jIndex : j.val = n := atCut.trans (count.symm.trans atIndex)
  have size : n ≤ h.length := by
    have present : j.val < h.length := j.isLt
    omega
  have same : h.take n = streamPrefix events n := by
    apply List.ext_get
    · simp [List.length_take, Nat.min_eq_left size, streamPrefix]
    · intro t left right
      have within : t < h.length := by
        rw [List.length_take] at left
        exact Nat.lt_of_lt_of_le left (Nat.min_le_right n h.length)
      have event := tr.observed_event_in_word initialized (i + 1) ⟨t, within⟩
      change (physical.filterMap id).get? t = some (h.get ⟨t, within⟩) at event
      rw [packed] at event
      have label : events t = h.get ⟨t, within⟩ := Option.some.inj event
      simpa [streamPrefix, List.get_eq_getElem] using label.symm
  obtain ⟨points, witness⟩ := run.finite_interval_witness starts
  obtain ⟨limited, follows⟩ := intervalWitness_take witness n
  rw [← same]
  exact ⟨limited, seqStep_is_deterministic ▸ follows⟩

end DistributedAlgorithms.SharedMemory.FourTagSnapshot
