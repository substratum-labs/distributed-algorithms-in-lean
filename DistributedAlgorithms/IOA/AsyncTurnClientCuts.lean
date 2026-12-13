import DistributedAlgorithms.IOA.AsyncTurnClientHistory

/-! Local sequential replay of the selected register operations. -/

namespace DistributedAlgorithms.IOA.AsyncTurnClient

open DistributedAlgorithms.SharedMemoryVsNetworks.ABDSWMR
open DistributedAlgorithms.SharedMemory.SparseAmbientHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence
open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicHistory (blockSchedule)
open DistributedAlgorithms.SharedMemory.AtomicSubstitution
  (Access SpecEvent WordReplay replayFromBlocks flattenBlocks IndexedCuts)

variable {n : Nat} {Addr Val Local User Decision : Type} [DecidableEq Addr]
variable {P : Client n Addr Val Local User Decision} {value : Addr → Val}

structure RegisterAccess (Addr Val : Type) where
  address : Addr
  input : RegInput Val
  output : RegOutput Val

def RegisterAccess.request (a : RegisterAccess Addr Val) : Request Addr Val :=
  (a.address, a.input)

def RegisterAccess.reply (a : RegisterAccess Addr Val) : Reply Addr Val :=
  (a.address, a.output)

structure AccessRow (n : Nat) (Addr Val : Type) where
  occurrence : Nat
  access : Access (Fin n) (RegisterAccess Addr Val)
  next : Val

/-- Read an actual invocation from the physical clock, discarding all other
events and every invocation sent to another register. -/
def Run.callAt (r : Run P value) (x : Addr) (j : Nat) :
    Option (Fin n × RegInput Val) :=
  match r.emit j with
  | some (.client i (.invoke y inp)) => if x = y then some (i, inp) else none
  | _ => none

theorem Run.callAt_some (r : Run P value) {x : Addr} {j i inp} :
    r.callAt x j = some (i, inp) ↔ r.emit j = some (.client i (.invoke x inp)) := by
  unfold Run.callAt
  split
  next port y input hit =>
    by_cases h : x = y
    · subst y
      simp [hit]
    · simp [h, hit, Ne.symm h]
  next miss =>
    constructor
    · simp
    · intro h
      exact (miss i x inp h).elim

theorem Run.historyInvoke (r : Run P value) {x : Addr} {j i inp}
    (h : r.callAt x j = some (i, inp)) :
    r.historyEmit x j = some (.invoke ⟨i.val, (node ((r.state j).register x) i).opSeq⟩ inp) := by
  rw [r.callAt_some] at h
  simp [Run.historyEmit, Run.registerEmit, h, registerAction]

theorem Run.historyInvoke_origin (r : Run P value) {x : Addr} {j key inp}
    (h : r.historyEmit x j = some (.invoke key inp)) :
    ∃ i, r.callAt x j = some (i, inp) ∧
      key = ⟨i.val, (node ((r.state j).register x) i).opSeq⟩ := by
  unfold Run.historyEmit Run.registerEmit at h
  cases he : r.emit j with
  | none => simp [he] at h
  | some a =>
    cases a with
    | client i localAction =>
      cases localAction with
      | invoke y input =>
        by_cases same : x = y
        · subst y
          simp [he, registerAction] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨i, (r.callAt_some).mpr he, rfl⟩
        · simp [he, registerAction, same] at h
      | reply y out => by_cases same : x = y <;> simp [he, registerAction, same] at h
      | user | localStep | decide | stop => simp [he, registerAction] at h
    | send y edge msg | receive y edge msg =>
      by_cases same : x = y <;> simp [he, registerAction, same] at h

/-- Run exactly the atomic register transitions for the selected invocation
indices at one cut. The rows retain their original physical indices. -/
def Run.evaluateRows (r : Run P value) (x : Addr) (state : Val) :
    List Nat → List (AccessRow n Addr Val) × Val
  | [] => ([], state)
  | j :: rest =>
    match r.callAt x j with
    | none => r.evaluateRows x state rest
    | some (i, input) =>
      let result := transition state input
      let tail := r.evaluateRows x result.2 rest
      (⟨j, ⟨i, ⟨x, input, result.1⟩⟩, result.2⟩ :: tail.1, tail.2)

theorem Run.evaluateRows_history (r : Run P value) (x : Addr) (state : Val) (indices : List Nat) :
    ((r.evaluateRows x state indices).1.map (fun a => (a.occurrence, a.access.op.output)),
        (r.evaluateRows x state indices).2) =
      sparseReplayIndices transition (r.historyEmit x) state indices := by
  induction indices generalizing state with
  | nil => rfl
  | cons j rest ih =>
    cases call : r.callAt x j with
    | none =>
      have noInvoke key input : r.historyEmit x j ≠ some (.invoke key input) := by
        intro h
        obtain ⟨_, hit, _⟩ := r.historyInvoke_origin h
        rw [call] at hit
        contradiction
      cases event : r.historyEmit x j with
      | none => simpa [Run.evaluateRows, call, sparseReplayIndices, event] using ih state
      | some eventKind =>
        cases eventKind with
        | respond key output => simpa [Run.evaluateRows, call, sparseReplayIndices, event] using ih state
        | invoke key input => exact (noInvoke key input event).elim
    | some pair =>
      obtain ⟨i, input⟩ := pair
      rw [Run.evaluateRows, call, sparseReplayIndices, r.historyInvoke call]
      have same := ih (transition state input).2
      exact congrArg (fun tail => ((j, (transition state input).1) :: tail.1, tail.2)) same

noncomputable def Run.witness (r : Run P value) (x : Addr) :
    AmbientInfiniteWitness transition (value x) (r.historyEmit x) :=
  Classical.choice (r.registerSerialization x)

noncomputable def Run.cutRows (r : Run P value) (x : Addr) : Nat → List (AccessRow n Addr Val)
  | 0 => []
  | k + 1 =>
    let w := r.witness x
    let state := (sparseReplayThrough transition (r.historyEmit x) (value x) w.blocks k).2
    (r.evaluateRows x state (w.blocks (k + 1))).1

def cellStep (x : Addr) (before : Val)
    (event : SpecEvent (Fin n) (Observation User Decision) Unit (RegisterAccess Addr Val))
    (after : Val) : Prop :=
  ∃ port op, event = .access port op ∧ op.address = x ∧
    transition before op.input = (op.output, after)

def AccessRow.event (row : AccessRow n Addr Val) :
    SpecEvent (Fin n) (Observation User Decision) Unit (RegisterAccess Addr Val) :=
  SpecEvent.ofAccess row.access

def AccessRow.step (row : AccessRow n Addr Val) :
    SpecEvent (Fin n) (Observation User Decision) Unit (RegisterAccess Addr Val) × Val :=
  (row.event, row.next)

theorem Run.evaluateRows_origin (r : Run P value) (x : Addr) (state : Val) (indices : List Nat)
    {row : AccessRow n Addr Val} (hit : row ∈ (r.evaluateRows x state indices).1) :
    row.occurrence ∈ indices ∧ row.access.op.address = x ∧
      r.callAt x row.occurrence = some (row.access.port, row.access.op.input) ∧
      ∃ before, transition before row.access.op.input = (row.access.op.output, row.next) := by
  induction indices generalizing state with
  | nil => cases hit
  | cons j rest ih =>
    rw [Run.evaluateRows] at hit
    cases event : r.callAt x j with
    | none =>
      rw [event] at hit
      obtain ⟨present, data⟩ := ih state hit
      exact ⟨List.mem_cons_of_mem _ present, data⟩
    | some p =>
      obtain ⟨i, inp⟩ := p
      rw [event] at hit
      rcases List.mem_cons.mp hit with rfl | later
      · exact ⟨List.mem_cons_self, rfl, event, state, by cases transition state inp; rfl⟩
      · obtain ⟨present, data⟩ := ih (transition state inp).2 later
        exact ⟨List.mem_cons_of_mem _ present, data⟩

theorem Run.evaluateRows_indices (r : Run P value) (x : Addr) (state : Val) (indices : List Nat)
    (actual : ∀ j ∈ indices, (r.callAt x j).isSome) :
    (r.evaluateRows x state indices).1.map AccessRow.occurrence = indices := by
  induction indices generalizing state with
  | nil => rfl
  | cons j rest ih =>
    obtain ⟨⟨i, input⟩, call⟩ := Option.isSome_iff_exists.mp (actual j List.mem_cons_self)
    rw [Run.evaluateRows, call]
    simp only [List.map_cons]
    rw [ih _ (fun k member => actual k (List.mem_cons_of_mem _ member))]

theorem Run.evaluateRows_legal (r : Run P value) (x : Addr) (state : Val) (indices : List Nat) :
    let results := r.evaluateRows x state indices
    let events := results.1.map (AccessRow.step (User := User) (Decision := Decision))
    (∀ j e t, events[j]? = some (e,t) →
      cellStep x ((Path.ofList state events).stateAt j) e t) ∧
    (Path.ofList state events).stateAt events.length = results.2 := by
  induction indices generalizing state with
  | nil =>
    dsimp [Run.evaluateRows]
    exact ⟨fun j e t h => by simp at h, rfl⟩
  | cons j rest ih =>
    simp only [Run.evaluateRows]
    cases event : r.callAt x j with
    | none => exact ih state
    | some pair =>
      obtain ⟨i, input⟩ := pair
      let result := transition state input
      let row : AccessRow n Addr Val := ⟨j, ⟨i, ⟨x, input, result.1⟩⟩, result.2⟩
      let rows := (r.evaluateRows x result.2 rest).1.map (AccessRow.step (User := User) (Decision := Decision))
      change (∀ k a t, (row.step :: rows)[k]? = some (a, t) →
          cellStep x ((Path.ofList state (row.step :: rows)).stateAt k) a t) ∧
        (Path.ofList state (row.step :: rows)).stateAt (row.step :: rows).length =
          (r.evaluateRows x result.2 rest).2
      obtain ⟨legal, ends⟩ := ih result.2
      constructor
      · intro k a t hit
        cases k with
        | zero =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hit)
          exact ⟨i, row.access.op, rfl, rfl, by cases transition state input; rfl⟩
        | succ k => exact Path.stateAt_cons state row.event row.next rows k ▸ legal k a t hit
      · rw [List.length_cons, Path.stateAt_cons]
        exact ends

theorem Run.cutRows_origin (r : Run P value) (x : Addr) {cut : Nat}
    {row : AccessRow n Addr Val} (hit : row ∈ r.cutRows x cut) :
    row.occurrence ∈ (r.witness x).blocks cut ∧ row.occurrence < cut ∧
      row.access.op.address = x ∧
      r.emit row.occurrence = some (.client row.access.port (.invoke x row.access.op.input)) ∧
      ∃ before, transition before row.access.op.input = (row.access.op.output, row.next) := by
  cases cut with
  | zero => cases hit
  | succ k =>
    obtain ⟨member, address, invocation, valid⟩ := r.evaluateRows_origin x _ _ hit
    exact ⟨member, ((r.witness x).invocation _ _ member).1, address,
      (r.callAt_some).mp invocation, valid⟩

theorem Run.cutRows_indices (r : Run P value) (x : Addr) (cut : Nat) :
    (r.cutRows x cut).map AccessRow.occurrence = (r.witness x).blocks cut := by
  cases cut with
  | zero =>
    exact (List.eq_nil_iff_forall_not_mem.mpr (r.witness x).blocksZero).symm
  | succ k =>
    apply r.evaluateRows_indices
    intro j member
    obtain ⟨_, key, input, invoked⟩ := (r.witness x).invocation _ _ member
    obtain ⟨i, call, _⟩ := r.historyInvoke_origin invoked
    rw [call]
    rfl

noncomputable def Run.cutState (r : Run P value) (x : Addr) : Nat → Val
  | 0 => value x
  | k + 1 => (sparseReplayThrough transition (r.historyEmit x) (value x) (r.witness x).blocks k).2

theorem Run.cutRows_replay (r : Run P value) (x : Addr) :
    Nonempty (WordReplay (cellStep (User := User) (Decision := Decision) x) (value x)
      (flattenBlocks fun k => (r.cutRows x k).map AccessRow.event)) := by
  let rows (k : Nat) := (r.cutRows x k).map (AccessRow.step (User := User) (Decision := Decision))
  have legal k j a t (hit : (rows k)[j]? = some (a, t)) :
      cellStep x ((Path.ofList (r.cutState x k) (rows k)).stateAt j) a t := by
    cases k with
    | zero => simp [rows, Run.cutRows] at hit
    | succ k => exact (r.evaluateRows_legal x (r.cutState x (k + 1)) _).1 j a t hit
  have ends k : (Path.ofList (r.cutState x k) (rows k)).stateAt (rows k).length =
      r.cutState x (k + 1) := by
    cases k with
    | zero => rfl
    | succ k =>
      have endPoint := (r.evaluateRows_legal x (r.cutState x (k + 1)) ((r.witness x).blocks (k + 1))).2
      change _ = (sparseReplayThrough transition (r.historyEmit x) (value x)
        (r.witness x).blocks (k + 1)).2
      rw [sparseReplayThrough_succ]
      exact endPoint.trans (congrArg Prod.snd (r.evaluateRows_history x
        (r.cutState x (k + 1)) ((r.witness x).blocks (k + 1))))
  have sameRows : (fun k => (rows k).map Prod.fst) = fun k => (r.cutRows x k).map AccessRow.event := by
    funext k
    rw [List.map_map]
    rfl
  rw [← sameRows]
  exact ⟨replayFromBlocks (cellStep x) (r.cutState x) rows legal ends⟩

theorem Run.cutRows_result (r : Run P value) (x : Addr) {cut : Nat}
    {row : AccessRow n Addr Val} (hit : row ∈ r.cutRows x cut) :
    (row.occurrence, row.access.op.output) ∈
      (sparseReplayThrough transition (r.historyEmit x) (value x) (r.witness x).blocks cut).1 := by
  cases cut with
  | zero => cases hit
  | succ k =>
    let w := r.witness x
    rw [sparseReplayThrough_succ]
    apply List.mem_append_right
    have computed := congrArg Prod.fst (r.evaluateRows_history x
      (sparseReplayThrough transition (r.historyEmit x) (value x) w.blocks k).2
      (w.blocks (k + 1)))
    rw [← computed]
    exact List.mem_map.mpr ⟨row, hit, rfl⟩

theorem Run.cutRows_observedResult (r : Run P value) (x : Addr)
    {cut j key output} {row : AccessRow n Addr Val} (hit : row ∈ r.cutRows x cut)
    (call : r.historyEmit x row.occurrence = some (.invoke key row.access.op.input))
    (reply : r.historyEmit x j = some (.respond key output)) :
    cut ≤ j ∧ output = row.access.op.output :=
  (r.witness x).scheduled_response_agreement (r.cutRows_origin x hit).1 call
    (r.cutRows_result x hit) reply

theorem Run.cutRows_contains (r : Run P value) (x : Addr) {cut j : Nat}
    (chosen : j ∈ (r.witness x).blocks cut) :
    ∃ row ∈ r.cutRows x cut, row.occurrence = j := by
  rw [← r.cutRows_indices x cut] at chosen
  exact List.mem_map.mp chosen

theorem Run.cutRows_forReply (r : Run P value) {x : Addr} {k j i inp out}
    (before : k < j) (call : r.emit k = some (.client i (.invoke x inp)))
    (quiet : ∀ t, k < t → t < j → r.portEmit i t = none)
    (reply : r.emit j = some (.client i (.reply x out))) :
    ∃ cut ≤ j, ∃ row ∈ r.cutRows x cut,
      row.occurrence = k ∧ row.access.port = i ∧ row.access.op.input = inp ∧
        row.access.op.output = out := by
  let key : DistributedAlgorithms.SharedMemory.AtomicHistory.Key :=
    ⟨i.val, (node ((r.state k).register x) i).opSeq⟩
  have callEvent : r.historyEmit x k = some (.invoke key inp) := r.historyInvoke (r.callAt_some.mpr call)
  have replyEvent : r.historyEmit x j = some (.respond key out) := by
    simp only [r.historyReply reply, key, r.historyReply_matches before call quiet]
  obtain ⟨source, cut, input, member, actual, _⟩ := (r.witness x).response _ _ _ replyEvent
  have same := (r.witness x).wellFormed.1 source k _ _ actual callEvent rfl rfl
  subst source
  obtain ⟨hcut, counted⟩ := mem_blocks_of_mem_blockSchedule member
  obtain ⟨row, inRows, rfl⟩ := r.cutRows_contains x counted
  obtain ⟨_, _, _, original, _⟩ := r.cutRows_origin x inRows
  have id := call.symm.trans original
  have agreement := r.cutRows_observedResult x inRows
    (show r.historyEmit x row.occurrence = some (.invoke key row.access.op.input) by
      have sameInput : inp = row.access.op.input := by cases id; rfl
      simpa only [← sameInput] using callEvent) replyEvent
  exact ⟨cut, hcut, row, inRows, rfl, by cases id; rfl, by cases id; rfl, agreement.2.symm⟩

def Run.invokedAddress (r : Run P value) (j : Nat) : Option Addr :=
  match r.emit j with
  | some (.client _ (.invoke x _)) => some x
  | _ => none

/-- At any finite cut only addresses invoked before that cut can have
linearized operations. The compiler does not bound the type of addresses. -/
def Run.addresses (r : Run P value) (cut : Nat) : Finset Addr :=
  ((List.range cut).filterMap r.invokedAddress).toFinset

theorem Run.cutRows_address_mem (r : Run P value) (x : Addr) {cut : Nat}
    {row : AccessRow n Addr Val} (hit : row ∈ r.cutRows x cut) :
    x ∈ r.addresses cut := by
  obtain ⟨_, before, _, call, _⟩ := r.cutRows_origin x hit
  rw [Run.addresses, List.mem_toFinset]
  exact List.mem_filterMap.mpr ⟨row.occurrence, List.mem_range.mpr before, by
    simp [Run.invokedAddress, call]⟩

noncomputable def Run.accessCuts (r : Run P value) :
    IndexedCuts (Fin n) (RegisterAccess Addr Val) :=
  fun cut => (r.addresses cut).toList.flatMap fun x =>
    (r.cutRows x cut).map fun row => (row.occurrence, row.access)

theorem Run.accessCuts_iff (r : Run P value) {cut i access} :
    (i, access) ∈ r.accessCuts cut ↔
      ∃ row ∈ r.cutRows access.op.address cut, row.occurrence = i ∧ row.access = access := by
  unfold Run.accessCuts
  constructor
  · intro hit
    obtain ⟨x, _, inAddress⟩ := List.mem_flatMap.mp hit
    obtain ⟨row, inRows, same⟩ := List.mem_map.mp inAddress
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
    exact ⟨row, (r.cutRows_origin x inRows).2.2.1.symm ▸ inRows, rfl, rfl⟩
  · rintro ⟨row, inRows, rfl, rfl⟩
    exact List.mem_flatMap.mpr ⟨_, Finset.mem_toList.mpr (r.cutRows_address_mem _ inRows),
      List.mem_map.mpr ⟨row, inRows, rfl⟩⟩

theorem Run.cutRows_nodup (r : Run P value) (x : Addr) (cut : Nat) :
    ((r.cutRows x cut).map AccessRow.occurrence).Nodup := by
  rw [r.cutRows_indices]
  cases cut with
  | zero => simp [List.eq_nil_iff_forall_not_mem.mpr (r.witness x).blocksZero]
  | succ k =>
    have distinct := (r.witness x).distinct (k + 1)
    rw [blockSchedule_map_fst_succ] at distinct
    exact distinct.sublist (List.sublist_append_right _ _)

theorem Run.cutRows_unique (r : Run P value) (x : Addr) {cut : Nat}
    {a b : AccessRow n Addr Val} (ha : a ∈ r.cutRows x cut) (hb : b ∈ r.cutRows x cut)
    (same : a.occurrence = b.occurrence) : a = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hb
  have hmi : i < ((r.cutRows x cut).map AccessRow.occurrence).length := by simpa
  have hmj : j < ((r.cutRows x cut).map AccessRow.occurrence).length := by simpa
  have index := ((r.cutRows_nodup x cut).getElem_inj_iff (hi := hmi) (hj := hmj)).mp
    (by simpa only [List.getElem_map] using same)
  subst j
  rfl

theorem Run.accessCuts_valid (r : Run P value) : r.accessCuts.Valid := by
  refine ⟨?_, ?_, ?_⟩
  · intro k i a h
    obtain ⟨row, inRows, rfl, _⟩ := r.accessCuts_iff.mp h
    exact (r.cutRows_origin a.op.address inRows).2.1
  · intro k
    apply List.nodup_flatMap.mpr
    refine ⟨?_, ?_⟩
    · intro x _
      apply List.pairwise_map.mpr
      have nd : (r.cutRows x k).Pairwise
          (fun a b => a.occurrence ≠ b.occurrence) :=
        List.pairwise_map.mp (r.cutRows_nodup x k)
      exact nd.imp (fun ne eq => ne (congrArg Prod.fst eq))
    · apply (Finset.nodup_toList (r.addresses k)).imp
      intro x y distinct
      apply List.disjoint_left.mpr
      intro p hx hy
      obtain ⟨a, ra, ea⟩ := List.mem_map.mp hx
      obtain ⟨b, rb, eb⟩ := List.mem_map.mp hy
      have eq : a.access.op.address = b.access.op.address :=
        congrArg (fun z => z.2.op.address) (ea.trans eb.symm)
      exact distinct ((r.cutRows_origin x ra).2.2.1.symm.trans
        (eq.trans (r.cutRows_origin y rb).2.2.1))
  · intro i k l a b first second
    obtain ⟨left, ha, eqA, rfl⟩ := r.accessCuts_iff.mp first
    obtain ⟨right, hb, eqB, rfl⟩ := r.accessCuts_iff.mp second
    have hleft := r.cutRows_origin left.access.op.address ha
    have hright := r.cutRows_origin right.access.op.address hb
    have address : left.access.op.address = right.access.op.address := by
      have same := hleft.2.2.2.1.symm.trans
        (show r.emit left.occurrence = some (.client right.access.port
          (.invoke right.access.op.address right.access.op.input)) by
            simpa only [eqA, eqB] using hright.2.2.2.1)
      exact (Action.invoke.inj (Event.client.inj (Option.some.inj same)).2).1
    have hb' : right ∈ r.cutRows left.access.op.address l := address.symm ▸ hb
    have sameOccurrence := eqA.trans eqB.symm
    have hright' := r.cutRows_origin left.access.op.address hb'
    have cut : k = l := (r.witness left.access.op.address).unique_cut hleft.1
      (sameOccurrence.symm ▸ hright'.1)
    subst l
    have row := r.cutRows_unique left.access.op.address ha hb' sameOccurrence
    exact ⟨rfl, congrArg AccessRow.access row⟩

end DistributedAlgorithms.IOA.AsyncTurnClient
