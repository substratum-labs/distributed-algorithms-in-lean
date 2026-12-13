import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Objects

/-! Ready-boundary ranks and weak-fair execution substitution. -/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

section SerialBoundary

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type} [DecidableEq P]

private theorem portProj_abstract_at_boundary (w : Word (ImplEvent P U S Inv Resp H))
    (cuts : CutSchedule P Acc) (p : P) (n : Nat)
    (present : ∀ i < n, (w.get? i).isSome) :
    portProj p (contract cuts (observedPrefix w n)) =
      portProj p (Word.blockPrefix (abstractBlock w cuts) n) ++
      portProj p ((cuts n).map SpecEvent.ofAccess) := by
  rw [abstractPrefix_eq_segment _ _ _ present]
  have length : (observedPrefix w n).length = n := eventBlocks_length_full w n present
  simp only [contract, portProj_append, length]

private theorem clientEmit_prefix_eq_immediate
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) (p : P) (plan : Nat → Option (Continuation Acc Local))
    (coherent : PlansSelected p entries plan) (n : Nat) :
    Word.blockPrefix (fun k => (clientEmit w p plan k).toList) n =
      portProj p (Word.blockPrefix
        (abstractBlock w (recordedSchedule entries (fun a => a.invocation+1))) n) ++
      portProj p (((recordedSchedule entries (fun a => a.invocation+1)) n).map SpecEvent.ofAccess) := by
  obtain ⟨tick,cut⟩ := clientTickLayouts valid p plan coherent
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Word.blockPrefix_succ, Word.blockPrefix_succ, portProj_append, ih, tick n,
      cut n, abstractBlock, portProj_append]
    simp only [originalOrdinary, List.append_assoc]

private theorem emitted_rank_length {Ev : Type} (emit : Nat → Option Ev) (n : Nat) :
    Word.rank (fun k => (emit k).isSome) n =
      (Word.blockPrefix (fun k => (emit k).toList) n).length := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Word.rank, Word.blockPrefix_succ, List.length_append, ih]
    cases emit n <;> simp

/-- Rank of this port's actions at an ambient serialized boundary. -/
noncomputable def serializedPortRank (w : Word (ImplEvent P U S Inv Resp H))
    (chosen : CutSchedule P Acc) (p : P) (n : Nat) : Nat :=
  (contractWord chosen w).count (Option.guard fun a => decide (a.port = p))
    (Word.blockOffset (abstractBlock w chosen) n)

/-- At a ready port, every previously invoked chosen operation has already
serialized. Its immediate client replay therefore reaches exactly the state
used by the serialized execution at this ambient boundary. -/
theorem ready_serialized_rank
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) (p : P) (plan : Nat → Option (Continuation Acc Local))
    (coherent : PlansSelected p entries plan) (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (n : Nat) (present : ∀ i < n, (w.get? i).isSome) (closed : PortClosedBelow entries p n) :
    serializedPortRank w chosen p n = Word.rank (fun k => (clientEmit w p plan k).isSome) n := by
  let canonical := recordedSchedule entries (recordedCut entries)
  let immediate := recordedSchedule entries (fun a => a.invocation+1)
  let cert := checkpointOfRecords valid p n present closed
  let xs := observedPrefix w n
  have full : xs.length = n := eventBlocks_length_full w n present
  have finiteChoose : portProj p (contract chosen xs) = portProj p (contract canonical xs) :=
    portProj_contract_congr_through p xs chosen canonical (fun k _ =>
      recorded_cut_port_eq valid chosen sameCalls p k)
  have source : portProj p (contract immediate xs) =
      portProj p (contract (schedule cert.sourceCut cert.calls) xs) :=
    portProj_contract_congr_through p xs immediate _ (fun k hk => cert.sourceCovers k (full ▸ hk))
  have target : portProj p (contract canonical xs) =
      portProj p (contract (schedule cert.targetCut cert.calls) xs) :=
    portProj_contract_congr_through p xs canonical _ (fun k hk => cert.targetCovers k (full ▸ hk))
  have same : portProj p (contract immediate xs) = portProj p (contract chosen xs) := by
    rw [finiteChoose, source, target]
    exact portProj_relocate_all xs cert.calls p cert.sourceCut cert.targetCut cert.separate
      (fun a ha => full.symm ▸ cert.bound a ha) cert.blocked cert.legalSource cert.legalTarget
  have silent : portProj p ((chosen n).map (SpecEvent.ofAccess (U := U) (S := S))) = [] := by
    rw [portProj_mapAccess, recorded_cut_port_eq valid chosen sameCalls p n]
    exact congrArg (List.map SpecEvent.ofAccess) cert.targetSilent
  rw [serializedPortRank, contractWord_eq_flatten, count_at_blockOffset, List.filterMap_eq_filter,
    emitted_rank_length]
  change (portProj p (Word.blockPrefix (abstractBlock w chosen) n)).length =
    (Word.blockPrefix (fun k => (clientEmit w p plan k).toList) n).length
  rw [clientEmit_prefix_eq_immediate valid p plan coherent,
    ← portProj_abstract_at_boundary w immediate p n present, same,
    portProj_abstract_at_boundary w chosen p n present, silent, List.append_nil]

end SerialBoundary

section BoundaryFairness

open DistributedAlgorithms.IOA

private theorem path_stateAt_terminal {St Ev : Type} (r : Path St Ev) {n m : Nat}
    (empty : r.events.get? n = none) (le : n ≤ m) : r.stateAt m = r.stateAt n := by
  induction le with
  | refl => rfl
  | step earlier ih => simp [Path.stateAt, r.events.none_of_le empty earlier, ih]

/-- Every actual contracted event lies before some ambient boundary. This
is weaker than unboundedness of the contracted clock, which may stabilize. -/
theorem flattenBlocks_clock_covers {Ev : Type} (blocks : Nat → List Ev) {i : Nat} {a : Ev}
    (present : (flattenBlocks blocks).get? i = some a) :
    ∃ n, i < Word.blockOffset blocks n := by
  obtain ⟨n,occurrence⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing blocks) _ _).mp present
  have atIndex : (Word.blockPrefix blocks n)[i]? = some a := occurrence
  have length := (List.getElem?_eq_some_iff.mp atIndex).1
  rw [Word.blockPrefix_length] at length
  exact ⟨n,length⟩

/-- An eventual state property remains eventual on a covering monotone
clock. If the clock stays bounded, it reaches the terminal state. -/
theorem eventual_at_covering_clock {St Ev : Type} (r : Path St Ev)
    (clock : Nat → Nat) (monotone : Monotone clock)
    (covering : ∀ k, (r.events.get? k).isSome → ∃ n, k < clock n)
    (property : St → Prop) {bound : Nat}
    (eventual : ∀ k ≥ bound, property (r.stateAt k)) :
    ∃ begin, ∀ n ≥ begin, property (r.stateAt (clock n)) := by
  classical
  by_cases reaches : ∃ begin, bound ≤ clock begin
  · obtain ⟨begin,hbegin⟩ := reaches
    exact ⟨begin, fun n hn => eventual _ (Nat.le_trans hbegin (monotone hn))⟩
  · have below (n : Nat) : clock n ≤ bound := Nat.le_of_lt (Nat.lt_of_not_ge fun h => reaches ⟨n,h⟩)
    let attained := fun k => ∃ n, clock n = k
    let last := Nat.findGreatest attained bound
    have lasts : attained last := Nat.findGreatest_spec (P := attained) (below 0) ⟨0,rfl⟩
    have largest (n : Nat) : clock n ≤ last :=
      Nat.le_findGreatest (P := attained) (below n) ⟨n,rfl⟩
    have empty : r.events.get? last = none := by
      cases atLast : r.events.get? last with
      | none => rfl
      | some a =>
        obtain ⟨n,far⟩ := covering last (by simp [atLast])
        exact (Nat.not_lt_of_ge (largest n) far).elim
    obtain ⟨begin, reached⟩ := lasts
    have lastBound : last ≤ bound := reached ▸ below begin
    have terminal : property (r.stateAt last) := by
      simpa only [path_stateAt_terminal r empty lastBound] using eventual bound le_rfl
    refine ⟨begin,?_⟩
    intro n after
    have eq : clock n = last :=
      Nat.le_antisymm (largest n) (reached ▸ monotone after)
    exact eq.symm ▸ terminal

end BoundaryFairness

section FiniteImplementation

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

variable {P U S Inv Resp H Acc : Type} [DecidableEq P]

omit [DecidableEq P] in
private theorem windows_close_before_finished_word
    {Local : P → Type} {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (portCases : ∀ p, Completes (InvokesAt p) (RepliesAt p) w ∨
      ∃ n label, w.get? n = some (.stop p label))
    {n : Nat} (terminal : w.get? n = none)
    {i : Nat} {a : Call P Acc} {cut : Nat} (entry : entries i = some (a,cut)) :
    a.boundary < n := by
  have valid := records_of_wrapper selected runs
  rcases portCases a.access.port with complete | ⟨s,label,stop⟩
  · have ready := ready_at_finished_word complete n terminal
    exact ready_closes_recorded_windows selected ready i
      (recorded_index_before_end valid terminal entry) a cut entry rfl
  · have sBefore : s < n := by
      by_contra! late
      rw [w.none_of_le terminal late] at stop
      contradiction
    obtain ⟨req,called⟩ := selected.invocation i a cut entry
    have iBefore : i < s := by
      rcases Nat.lt_trichotomy i s with before | eq | after
      · exact before
      · subst i
        rw [stop] at called
        exact nomatch Option.some.inj called
      · exact (quiet_after_stop (runs a.access.port) stop i after _ called rfl).elim
    have endsByStop : a.boundary ≤ s := by
      by_contra! late
      exact selected.noEarlyExit i a cut s _ entry iBefore late stop rfl
    exact Nat.lt_of_le_of_lt endsByStop sBefore

omit [DecidableEq P] in
private theorem finished_schedule_quiet
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w)
    (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (n : Nat) (terminal : w.get? n = none)
    (closed : ∀ i a k, entries i = some (a,k) → a.boundary < n) :
    ∀ k ≥ n, abstractBlock w chosen k = [] := by
  intro k late
  have noAccess : chosen k = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro access member
    have retained := (sameCalls k).mem_iff.mp member
    obtain ⟨a,ha,atK,_⟩ := mem_schedule retained
    obtain ⟨i,_,indexed⟩ := List.mem_filterMap.mp ha
    obtain ⟨⟨b,cut⟩,entry,rfl⟩ := Option.map_eq_some_iff.mp indexed
    have chosenAt := recordedCut_ok valid entry
    have window := (valid.window i b cut entry).2
    have before := closed i b cut entry
    have equals : recordedCut entries b = k := atK
    omega
  simp [abstractBlock, noAccess, w.none_of_le terminal late]

/-- A complete source word can end. On the subsequent stuttering suffix
both the serialized clock and the immediate client rank are constant. -/
private theorem finished_ready_rank
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (valid : RecordedCalls entries w) (p : P) {Local : Type}
    (plan : Nat → Option (Continuation Acc Local)) (coherent : PlansSelected p entries plan)
    (chosen : CutSchedule P Acc) (sameCalls : ∀ k,
      (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (n : Nat) (present : ∀ i < n, (w.get? i).isSome) (terminal : w.get? n = none)
    (closed : ∀ i a k, entries i = some (a,k) → a.boundary < n)
    {m : Nat} (tail : n ≤ m) :
    serializedPortRank w chosen p m = Word.rank (fun k => (clientEmit w p plan k).isSome) m := by
  have allQuiet := finished_schedule_quiet valid chosen sameCalls n terminal closed
  have offsetStable : Word.blockOffset (abstractBlock w chosen) m =
      Word.blockOffset (abstractBlock w chosen) n := by
    induction tail with
    | refl => rfl
    | @step m late ih => rw [Word.blockOffset_succ, allQuiet m late, List.length_nil, Nat.add_zero, ih]
  have rankStable : Word.rank (fun k => (clientEmit w p plan k).isSome) m =
      Word.rank (fun k => (clientEmit w p plan k).isSome) n := by
    clear offsetStable
    induction tail with
    | refl => rfl
    | @step m late ih =>
      rw [Word.rank, ih]
      simp [clientEmit, w.none_of_le terminal late]
  unfold serializedPortRank at *
  rw [offsetStable, rankStable]
  exact ready_serialized_rank valid p plan coherent chosen sameCalls n present
    (fun i _ a k entry _ => closed i a k entry)

end FiniteImplementation

section ReadyAssembly

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

variable {P X U S Inv Resp H Acc : Type} [DecidableEq P] [DecidableEq X]
variable {Local : P → Type} {Cell : X → Type}

/-- Reconstruct one global path and expose its state at every live ready
port. The port's selected accesses can be moved to the object cuts without
altering the local state reached at such a boundary. -/
theorem substitution_with_ready_states
    {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contracts : ∀ p, ClientObjectContract (runs p) entries request result)
    (portCases : ∀ p, Completes (InvokesAt p) (RepliesAt p) w ∨
      ∃ n label, w.get? n = some (.stop p label))
    (address : Acc → X) (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initCell : (x : X) → Cell x)
    (cells : ∀ x, WordReplay (cellStep x) (initCell x)
      ((contractWord chosen w).filter fun e => participates address e (.inr x))) :
    ∃ replay : WordReplay
      (jointStep (participates address) (coordinateStep
        (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
        cellStep))
      (rebuiltInitial initial initCell) (contractWord chosen w),
      ((contractWord chosen w).filterMap SpecEvent.toExtern = w.filterMap ImplEvent.toExtern) ∧
      ∀ p n s, ¬ Awaiting w (InvokesAt p) (RepliesAt p) n →
        (runs p).state n = .running s →
        replay.state (Word.blockOffset (abstractBlock w chosen) n) (.inl p) = .active s := by
  classical
  have valid := records_of_wrapper selected runs
  have extent := word_extent w
  choose plan coherent localReplay agrees using fun p =>
    client_replay_at_immediate_cuts (runs p) valid request result (contracts p)
  have ports (p : P) :
      (contractWord chosen w).filter (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) := by
    rw [recorded_cut_permutation_preserves_port valid chosen sameCalls p]
    rcases portCases p with complete | ⟨n,label,stop⟩
    · rcases extent with infinite | ⟨n,finite,terminal⟩
      · exact (wrapper_live_port_relocation selected runs p infinite complete).symm
      · exact (finished_live_port_relocation valid selected p n finite terminal complete).symm
    · exact (wrapper_stopped_port_relocation selected runs p n stop).symm
  let portRun (p : P) : WordReplay
      (OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
      (.active (initial p))
      ((contractWord chosen w).filter fun a => decide (a.port = p)) :=
    ⟨(localReplay p).state, (localReplay p).start,
      fun i a hit => (localReplay p).occurs i a (ports p ▸ hit),
      fun i missing => (localReplay p).idle i (ports p ▸ missing)⟩
  let componentStep := coordinateStep
      (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
      cellStep
  let coordinateRuns :
      ∀ i, WordReplay (componentStep i) (rebuiltInitial initial initCell i)
        ((contractWord chosen w).filter fun a => participates address a i)
    | .inl p => portRun p
    | .inr x => cells x
  let replay := coordinateWordReplay (participates address) componentStep
    (rebuiltInitial initial initCell) (contractWord chosen w) coordinateRuns
  refine ⟨replay, contractWord_preserves_external chosen w, ?_⟩
  intro p n s ready running
  change (localReplay p).state (serializedPortRank w chosen p n) = .active s
  have serial : serializedPortRank w chosen p n =
      Word.rank (fun k => (clientEmit w p (plan p) k).isSome) n := by
    rcases extent with infinite | ⟨endIndex,finite,terminal⟩
    · exact ready_serialized_rank valid p (plan p) (coherent p) chosen sameCalls n
        (fun j _ => infinite j) (ready_closes_recorded_windows selected ready)
    · by_cases within : n ≤ endIndex
      · exact ready_serialized_rank valid p (plan p) (coherent p) chosen sameCalls n
          (fun j before => finite j (Nat.lt_of_lt_of_le before within))
          (ready_closes_recorded_windows selected ready)
      · exact finished_ready_rank valid p (plan p) (coherent p) chosen sameCalls
          endIndex finite terminal (fun i a k entry =>
            windows_close_before_finished_word selected runs portCases terminal entry)
          (Nat.le_of_lt (Nat.lt_of_not_ge within))
  rw [serial]
  exact agrees p n s running

/-- For a full padded run, reconstruct the original clients even when a
request never completes. At each ready boundary the original state agrees
with the waiting wrapper's retained local state. -/
theorem substitution_with_full_ready_states
    {initial : (p : P) → Local p}
    {visible : (p : P) → Local p → U → Local p → Prop}
    {invokes : (p : P) → Local p → Inv → Prop}
    {returns : (p : P) → Local p → Inv → Resp → Local p → Prop}
    {entries : CallEntries P Acc} {w : Word (ImplEvent P U S Inv Resp H)}
    (selected : WindowSelection entries w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (request : Acc → Inv) (result : Acc → Resp)
    (contracts : ∀ p, ClientObjectContract (runs p) entries request result)
    (full : ∀ i, (w.get? i).isSome)
    (address : Acc → X) (chosen : CutSchedule P Acc)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initCell : (x : X) → Cell x)
    (cells : ∀ x, WordReplay (cellStep x) (initCell x)
      ((contractWord chosen w).filter fun e => participates address e (.inr x))) :
    ∃ replay : WordReplay
      (jointStep (participates address) (coordinateStep
        (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
        cellStep))
      (rebuiltInitial initial initCell) (contractWord chosen w),
      ((contractWord chosen w).filterMap SpecEvent.toExtern = w.filterMap ImplEvent.toExtern) ∧
      ∀ p n s, ¬ Awaiting w (InvokesAt p) (RepliesAt p) n →
        (runs p).state n = .running s →
        replay.state (Word.blockOffset (abstractBlock w chosen) n) (.inl p) = .active s := by
  classical
  have valid := records_of_wrapper selected runs
  choose plan coherent localReplay agrees using fun p =>
    client_replay_at_immediate_cuts (runs p) valid request result (contracts p)
  have ports (p : P) :
      (contractWord chosen w).filter (fun a => decide (a.port = p)) =
      (contractWord (recordedSchedule entries (fun a => a.invocation + 1)) w).filter
        (fun a => decide (a.port = p)) := by
    rw [recorded_cut_permutation_preserves_port valid chosen sameCalls p]
    symm
    exact recorded_port_relocation valid p (fun n => by
      obtain ⟨m, le, closed⟩ := selected_windows_cofinally_close selected runs p n
      exact ⟨m, le, closed, fun i _ => full i⟩)
  let portRun (p : P) : WordReplay
      (OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
      (.active (initial p))
      ((contractWord chosen w).filter fun a => decide (a.port = p)) :=
    ⟨(localReplay p).state, (localReplay p).start,
      fun i a hit => (localReplay p).occurs i a (ports p ▸ hit),
      fun i missing => (localReplay p).idle i (ports p ▸ missing)⟩
  let componentStep := coordinateStep
      (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
      cellStep
  let coordinateRuns :
      ∀ i, WordReplay (componentStep i) (rebuiltInitial initial initCell i)
        ((contractWord chosen w).filter fun a => participates address a i)
    | .inl p => portRun p
    | .inr x => cells x
  let replay := coordinateWordReplay (participates address) componentStep
    (rebuiltInitial initial initCell) (contractWord chosen w) coordinateRuns
  refine ⟨replay, contractWord_preserves_external chosen w, ?_⟩
  intro p n s ready running
  change (localReplay p).state (serializedPortRank w chosen p n) = .active s
  have serial : serializedPortRank w chosen p n =
      Word.rank (fun k => (clientEmit w p (plan p) k).isSome) n := by
    exact ready_serialized_rank valid p (plan p) (coherent p) chosen sameCalls n
      (fun j _ => full j) (ready_closes_recorded_windows selected ready)
  rw [serial]
  exact agrees p n s running

end ReadyAssembly

section ProductScheduler

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

variable {P X U S Inv Resp H Acc : Type} [DecidableEq P] [DecidableEq X]
variable {Local : P → Type} {Cell : X → Type}

omit [DecidableEq P] in
private theorem covering_from_actions {St : Type}
    {w : Word (ImplEvent P U S Inv Resp H)} {chosen : CutSchedule P Acc}
    {target : Path St (SpecEvent P U S Acc)}
    (events : target.actions = contractWord chosen w) :
    ∀ k, (target.events.get? k).isSome → ∃ n, k < Word.blockOffset (abstractBlock w chosen) n := by
  intro k has
  obtain ⟨⟨a,t⟩, event⟩ := Option.isSome_iff_exists.mp has
  have observed : target.actions.get? k = some a := by rw [Path.actions_get?, event]; rfl
  rw [events] at observed
  exact flattenBlocks_clock_covers _ observed

omit [DecidableEq P] in
/-- Reflect ready-state enablement to the actual compatible implementation
product. Only the controlling client must supply a step. The other
participants take the action by input-enabled compatibility. -/
theorem readyEnabled_in_product
    {ι : Type} [Countable ι] {State : ι → Type}
    {A : (i : ι) → Automaton (State i) (ImplEvent P U S Inv Resp H)}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (owner : ι) (c : (tasks owner).Task) (p : P)
    (phase : State owner → ClientPhase (Local p) Inv)
    (visible : Local p → U → Local p → Prop)
    (invokes : Local p → Inv → Prop) (returns : Local p → Inv → Resp → Local p → Prop)
    (take : ∀ state e next, LocallyControlled (A owner) e → BlockingStep p visible invokes returns (phase state) e next →
      ∃ t, (A owner).step state e t)
    (request : Acc → Inv) (result : Acc → Resp)
    (invocationReady : ∀ s op t, returns s (request op) (result op) t → invokes s (request op))
    {sourceState : (i : ι) → State i} {localState : Local p}
    (running : phase (sourceState owner) = .running localState)
    {a : SpecEvent P U S Acc} {post : OriginalPhase (Local p)}
    (step : OriginalClientStep p visible (fun s op t => returns s (request op) (result op) t)
      (.active localState) a post)
    {command : ImplEvent P U S Inv Resp H}
    (emits : clientCommand request a = some command)
    (member : (tasks owner).member c command) :
    (familyTaskPartition compatible tasks).Enabled ⟨owner,c⟩ sourceState := by
  obtain ⟨next, localStep⟩ := ready_enablement_reflects request result invocationReady step emits
  obtain ⟨t, enabled⟩ := take (sourceState owner) command next
    ((tasks owner).controlled member) (running.symm ▸ localStep)
  exact (family_task_enabled_iff compatible tasks sourceState owner c).mpr ⟨command,t,member,enabled⟩

/-- Reflection on the serialized clock supplies the final ready-enable
condition of the task alignment. The terminal branch also applies when
the reconstructed projection has finitely many actions. -/
theorem scheduler_readyEnabled
    {ι : Type} [Countable ι] {State : ι → Type}
    {A : (i : ι) → Automaton (State i) (ImplEvent P U S Inv Resp H)}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (source : Path ((i : ι) → State i) (ImplEvent P U S Inv Resp H))
    (owner : ι) (c : (tasks owner).Task) (p : P)
    (phase : State owner → ClientPhase (Local p) Inv)
    {initial : Local p}
    (visible : (p : P) → Local p → U → Local p → Prop)
    (invokes : Local p → Inv → Prop)
    (returns : (p : P) → Local p → Inv → Resp → Local p → Prop)
    (run : WordReplay (BlockingStep p (visible p) invokes (returns p)) (.running initial) source.actions)
    (binding : ∀ n, phase (source.stateAt n owner) = run.state n)
    (take : ∀ state e next, LocallyControlled (A owner) e → BlockingStep p (visible p) invokes (returns p) (phase state) e next →
      ∃ t, (A owner).step state e t)
    (chosen : CutSchedule P Acc)
    (address : Acc → X) (request : Acc → Inv) (result : Acc → Resp)
    (invocationReady : ∀ s op t, returns p s (request op) (result op) t → invokes s (request op))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (original : Automaton ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (originalStep : original.step = jointStep (participates address)
      (coordinateStep (fun p => OriginalClientStep p (visible p)
        (fun s op t => returns p s (request op) (result op) t)) cellStep))
    (target : Path ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (targetWord : target.actions = contractWord chosen source.actions)
    (targetTasks : TaskPartition original) (d : targetTasks.Task)
    (command : ∀ a, targetTasks.member d a → a.port = p ∧
      ∃ e, clientCommand request a = some e ∧ (tasks owner).member c e)
    (live : ∀ k stop, source.actions.get? k ≠ some (.stop p stop))
    (synchronized : ∀ n s, ¬ Awaiting source.actions (InvokesAt p) (RepliesAt p) n →
      run.state n = .running s →
      target.stateAt (Word.blockOffset (abstractBlock source.actions chosen) n) (.inl p) = .active s) :
    ∀ bound, (∀ n ≥ bound, targetTasks.Enabled d (target.stateAt n)) →
      ∃ begin, ∀ m ≥ begin, ¬ Awaiting source.actions (InvokesAt p) (RepliesAt p) m →
        (familyTaskPartition compatible tasks).Enabled ⟨owner,c⟩ (source.stateAt m) := by
  intro bound enabled
  let clock := Word.blockOffset (abstractBlock source.actions chosen)
  obtain ⟨begin,eventually⟩ := eventual_at_covering_clock target clock
    (fun _ _ le => Word.blockOffset_mono _ le) (covering_from_actions targetWord)
    (targetTasks.Enabled d) enabled
  refine ⟨begin,?_⟩
  intro m hm ready
  obtain ⟨s,running⟩ := running_at_ready_live_boundary run m live ready
  obtain ⟨a,t,ha,step⟩ := eventually m hm
  obtain ⟨ownerEq,e,emits,member⟩ := command a ha
  rw [originalStep] at step
  have portStep := step (.inl p)
  have localStep : OriginalClientStep p (visible p)
      (fun s op t => returns p s (request op) (result op) t) (.active s) a (t (.inl p)) := by
    have same : target.stateAt (clock m) (.inl p) = .active s := synchronized m s ready running
    simpa [participates, ownerEq, coordinateStep, same] using portStep
  exact readyEnabled_in_product compatible tasks owner c p phase _ _ _ take request result
    invocationReady ((binding m).trans running) localStep emits member

omit [DecidableEq P] in
private theorem originalStop_state
    {p : P} {visible : Local p → U → Local p → Prop}
    {access : Local p → Acc → Local p → Prop}
    {s t : OriginalPhase (Local p)} {label : S}
    (step : OriginalClientStep p visible access s (.stop p label) t) : t = .stopped := by
  cases step
  rfl

/-- A stopped process in the reconstructed execution can never enable
another original process task at its port. -/
theorem stopped_task_disabled
    (address : Acc → X)
    (visible : (p : P) → Local p → U → Local p → Prop)
    (access : (p : P) → Local p → Acc → Local p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (original : Automaton ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (originalStep : original.step = jointStep (participates address)
      (coordinateStep (fun p => OriginalClientStep p (visible p) (access p)) cellStep))
    (target : Path ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (legal : target.Legal original)
    (tasks : TaskPartition original) (d : tasks.Task) (p : P)
    (belongs : ∀ a, tasks.member d a → a.port = p)
    {n : Nat} {label : S} (stop : target.actions.get? n = some (.stop p label)) :
    UnboundedlyOften (fun j => ¬ tasks.Enabled d (target.stateAt j)) := by
  rw [Path.actions_get?] at stop
  obtain ⟨⟨a,t⟩, event, eq⟩ := Option.map_eq_some_iff.mp stop
  change a = .stop p label at eq
  subst a
  have base : target.stateAt (n+1) (.inl p) = .stopped := by
    have step := legal n (.stop p label) t event
    rw [originalStep] at step
    have localStep : OriginalClientStep p (visible p) (access p)
        (target.stateAt n (.inl p)) (.stop p label) (t (.inl p)) := by
      simpa [participates, SpecEvent.port, coordinateStep] using step (.inl p)
    rw [Path.stateAt, event]
    exact originalStop_state localStep
  have persisted : ∀ k ≥ n+1, target.stateAt k (.inl p) = .stopped := by
    intro k hk
    induction hk with
    | refl => exact base
    | @step k _ ih =>
      cases hit : target.events.get? k with
      | none => simpa [Path.stateAt, hit] using ih
      | some pair =>
        obtain ⟨a,t⟩ := pair
        have step := legal k a t hit
        rw [originalStep] at step
        have localStep := step (.inl p)
        by_cases owns : a.port = p
        · have bad : OriginalClientStep p (visible p) (access p) .stopped a (t (.inl p)) := by
            simpa [participates, owns, coordinateStep, ih] using localStep
          cases bad
        · rw [Path.stateAt, hit]
          simpa [participates, owns, coordinateStep, ih] using localStep
  intro bound
  refine ⟨max bound (n+1),Nat.le_max_left _ _,?_⟩
  have atTerminal := persisted (max bound (n+1)) (Nat.le_max_right _ _)
  rintro ⟨a,t,member,step⟩
  rw [originalStep] at step
  have localStep : OriginalClientStep p (visible p) (access p) .stopped a (t (.inl p)) := by
    simpa [participates, belongs a member, coordinateStep, atTerminal] using step (.inl p)
  cases localStep

/-- Weak fairness of the actual implementation product transfers to the
reconstructed original execution. A stopped task has a disabled suffix.
For a surviving task, completion drains outstanding calls and the ready
state equality lets the implementation schedule any enabled original step. -/
theorem fair_substitution_scheduler
    {ι : Type} [Countable ι] {State : ι → Type}
    {A : (i : ι) → Automaton (State i) (ImplEvent P U S Inv Resp H)}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (source : Path ((i : ι) → State i) (ImplEvent P U S Inv Resp H))
    (fair : source.IsFairExecution (familyTaskPartition compatible tasks))
    (sourceOwner : P → ι) (sourceTask : ∀ p, (tasks (sourceOwner p)).Task)
    (phase : (p : P) → State (sourceOwner p) → ClientPhase (Local p) Inv)
    (initial : (p : P) → Local p)
    (visible : (p : P) → Local p → U → Local p → Prop)
    (invokes : (p : P) → Local p → Inv → Prop)
    (returns : (p : P) → Local p → Inv → Resp → Local p → Prop)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) source.actions)
    (binding : ∀ p n, phase p (source.stateAt n (sourceOwner p)) = (runs p).state n)
    (take : ∀ p state e next, LocallyControlled (A (sourceOwner p)) e →
      BlockingStep p (visible p) (invokes p) (returns p) (phase p state) e next →
      ∃ t, (A (sourceOwner p)).step state e t)
    (chosen : CutSchedule P Acc) (address : Acc → X) (request : Acc → Inv) (result : Acc → Resp)
    (invocationReady : ∀ p s op t, returns p s (request op) (result op) t → invokes p s (request op))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (original : Automaton ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (originalStep : original.step = jointStep (participates address)
      (coordinateStep (fun p => OriginalClientStep p (visible p)
        (fun s op t => returns p s (request op) (result op) t)) cellStep))
    (target : Path ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (targetWord : target.actions = contractWord chosen source.actions)
    (legal : target.IsExecution original)
    (targetTasks : TaskPartition original) (targetPort : targetTasks.Task → P)
    (visibleMember : ∀ d u, let p := targetPort d
      (tasks (sourceOwner p)).member (sourceTask p) (.user p u) →
      targetTasks.member d (.user p u))
    (accessMember : ∀ d a, a.port = targetPort d → targetTasks.member d (SpecEvent.ofAccess a))
    (sourceMember : ∀ p e, (tasks (sourceOwner p)).member (sourceTask p) e →
      (∃ u, e = .user p u) ∨ (∃ req, e = .inv p req))
    (command : ∀ d a, targetTasks.member d a → a.port = targetPort d ∧
      ∃ e, clientCommand request a = some e ∧
        (tasks (sourceOwner (targetPort d))).member (sourceTask (targetPort d)) e)
    (entries : CallEntries P Acc) (valid : RecordedCalls entries source.actions)
    (selectedCall : ∀ p, (∀ i label, source.actions.get? i ≠ some (.stop p label)) →
      ∀ i req, source.actions.get? i = some (.inv p req) → ∃ a k, entries i = some (a,k))
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (completed : ∀ p, (∀ i label, source.actions.get? i ≠ some (.stop p label)) →
      Completes (InvokesAt p) (RepliesAt p) source.actions)
    (synchronized : ∀ p n s, ¬ Awaiting source.actions (InvokesAt p) (RepliesAt p) n →
      (runs p).state n = .running s →
      target.stateAt (Word.blockOffset (abstractBlock source.actions chosen) n) (.inl p) = .active s) :
    target.IsFairExecution targetTasks := by
  classical
  refine ⟨legal, ?_⟩
  intro d
  let p := targetPort d
  by_cases dead : ∃ n label, source.actions.get? n = some (.stop p label)
  · obtain ⟨n,label,stop⟩ := dead
    have observed : SpecEvent.stop p label ∈ abstractBlock source.actions chosen n := by
      exact List.mem_append_right _ (by simp [stop, ImplEvent.toSpecList])
    obtain ⟨k,_,hit⟩ := flattenBlocks_occurrence (abstractBlock source.actions chosen) observed
    have targetStop : target.actions.get? k = some (.stop p label) := by rw [targetWord]; exact hit
    exact Or.inr (stopped_task_disabled address visible
      (fun p s op t => returns p s (request op) (result op) t) cellStep original
      originalStep target legal.2 targetTasks d p (fun a ha => (command d a ha).1) targetStop)
  · have live : ∀ n label, source.actions.get? n ≠ some (.stop p label) :=
      fun n label hit => dead ⟨n,label,hit⟩
    have ready := scheduler_readyEnabled compatible tasks source (sourceOwner p) (sourceTask p)
      p (phase p) visible (invokes p) returns (runs p) (binding p) (take p) chosen address request result
      (invocationReady p) cellStep original originalStep target targetWord targetTasks d (command d)
      live (synchronized p)
    let aligned := wrapperTaskAlignment source target (familyTaskPartition compatible tasks)
      targetTasks ⟨sourceOwner p,sourceTask p⟩ d entries p valid chosen sameCalls targetWord
      (visibleMember d) (accessMember d) (sourceMember p) (selectedCall p live) ready
    exact aligned_task_fair aligned (completed p live) fair.2

/-- A fair actual wrapped execution admits a fair original shared-memory
execution. The result includes original state transitions and preserves the
joint user/stop word. Client task ownership, object completion, and the
finite selected-access placement are input contracts. -/
theorem fair_substitution_of_ready_reconstruction
    {ι : Type} [Countable ι] {State : ι → Type}
    {A : (i : ι) → Automaton (State i) (ImplEvent P U S Inv Resp H)}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (source : Path ((i : ι) → State i) (ImplEvent P U S Inv Resp H))
    (fair : source.IsFairExecution (familyTaskPartition compatible tasks))
    (sourceOwner : P → ι) (sourceTask : ∀ p, (tasks (sourceOwner p)).Task)
    (phase : (p : P) → State (sourceOwner p) → ClientPhase (Local p) Inv)
    (initial : (p : P) → Local p)
    (visible : (p : P) → Local p → U → Local p → Prop)
    (invokes : (p : P) → Local p → Inv → Prop)
    (returns : (p : P) → Local p → Inv → Resp → Local p → Prop)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) source.actions)
    (binding : ∀ p n, phase p (source.stateAt n (sourceOwner p)) = (runs p).state n)
    (take : ∀ p state e next, LocallyControlled (A (sourceOwner p)) e →
      BlockingStep p (visible p) (invokes p) (returns p) (phase p state) e next →
      ∃ t, (A (sourceOwner p)).step state e t)
    (chosen : CutSchedule P Acc) (address : Acc → X) (request : Acc → Inv) (result : Acc → Resp)
    (invocationReady : ∀ p s op t, returns p s (request op) (result op) t → invokes p s (request op))
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (original : Automaton ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
      (SpecEvent P U S Acc))
    (originalStep : original.step = jointStep (participates address)
      (coordinateStep (fun p => OriginalClientStep p (visible p)
        (fun s op t => returns p s (request op) (result op) t)) cellStep))
    (initCell : (x : X) → Cell x)
    (initialized : original.initial (rebuiltInitial initial initCell))
    (targetTasks : TaskPartition original) (targetPort : targetTasks.Task → P)
    (visibleMember : ∀ d u, let p := targetPort d
      (tasks (sourceOwner p)).member (sourceTask p) (.user p u) →
      targetTasks.member d (.user p u))
    (accessMember : ∀ d a, a.port = targetPort d → targetTasks.member d (SpecEvent.ofAccess a))
    (sourceMember : ∀ p e, (tasks (sourceOwner p)).member (sourceTask p) e →
      (∃ u, e = .user p u) ∨ (∃ req, e = .inv p req))
    (command : ∀ d a, targetTasks.member d a → a.port = targetPort d ∧
      ∃ e, clientCommand request a = some e ∧
        (tasks (sourceOwner (targetPort d))).member (sourceTask (targetPort d)) e)
    (entries : CallEntries P Acc) (selected : WindowSelection entries source.actions)
    (sameCalls : ∀ k, (chosen k).Perm (recordedSchedule entries (recordedCut entries) k))
    (contracts : ∀ p, ClientObjectContract (runs p) entries request result)
    (complete : ∀ p, (∀ i label, source.actions.get? i ≠ some (.stop p label)) →
      Completes (InvokesAt p) (RepliesAt p) source.actions)
    (cells : ∀ x, WordReplay (cellStep x) (initCell x)
      ((contractWord chosen source.actions).filter fun e => participates address e (.inr x))) :
    ∃ target : Path ((i : P ⊕ X) → Coordinate (fun p => OriginalPhase (Local p)) Cell i)
        (SpecEvent P U S Acc),
      target.IsFairExecution targetTasks ∧
      target.actions = contractWord chosen source.actions ∧
      target.actions.filterMap SpecEvent.toExtern = source.actions.filterMap ImplEvent.toExtern := by
  classical
  have portCases (p : P) :
      Completes (InvokesAt p) (RepliesAt p) source.actions ∨
      ∃ n label, source.actions.get? n = some (.stop p label) := by
    by_cases stopped : ∃ n label, source.actions.get? n = some (.stop p label)
    · exact Or.inr stopped
    · exact Or.inl (complete p (fun i label stop => stopped ⟨i,label,stop⟩))
  obtain ⟨replay,observed,atReady⟩ :=
    substitution_with_ready_states selected runs request result contracts portCases
      address chosen sameCalls cellStep initCell cells
  let r : WordReplay original.step (rebuiltInitial initial initCell)
      (contractWord chosen source.actions) :=
    ⟨replay.state, replay.start, fun n a hit => originalStep.symm ▸ replay.occurs n a hit, replay.idle⟩
  have legal := r.path_execution initialized
  have synchronized (p : P) (n : Nat) (s : Local p)
      (ready : ¬ Awaiting source.actions (InvokesAt p) (RepliesAt p) n)
      (running : (runs p).state n = .running s) :
      r.path.stateAt (Word.blockOffset (abstractBlock source.actions chosen) n) (.inl p) = .active s := by
    rw [r.path_stateAt]
    exact atReady p n s ready running
  have selectedCall (p : P) (live : ∀ i label, source.actions.get? i ≠ some (.stop p label))
      (i : Nat) (req : Inv) (call : source.actions.get? i = some (.inv p req)) :
      ∃ a k, entries i = some (a,k) :=
    completed_invocation_selected (contracts p) (complete p live) call
  have fairTarget := fair_substitution_scheduler compatible tasks source fair sourceOwner sourceTask phase
    initial visible invokes returns runs binding take chosen address request result invocationReady
    cellStep original originalStep r.path r.path_actions legal targetTasks targetPort visibleMember
    accessMember sourceMember command entries (records_of_wrapper selected runs)
    selectedCall sameCalls complete synchronized
  exact ⟨r.path,fairTarget,r.path_actions,r.path_actions.symm ▸ observed⟩

end ProductScheduler

end DistributedAlgorithms.SharedMemory.AtomicSubstitution
