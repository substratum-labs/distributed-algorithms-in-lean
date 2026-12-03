import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Finite
import DistributedAlgorithms.IOA.ExecutionBlocks
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.IOA.Pasting
import DistributedAlgorithms.SharedMemory.ObjectComposition

/-! Substitution on finite and infinite words, including retiring port projections. -/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

section StreamSubstitution

open DistributedAlgorithms.IOA

variable {α β : Type}

theorem blockPrefixes_increasing (blocks : Nat → List α) :
    Monotone (fun n => Word.ofList (Word.blockPrefix blocks n)) := by
  apply monotone_nat_of_le_succ
  intro n
  exact (Word.ofList_le_ofList_iff ..).mpr ⟨blocks n, rfl⟩

/-- Flatten a sequence of finite blocks, including empty blocks. If eventually
silent, the result is a finite word. -/
noncomputable def flattenBlocks (blocks : Nat → List α) : Word α :=
  Word.chainUnion (fun n => Word.ofList (Word.blockPrefix blocks n))
    (blockPrefixes_increasing blocks)

private theorem blockPrefix_filterMap (blocks : Nat → List α) (f : α → Option β) (n : Nat) :
    (Word.blockPrefix blocks n).filterMap f =
      Word.blockPrefix (fun i => (blocks i).filterMap f) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Word.blockPrefix_succ, List.filterMap_append, ih]

theorem flattenBlocks_filterMap (blocks : Nat → List α) (f : α → Option β) :
    (flattenBlocks blocks).filterMap f = flattenBlocks (fun i => (blocks i).filterMap f) := by
  have observed := Word.isLUB_filterMap f (blockPrefixes_increasing blocks)
    (Word.isLUB_chainUnion _ (blockPrefixes_increasing blocks))
  have same : (fun n => (Word.ofList (Word.blockPrefix blocks n)).filterMap f) =
      fun n => Word.ofList (Word.blockPrefix (fun i => (blocks i).filterMap f) n) := by
    funext n
    rw [Word.filterMap_ofList, blockPrefix_filterMap]
  rw [same] at observed
  exact observed.unique (Word.isLUB_chainUnion _ (blockPrefixes_increasing _))

private theorem eventBlocks_length (w : Word α) (n : Nat) :
    (Word.blockPrefix (fun i => (w.get? i).toList) n).length ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Word.blockPrefix_succ, List.length_append]
    cases w.get? n <;> simp <;> omega

theorem eventBlocks_length_full (w : Word α) (n : Nat)
    (full : ∀ j < n, (w.get? j).isSome) :
    (Word.blockPrefix (fun i => (w.get? i).toList) n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Word.blockPrefix_succ, List.length_append, ih (fun j hj => full j (by omega))]
    obtain ⟨a, atN⟩ := Option.isSome_iff_exists.mp (full n (by omega))
    simp [atN]

theorem eventBlocks_prefix (w : Word α) (n k : Nat) :
    (Word.blockPrefix (fun i => (w.get? i).toList) n)[k]? =
      if k < n then w.get? k else none := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Word.blockPrefix_succ]
    by_cases h : k < n
    · rw [ite_eq_left (by omega : k < n + 1)]
      cases atK : w.get? k with
      | none =>
        have atN := w.none_of_le atK (by omega : k ≤ n)
        simpa only [atN, Option.toList_none, List.append_nil, ite_eq_left h, atK] using ih
      | some a =>
        have inPrefix := ih.trans (ite_eq_left h) |>.trans atK
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp inPrefix).1, inPrefix]
    · by_cases atN : k = n
      · subst k
        rw [ite_eq_left (Nat.lt_succ_self _)]
        cases read : w.get? n with
        | none =>
          rw [Option.toList_none, List.append_nil]
          exact List.getElem?_eq_none (eventBlocks_length w n)
        | some a =>
          have full := eventBlocks_length_full w n (fun j hj => w.noHoles hj (by simp [read]))
          rw [List.getElem?_append_right (Nat.le_of_eq full), full, Nat.sub_self]
          rfl
      · rw [ite_eq_right (show ¬ k < n + 1 by omega)]
        apply List.getElem?_eq_none
        rw [List.length_append]
        have bound := eventBlocks_length w n
        cases w.get? n <;> simp <;> omega

theorem flattenBlocks_events (w : Word α) :
    flattenBlocks (fun i => (w.get? i).toList) = w := by
  apply Word.ext
  funext k
  apply Option.ext
  intro a
  rw [flattenBlocks, Word.chainUnion_get?_iff]
  constructor
  · rintro ⟨n, hn⟩
    change (Word.blockPrefix (fun i => (w.get? i).toList) n)[k]? = some a at hn
    rw [eventBlocks_prefix] at hn
    split at hn
    · exact hn
    · contradiction
  · intro h
    refine ⟨k + 1, ?_⟩
    change (Word.blockPrefix (fun i => (w.get? i).toList) (k+1))[k]? = some a
    simpa only [eventBlocks_prefix, ite_eq_left (Nat.lt_succ_self _)] using h

/-- Ignore implementation-only actions and insert the accesses at their cuts.
A stop at index n follows the accesses at cut n. -/
noncomputable def contractWord {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (w : Word (ImplEvent P U S Inv Resp H)) :
    Word (SpecEvent P U S Acc) :=
  flattenBlocks fun n =>
    (cuts n).map SpecEvent.ofAccess ++ ((w.get? n).toList.flatMap ImplEvent.toSpecList)

/-- The complete stream preserves user and stop events, including their
relative order, even if the retained observations form a finite word. -/
theorem contractWord_preserves_external {P U S Inv Resp H Acc : Type}
    (cuts : CutSchedule P Acc) (w : Word (ImplEvent P U S Inv Resp H)) :
    (contractWord cuts w).filterMap SpecEvent.toExtern = w.filterMap ImplEvent.toExtern := by
  conv_rhs => rw [← flattenBlocks_events w]
  rw [contractWord, flattenBlocks_filterMap, flattenBlocks_filterMap]
  congr 1
  funext n
  rw [List.filterMap_append, filterMap_toExtern_ofAccess, List.nil_append]
  cases atN : w.get? n with
  | none => simp
  | some a => cases a <;>
      simp [ImplEvent.toSpecList, SpecEvent.toExtern, ImplEvent.toExtern]

/-- States at all event boundaries, with a constant tail after a finite word. -/
structure WordReplay {St Ev : Type} (step : St → Ev → St → Prop)
    (initial : St) (w : Word Ev) where
  state : Nat → St
  start : state 0 = initial
  occurs : ∀ n a, w.get? n = some a → step (state n) a (state (n+1))
  idle : ∀ n, w.get? n = none → state (n+1) = state n

noncomputable def WordReplay.path {St Ev : Type} {step : St → Ev → St → Prop}
    {initial : St} {w : Word Ev} (run : WordReplay step initial w) : Path St Ev where
  start := initial
  events :=
    { get? := fun n => (w.get? n).map fun a => (a, run.state (n+1))
      noHoles := by
        simp only [Option.isSome_map]
        exact w.noHoles }

theorem WordReplay.path_stateAt {St Ev : Type} {step : St → Ev → St → Prop}
    {initial : St} {w : Word Ev} (run : WordReplay step initial w) (n : Nat) :
    run.path.stateAt n = run.state n := by
  induction n with
  | zero => exact run.start.symm
  | succ n ih =>
    cases atN : w.get? n with
    | none =>
      rw [Path.stateAt]
      have empty : run.path.events.get? n = none := by simp [path, atN]
      rw [empty, ih]
      exact (run.idle n atN).symm
    | some a =>
      simp only [Path.stateAt, path, atN, Option.map_some]

theorem WordReplay.path_actions {St Ev : Type} {step : St → Ev → St → Prop}
    {initial : St} {w : Word Ev} (run : WordReplay step initial w) :
    run.path.actions = w := by
  apply Word.ext
  funext n
  rw [Path.actions_get?]
  change ((w.get? n).map _).map Prod.fst = w.get? n
  cases w.get? n <;> rfl

theorem WordReplay.path_execution {St Ev : Type} {A : Automaton St Ev}
    {initial : St} {w : Word Ev} (run : WordReplay A.step initial w)
    (init : A.initial initial) : run.path.IsExecution A := by
  refine ⟨init, ?_⟩
  intro n a t occurrence
  rw [run.path_stateAt n]
  change (w.get? n).map (fun e => (e, run.state (n+1))) = some (a, t) at occurrence
  cases atN : w.get? n with
  | none => simp [atN] at occurrence
  | some e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (by simpa only [atN, Option.map_some] using occurrence))
    exact run.occurs n e atN

/-- Assemble all coordinate replays on a single finite or infinite word.
A coordinate answers at the rank of its retained actions, so a coordinate
whose projection terminates remains at exactly its terminal state. -/
noncomputable def coordinateWordReplay {Slot Ev : Type} {St : Slot → Type}
    (active : Ev → Slot → Bool) (step : (i : Slot) → St i → Ev → St i → Prop)
    (initial : (i : Slot) → St i) (w : Word Ev)
    (runs : ∀ i, WordReplay (step i) (initial i) (w.filter fun a => active a i)) :
    WordReplay (jointStep active step) initial w := by
  let keep := fun i => Option.guard (fun a => active a i)
  let pos := fun i => w.count (keep i)
  refine ⟨fun n i => (runs i).state (pos i n), ?_, ?_, ?_⟩
  · funext i
    exact (runs i).start
  · intro n a ha i
    cases hit : active a i with
    | false =>
      have steady : pos i (n+1) = pos i n := by
        simp [pos, keep, Word.count_succ, ha, hit, Option.guard]
      simp [steady]
    | true =>
      have retained : (w.get? n).bind (keep i) = some a := by
        simp [keep, ha, hit, Option.guard]
      have inc : pos i (n+1) = pos i n + 1 := by
        simp [pos, Word.count_succ, retained]
      have occurrence := Word.filterMap_at_count w (keep i) retained
      simpa only [hit, inc, ite_true, Bool.true_eq] using
        (runs i).occurs (pos i n) a occurrence
  · intro n hn
    funext i
    have steady : pos i (n+1) = pos i n := by
      simp [pos, Word.count_succ, hn]
    rw [steady]

/-- Given compatible local histories in their original port order and the
chosen variable order, the entire contraction has one legal state sequence
with precisely the original user and stop observations. -/
theorem stream_substitution_of_local_runs
    {P X U S Acc Inv Resp H : Type} [DecidableEq P] [DecidableEq X]
    {Client : P → Type} {Cell : X → Type}
    (address : Acc → X) (cuts : CutSchedule P Acc) (w : Word (ImplEvent P U S Inv Resp H))
    (clientStep : (p : P) → Client p → SpecEvent P U S Acc → Client p → Prop)
    (cellStep : (x : X) → Cell x → SpecEvent P U S Acc → Cell x → Prop)
    (initial : (i : P ⊕ X) → Coordinate Client Cell i)
    (ports : ∀ p, WordReplay (clientStep p) (initial (.inl p))
      ((contractWord cuts w).filter fun a => decide (a.port = p)))
    (cells : ∀ x, WordReplay (cellStep x) (initial (.inr x))
      ((contractWord cuts w).filter fun e => participates address e (.inr x))) :
    Nonempty (WordReplay (jointStep (participates address) (coordinateStep clientStep cellStep))
      initial (contractWord cuts w)) ∧
    (contractWord cuts w).filterMap SpecEvent.toExtern = w.filterMap ImplEvent.toExtern := by
  refine ⟨⟨coordinateWordReplay _ _ _ _ ?_⟩, contractWord_preserves_external cuts w⟩
  intro i
  cases i with
  | inl p => exact ports p
  | inr x => exact cells x

end StreamSubstitution

section BlockingProgress

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition

variable {Ev : Type}

def ResponseAt (w : Word Ev) (matchesReply : Ev → Ev → Prop)
    (call : Ev) (index : Nat) : Prop :=
  ∃ reply, w.get? index = some reply ∧ matchesReply call reply

/-- This port has issued a call and has not received its matching response
at the indicated boundary. Invocation and response indices belong to the
same observable word. -/
def Awaiting (w : Word Ev) (invocation : Ev → Prop) (matchesReply : Ev → Ev → Prop)
    (boundary : Nat) : Prop :=
  ∃ i < boundary, ∃ a, w.get? i = some a ∧ invocation a ∧
    ∀ j, i < j → j < boundary → ¬ ResponseAt w matchesReply a j

/-- The blocking wrapper must finish its previous call before issuing its
next invocation, and labels that count as replies are distinct from its
invocation labels. -/
structure SerialPort (w : Word Ev) (invocation : Ev → Prop)
    (matchesReply : Ev → Ev → Prop) : Prop where
  serial : ∀ i j a b, i < j → w.get? i = some a → w.get? j = some b →
    invocation a → invocation b → ∃ k, i < k ∧ k < j ∧ ResponseAt w matchesReply a k
  different : ∀ a b, invocation b → ¬ matchesReply a b

/-- Completion and serial issuance imply that no port stays blocked
permanently. The first reply to a pending call reaches a boundary at which
neither that call nor any other call at this port can be outstanding. -/
theorem ready_unboundedly_often {w : Word Ev} {invocation : Ev → Prop}
    {matchesReply : Ev → Ev → Prop} (serial : SerialPort w invocation matchesReply)
    (complete : Completes invocation matchesReply w) :
    UnboundedlyOften (fun n => ¬ Awaiting w invocation matchesReply n) := by
  classical
  intro bound
  by_cases waiting : Awaiting w invocation matchesReply bound
  · obtain ⟨i, hi, a, event, inv, noReply⟩ := waiting
    obtain ⟨m, b, later, hb, matchReply⟩ := complete i a event inv
    have existsReply : ∃ j, i < j ∧ ResponseAt w matchesReply a j :=
      ⟨m, later, b, hb, matchReply⟩
    let first := Nat.find existsReply
    have firstReply : i < first ∧ ResponseAt w matchesReply a first :=
      Nat.find_spec existsReply
    have boundLe : bound ≤ first := by
      by_contra! short
      exact noReply first firstReply.1 short firstReply.2
    refine ⟨first + 1, by omega, ?_⟩
    rintro ⟨j, jLe, c, occurrence, call, pending⟩
    rcases Nat.lt_trichotomy j i with before | rfl | after
    · obtain ⟨k, afterCall, beforeFirst, reply⟩ :=
        serial.serial j i c a before occurrence event call inv
      exact pending k afterCall (by omega) reply
    · have same : c = a := Option.some.inj (occurrence.symm.trans event)
      subst c
      exact pending first firstReply.1 (Nat.lt_succ_self _) firstReply.2
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ jLe) with isReply | beforeReply
      · obtain ⟨reply, found, related⟩ := firstReply.2
        have same : c = reply := Option.some.inj ((isReply ▸ occurrence).symm.trans found)
        exact serial.different a reply (same ▸ call) related
      · obtain ⟨k, laterCall, beforeCall, reply⟩ :=
          serial.serial i j a c after event occurrence inv call
        exact (Nat.not_lt_of_ge (Nat.find_min' existsReply ⟨laterCall, reply⟩)) (by omega)
  · exact ⟨bound, le_rfl, waiting⟩

/-- Once new invocations cease, the first ready boundary after that point
is followed by a whole ready suffix. -/
theorem eventually_ready_of_no_new_calls {w : Word Ev} {invocation : Ev → Prop}
    {matchesReply : Ev → Ev → Prop} (serial : SerialPort w invocation matchesReply)
    (complete : Completes invocation matchesReply w)
    (begin : Nat) (noNew : ∀ n ≥ begin, ∀ a, w.get? n = some a → ¬ invocation a) :
    ∃ ready, begin ≤ ready ∧ ∀ m ≥ ready, ¬ Awaiting w invocation matchesReply m := by
  obtain ⟨ready, lower, quiet⟩ := ready_unboundedly_often serial complete begin
  refine ⟨ready, lower, ?_⟩
  intro m hm
  rintro ⟨n, _, a, occurrence, call, outstanding⟩
  have old : n < begin := Nat.lt_of_not_ge fun ge => noNew n ge a occurrence call
  exact quiet ⟨n, Nat.lt_of_lt_of_le old lower, a, occurrence, call,
    fun j after before => outstanding j after (Nat.lt_of_lt_of_le before hm)⟩

/-- A failure budget counts ports, not occurrences of stop actions. -/
def RespectsFailureBudget {Port : Type}
    (stopPort : Ev → Option Port) (budget : Nat) (w : Word Ev) : Prop :=
  ∃ stopped : List Port, stopped.length ≤ budget ∧
    ∀ n a p, w.get? n = some a → stopPort a = some p → p ∈ stopped

theorem RespectsFailureBudget.filter {Port : Type} {stopPort : Ev → Option Port}
    {budget : Nat} {w : Word Ev} (h : RespectsFailureBudget stopPort budget w)
    (keep : Ev → Bool) : RespectsFailureBudget stopPort budget (w.filter keep) := by
  obtain ⟨stopped, bound, covered⟩ := h
  refine ⟨stopped, bound, ?_⟩
  intro n a p occurrence stop
  obtain ⟨source, _, retained⟩ := (Word.filterMap_get?_iff w (Option.guard keep) n a).mp occurrence
  obtain ⟨b, seen, selected⟩ := Option.bind_eq_some_iff.mp retained
  by_cases kept : keep b
  · have eq : b = a := by simpa [Option.guard, kept] using selected
    exact covered source b p seen (eq ▸ stop)
  · simp [Option.guard, kept] at selected

/-- A fair compatible composition cannot indefinitely block a serial
nonfailed port when the object guarantees replies under the failure budget.
The budget is inherited by the actual projection from the product trace. -/
theorem bounded_failure_substitution_ready
    {ι Ev Port : Type} [Countable ι] {St : ι → Type}
    {A : (i : ι) → Automaton (St i) Ev}
    (compatible : FamilyCompatible A) (tasks : ∀ i, TaskPartition (A i))
    (object : ι) {invocation : Ev → Prop} {matchesReply : Ev → Ev → Prop}
    (visible : ∀ a, invocation a → signature (A object) a = true)
    (stopPort : Ev → Option Port) (budget : Nat) {w : Word Ev}
    (budgetOK : RespectsFailureBudget stopPort budget w)
    (serial : SerialPort w invocation matchesReply)
    (localCompletion : ∀ v, IsFairTrace (tasks object) v →
      RespectsFailureBudget stopPort budget v → Completes invocation matchesReply v)
    (fair : IsFairTrace (familyTaskPartition compatible tasks) w) :
    UnboundedlyOften (fun n => ¬ Awaiting w invocation matchesReply n) := by
  apply ready_unboundedly_often serial
  -- The proof of fair projection supplies exactly this component trace.
  -- Lift its concrete completion witnesses back through the order-preserving filter.
  have localFair := family_fair_trace_projection compatible tasks fair object
  let keep := Option.guard (signature (A object))
  have localComplete := localCompletion _ localFair (budgetOK.filter _)
  intro n a occurrence inv
  have kept : (w.get? n).bind keep = some a := by
    simp [keep, occurrence, Option.guard, visible a inv]
  obtain ⟨k, b, later, response, matching⟩ :=
    localComplete _ a (Word.filterMap_at_count w keep kept) inv
  obtain ⟨m, rank, lifted⟩ := (Word.filterMap_get?_iff w keep k b).mp response
  have laterGlobal : n < m := by
    apply Nat.lt_of_not_ge
    intro le
    exact Nat.not_lt_of_ge (show w.count keep m ≤ w.count keep n from Word.rank_mono _ le)
      (rank ▸ later)
  obtain ⟨c, seen, selected⟩ := Option.bind_eq_some_iff.mp lifted
  by_cases hit : signature (A object) c
  · have eq : c = b := by simpa [keep, Option.guard, hit] using selected
    exact ⟨m, b, laterGlobal, eq ▸ seen, matching⟩
  · simp [keep, Option.guard, hit] at selected

end BlockingProgress

section CofinalRelocation

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc : Type}

/-- Events of the implementation preceding cut n. -/
def observedPrefix (w : Word (ImplEvent P U S Inv Resp H)) (n : Nat) :
    List (ImplEvent P U S Inv Resp H) :=
  Word.blockPrefix (fun i => (w.get? i).toList) n

/-- The abstract events at one cut and its following input event. -/
def abstractBlock (w : Word (ImplEvent P U S Inv Resp H)) (cuts : CutSchedule P Acc)
    (n : Nat) : List (SpecEvent P U S Acc) :=
  (cuts n).map SpecEvent.ofAccess ++ ((w.get? n).toList.flatMap ImplEvent.toSpecList)

theorem contractWord_eq_flatten
    (w : Word (ImplEvent P U S Inv Resp H)) (cuts : CutSchedule P Acc) :
    contractWord cuts w = flattenBlocks (abstractBlock w cuts) := rfl

theorem abstractPrefix_eq_segment
    (w : Word (ImplEvent P U S Inv Resp H)) (cuts : CutSchedule P Acc)
    (n : Nat) (present : ∀ i < n, (w.get? i).isSome) :
    Word.blockPrefix (abstractBlock w cuts) n =
      contractSegment cuts 0 (observedPrefix w n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have full : (observedPrefix w n).length = n :=
      eventBlocks_length_full w n (fun i hi => present i (by omega))
    obtain ⟨a, occurrence⟩ := Option.isSome_iff_exists.mp (present n (by omega))
    rw [Word.blockPrefix_succ, ih (fun i hi => present i (by omega))]
    change _ = contractSegment cuts 0 (observedPrefix w n ++ (w.get? n).toList)
    rw [contractSegment_append, Nat.zero_add, full]
    simp [abstractBlock, occurrence, contractSegment]

private theorem flattenBlocks_eq_of_cofinal {Ev : Type} {x y : Nat → List Ev}
    {good : Nat → Prop} (cofinal : UnboundedlyOften good)
    (agree : ∀ n, good n → Word.blockPrefix x n = Word.blockPrefix y n) :
    flattenBlocks x = flattenBlocks y := by
  apply Word.ext
  funext i
  apply Option.ext
  intro a
  rw [flattenBlocks, flattenBlocks, Word.chainUnion_get?_iff, Word.chainUnion_get?_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨m, later, hm⟩ := cofinal n
    use m
    rw [← agree m hm]
    exact blockPrefixes_increasing x later hn
  · rintro ⟨n, hn⟩
    obtain ⟨m, later, hm⟩ := cofinal n
    use m
    rw [agree m hm]
    exact blockPrefixes_increasing y later hn

/-- An unbounded sequence of complete local checkpoints suffices for equality
of the entire port projections. No common checkpoint across different ports
is needed. -/
theorem port_word_relocation_of_cofinal [DecidableEq P]
    (w : Word (ImplEvent P U S Inv Resp H)) (p : P)
    (left right : CutSchedule P Acc)
    (good : Nat → Prop) (cofinal : UnboundedlyOften good)
    (present : ∀ n, good n → ∀ i < n, (w.get? i).isSome)
    (emptyLeft : ∀ n, good n → accessProj p (left n) = [])
    (emptyRight : ∀ n, good n → accessProj p (right n) = [])
    (checkpoint : ∀ n, good n →
      portProj p (contract left (observedPrefix w n)) =
      portProj p (contract right (observedPrefix w n))) :
    (contractWord left w).filter (fun a => decide (a.port = p)) =
      (contractWord right w).filter (fun a => decide (a.port = p)) := by
  unfold Word.filter
  rw [contractWord_eq_flatten, contractWord_eq_flatten,
    flattenBlocks_filterMap, flattenBlocks_filterMap]
  apply flattenBlocks_eq_of_cofinal cofinal
  intro n hn
  have full := eventBlocks_length_full w n (present n hn)
  have segment (cuts : CutSchedule P Acc) (empty : accessProj p (cuts n) = []) :
      Word.blockPrefix (fun i => (abstractBlock w cuts i).filterMap
        (Option.guard (fun a => decide (a.port = p)))) n =
      portProj p (contract cuts (observedPrefix w n)) := by
    rw [← blockPrefix_filterMap, abstractPrefix_eq_segment _ _ _ (present n hn)]
    rw [List.filterMap_eq_filter]
    change portProj p _ = portProj p (contractSegment _ _ _ ++ _)
    rw [portProj_append, portProj_mapAccess]
    rw [show (observedPrefix w n).length = n from full, empty]
    simp
  rw [segment left (emptyLeft n hn), segment right (emptyRight n hn)]
  exact checkpoint n hn

private theorem portProj_segment_congr_on [DecidableEq P]
    (p : P) (xs : List (ImplEvent P U S Inv Resp H))
    (base : Nat) (left right : CutSchedule P Acc)
    (agree : ∀ n, base ≤ n → n < base + xs.length →
      accessProj p (left n) = accessProj p (right n)) :
    portProj p (contractSegment left base xs) =
      portProj p (contractSegment right base xs) := by
  induction xs generalizing base with
  | nil => rfl
  | cons a xs ih =>
    simp only [contractSegment, portProj_append, portProj_mapAccess]
    rw [agree base le_rfl (by simp), ih (base+1)]
    intro n start stop
    exact agree n (by omega) (by simp only [List.length_cons]; omega)

theorem portProj_contract_congr_through [DecidableEq P]
    (p : P) (xs : List (ImplEvent P U S Inv Resp H))
    (left right : CutSchedule P Acc)
    (agree : ∀ n ≤ xs.length, accessProj p (left n) = accessProj p (right n)) :
    portProj p (contract left xs) = portProj p (contract right xs) := by
  simp only [contract, portProj_append, portProj_mapAccess, agree xs.length le_rfl]
  rw [portProj_segment_congr_on p xs 0 left right]
  intro n _ stop
  exact agree n (by omega)

/-- At a port's complete checkpoint, restrict the actual schedules to a
finite family of calls. The finite relocation lemma then supplies the
checkpoint equality needed to transport the whole stream. -/
structure PortCheckpoint [DecidableEq P]
    (w : Word (ImplEvent P U S Inv Resp H)) (p : P)
    (left right : CutSchedule P Acc) (n : Nat) where
  present : ∀ i < n, (w.get? i).isSome
  calls : List (Call P Acc)
  sourceCut : Call P Acc → Nat
  targetCut : Call P Acc → Nat
  separate : calls.Pairwise Call.Separate
  bound : ∀ a ∈ calls, a.boundary ≤ n
  blocked : ∀ a ∈ calls, ∀ k (hk : k < (observedPrefix w n).length),
    a.invocation < k → k < a.boundary →
      ¬ ((observedPrefix w n)[k]'hk).isRelevantAt a.access.port
  legalSource : ∀ a ∈ calls, a.invocation < sourceCut a ∧ sourceCut a ≤ a.boundary
  legalTarget : ∀ a ∈ calls, a.invocation < targetCut a ∧ targetCut a ≤ a.boundary
  sourceCovers : ∀ k ≤ n, accessProj p (left k) = accessProj p (schedule sourceCut calls k)
  targetCovers : ∀ k ≤ n, accessProj p (right k) = accessProj p (schedule targetCut calls k)
  sourceSilent : accessProj p (left n) = []
  targetSilent : accessProj p (right n) = []

theorem port_word_relocation [DecidableEq P]
    (w : Word (ImplEvent P U S Inv Resp H)) (p : P)
    (left right : CutSchedule P Acc) (good : Nat → Prop) (cofinal : UnboundedlyOften good)
    (cert : ∀ n, good n → PortCheckpoint w p left right n) :
    (contractWord left w).filter (fun a => decide (a.port = p)) =
      (contractWord right w).filter (fun a => decide (a.port = p)) := by
  apply port_word_relocation_of_cofinal w p left right good cofinal
    (fun n hn => (cert n hn).present) (fun n hn => (cert n hn).sourceSilent)
    (fun n hn => (cert n hn).targetSilent)
  intro n hn
  let h := cert n hn
  have full : (observedPrefix w n).length = n := eventBlocks_length_full w n h.present
  rw [portProj_contract_congr_through p _ left (schedule h.sourceCut h.calls)
      (fun k hk => h.sourceCovers k (by simpa only [full] using hk)),
    portProj_contract_congr_through p _ right (schedule h.targetCut h.calls)
      (fun k hk => h.targetCovers k (by simpa only [full] using hk))]
  exact portProj_relocate_all _ h.calls p h.sourceCut h.targetCut h.separate
    (fun a ha => by simpa only [full] using h.bound a ha) h.blocked h.legalSource h.legalTarget

private theorem flattenBlocks_of_quiet {Ev : Type} (blocks : Nat → List Ev) (n : Nat)
    (quiet : ∀ k ≥ n, blocks k = []) :
    flattenBlocks blocks = Word.ofList (Word.blockPrefix blocks n) := by
  apply Word.chainUnion_eq_of_stable _ _ n
  intro m hm
  have same : Word.blockPrefix blocks m = Word.blockPrefix blocks n := by
    induction hm with
    | refl => rfl
    | @step m hm ih => rw [Word.blockPrefix_succ, quiet m hm, List.append_nil, ih]
  exact congrArg Word.ofList same

private theorem portWord_empty_after [DecidableEq P]
    (w : Word (ImplEvent P U S Inv Resp H)) (p : P)
    (left right : CutSchedule P Acc) (n : Nat)
    (present : ∀ j < n, (w.get? j).isSome)
    (quiet : ∀ k > n, portProj p (abstractBlock w left k) = [] ∧
      portProj p (abstractBlock w right k) = [])
    (checkpoint : portProj p (contract left (observedPrefix w n)) =
      portProj p (contract right (observedPrefix w n))) :
    (contractWord left w).filter (fun a => decide (a.port = p)) =
      (contractWord right w).filter (fun a => decide (a.port = p)) := by
  unfold Word.filter
  rw [contractWord_eq_flatten, contractWord_eq_flatten,
    flattenBlocks_filterMap, flattenBlocks_filterMap]
  simp_rw [List.filterMap_eq_filter]
  change flattenBlocks (fun i => portProj p (abstractBlock w left i)) =
    flattenBlocks (fun i => portProj p (abstractBlock w right i))
  rw [flattenBlocks_of_quiet _ (n+1) (fun k hk => (quiet k hk).1),
      flattenBlocks_of_quiet _ (n+1) (fun k hk => (quiet k hk).2)]
  have atTerminal (cuts : CutSchedule P Acc) :
      Word.blockPrefix (fun i => portProj p (abstractBlock w cuts i)) (n+1) =
        portProj p (contract cuts (observedPrefix w n)) ++
          portProj p ((w.get? n).toList.flatMap (ImplEvent.toSpecList (Acc := Acc))) := by
    rw [Word.blockPrefix_succ]
    have before : Word.blockPrefix (fun i => portProj p (abstractBlock w cuts i)) n =
        portProj p (contractSegment cuts 0 (observedPrefix w n)) := by
      unfold portProj
      simp_rw [← List.filterMap_eq_filter]
      rw [← blockPrefix_filterMap, abstractPrefix_eq_segment _ _ _ present]
    rw [before]
    simp only [abstractBlock, portProj_append, contract, List.append_assoc,
      show (observedPrefix w n).length = n from eventBlocks_length_full w n present]
  rw [atTerminal left, atTerminal right, checkpoint]

/-- A local projection may terminate even when the rest of the implementation
continues. It suffices to verify its final checkpoint and absence of later
local events on either schedule. Terminal cuts may contain an access. -/
theorem port_word_relocation_terminal [DecidableEq P]
    (w : Word (ImplEvent P U S Inv Resp H)) (p : P) (left right : CutSchedule P Acc)
    (n : Nat) (present : ∀ j < n, (w.get? j).isSome)
    (quiet : ∀ k > n, portProj p (abstractBlock w left k) = [] ∧
      portProj p (abstractBlock w right k) = [])
    (calls : List (Call P Acc)) (sourceCut targetCut : Call P Acc → Nat)
    (separate : calls.Pairwise Call.Separate)
    (bound : ∀ a ∈ calls, a.boundary ≤ n)
    (blocked : ∀ a ∈ calls, ∀ k (hk : k < (observedPrefix w n).length),
      a.invocation < k → k < a.boundary →
        ¬ ((observedPrefix w n)[k]'hk).isRelevantAt a.access.port)
    (legalSource : ∀ a ∈ calls, a.invocation < sourceCut a ∧ sourceCut a ≤ a.boundary)
    (legalTarget : ∀ a ∈ calls, a.invocation < targetCut a ∧ targetCut a ≤ a.boundary)
    (sourceCovers : ∀ k ≤ n, accessProj p (left k) = accessProj p (schedule sourceCut calls k))
    (targetCovers : ∀ k ≤ n, accessProj p (right k) = accessProj p (schedule targetCut calls k)) :
    (contractWord left w).filter (fun a => decide (a.port = p)) =
      (contractWord right w).filter (fun a => decide (a.port = p)) := by
  apply portWord_empty_after w p left right n present quiet
  have full : (observedPrefix w n).length = n := eventBlocks_length_full w n present
  rw [portProj_contract_congr_through p _ left (schedule sourceCut calls)
      (fun k hk => sourceCovers k (by simpa only [full] using hk)),
    portProj_contract_congr_through p _ right (schedule targetCut calls)
      (fun k hk => targetCovers k (by simpa only [full] using hk))]
  exact portProj_relocate_all _ calls p sourceCut targetCut separate
    (fun a ha => by simpa only [full] using bound a ha) blocked legalSource legalTarget

end CofinalRelocation

section TaskFairnessTransfer

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition

/-- After new calls cease, every pending matching response has passed by some
source boundary. The observation clock need only reach every present event:
if the observable trace ends, it can keep the same terminal rank forever. -/
theorem eventually_ready_at_clock {Ev : Type} {w : Word Ev}
    {invocation : Ev → Prop} {matchesReply : Ev → Ev → Prop}
    (complete : Completes invocation matchesReply w)
    (clock : Nat → Nat) (increasing : Monotone clock)
    (covers : ∀ j a, w.get? j = some a → ∃ m, j < clock m)
    (begin : Nat) (noNew : ∀ n ≥ begin, ∀ a, w.get? n = some a → ¬ invocation a) :
    ∃ ready, ∀ m ≥ ready, ¬ Awaiting w invocation matchesReply (clock m) := by
  have drained (n : Nat) : ∃ ready, ∀ m ≥ ready, ∀ j < n, ∀ a,
      w.get? j = some a → invocation a →
      ∃ k, j < k ∧ k < clock m ∧ ResponseAt w matchesReply a k := by
    induction n with
    | zero =>
      exact ⟨0, fun _ _ _ lower => (Nat.not_lt_zero _ lower).elim⟩
    | succ n ih =>
      obtain ⟨old, oldBound⟩ := ih
      by_cases new : ∃ a, w.get? n = some a ∧ invocation a
      · obtain ⟨a, event, eligible⟩ := new
        obtain ⟨k, b, afterCall, reply, matching⟩ := complete n a event eligible
        obtain ⟨seen, afterReply⟩ := covers k b reply
        refine ⟨max old seen, ?_⟩
        intro m hm j hj c observed call
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with atN | before
        · subst j
          have eq : c = a := Option.some.inj (observed.symm.trans event)
          subst c
          exact ⟨k, afterCall, Nat.lt_of_lt_of_le afterReply
            (increasing (Nat.le_trans (Nat.le_max_right _ _) hm)), b, reply, matching⟩
        · exact oldBound m (Nat.le_trans (Nat.le_max_left _ _) hm) j before c observed call
      · refine ⟨old, ?_⟩
        intro m hm j hj a event eligible
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with eq | before
        · subst j
          exact (new ⟨a, event, eligible⟩).elim
        · exact oldBound m hm j before a event eligible
  obtain ⟨ready, after⟩ := drained begin
  refine ⟨ready, ?_⟩
  intro m hm
  rintro ⟨j, _, a, event, eligible, pending⟩
  have old : j < begin := Nat.lt_of_not_ge fun ge => noNew j ge a event eligible
  obtain ⟨k, low, high, reply⟩ := after m hm j old a event eligible
  exact pending k low high reply

/-- Task-level data for the substitution simulation. A source task's late
occurrences have late abstract counterparts. When the abstract task stops
acting, the source stops starting calls for it. At ready boundaries, eventual
abstract enablement reflects back to the source scheduler. -/
structure TaskAlignment
    {I A Ev Si Sa : Type} {implementation : Automaton Si I} {original : Automaton Sa A}
    (source : Path Si I) (target : Path Sa A)
    (sourceTasks : TaskPartition implementation) (targetTasks : TaskPartition original)
    (c : sourceTasks.Task) (d : targetTasks.Task)
    (w : Word Ev) (invocation : Ev → Prop) (matchesReply : Ev → Ev → Prop) where
  clock : Nat → Nat
  increasing : Monotone clock
  covers : ∀ j a, w.get? j = some a → ∃ m, j < clock m
  occurs : ∀ bound, ∃ begin, ∀ m ≥ begin, source.TaskOccurs sourceTasks c m →
    ∃ n ≥ bound, target.TaskOccurs targetTasks d n
  noNew : ∀ bound, (∀ n ≥ bound, ¬ target.TaskOccurs targetTasks d n) →
    ∃ begin, ∀ j ≥ begin, ∀ a, w.get? j = some a → ¬ invocation a
  readyEnabled : ∀ bound, (∀ n ≥ bound, targetTasks.Enabled d (target.stateAt n)) →
    ∃ begin, ∀ m ≥ begin, ¬ Awaiting w invocation matchesReply (clock m) →
      sourceTasks.Enabled c (source.stateAt m)

/-- Weak fairness transfers for each aligned task whose outstanding calls
complete. If the target were continuously enabled and took no more steps,
no new calls could start. Completion drains the old calls, and enablement
then reflects to the implementation, contradicting its task fairness. -/
theorem aligned_task_fair
    {I A Ev Si Sa : Type} {implementation : Automaton Si I} {original : Automaton Sa A}
    {source : Path Si I} {target : Path Sa A}
    {sourceTasks : TaskPartition implementation} {targetTasks : TaskPartition original}
    {c : sourceTasks.Task} {d : targetTasks.Task}
    {w : Word Ev} {invocation : Ev → Prop} {matchesReply : Ev → Ev → Prop}
    (aligned : TaskAlignment source target sourceTasks targetTasks c d w invocation matchesReply)
    (complete : Completes invocation matchesReply w) (fair : source.Fair sourceTasks) :
    UnboundedlyOften (target.TaskOccurs targetTasks d) ∨
      UnboundedlyOften (fun n => ¬ targetTasks.Enabled d (target.stateAt n)) := by
  classical
  by_cases active : UnboundedlyOften (target.TaskOccurs targetTasks d)
  · exact Or.inl active
  right
  unfold UnboundedlyOften at active ⊢
  by_contra! enabled
  push Not at active
  obtain ⟨last, inactive⟩ := active
  obtain ⟨start, alwaysEnabled⟩ := enabled
  obtain ⟨actionBound, occurrence⟩ := aligned.occurs last
  obtain ⟨invocationBound, noNew⟩ := aligned.noNew last inactive
  obtain ⟨drained, ready⟩ :=
    eventually_ready_at_clock complete aligned.clock aligned.increasing aligned.covers invocationBound noNew
  obtain ⟨enabledBound, reflect⟩ := aligned.readyEnabled start alwaysEnabled
  rcases fair c with occurrences | disabled
  · obtain ⟨m, hm, act⟩ := occurrences actionBound
    obtain ⟨n, hn, occurs⟩ := occurrence m hm act
    exact inactive n hn occurs
  · obtain ⟨m, hm, off⟩ := disabled (max drained enabledBound)
    exact off (reflect m (Nat.le_trans (Nat.le_max_right _ _) hm)
      (ready m (Nat.le_trans (Nat.le_max_left _ _) hm)))

/-- Combine the task proof with a legal reconstructed execution. Failed or
removed tasks may be certified by their later disablement, independently
of completion for the surviving tasks. -/
theorem fair_execution_of_aligned
    {I A Ev Si Sa : Type} {implementation : Automaton Si I} {original : Automaton Sa A}
    {source : Path Si I} {target : Path Sa A}
    {sourceTasks : TaskPartition implementation} {targetTasks : TaskPartition original}
    (fair : source.IsFairExecution sourceTasks) (legal : target.IsExecution original)
    (w : Word Ev)
    (invocation : targetTasks.Task → Ev → Prop)
    (matchesReply : targetTasks.Task → Ev → Ev → Prop)
    (tasks : ∀ d, UnboundedlyOften (fun n => ¬ targetTasks.Enabled d (target.stateAt n)) ∨
      (Completes (invocation d) (matchesReply d) w ∧
        ∃ c, Nonempty (TaskAlignment source target sourceTasks targetTasks c d
          w (invocation d) (matchesReply d)))) :
    target.IsFairExecution targetTasks := by
  refine ⟨legal, ?_⟩
  intro d
  rcases tasks d with off | ⟨complete, c, ⟨aligned⟩⟩
  · exact Or.inr off
  · exact aligned_task_fair aligned complete fair.2

end TaskFairnessTransfer

section WordTermination

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

/-- Completion makes a finite trace's terminal boundary ready. -/
theorem ready_at_finished_word
    {Ev : Type} {w : Word Ev} {invocation : Ev → Prop} {matchesReply : Ev → Ev → Prop}
    (complete : Completes invocation matchesReply w) (n : Nat) (terminal : w.get? n = none) :
    ¬ Awaiting w invocation matchesReply n := by
  rintro ⟨i,_,a,call,eligible,pending⟩
  obtain ⟨j,b,later,reply,matching⟩ := complete i a call eligible
  have before : j < n := by
    by_contra! late
    rw [w.none_of_le terminal late] at reply
    contradiction
  exact pending j later before ⟨b,reply,matching⟩

theorem word_extent {Ev : Type} (w : Word Ev) :
    (∀ i, (w.get? i).isSome) ∨ ∃ n, (∀ i < n, (w.get? i).isSome) ∧ w.get? n = none := by
  classical
  by_cases ends : ∃ n, w.get? n = none
  · refine Or.inr ⟨Nat.find ends, ?_, Nat.find_spec ends⟩
    intro i earlier
    cases atI : w.get? i with
    | some a => rfl
    | none => exact (Nat.not_lt_of_ge (Nat.find_min' ends atI) earlier).elim
  · exact Or.inl (fun i => by
      cases atI : w.get? i with
      | some a => rfl
      | none => exact (ends ⟨i,atI⟩).elim)

end WordTermination

end DistributedAlgorithms.SharedMemory.AtomicSubstitution
