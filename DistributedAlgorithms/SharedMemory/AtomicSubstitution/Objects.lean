import DistributedAlgorithms.SharedMemory.AtomicSubstitution.Client
import DistributedAlgorithms.SharedMemory.CanonicalAtomicObject

/-! Transport of stop-aware object witnesses into the original variables’ executions. -/

namespace DistributedAlgorithms.SharedMemory.AtomicSubstitution

section StatefulBlocks

open DistributedAlgorithms.IOA

variable {St Ev : Type}

/-- Stateful blocks can be empty, including an infinite empty suffix.
Every present event belongs to a finite block prefix, whose legal
execution fixes the state at that event's boundary. -/
noncomputable def replayFromBlocks
    (step : St → Ev → St → Prop) (boundary : Nat → St) (rows : Nat → List (Ev × St))
    (legal : ∀ i n a t, (rows i)[n]? = some (a,t) →
      step ((Path.ofList (boundary i) (rows i)).stateAt n) a t)
    (ends : ∀ i, (Path.ofList (boundary i) (rows i)).stateAt (rows i).length = boundary (i+1)) :
    WordReplay step (boundary 0) (flattenBlocks fun k => (rows k).map Prod.fst) := by
  let path : Path St Ev := ⟨boundary 0, flattenBlocks rows⟩
  let machine : Automaton St Ev :=
    { role := fun _ => .internal, initial := fun _ => True, step := step
      initialized := ⟨boundary 0, trivial⟩, step_labeled := fun _ => by decide
      input_enabled := fun _ _ h => by contradiction }
  have actions : path.actions = flattenBlocks (fun k => (rows k).map Prod.fst) := by
    change (flattenBlocks rows).filterMap (fun e => some e.1) = _
    simp only [flattenBlocks_filterMap, List.filterMap_eq_map']
  refine ⟨path.stateAt, rfl, ?_, ?_⟩
  · intro n a hit
    have seen : path.actions.get? n = some a := by rwa [actions]
    rw [Path.actions_get?] at seen
    obtain ⟨⟨e,t⟩, atN, eq⟩ := Option.map_eq_some_iff.mp seen
    change e = a at eq
    subst e
    obtain ⟨k, hk⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing rows) _ _).mp atN
    have stateAgree : path.stateAt n = (Path.prefixBlocks (boundary 0) rows k).stateAt n := by
      apply Path.stateAt_eq_of_prefix (r := path) (q := Path.prefixBlocks (boundary 0) rows k) rfl n
      intro m hm
      obtain ⟨label,hlabel⟩ := Option.isSome_iff_exists.mp
        ((Word.ofList (Word.blockPrefix rows k)).noHoles hm (by simp [hk]))
      have source := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing rows) m label).mpr
        ⟨k,hlabel⟩
      exact source.trans hlabel.symm
    have stepAt := Path.prefixBlocks_legal (A := machine) (fun i => legal i) ends k n a t hk
    rw [stateAgree, Path.stateAt, atN]
    exact stepAt
  · intro n noneAt
    have seen : path.actions.get? n = none := by rwa [actions]
    rw [Path.actions_get?] at seen
    have atN : path.events.get? n = none := by
      cases h : path.events.get? n <;> simp_all
    simp [Path.stateAt, atN]

end StatefulBlocks

section ObjectRows

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.CanonicalObject
open DistributedAlgorithms.SharedMemory.AtomicHistory (blockSchedule)

variable {Val Inv Resp : Type}

/-- The operation recorded at a sequential replay row retains the call index,
port, request and actual result. -/
structure ObjectAccess (Inv Resp : Type) where
  index : Nat
  port : Nat
  request : Inv
  result : Resp

def objectEvaluate (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp) :
    Val → List Nat → List (ObjectAccess Inv Resp × Val) × Val
  | s, [] => ([], s)
  | s, i :: tail =>
    match tr i with
    | .invoke p request =>
      let next := spec.apply s request
      let rest := objectEvaluate spec tr next.2 tail
      ((⟨i, p, request, next.1⟩, next.2) :: rest.1, rest.2)
    | _ => objectEvaluate spec tr s tail

def objectTable (rows : List (ObjectAccess Inv Resp × Val)) : List (Nat × Resp) :=
  rows.map fun row => (row.1.index, row.1.result)

theorem objectEvaluate_matches (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (s : Val) (xs : List Nat) :
    let run := objectEvaluate spec tr s xs
    (objectTable run.1, run.2) = replayTraceIndices spec tr s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    cases hit : tr i with
    | invoke p x =>
      have next := ih (spec.apply s x).2
      simp only [objectEvaluate, replayTraceIndices, hit, objectTable, List.map_cons] at next ⊢
      rw [← next]
    | respond => simpa only [objectEvaluate, replayTraceIndices, hit] using ih s
    | stop => simpa only [objectEvaluate, replayTraceIndices, hit] using ih s

theorem objectEvaluate_append (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (s : Val) (xs ys : List Nat) :
    objectEvaluate spec tr s (xs ++ ys) =
      let before := objectEvaluate spec tr s xs
      let after := objectEvaluate spec tr before.2 ys
      (before.1 ++ after.1, after.2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    cases hit : tr i with
    | invoke =>
      simp only [List.cons_append, objectEvaluate, hit, ih, List.cons_append]
    | respond => simpa only [List.cons_append, objectEvaluate, hit] using ih s
    | stop => simpa only [List.cons_append, objectEvaluate, hit] using ih s

def objectStep (spec : VariableType Val Inv Resp) (s : Val)
    (op : ObjectAccess Inv Resp) (t : Val) : Prop :=
  spec.apply s op.request = (op.result,t)

private theorem objectEvaluate_legal (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (xs : List Nat) (s : Val) :
    ∀ n op t, (objectEvaluate spec tr s xs).1[n]? = some (op,t) →
      objectStep spec ((Path.ofList s (objectEvaluate spec tr s xs).1).stateAt n) op t := by
  induction xs generalizing s with
  | nil => intro n op t hit; simp [objectEvaluate] at hit
  | cons i tail ih =>
    cases event : tr i with
    | invoke p x =>
      intro n a t hit
      simp only [objectEvaluate, event] at hit ⊢
      cases n with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hit
        obtain ⟨rfl, rfl⟩ := hit
        rfl
      | succ n =>
        rw [Path.stateAt_cons]
        exact ih _ n a t (by simpa only [List.getElem?_cons_succ] using hit)
    | respond => simpa only [objectEvaluate, event] using ih s
    | stop => simpa only [objectEvaluate, event] using ih s

private theorem objectEvaluate_end (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (xs : List Nat) (s : Val) :
    (Path.ofList s (objectEvaluate spec tr s xs).1).stateAt (objectEvaluate spec tr s xs).1.length =
      (objectEvaluate spec tr s xs).2 := by
  induction xs generalizing s with
  | nil => rfl
  | cons i tail ih =>
    cases event : tr i with
    | invoke =>
      simp only [objectEvaluate, event, List.length_cons, Path.stateAt_cons]
      exact ih _
    | respond => simpa only [objectEvaluate, event] using ih s
    | stop => simpa only [objectEvaluate, event] using ih s

def objectBoundary (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (blocks : Nat → List Nat) (n : Nat) : Val :=
  (objectEvaluate spec tr spec.init ((blockSchedule blocks n).map Prod.fst)).2

def objectBlockRows (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (blocks : Nat → List Nat) (k : Nat) : List (ObjectAccess Inv Resp × Val) :=
  (objectEvaluate spec tr (objectBoundary spec tr blocks k) (blocks (k+1))).1

theorem objectBoundary_matches (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (blocks : Nat → List Nat) (k : Nat) :
    objectBoundary spec tr blocks k = (replayTraceThrough spec tr blocks k).2 := by
  exact congrArg Prod.snd (objectEvaluate_matches spec tr _ _)

theorem objectRowPrefix_matches (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (blocks : Nat → List Nat) (n : Nat) :
    Word.blockPrefix (objectBlockRows spec tr blocks) n =
      (objectEvaluate spec tr spec.init ((blockSchedule blocks n).map Prod.fst)).1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Word.blockPrefix_succ, ih]
    simp only [blockSchedule, List.map_append, List.map_map, Function.comp_def,
      List.map_id', objectEvaluate_append]
    rfl

/-- A prior canonical stop-aware witness yields the actual sequential
operations of the shared variable, in the supplied order even within ties. -/
noncomputable def canonicalObjectReplay
    (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (witness : AtomicTraceWitness spec tr) :
    WordReplay (objectStep spec) spec.init
      (flattenBlocks fun n => (objectBlockRows spec tr witness.blocks n).map Prod.fst) := by
  apply replayFromBlocks (objectStep spec) (objectBoundary spec tr witness.blocks)
    (objectBlockRows spec tr witness.blocks)
  · intro i
    exact objectEvaluate_legal _ _ _ _
  · intro i
    unfold objectBlockRows
    rw [objectEvaluate_end]
    simp only [objectBoundary, blockSchedule, List.map_append, List.map_map, Function.comp_def,
      List.map_id', objectEvaluate_append]

/-- The result carried by a replay row agrees with the response table
used in the earlier atomicity theorem. -/
theorem canonicalRows_reply
    (spec : VariableType Val Inv Resp) (tr : Nat → ExtAction Inv Resp)
    (witness : AtomicTraceWitness spec tr) {r p : Nat} {y : Resp}
    (reply : tr r = .respond p y) :
    ∃ i x row v, i < r ∧ tr i = .invoke p x ∧
      (row,v) ∈ Word.blockPrefix (objectBlockRows spec tr witness.blocks) r ∧
      row.index = i ∧ row.result = y := by
  obtain ⟨i,x,earlier,invoke,_,covered⟩ := witness.response r p y reply
  have table : objectTable (Word.blockPrefix (objectBlockRows spec tr witness.blocks) r) =
      (replayTraceThrough spec tr witness.blocks r).1 := by
    rw [objectRowPrefix_matches]
    exact congrArg Prod.fst (objectEvaluate_matches _ _ _ _)
  rw [← table] at covered
  obtain ⟨⟨row,v⟩, found, keyEq⟩ := List.mem_map.mp covered
  exact ⟨i,x,row,v,earlier,invoke,found,(Prod.mk.inj keyEq).1,(Prod.mk.inj keyEq).2⟩

end ObjectRows

section BlockClocks

open DistributedAlgorithms.IOA

variable {Ev : Type}

private theorem blockPrefix_constant (blocks : Nat → List Ev) {a b : Nat}
    (le : a ≤ b) (silent : ∀ j, a ≤ j → j < b → blocks j = []) :
    Word.blockPrefix blocks b = Word.blockPrefix blocks a := by
  induction le with
  | refl => rfl
  | @step n le ih =>
    rw [Word.blockPrefix_succ, silent n le (Nat.lt_succ_self _), List.append_nil]
    exact ih (fun j lower upper => silent j lower (Nat.lt_succ_of_lt upper))

/-- Inserting arbitrarily many empty ambient-clock cuts between consecutive
object cuts preserves the entire word, including a finite projection. -/
theorem flattenBlocks_of_clock (ambient localBlocks : Nat → List Ev)
    (clock : Nat → Nat) (strict : StrictMono clock)
    (atCut : ∀ k, ambient (clock k) = localBlocks k)
    (silent : ∀ n, (∀ k, clock k ≠ n) → ambient n = []) :
    flattenBlocks ambient = flattenBlocks localBlocks := by
  have prefixAt (n : Nat) : Word.blockPrefix ambient (clock n) =
      Word.blockPrefix localBlocks n := by
    induction n with
    | zero =>
      exact blockPrefix_constant ambient (Nat.zero_le _) (fun j _ below =>
        silent j (fun k eq => (Nat.not_lt_of_ge (strict.monotone (Nat.zero_le k))) (eq ▸ below)))
    | succ n ih =>
      have stop := blockPrefix_constant ambient (Nat.succ_le_of_lt (strict (Nat.lt_succ_self n)))
        (fun j after before => silent j (fun k eq => by
          by_cases early : k ≤ n
          · have le := strict.monotone early
            omega
          · have le := strict.monotone (show n + 1 ≤ k by omega)
            have bound : clock (n + 1) ≤ j := eq ▸ le
            exact (Nat.not_lt_of_ge bound) before))
      rw [stop, Word.blockPrefix_succ, Word.blockPrefix_succ, ih, atCut]
  have reaches (n : Nat) : n ≤ clock n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt ih (strict (Nat.lt_succ_self _)))
  apply le_antisymm
  · intro i a present
    obtain ⟨n, event⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing ambient) _ _).mp present
    apply (Word.chainUnion_get?_iff _ (blockPrefixes_increasing localBlocks) _ _).mpr
    refine ⟨n, ?_⟩
    have included := blockPrefixes_increasing ambient (reaches n) event
    change (Word.ofList (Word.blockPrefix ambient (clock n))).get? i = some a at included
    rwa [prefixAt] at included
  · intro i a present
    obtain ⟨n, event⟩ := (Word.chainUnion_get?_iff _ (blockPrefixes_increasing localBlocks) _ _).mp present
    apply (Word.chainUnion_get?_iff _ (blockPrefixes_increasing ambient) _ _).mpr
    refine ⟨clock n, ?_⟩
    rwa [prefixAt]

def WordReplay.rename {St Old New : Type} {oldStep : St → Old → St → Prop}
    {newStep : St → New → St → Prop} {initial : St} {w : Word Old}
    (run : WordReplay oldStep initial w) (label : Old → New)
    (legal : ∀ s a t, oldStep s a t → newStep s (label a) t) :
    WordReplay newStep initial (w.filterMap fun e => some (label e)) := by
  refine ⟨run.state, run.start, ?_, ?_⟩
  · intro n a seen
    rw [Word.get?_filterMap_some] at seen
    obtain ⟨e, eSeen, rfl⟩ := Option.map_eq_some_iff.mp seen
    exact legal _ _ _ (run.occurs n e eSeen)
  · intro n absent
    rw [Word.get?_filterMap_some] at absent
    cases h : w.get? n with
    | none => exact run.idle n h
    | some a => simp [h] at absent

end BlockClocks

section ObjectTransport

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.CanonicalObject

variable {Val Inv Resp X U S Acc WholeInv WholeResp H : Type} [DecidableEq X]

/-- An object projection may skip ambient cuts. This theorem supplies its
original shared-variable replay from the canonical witness under an ordered
transport of cut blocks. The hypotheses concern the schedule and its labelling,
not the legality of the resulting variable execution. -/
theorem canonical_cell_replay_from_clock
    (spec : VariableType Val Inv Resp)
    (tr : Nat → ExtAction Inv Resp) (witness : AtomicTraceWitness spec tr)
    (w : Word (ImplEvent Nat U S WholeInv WholeResp H))
    (schedule : CutSchedule Nat Acc) (address : Acc → X) (x : X)
    (label : ObjectAccess Inv Resp → SpecEvent Nat U S Acc)
    (step : Val → SpecEvent Nat U S Acc → Val → Prop)
    (respects : ∀ s a t, objectStep spec s a t → step s (label a) t)
    (clock : Nat → Nat) (strict : StrictMono clock)
    (transport : ∀ k,
      (abstractBlock w schedule (clock k)).filter (fun e => participates address e (.inr x)) =
        (objectBlockRows spec tr witness.blocks k).map (label ∘ Prod.fst))
    (empty : ∀ n, (∀ k, clock k ≠ n) →
      (abstractBlock w schedule n).filter (fun e => participates address e (.inr x)) = []) :
    Nonempty (WordReplay step spec.init
      ((contractWord schedule w).filter fun e => participates address e (.inr x))) := by
  have labels :
      ((contractWord schedule w).filter fun e => participates address e (.inr x)) =
        (flattenBlocks fun k => (objectBlockRows spec tr witness.blocks k).map Prod.fst).filterMap
          (fun a => some (label a)) := by
    unfold Word.filter
    rw [contractWord_eq_flatten, flattenBlocks_filterMap, flattenBlocks_filterMap]
    simp only [List.filterMap_eq_filter, List.filterMap_eq_map', List.map_map]
    exact flattenBlocks_of_clock _ _ clock strict transport empty
  rw [labels]
  exact ⟨(canonicalObjectReplay spec tr witness).rename label respects⟩

end ObjectTransport

section ObjectAmbientPositions

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.CanonicalObject

variable {Ambient LocalEvent : Type}

private theorem retained_count_strict (w : Word Ambient) (select : Ambient → Option LocalEvent)
    {i j : Nat} {a : LocalEvent} (kept : (w.get? i).bind select = some a) (lt : i < j) :
    w.count select i < w.count select j := by
  have bump : w.count select (i+1) = w.count select i + 1 := by
    simp [Word.count_succ, kept]
  have le : w.count select (i+1) ≤ w.count select j :=
    Word.rank_mono _ (Nat.succ_le_of_lt lt)
  omega

/-- Positions of the retained object interactions in the implementation.
The embedding and its coverage are derived from the actual word projection. -/
structure ObjectClock (w : Word Ambient) (select : Ambient → Option LocalEvent)
    (localTrace : Nat → LocalEvent) where
  position : Nat → Nat
  strict : StrictMono position
  atPosition : ∀ i, (w.get? (position i)).bind select = some (localTrace i)
  covers : ∀ n a, (w.get? n).bind select = some a → ∃ i, position i = n ∧ localTrace i = a

noncomputable def objectClockOfProjection
    (w : Word Ambient) (select : Ambient → Option LocalEvent) (tr : Nat → LocalEvent)
    (projection : w.filterMap select = Word.ofStream tr) :
    ObjectClock w select tr := by
  classical
  have events (i : Nat) : ∃ n, w.count select n = i ∧
      (w.get? n).bind select = some (tr i) := by
    apply (Word.filterMap_get?_iff w select i _).mp
    rw [projection]
    rfl
  let position := fun i => (events i).choose
  have index (i : Nat) := (events i).choose_spec.1
  have hit (i : Nat) := (events i).choose_spec.2
  refine ⟨position, ?_, hit, ?_⟩
  · intro i j order
    by_contra! reverse
    have count : w.count select (position j) ≤ w.count select (position i) :=
      Word.rank_mono _ reverse
    rw [index j, index i] at count
    omega
  · intro n a retained
    let i := w.count select n
    have atI : tr i = a := by
      have atProjected := Word.filterMap_at_count w select retained
      rw [projection] at atProjected
      exact Option.some.inj atProjected
    have equal : position i = n := by
      rcases Nat.lt_trichotomy (position i) n with lo | same | hi
      · have lt := retained_count_strict w select (hit i) lo
        rw [index i] at lt
        exact (Nat.lt_irrefl _ lt).elim
      · exact same
      · have lt := retained_count_strict w select retained hi
        rw [index i] at lt
        exact (Nat.lt_irrefl _ lt).elim
    exact ⟨i,equal,atI⟩

variable {Val Inv Resp : Type}

private theorem objectEvaluate_row_origin {spec : VariableType Val Inv Resp}
    {tr : Nat → ExtAction Inv Resp} {xs : List Nat} {s : Val}
    {a : ObjectAccess Inv Resp} {v : Val}
    (member : (a,v) ∈ (objectEvaluate spec tr s xs).1) :
    a.index ∈ xs ∧ tr a.index = .invoke a.port a.request := by
  induction xs generalizing s with
  | nil => cases member
  | cons i tail ih =>
    cases hit : tr i with
    | invoke p x =>
      simp only [objectEvaluate, hit] at member
      rcases List.mem_cons.mp member with eq | rest
      · cases eq
        exact ⟨by simp,hit⟩
      · obtain ⟨part, origin⟩ := ih rest
        exact ⟨List.mem_cons_of_mem _ part,origin⟩
    | stop =>
      simp only [objectEvaluate, hit] at member
      obtain ⟨part, origin⟩ := ih member
      exact ⟨List.mem_cons_of_mem _ part,origin⟩
    | respond =>
      simp only [objectEvaluate, hit] at member
      obtain ⟨part, origin⟩ := ih member
      exact ⟨List.mem_cons_of_mem _ part,origin⟩

/-- Every operation row is attached to an actual invocation and the cut
certified by the prior stop-aware atomic witness. -/
theorem canonical_row_window
    {spec : VariableType Val Inv Resp} {tr : Nat → ExtAction Inv Resp}
    (witness : AtomicTraceWitness spec tr) {k : Nat} {a : ObjectAccess Inv Resp} {v : Val}
    (member : (a,v) ∈ objectBlockRows spec tr witness.blocks k) :
    a.index < k+1 ∧ tr a.index = .invoke a.port a.request ∧
    (∀ s < k+1, tr s ≠ .stop a.port) ∧
    (∀ r, a.index < r → r < k+1 → ∀ y, tr r ≠ .respond a.port y) := by
  obtain ⟨owner, invoked⟩ := objectEvaluate_row_origin member
  obtain ⟨before,p,x,lookup,stops,replies⟩ := witness.invocation (k+1) a.index owner
  have eq : p = a.port := (ExtAction.invoke.inj (lookup.symm.trans invoked)).1
  subst p
  exact ⟨before,invoked,stops,replies⟩

/-- A local cut can be placed at the boundary before its next retained
object event in the implementation. No actual stop or matching reply can
intervene when those exit events are retained by the object projection. -/
theorem ambient_row_window
    {WholeInv WholeResp U S H : Type}
    {spec : VariableType Val Inv Resp} {tr : Nat → ExtAction Inv Resp}
    (witness : AtomicTraceWitness spec tr)
    {w : Word (ImplEvent Nat U S WholeInv WholeResp H)}
    {select : ImplEvent Nat U S WholeInv WholeResp H → Option (ExtAction Inv Resp)}
    (clock : ObjectClock w select tr)
    {k : Nat} {a : ObjectAccess Inv Resp} {v : Val}
    (member : (a,v) ∈ objectBlockRows spec tr witness.blocks k)
    (keepExit : ∀ j e, clock.position a.index < j → j < clock.position (k+1) →
      w.get? j = some e → LeavesBlocked a.port e →
      ∃ localEvent, select e = some localEvent ∧
        (localEvent = .stop a.port ∨ ∃ y, localEvent = .respond a.port y)) :
    clock.position a.index < clock.position (k+1) ∧
      ∀ j < clock.position (k+1), ¬ ClientExit w a.port (clock.position a.index) j := by
  obtain ⟨prior,_,noStop,noReply⟩ := canonical_row_window witness member
  refine ⟨clock.strict prior, ?_⟩
  intro j before exit
  obtain ⟨after,e,atJ,exits⟩ := exit
  obtain ⟨localEvent,kept,shape⟩ := keepExit j e after before atJ exits
  have selected : (w.get? j).bind select = some localEvent := by rw [atJ]; exact kept
  obtain ⟨l,lPosition,lEvent⟩ := clock.covers j localEvent selected
  have below : l < k+1 := by
    by_contra! reverse
    exact (Nat.not_lt_of_ge (clock.strict.monotone reverse)) (lPosition.symm ▸ before)
  have later : a.index < l := by
    by_contra! reverse
    exact (Nat.not_lt_of_ge (clock.strict.monotone reverse)) (lPosition.symm ▸ after)
  rcases shape with stop | ⟨y, reply⟩
  · exact noStop l below (lEvent.trans stop)
  · exact noReply l later below y (lEvent.trans reply)

end ObjectAmbientPositions

section CellAssembly

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.CanonicalObject

variable {X Acc U S WholeInv WholeResp H : Type} [DecidableEq X]
variable {Val Inv Resp : X → Type}

/-- The variable witness supplies its sequential operation blocks and their
ambient cuts. Heterogeneous variables keep their own state, request and
response types. -/
structure CellWitness (Val Inv Resp : Type) where
  spec : VariableType Val Inv Resp
  external : Nat → ExtAction Inv Resp
  atomic : AtomicTraceWitness spec external
  clock : Nat → Nat
  strict : StrictMono clock

private noncomputable def delayedBlock {Ev : Type}
    (clock : Nat → Nat) (blocks : Nat → List Ev) (n : Nat) : List Ev := by
  classical
  exact if h : ∃ k, clock k = n then blocks (Nat.find h) else []

private theorem delayedBlock_at {Ev : Type} (clock : Nat → Nat) (blocks : Nat → List Ev)
    (strict : StrictMono clock) (i : Nat) :
    delayedBlock clock blocks (clock i) = blocks i := by
  classical
  unfold delayedBlock
  split
  next found =>
    exact congrArg blocks (strict.injective (Nat.find_spec found))
  next missing =>
    exact (missing ⟨i,rfl⟩).elim

private theorem delayedBlock_empty {Ev : Type} (clock : Nat → Nat) (blocks : Nat → List Ev)
    (n : Nat) (missing : ∀ i, clock i ≠ n) :
    delayedBlock clock blocks n = [] := by
  classical
  have absent : ¬ ∃ k, clock k = n := by simpa using missing
  simp [delayedBlock, absent]

noncomputable def cellAccessBlock
    (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (x : X) (n : Nat) : List (Access Nat Acc) :=
  let v := witness x
  delayedBlock v.clock (fun k => (objectBlockRows v.spec v.external v.atomic.blocks k).map
    (tag x ∘ Prod.fst)) n

/-- A stable interleaving across variables: within each cut the enumeration
breaks ties between variables, and each variable keeps its own witness order. -/
noncomputable def mergeCellCuts
    (objects : List X) (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc) : CutSchedule Nat Acc :=
  fun n => objects.flatMap fun x => cellAccessBlock witness tag x n

omit [DecidableEq X] in
private theorem cellAccessBlock_tag
    (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (address : Acc → X) (tagged : ∀ x row, address (tag x row).op = x)
    {x n a} (member : a ∈ cellAccessBlock witness tag x n) : address a.op = x := by
  classical
  unfold cellAccessBlock at member
  dsimp only at member
  unfold delayedBlock at member
  split at member
  next has =>
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
    exact tagged x row.1
  next => cases member

theorem filter_cell_groups {Port : Type}
    (address : Acc → X) (group : X → List (Access Port Acc))
    (owned : ∀ x a, a ∈ group x → address a.op = x)
    (objects : List X) (unique : objects.Nodup) (x : X) :
    (objects.flatMap group).filter (fun a => decide (address a.op = x)) =
      if x ∈ objects then group x else [] := by
  induction objects with
  | nil => simp
  | cons y tail ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    have here : (group y).filter (fun a => decide (address a.op = x)) =
        if y = x then group y else [] := by
      by_cases eq : y = x
      · rw [ite_eq_left eq]
        exact List.filter_eq_self.mpr (fun a ha => decide_eq_true ((owned y a ha).trans eq))
      · rw [ite_eq_right eq]
        exact List.filter_eq_nil_iff.mpr (fun a ha => by simp [owned y a ha,eq])
    rw [List.flatMap_cons, List.filter_append, here, ih tailUnique]
    by_cases equal : y = x
    · subst y; simp [fresh]
    · simp [equal, Ne.symm equal]

private theorem mergeCellCuts_projection
    (objects : List X) (unique : objects.Nodup) (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (address : Acc → X) (tagged : ∀ x row, address (tag x row).op = x)
    (w : Word (ImplEvent Nat U S WholeInv WholeResp H)) (x : X) (present : x ∈ objects)
    (n : Nat) :
    (abstractBlock w (mergeCellCuts objects witness tag) n).filter
        (fun a => participates address a (.inr x)) =
      (cellAccessBlock witness tag x n).map SpecEvent.ofAccess := by
  rw [abstractBlock, List.filter_append, List.filter_map]
  have unrelated : (((w.get? n).toList.flatMap
      (ImplEvent.toSpecList (Acc := Acc))).filter (fun a => participates address a (.inr x))) = [] := by
    cases w.get? n with
    | none => rfl
    | some a => cases a <;> rfl
  have atPorts := filter_cell_groups address (fun x => cellAccessBlock witness tag x n)
    (fun _ _ member => cellAccessBlock_tag witness tag address tagged member) objects unique x
  change List.map SpecEvent.ofAccess
      ((mergeCellCuts objects witness tag n).filter (fun a => decide (address a.op = x))) ++ _ = _
  rw [unrelated, List.append_nil, show
    (mergeCellCuts objects witness tag n).filter (fun a => decide (address a.op = x)) =
      cellAccessBlock witness tag x n from by simpa [mergeCellCuts, present] using atPorts]

/-- A merged bank of object schedules gives an actual sequential replay for
each variable of the reconstructed shared-memory machine. -/
theorem mergeCellCuts_replay
    (objects : List X) (unique : objects.Nodup)
    (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (address : Acc → X) (tagged : ∀ x row, address (tag x row).op = x)
    (w : Word (ImplEvent Nat U S WholeInv WholeResp H))
    (step : (x : X) → Val x → SpecEvent Nat U S Acc → Val x → Prop)
    (respects : ∀ x s a t, objectStep (witness x).spec s a t →
      step x s (SpecEvent.ofAccess (tag x a)) t)
    (x : X) (present : x ∈ objects) :
    Nonempty (WordReplay (step x) (witness x).spec.init
      ((contractWord (mergeCellCuts objects witness tag) w).filter
        fun e => participates address e (.inr x))) := by
  let cell := witness x
  have projected := mergeCellCuts_projection objects unique witness tag address tagged w x present
  refine canonical_cell_replay_from_clock cell.spec cell.external cell.atomic w _ address x
    (fun row => SpecEvent.ofAccess (tag x row)) (step x) (respects x) cell.clock cell.strict ?_ ?_
  · intro k
    rw [projected, cellAccessBlock, delayedBlock_at _ _ cell.strict]
    rw [List.map_map]
    rfl
  · intro n absent
    rw [projected, cellAccessBlock, delayedBlock_empty _ _ _ absent]
    rfl

end CellAssembly

section IndexedSchedule

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc : Type}

/-- Store the invocation index alongside each access in its chosen cut block. -/
abbrev IndexedCuts (P Acc : Type) := Nat → List (Nat × Access P Acc)

structure IndexedCuts.Valid (cuts : IndexedCuts P Acc) : Prop where
  after : ∀ k i a, (i,a) ∈ cuts k → i < k
  noDuplicate : ∀ k, (cuts k).Nodup
  uniqueCall : ∀ i k l a b, (i,a) ∈ cuts k → (i,b) ∈ cuts l → k = l ∧ a = b

/-- A call-indexed view of the same chosen blocks. Lookup retains its original
ambient cut without changing the order of the blocks themselves. -/
noncomputable def IndexedCuts.lookup (cuts : IndexedCuts P Acc) : SelectedCuts P Acc :=
  fun i => by
    classical
    exact if h : ∃ pair : Access P Acc × Nat, (i,pair.1) ∈ cuts pair.2 then some h.choose else none

theorem IndexedCuts.lookup_iff {cuts : IndexedCuts P Acc} (valid : cuts.Valid)
    {i k a} : cuts.lookup i = some (a,k) ↔ (i,a) ∈ cuts k := by
  classical
  unfold IndexedCuts.lookup
  split
  next has =>
    constructor
    · intro eq
      have pair := Option.some.inj eq
      simpa only [pair] using has.choose_spec
    · intro ha
      obtain ⟨cut, access⟩ := valid.uniqueCall i has.choose.2 k has.choose.1 a has.choose_spec ha
      exact congrArg some (Prod.ext access cut)
  next absent =>
    constructor
    · intro h; cases h
    · intro ha; exact (absent ⟨(a,k),ha⟩).elim

/-- The per-index records obtained from the object evidence yield exactly the
set of accesses at each supplied ambient cut. The supplied order is retained
by the actual schedule, rather than sorting equal-cut accesses by call index. -/
theorem IndexedCuts.sameCalls
    {cuts : IndexedCuts P Acc} (valid : cuts.Valid)
    {w : Word (ImplEvent P U S Inv Resp H)}
    (records : RecordedCalls (windowsFromPlacement cuts.lookup w) w) (k : Nat) :
    ((cuts k).map Prod.snd).Perm
      (recordedSchedule (windowsFromPlacement cuts.lookup w)
        (recordedCut (windowsFromPlacement cuts.lookup w)) k) := by
  let entries := windowsFromPlacement cuts.lookup w
  let atK := fun i => (cuts.lookup i).bind fun (a,j) => if j = k then some (i,a) else none
  let indexOrder := (List.range k).filterMap atK
  have membership : ∀ i a, (i,a) ∈ indexOrder ↔ (i,a) ∈ cuts k := by
    intro i a
    constructor
    · intro member
      obtain ⟨j,_,computed⟩ := List.mem_filterMap.mp member
      obtain ⟨⟨b,l⟩,known,hit⟩ := Option.bind_eq_some_iff.mp computed
      change (if l = k then some (j,b) else none) = some (i,a) at hit
      split at hit
      next eq =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj hit)
        subst l
        exact (IndexedCuts.lookup_iff valid).mp known
      next => cases hit
    · intro member
      refine List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (valid.after k i a member),?_⟩
      simp [atK, (IndexedCuts.lookup_iff valid).mpr member]
  have noDuplicate : indexOrder.Nodup := by
    apply List.pairwise_filterMap.mpr
    apply List.pairwise_lt_range.imp
    intro i j less left leftFound right rightFound equal
    have fstAt {n row} (hit : atK n = some row) : row.1 = n := by
      obtain ⟨⟨b,l⟩,_, eq⟩ := Option.bind_eq_some_iff.mp hit
      change (if l = k then some (n,b) else none) = some row at eq
      split at eq
      · exact congrArg Prod.fst (Option.some.inj eq).symm
      · cases eq
    exact Nat.ne_of_lt less ((fstAt leftFound).symm.trans (equal ▸ fstAt rightFound))
  have perm : (cuts k).Perm indexOrder := by
    apply (List.perm_ext_iff_of_nodup (valid.noDuplicate k) noDuplicate).mpr
    rintro ⟨i,a⟩
    exact (membership i a).symm
  have eqSchedule (indices : List Nat) :
      (indices.filterMap atK).map Prod.snd =
      schedule (recordedCut entries) (indices.filterMap fun i => (entries i).map Prod.fst) k := by
    induction indices with
    | nil => rfl
    | cons i tail ih =>
      cases selected : cuts.lookup i with
      | none =>
        have entry : entries i = none := by simp [entries, windowsFromPlacement, selected]
        simpa [atK,selected,entry] using ih
      | some pair =>
        obtain ⟨a,j⟩ := pair
        let call : Call P Acc := ⟨a,i,windowEnd w a.port i j⟩
        have entry : entries i = some (call,j) := by simp [entries,windowsFromPlacement,selected,call]
        have whereAt : recordedCut entries call = j := recordedCut_ok records entry
        by_cases eq : k = j
        · have head : atK i = some (i,a) := by simp [atK,selected,eq.symm]
          simp only [List.filterMap_cons, head, entry, Option.map_some, List.map_cons,
            schedule, addAccessAt, whereAt, ite_eq_left eq]
          exact congrArg (a :: ·) ih
        · have head : atK i = none := by simp [atK,selected,Ne.symm eq]
          simpa only [List.filterMap_cons, head, entry, Option.map_some, schedule,
            addAccessAt, whereAt, ite_eq_right eq] using ih
  change List.Perm _ (schedule (recordedCut entries) (recordedCalls entries k) k)
  rw [recordedCalls, ← eqSchedule]
  exact perm.map Prod.snd

end IndexedSchedule

section IndexedCellBank

open DistributedAlgorithms.IOA
open DistributedAlgorithms.SharedMemory.CanonicalObject
open DistributedAlgorithms.SharedMemory.AtomicComposition (Completes)

variable {X Acc U S WholeInv WholeResp H : Type} [DecidableEq X]
variable {Val Inv Resp : X → Type}

/-- Add the ambient invocation index to the heterogeneous bank of ordered
cell operations. The index determines the client's call record. -/
noncomputable def mergeIndexedCellCuts
    (objects : List X) (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (origin : X → Nat → Nat)
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc) : IndexedCuts Nat Acc :=
  fun n => objects.flatMap fun x =>
    let v := witness x
    delayedBlock v.clock (fun k => (objectBlockRows v.spec v.external v.atomic.blocks k).map
      (fun row => (origin x row.1.index, tag x row.1))) n

omit [DecidableEq X] in
theorem mergeIndexedCellCuts_schedule
    (objects : List X) (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (origin : X → Nat → Nat)
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc) (n : Nat) :
    (mergeIndexedCellCuts objects witness origin tag n).map Prod.snd =
      mergeCellCuts objects witness tag n := by
  classical
  simp only [mergeIndexedCellCuts, mergeCellCuts, List.map_flatMap]
  congr 1
  funext x
  simp only [cellAccessBlock]
  unfold delayedBlock
  split
  · simp [List.map_map, Function.comp_def]
  · rfl

/-- Safety of the reconstructed shared-memory execution from the canonical
object witnesses and actual wrapped client transitions, with the explicit
ambient placement and client/object interface contracts. -/
theorem substitution_from_cell_witnesses
    {Local : Nat → Type} {initial : (p : Nat) → Local p}
    {visible : (p : Nat) → Local p → U → Local p → Prop}
    {invokes : (p : Nat) → Local p → WholeInv → Prop}
    {returns : (p : Nat) → Local p → WholeInv → WholeResp → Local p → Prop}
    {w : Word (ImplEvent Nat U S WholeInv WholeResp H)}
    (objects : List X) (unique : objects.Nodup) (all : ∀ x, x ∈ objects)
    (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    (origin : X → Nat → Nat)
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (address : Acc → X) (tagged : ∀ x row, address (tag x row).op = x)
    (indexed : (mergeIndexedCellCuts objects witness origin tag).Valid)
    (placed : PlacementWindows (mergeIndexedCellCuts objects witness origin tag).lookup w)
    (runs : ∀ p, WordReplay (BlockingStep p (visible p) (invokes p) (returns p))
      (.running (initial p)) w)
    (request : Acc → WholeInv) (result : Acc → WholeResp)
    (contracts : ∀ p, ClientObjectContract (runs p)
      (windowsFromPlacement (mergeIndexedCellCuts objects witness origin tag).lookup w) request result)
    (portCases : ∀ p, Completes (InvokesAt p) (RepliesAt p) w ∨
      ∃ n label, w.get? n = some (.stop p label))
    (cellStep : (x : X) → Val x → SpecEvent Nat U S Acc → Val x → Prop)
    (respects : ∀ x s a t, objectStep (witness x).spec s a t →
      cellStep x s (SpecEvent.ofAccess (tag x a)) t) :
    Nonempty (WordReplay
      (jointStep (participates address) (coordinateStep
        (fun p => OriginalClientStep p (visible p) (fun s op t => returns p s (request op) (result op) t))
        cellStep))
      (rebuiltInitial initial (fun x => (witness x).spec.init))
      (contractWord (mergeCellCuts objects witness tag) w)) ∧
    (contractWord (mergeCellCuts objects witness tag) w).filterMap SpecEvent.toExtern =
      w.filterMap ImplEvent.toExtern := by
  classical
  have window := windowsFromPlacement_valid placed
  have records := records_of_wrapper window runs
  have sameCalls (k : Nat) : (mergeCellCuts objects witness tag k).Perm
      (recordedSchedule (windowsFromPlacement (mergeIndexedCellCuts objects witness origin tag).lookup w)
        (recordedCut (windowsFromPlacement (mergeIndexedCellCuts objects witness origin tag).lookup w)) k) := by
    rw [← mergeIndexedCellCuts_schedule objects witness origin tag]
    exact IndexedCuts.sameCalls indexed records k
  have replay := substitution_replays_actual_clients (P := Nat) (X := X)
    (Local := Local) (Cell := Val) window runs request result contracts portCases
    address (mergeCellCuts objects witness tag) sameCalls cellStep (fun x => (witness x).spec.init)
    (fun x => Classical.choice (mergeCellCuts_replay objects unique witness tag address tagged w cellStep
      respects x (all x)))
  exact replay

omit [DecidableEq X] in
/-- The object bank's chosen rows inherit ambient cut legality from the
actual object projections. Routing needs to reflect an invocation's
endpoint and retain any exit that can close its recorded port window. -/
theorem cell_bank_placements
    (objects : List X)
    (witness : (x : X) → CellWitness (Val x) (Inv x) (Resp x))
    {w : Word (ImplEvent Nat U S WholeInv WholeResp H)}
    (select : (x : X) → ImplEvent Nat U S WholeInv WholeResp H →
      Option (ExtAction (Inv x) (Resp x)))
    (clock : ∀ x, ObjectClock w (select x) (witness x).external)
    (clockCut : ∀ x k, (witness x).clock k = (clock x).position (k+1))
    (tag : (x : X) → ObjectAccess (Inv x) (Resp x) → Access Nat Acc)
    (portTag : ∀ x row, (tag x row).port = row.port)
    (reflectInvoke : ∀ x e p input, select x e = some (.invoke p input) →
      ∃ request, e = .inv p request)
    (reflectExit : ∀ x k row v, (row,v) ∈ objectBlockRows (witness x).spec
      (witness x).external (witness x).atomic.blocks k →
      ∀ j e, (clock x).position row.index < j → j < (clock x).position (k+1) →
        w.get? j = some e → LeavesBlocked row.port e →
        ∃ localEvent, select x e = some localEvent ∧
          (localEvent = .stop row.port ∨ ∃ y, localEvent = .respond row.port y))
    (valid : (mergeIndexedCellCuts objects witness (fun x => (clock x).position) tag).Valid) :
    PlacementWindows (mergeIndexedCellCuts objects witness (fun x => (clock x).position) tag).lookup w := by
  classical
  let indexed := mergeIndexedCellCuts objects witness (fun x => (clock x).position) tag
  have atRow {i cut : Nat} {a : Access Nat Acc} (hit : indexed.lookup i = some (a,cut)) :
      ∃ x k row v, (row,v) ∈ objectBlockRows (witness x).spec (witness x).external
        (witness x).atomic.blocks k ∧ i = (clock x).position row.index ∧
        a = tag x row ∧ cut = (clock x).position (k+1) := by
    have chosen := (IndexedCuts.lookup_iff valid).mp hit
    obtain ⟨x, _, fromCell⟩ := List.mem_flatMap.mp chosen
    change (i,a) ∈ delayedBlock (witness x).clock (fun k =>
      (objectBlockRows (witness x).spec (witness x).external (witness x).atomic.blocks k).map
        (fun row => ((clock x).position row.1.index, tag x row.1))) cut at fromCell
    unfold delayedBlock at fromCell
    split at fromCell
    next mapped =>
      obtain ⟨⟨row,v⟩, inRows, pair⟩ := List.mem_map.mp fromCell
      have eq := Prod.mk.inj pair
      exact ⟨x, Nat.find mapped, row, v, inRows, eq.1.symm, eq.2.symm,
        (Nat.find_spec mapped).symm.trans (clockCut x _)⟩
    next => cases fromCell
  refine ⟨?_, ?_, ?_⟩
  · intro i a cut source
    obtain ⟨x,k,row,v,chosen,rfl,rfl,_⟩ := atRow source
    have inLocal := (canonical_row_window (witness x).atomic chosen).2.1
    have atI := (clock x).atPosition row.index
    rw [inLocal] at atI
    obtain ⟨e, actual, retained⟩ := Option.bind_eq_some_iff.mp atI
    obtain ⟨request,rfl⟩ := reflectInvoke x e row.port row.request retained
    exact ⟨request, portTag x row ▸ actual⟩
  · intro i a cut source
    obtain ⟨x,k,row,v,chosen,rfl,_,rfl⟩ := atRow source
    exact (clock x).strict (canonical_row_window (witness x).atomic chosen).1
  · intro i a cut source j before
    obtain ⟨x,k,row,v,chosen,rfl,rfl,rfl⟩ := atRow source
    rw [portTag]
    exact (ambient_row_window (witness x).atomic (clock x) chosen
      (reflectExit x k row v chosen)).2 j before

end IndexedCellBank

section ReadyEnablement

open DistributedAlgorithms.IOA

variable {P U S Inv Resp H Acc Local : Type}

def clientCommand (request : Acc → Inv) :
    SpecEvent P U S Acc → Option (ImplEvent P U S Inv Resp H)
  | .user p u => some (.user p u)
  | .access p op => some (.inv p (request op))
  | .stop _ _ => none

/-- A runnable original process step is still available at a ready wrapped
process. User and retained local actions are unchanged, and an enabled
access becomes the corresponding invocation. Stop inputs are not process
task occurrences. -/
theorem ready_enablement_reflects
    {p : P} {visible : Local → U → Local → Prop}
    {invokes : Local → Inv → Prop} {returns : Local → Inv → Resp → Local → Prop}
    (request : Acc → Inv) (result : Acc → Resp)
    (invocationReady : ∀ s op t,
      returns s (request op) (result op) t → invokes s (request op))
    {s : Local} {a : SpecEvent P U S Acc} {t : OriginalPhase Local}
    (original : OriginalClientStep p visible
      (fun s op t => returns s (request op) (result op) t) (.active s) a t)
    {command : ImplEvent P U S Inv Resp H} (emits : clientCommand request a = some command) :
    ∃ next, BlockingStep p visible invokes returns (.running s) command next := by
  cases original with
  | visible legal =>
    cases Option.some.inj emits
    exact ⟨_, BlockingStep.visible legal⟩
  | access legal =>
    cases Option.some.inj emits
    exact ⟨_, BlockingStep.invoke (invocationReady _ _ _ legal)⟩
  | stop => cases emits

end ReadyEnablement

section BoundaryRanks

open DistributedAlgorithms.IOA

/-- The rank of a projected trace at a cut is exactly the size of the
projection of the finite block prefix preceding that cut. -/
theorem count_at_blockOffset {Ev Image : Type} (blocks : Nat → List Ev)
    (select : Ev → Option Image) (n : Nat) :
    (flattenBlocks blocks).count select (Word.blockOffset blocks n) =
      ((Word.blockPrefix blocks n).filterMap select).length := by
  let xs := Word.blockPrefix blocks n
  let prefixWord := Word.ofList xs
  have eqAt (i : Nat) (hi : i < xs.length) :
      prefixWord.get? i = (flattenBlocks blocks).get? i := by
    have used : prefixWord.get? i = some xs[i] := List.getElem?_eq_getElem hi
    exact used.trans ((Word.chainUnion_get?_iff _ (blockPrefixes_increasing blocks) i _).mpr
      ⟨n,used⟩).symm
  have eqCount (i : Nat) (hi : i ≤ xs.length) :
      prefixWord.count select i = (flattenBlocks blocks).count select i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [Word.count_succ, Word.count_succ, ih (by omega), eqAt i (by omega)]
  have tail : ∀ i ≥ xs.length, (prefixWord.get? i).bind select = none := by
    intro i hi
    exact congrArg (fun s => s.bind select) (List.getElem?_eq_none hi)
  obtain ⟨result, rank, eq⟩ := Word.filterMap_finite_of_tail prefixWord select xs.length tail
  have same : xs.filterMap select = result := by
    rw [Word.filterMap_ofList] at eq
    have forward := (Word.ofList_le_ofList_iff ..).mp eq.le
    have reverse := (Word.ofList_le_ofList_iff ..).mp eq.symm.le
    exact forward.eq_of_length (Nat.le_antisymm forward.length_le reverse.length_le)
  change (flattenBlocks blocks).count select (Word.blockOffset blocks n) =
    (xs.filterMap select).length
  rw [← Word.blockPrefix_length, ← eqCount xs.length le_rfl, same, rank]

end BoundaryRanks

end DistributedAlgorithms.SharedMemory.AtomicSubstitution
