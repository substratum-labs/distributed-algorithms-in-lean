import DistributedAlgorithms.SharedMemory.RegisterPrecedence.DownsetReplay

/-!
Finite-history instance of the atomic read/write-register partial-order
criterion (MIT 6.852 Lecture 18, pp. 27–28).

Given a well-formed, complete finite register history `h`, an enumeration
`ops` of its selected calls (`Selection h ops`), and a strict partial order
`before` satisfying write comparability, real-time compatibility, write
acknowledgements, and latest-preceding-write read values, we derive:
* finite predecessor sets from the finite selected-call enumeration,
* physical cuts `Timing.cut` and tie-breaking order `Timing.linearBefore`,
* a stable permutation sort covering every operation without duplicates,
* sequential register replay via `stateAfter_eq_latest` over strict prefixes,
* an `IntervalWitness` with in-window cuts, and
* a `Linearization` via `interval_sound`.
-/

namespace DistributedAlgorithms.SharedMemory.RegisterPrecedence

open DistributedAlgorithms.SharedMemory.AtomicHistory

/-- Sequential transition relation of a single atomic read/write register. -/
def registerStep {Val : Type} (state : Val) (inp : Input Val) (out : Output Val)
    (next : Val) : Prop :=
  transition state inp = (out, next)

/-- Every invocation event in `h` has a matching observed response in `h`. -/
def AllCompleted {Inp Out : Type} (h : History Inp Out) : Prop :=
  ∀ i : Fin h.length, (h.get i).isInvocation = true →
    ∃ r : Fin h.length, ObservedResponse h (h.get i).key r

/-- The finite-history partial-order criterion for an atomic read/write
register with initial value `initial` over a well-formed complete history `h`
and its selected calls `ops`. -/
structure RegisterCriterion {Val : Type} (initial : Val)
    (h : History (Input Val) (Output Val)) (ops : List (Chosen h)) where
  /-- Well-formedness and valid selection of calls in `h`. -/
  selection : Selection h ops
  /-- All invoked calls in `h` are completed. -/
  allCompleted : AllCompleted h
  /-- Strict partial order on the actual operations enumerated by `ops`. -/
  before : Fin ops.length → Fin ops.length → Prop
  trans : ∀ {a b c}, before a b → before b c → before a c
  irrefl : ∀ a, ¬ before a a
  /-- Every write is comparable with every distinct operation. -/
  writeComparable : ∀ {w a : Fin ops.length} {v : Val},
    writtenValue (ops.get w).input = some v → w ≠ a → before w a ∨ before a w
  /-- Real-time compatibility: if `b` finishes before `a` starts, `a` cannot precede `b`. -/
  realTimeCompatible : ∀ {a b : Fin ops.length},
    RealTime h (ops.get b) (ops.get a) → ¬ before a b
  /-- Every write returns `ack`. -/
  writeAck : ∀ (w : Fin ops.length) (v : Val),
    (ops.get w).input = .write v → (ops.get w).output = .ack
  /-- Every read returns the value of the latest preceding write in `before`,
  or `initial` when no write precedes it. -/
  readLatest : ∀ (r : Fin ops.length),
    (ops.get r).input = .read →
    ∃ returned : Val, (ops.get r).output = .value returned ∧
      ((returned = initial ∧
          ∀ (w : Fin ops.length) (v : Val),
            writtenValue (ops.get w).input = some v → ¬ before w r) ∨
        ∃ w : Fin ops.length,
          writtenValue (ops.get w).input = some returned ∧ before w r ∧
          ∀ (w' : Fin ops.length) (v : Val),
            writtenValue (ops.get w').input = some v → before w' r →
              w' = w ∨ before w' w)

section Helpers

private theorem option_eq_some_get {α : Type} :
    ∀ (o : Option α) (h : o.isSome = true), o = some (o.get h)
  | none, h => Bool.noConfusion h
  | some _, _ => rfl

private theorem list_get_mem {α : Type} :
    ∀ (l : List α) (i : Fin l.length), l.get i ∈ l
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self
  | _ :: xs, ⟨i + 1, hi⟩ =>
    List.mem_cons_of_mem _ (list_get_mem xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩)

private theorem nodup_map_get_inj {α β : Type} (f : α → β) {l : List α}
    (h : (l.map f).Nodup) {i j : Fin l.length} (heq : f (l.get i) = f (l.get j)) :
    i = j := by
  induction l with
  | nil => exact Fin.elim0 i
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp h
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => rfl
    | ⟨0, _⟩, ⟨j + 1, hj⟩ =>
      have hmem : f (xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩) ∈ xs.map f :=
        List.mem_map.mpr ⟨xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩,
          list_get_mem xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩, rfl⟩
      change f x = f (xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩) at heq
      rw [← heq] at hmem
      exact False.elim (hx hmem)
    | ⟨i + 1, hi⟩, ⟨0, _⟩ =>
      have hmem : f (xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩) ∈ xs.map f :=
        List.mem_map.mpr ⟨xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩,
          list_get_mem xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩
      change f (xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩) = f x at heq
      rw [heq] at hmem
      exact False.elim (hx hmem)
    | ⟨i + 1, hi⟩, ⟨j + 1, hj⟩ =>
      change f (xs.get ⟨i, Nat.lt_of_succ_lt_succ hi⟩) =
        f (xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩) at heq
      have hsub := ih hxs (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
        (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩) heq
      exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hsub))

/-- Canonical index enumeration of a finite list. -/
private def allIndices {α : Type} : (l : List α) → List (Fin l.length)
  | [] => []
  | _ :: xs => ⟨0, Nat.zero_lt_succ _⟩ :: (allIndices xs).map Fin.succ

private theorem allIndices_mem {α : Type} :
    ∀ (l : List α) (i : Fin l.length), i ∈ allIndices l
  | [], i => Fin.elim0 i
  | _ :: _, ⟨0, _⟩ => List.mem_cons_self
  | _ :: xs, ⟨i + 1, hi⟩ =>
    List.mem_cons_of_mem _
      (List.mem_map.mpr ⟨⟨i, Nat.lt_of_succ_lt_succ hi⟩,
        allIndices_mem xs ⟨i, Nat.lt_of_succ_lt_succ hi⟩, rfl⟩)

private theorem allIndices_nodup {α : Type} :
    ∀ (l : List α), (allIndices l).Nodup
  | [] => List.Pairwise.nil
  | _ :: xs => by
    apply List.nodup_cons.mpr
    constructor
    · intro hMem
      rcases List.mem_map.mp hMem with ⟨j, _, hj⟩
      exact Nat.succ_ne_zero j.val (congrArg Fin.val hj)
    · exact List.pairwise_map.mpr
        ((allIndices_nodup xs).imp
          (fun hne heq => hne (Fin.ext (Nat.succ.inj (congrArg Fin.val heq)))))

private theorem allIndices_map_get {α : Type} :
    ∀ (l : List α), (allIndices l).map l.get = l
  | [] => rfl
  | x :: xs => by
    change x :: ((allIndices xs).map Fin.succ).map (x :: xs).get = x :: xs
    rw [List.map_map]
    have hfun : ((x :: xs).get ∘ Fin.succ) = xs.get := funext fun _ => rfl
    rw [hfun, allIndices_map_get xs]

private theorem chosen_response_isSome {Val : Type} {h : History (Input Val) (Output Val)}
    (complete : AllCompleted h) {a : Chosen h} (valid : a.Valid) :
    a.response.isSome = true := by
  have hInv : (h.get a.invocation).isInvocation = true := by
    rw [valid.1]
    rfl
  obtain ⟨r, hr⟩ := complete a.invocation hInv
  have hKey : (h.get a.invocation).key = a.key := by
    rw [valid.1]
    rfl
  rw [hKey] at hr
  cases hResp : a.response with
  | none =>
    have hNone := valid.2
    rw [hResp] at hNone
    dsimp only at hNone
    exact False.elim (hNone r hr)
  | some _ => rfl

private theorem pairwise_get {α : Type} {R : α → α → Prop} :
    ∀ {l : List α}, l.Pairwise R →
      ∀ {i j : Fin l.length}, i.val < j.val → R (l.get i) (l.get j)
  | [], _, i, _, _ => Fin.elim0 i
  | _ :: _, _, ⟨0, _⟩, ⟨0, _⟩, hLt => absurd hLt (Nat.lt_irrefl 0)
  | _ :: xs, hPair, ⟨0, _⟩, ⟨j + 1, hj⟩, _ =>
    (List.pairwise_cons.mp hPair).1 (xs.get ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
      (list_get_mem xs ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
  | _ :: _, _, ⟨_ + 1, _⟩, ⟨0, _⟩, hLt => absurd hLt (Nat.not_lt_zero _)
  | _ :: _xs, hPair, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hLt =>
    pairwise_get (List.pairwise_cons.mp hPair).2
      (i := ⟨i, Nat.lt_of_succ_lt_succ hi⟩)
      (j := ⟨j, Nat.lt_of_succ_lt_succ hj⟩)
      (Nat.lt_of_succ_lt_succ hLt)

private theorem replay_writeAck {Val : Type} {h : History (Input Val) (Output Val)} :
    ∀ {state : Val} {l : List (Chosen h)},
      Replay registerStep state l →
      ∀ (w : Fin l.length) (v : Val), (l.get w).input = .write v → (l.get w).output = .ack
  | _, [], _, w, _, _ => Fin.elim0 w
  | _, a :: _, hReplay, ⟨0, _⟩, v, hInp => by
    obtain ⟨_, hStep, _⟩ := hReplay
    change a.input = .write v at hInp
    unfold registerStep at hStep
    rw [hInp] at hStep
    exact (Prod.mk.inj hStep).1.symm
  | _, _ :: _, hReplay, ⟨k + 1, hk⟩, v, hInp => by
    obtain ⟨_, _, hRest⟩ := hReplay
    exact replay_writeAck hRest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ v hInp

private theorem replay_readLatest {Val : Type} {h : History (Input Val) (Output Val)} :
    ∀ {state : Val} {l : List (Chosen h)},
      Replay registerStep state l →
      ∀ (r : Fin l.length), (l.get r).input = .read →
        ∃ returned : Val, (l.get r).output = .value returned ∧
          ((returned = state ∧
              ∀ (w : Fin l.length) (v : Val),
                writtenValue (l.get w).input = some v → ¬ w.val < r.val) ∨
            ∃ w : Fin l.length,
              writtenValue (l.get w).input = some returned ∧ w.val < r.val ∧
              ∀ (w' : Fin l.length) (v : Val),
                writtenValue (l.get w').input = some v → w'.val < r.val →
                  w' = w ∨ w'.val < w.val)
  | _, [], _, r, _ => Fin.elim0 r
  | state, a :: _, hReplay, ⟨0, _⟩, hInp => by
    obtain ⟨_, hStep, _⟩ := hReplay
    change a.input = .read at hInp
    unfold registerStep at hStep
    rw [hInp] at hStep
    refine ⟨state, (Prod.mk.inj hStep).1.symm, Or.inl ⟨rfl, ?_⟩⟩
    intro w _ _ hLt
    exact Nat.not_lt_zero w.val hLt
  | state, a :: _, hReplay, ⟨k + 1, hk⟩, hInp => by
    obtain ⟨next, hStep, hRest⟩ := hReplay
    obtain ⟨returned, hOut, hCases⟩ :=
      replay_readLatest hRest ⟨k, Nat.lt_of_succ_lt_succ hk⟩ hInp
    refine ⟨returned, hOut, ?_⟩
    rcases hCases with ⟨hReturned, hNoWrite⟩ | ⟨w, hW, hWLt, hMax⟩
    · subst returned
      cases haInp : a.input with
        | read =>
          unfold registerStep at hStep
          rw [haInp] at hStep
          have hNextEq : state = next := (Prod.mk.inj hStep).2
          left
          refine ⟨hNextEq.symm, ?_⟩
          intro w v hWrite hLt
          match w with
          | ⟨0, _⟩ =>
            change writtenValue a.input = some v at hWrite
            rw [haInp] at hWrite
            cases hWrite
          | ⟨j + 1, hj⟩ =>
            exact hNoWrite ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v hWrite (Nat.lt_of_succ_lt_succ hLt)
        | write v =>
          unfold registerStep at hStep
          rw [haInp] at hStep
          have hNextEq : v = next := (Prod.mk.inj hStep).2
          right
          refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, Nat.zero_lt_succ k, ?_⟩
          · change writtenValue a.input = some next
            rw [haInp, hNextEq]
            rfl
          · intro w' v' hWrite' hLt'
            match w' with
            | ⟨0, _⟩ => exact Or.inl rfl
            | ⟨j + 1, hj⟩ =>
              exact False.elim
                (hNoWrite ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v' hWrite' (Nat.lt_of_succ_lt_succ hLt'))
    · right
      refine ⟨w.succ, hW, Nat.succ_lt_succ hWLt, ?_⟩
      intro w' v' hWrite' hLt'
      match w' with
      | ⟨0, _⟩ => exact Or.inr (Nat.zero_lt_succ w.val)
      | ⟨j + 1, hj⟩ =>
        rcases hMax ⟨j, Nat.lt_of_succ_lt_succ hj⟩ v' hWrite' (Nat.lt_of_succ_lt_succ hLt') with
          hEq | hLt
        · left
          exact Fin.ext (congrArg Nat.succ (congrArg Fin.val hEq))
        · exact Or.inr (Nat.succ_lt_succ hLt)

end Helpers

namespace RegisterCriterion

variable {Val : Type} {initial : Val}
variable {h : History (Input Val) (Output Val)} {ops : List (Chosen h)}
variable (c : RegisterCriterion initial h ops)

include c

theorem chosen_valid (a : Fin ops.length) : (ops.get a).Valid :=
  c.selection.2.1 (ops.get a) (list_get_mem ops a)

/-- Explicit response event position in `h` for each selected operation. -/
def responsePos (a : Fin ops.length) : Fin h.length :=
  (ops.get a).response.get (chosen_response_isSome c.allCompleted (c.chosen_valid a))

theorem response_eq_some (a : Fin ops.length) :
    (ops.get a).response = some (c.responsePos a) :=
  option_eq_some_get (ops.get a).response
    (chosen_response_isSome c.allCompleted (c.chosen_valid a))

theorem invocation_event (a : Fin ops.length) :
    h.get (ops.get a).invocation = .invoke (ops.get a).key (ops.get a).input :=
  (c.chosen_valid a).1

theorem invocation_lt_response (a : Fin ops.length) :
    (ops.get a).invocation < c.responsePos a := by
  have hValid := (c.chosen_valid a).2
  rw [c.response_eq_some a] at hValid
  exact hValid.1

theorem response_event (a : Fin ops.length) :
    h.get (c.responsePos a) = .respond (ops.get a).key (ops.get a).output := by
  have hValid := (c.chosen_valid a).2
  rw [c.response_eq_some a] at hValid
  exact hValid.2

theorem observedResponse (a : Fin ops.length) :
    ObservedResponse h (ops.get a).key (c.responsePos a) := by
  unfold ObservedResponse
  rw [c.response_event a]
  exact ⟨rfl, rfl⟩

/-- Every invocation event in a well-formed complete history is selected in `ops`. -/
theorem all_invocations_selected (i : Fin h.length)
    (hInv : (h.get i).isInvocation = true) :
    i ∈ ops.map Chosen.invocation := by
  obtain ⟨r, hr⟩ := c.allCompleted i hInv
  have hRespMem : some r ∈ ops.map Chosen.response := c.selection.2.2.2 r hr.2
  rcases List.mem_map.mp hRespMem with ⟨a, haMem, haResp⟩
  have haValid := c.selection.2.1 a haMem
  have hObsA : ObservedResponse h a.key r :=
    (chosen_response_iff c.selection.1 haValid r).mpr haResp
  have hKeyEq : (h.get a.invocation).key = (h.get i).key := by
    rw [haValid.1]
    exact hObsA.1.symm.trans hr.1
  have hInvA : (h.get a.invocation).isInvocation = true := by
    rw [haValid.1]
    rfl
  have hEq : a.invocation = i :=
    c.selection.1.1 a.invocation i hKeyEq (hInvA.trans hInv.symm)
  exact List.mem_map.mpr ⟨a, haMem, hEq⟩

/-- Physical `[invoke, reply]` interval for each selected operation. -/
def interval (a : Fin ops.length) : Interval where
  invoke := (ops.get a).invocation.val
  reply := (c.responsePos a).val
  endsLater := Fin.lt_def.mp (c.invocation_lt_response a)

/-- Invocation and response positions are distinct because their events in `h`
have different constructors. -/
theorem distinctEvents {a b : Fin ops.length} :
    (c.interval a).invoke ≠ (c.interval b).reply := by
  intro hEq
  have hFin : (ops.get a).invocation = c.responsePos b := Fin.ext hEq
  have hInv := c.invocation_event a
  have hResp := c.response_event b
  rw [hFin] at hInv
  rw [hInv] at hResp
  cases hResp

theorem invoke_injective :
    Function.Injective (fun a : Fin ops.length => (c.interval a).invoke) := fun _ _ hEq =>
  nodup_map_get_inj Chosen.invocation c.selection.2.2.1 (Fin.ext hEq)

theorem noReverseTime {a b : Fin ops.length} (hab : c.before a b) :
    (c.interval a).invoke ≤ (c.interval b).reply := by
  by_contra hNotLe
  have hLt : c.responsePos b < (ops.get a).invocation :=
    Fin.lt_def.mpr (Nat.lt_of_not_ge hNotLe)
  exact c.realTimeCompatible ⟨c.responsePos b, c.observedResponse b, hLt⟩ hab

/-- `Timing` instance with predecessor finiteness derived directly from the
finite selected-call enumeration `Fin ops.length`. -/
noncomputable def timing : Timing c.interval where
  before := c.before
  trans := c.trans
  irrefl := c.irrefl
  predecessors b :=
    letI := Classical.decPred (fun a => c.before a b)
    Finset.univ.filter (fun a => c.before a b)
  mem_predecessors := by
    intro a b
    simp
  noReverseTime := c.noReverseTime

/-- Selected-operation indices sorted by the shared linear extension. -/
noncomputable def sortedIndices : List (Fin ops.length) :=
  c.timing.sort (allIndices ops)

theorem sortedIndices_perm : c.sortedIndices.Perm (allIndices ops) :=
  c.timing.sort_perm (allIndices ops)

theorem sortedIndices_mem (a : Fin ops.length) : a ∈ c.sortedIndices :=
  c.sortedIndices_perm.mem_iff.mpr (allIndices_mem ops a)

theorem sortedIndices_pairwise : c.sortedIndices.Pairwise c.timing.linearBefore :=
  c.timing.sort_pairwise c.invoke_injective (allIndices_nodup ops)

/-- Placed operations with explicit physical cuts `Timing.cut`. -/
noncomputable def placedOps : List (Placed h) :=
  c.sortedIndices.map fun a => (ops.get a, c.timing.cut a)

/-- Linearized sequence of actual selected calls. -/
noncomputable def linearizedOps : List (Chosen h) :=
  c.sortedIndices.map ops.get

theorem placedOps_map_fst : c.placedOps.map Prod.fst = c.linearizedOps := by
  unfold placedOps linearizedOps
  rw [List.map_map]
  rfl

theorem linearizedOps_perm : c.linearizedOps.Perm ops := by
  unfold linearizedOps
  have hPerm := c.sortedIndices_perm.map ops.get
  rw [allIndices_map_get] at hPerm
  exact hPerm

theorem linearizedOps_selection : Selection h c.linearizedOps := by
  obtain ⟨wf, hValid, hNodup, hResp⟩ := c.selection
  refine ⟨wf, ?_, ?_, ?_⟩
  · intro a ha
    exact hValid a (c.linearizedOps_perm.mem_iff.mp ha)
  · exact (c.linearizedOps_perm.map Chosen.invocation).nodup_iff.mpr hNodup
  · intro r hr
    exact (c.linearizedOps_perm.map Chosen.response).mem_iff.mpr (hResp r hr)

theorem cut_inWindow (a : Fin ops.length) :
    InWindow (ops.get a, c.timing.cut a) := by
  constructor
  · exact Nat.succ_le_of_lt (c.timing.cut_after_invocation a)
  · have hUpper : (ops.get a).upper = (c.interval a).reply := by
      unfold Chosen.upper interval
      rw [c.response_eq_some a]
    rw [hUpper]
    exact c.timing.cut_before_response c.distinctEvents a

theorem cut_le_of_linearBefore {a b : Fin ops.length}
    (hLin : c.timing.linearBefore a b) : c.timing.cut a ≤ c.timing.cut b := by
  unfold Timing.linearBefore at hLin
  omega

theorem placedOps_placement : Placement c.placedOps := by
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨a, _, rfl⟩
    exact c.cut_inWindow a
  · unfold placedOps
    exact List.pairwise_map.mpr
      (c.sortedIndices_pairwise.imp (fun hLin => c.cut_le_of_linearBefore hLin))

theorem linearizedOps_replay : Replay registerStep initial c.linearizedOps := by
  apply replay_downset c.timing (fun a => (ops.get a).input) (fun a => (ops.get a).output)
    initial c.writeComparable c.writeAck c.readLatest ops.get (fun _ => rfl) (fun _ => rfl)
    c.sortedIndices_pairwise
  intro a _ w _
  exact c.sortedIndices_mem w

theorem intervalWitness : IntervalWitness registerStep initial h c.placedOps := by
  refine ⟨?_, ?_, c.placedOps_placement⟩
  · rw [c.placedOps_map_fst]
    exact c.linearizedOps_selection
  · rw [c.placedOps_map_fst]
    exact c.linearizedOps_replay

theorem linearization : Linearization registerStep initial h c.linearizedOps := by
  have hLin := interval_sound c.intervalWitness
  rw [c.placedOps_map_fst] at hLin
  exact hLin

omit c

/-- Converse (necessity): any finite complete linearization induces a
`RegisterCriterion` using its list-index order. -/
def ofLinearization {Val : Type} {initial : Val}
    {h : History (Input Val) (Output Val)} {ops : List (Chosen h)}
    (lin : Linearization registerStep initial h ops) (complete : AllCompleted h) :
    RegisterCriterion initial h ops where
  selection := lin.1
  allCompleted := complete
  before a b := a.val < b.val
  trans := Nat.lt_trans
  irrefl a := Nat.lt_irrefl a.val
  writeComparable := by
    intro w a _ _ hNe
    have hVal : w.val ≠ a.val := fun hEq => hNe (Fin.ext hEq)
    omega
  realTimeCompatible hRT hLt := pairwise_get lin.2.2 hLt hRT
  writeAck := replay_writeAck lin.2.1
  readLatest := replay_readLatest lin.2.1

end RegisterCriterion

/-- Sufficiency of the finite-history atomic register partial-order criterion,
producing an explicit `IntervalWitness` and `Linearization` that is a
permutation of the supplied selected calls. -/
theorem atomic_register_criterion_witness {Val : Type} {initial : Val}
    {h : History (Input Val) (Output Val)} {ops : List (Chosen h)}
    (criterion : RegisterCriterion initial h ops) :
    ∃ points : List (Placed h),
      (points.map Prod.fst).Perm ops ∧
      IntervalWitness registerStep initial h points ∧
      Linearization registerStep initial h (points.map Prod.fst) :=
  ⟨criterion.placedOps,
    by rw [criterion.placedOps_map_fst]; exact criterion.linearizedOps_perm,
    criterion.intervalWitness,
    interval_sound criterion.intervalWitness⟩

theorem atomic_register_criterion_sufficient {Val : Type} {initial : Val}
    {h : History (Input Val) (Output Val)} {ops : List (Chosen h)}
    (criterion : RegisterCriterion initial h ops) :
    ∃ linearized : List (Chosen h),
      linearized.Perm ops ∧
      Linearization registerStep initial h linearized :=
  ⟨criterion.linearizedOps, criterion.linearizedOps_perm, criterion.linearization⟩

theorem atomic_register_criterion_iff {Val : Type} {initial : Val}
    {h : History (Input Val) (Output Val)} :
    (∃ ops : List (Chosen h), Nonempty (RegisterCriterion initial h ops)) ↔
      AllCompleted h ∧ ∃ lin : List (Chosen h), Linearization registerStep initial h lin := by
  constructor
  · rintro ⟨_, ⟨c⟩⟩
    exact ⟨c.allCompleted, c.linearizedOps, c.linearization⟩
  · rintro ⟨hComp, lin, hLin⟩
    exact ⟨lin, ⟨RegisterCriterion.ofLinearization hLin hComp⟩⟩

end DistributedAlgorithms.SharedMemory.RegisterPrecedence
