import DistributedAlgorithms.IOA.AsyncHomeNodeRegister

/-!
# Chapter 17 — §17.2 Home-Node Atomic Register: Linearizability, Liveness & Round-Trip Time

Companion correctness module for `AsyncHomeNodeRegister.lean`:
1. **Unconditional Atomicity / Linearizability (`homeNode_linearizable`)**:
   For every finite prefix `N` of every well-formed execution `r` of `HomeNode.network v0 home`
   (without fairness or `NoStops`), `prefixHistory r N` admits an `AtomicHistory.IntervalWitness`
   and therefore an `AtomicHistory.Linearization registerStep v0` via `AtomicHistory.interval_sound`.
2. **Wait-Free Liveness (`homeNode_eventually_responds`)**:
   Under weak fairness (`r.IsFairExecution (tasks v0 home)`) and `NoStops r`, every invoked
   operation at client `i` eventually emits `.respond i out`.
3. **Round-Trip Parallel Time Bound (`homeNode_round_trip_time`)**:
   Under `r.Admissible (tasks v0 home) bound time`, local task caps `≤ ell`, concrete FIFO
   channel delivery caps `≤ d_wire`, and `NoStops r`, every invoked operation responds within
   `time k0 + 3 * ell + 2 * d_wire` (leveraging `homeNode_wire_length_le_one` for zero
   head-of-line blocking).
-/

namespace DistributedAlgorithms.SharedMemoryVsNetworks.HomeNode

open NNReal
open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.SharedMemory.AtomicHistory
open DistributedAlgorithms.SharedMemory.RegisterPrecedence

abbrev HistEvent (Val : Type) :=
  DistributedAlgorithms.SharedMemory.AtomicHistory.Event (RegInput Val) (RegOutput Val)

/-! ## §17.2.1 Unconditional Atomicity / Linearizability -/

/-- External register history event emitted at step `k` of a `HomeNode` execution. -/
def historyAt {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) (k : Nat) :
    List (HistEvent Val) :=
  match r.events.get? k with
  | some (.invoke i inp, _) => [.invoke ⟨i.val, (node (r.stateAt k) i).opSeq⟩ inp]
  | some (.respond i out, _) => [.respond ⟨i.val, (node (r.stateAt k) i).opSeq⟩ out]
  | _ => []

/-- External register history over the first `N` steps of execution `r`. -/
def prefixHistory {n : Nat} {Val : Type} (r : Path (HomeConfig n Val) (HomeAct n Val)) :
    Nat → History (RegInput Val) (RegOutput Val)
  | 0 => []
  | k + 1 => prefixHistory r k ++ historyAt r k

/-- Lift a `Chosen h` into an extended history `h ++ [e]`. -/
def liftChosen {Inp Out : Type} {h : History Inp Out}
    (e : DistributedAlgorithms.SharedMemory.AtomicHistory.Event Inp Out)
    (a : Chosen h) : Chosen (h ++ [e]) where
  key := a.key
  input := a.input
  output := a.output
  invocation := a.invocation.castLE (by simp)
  response := a.response.map (Fin.castLE (by simp))

/-- Lift a `Placed h` into `h ++ [e]` keeping the exact same linearization cut. -/
def liftPlaced {Inp Out : Type} {h : History Inp Out}
    (e : DistributedAlgorithms.SharedMemory.AtomicHistory.Event Inp Out)
    (p : Placed h) : Placed (h ++ [e]) :=
  (liftChosen e p.1, p.2)

private lemma list_get_append_left {α : Type} {l1 l2 : List α} (i : Fin l1.length) :
    (l1 ++ l2).get (i.castLE (by simp)) = l1.get i := by
  simp [List.get_eq_getElem, List.getElem_append_left i.isLt]

private lemma list_get_append_lt {α : Type} {l : List α} {e : α}
    {idx : Fin (l ++ [e]).length} (h : idx.val < l.length) :
    (l ++ [e]).get idx = l.get ⟨idx.val, h⟩ := by
  simp [List.get_eq_getElem, List.getElem_append_left h]

private lemma list_get_append_singleton_last {α : Type} (l : List α) (e : α) :
    (l ++ [e]).get ⟨l.length, by simp⟩ = e := by
  simp [List.get_eq_getElem]

private lemma fin_eq_last_of_not_lt {α : Type} {l : List α} {e : α}
    {idx : Fin (l ++ [e]).length} (h : ¬ idx.val < l.length) :
    idx = ⟨l.length, by simp⟩ := by
  have hLt := idx.isLt
  simp only [List.length_append, List.length_singleton] at hLt
  exact Fin.ext (show idx.val = l.length by omega)

private lemma filter_req_eq_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : ∀ m ∈ l, ∀ s inp, m ≠ .req s inp) :
    l.filter (fun m => match m with | .req _ _ => true | _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | req s inp => exact absurd rfl (h _ List.mem_cons_self s inp)
    | resp _ _ =>
      simp [ih (fun m hm => h m (List.mem_cons_of_mem _ hm))]

private lemma filter_resp_eq_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : ∀ m ∈ l, ∀ s out, m ≠ .resp s out) :
    l.filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
  induction l with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | req _ _ =>
      simp [ih (fun m hm => h m (List.mem_cons_of_mem _ hm))]
    | resp s out => exact absurd rfl (h _ List.mem_cons_self s out)

private lemma no_req_of_filter_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : l.filter (fun m => match m with | .req _ _ => true | _ => false) = []) :
    ∀ m ∈ l, ∀ s inp, m ≠ .req s inp := by
  intro m hm s inp hEq
  subst hEq
  have hMem : HomeMsg.req s inp ∈ l.filter (fun m => match m with | .req _ _ => true | _ => false) :=
    List.mem_filter.mpr ⟨hm, rfl⟩
  rw [h] at hMem; cases hMem

private lemma no_resp_of_filter_nil {Val : Type} {l : List (HomeMsg Val)}
    (h : l.filter (fun m => match m with | .resp _ _ => true | _ => false) = []) :
    ∀ m ∈ l, ∀ s out, m ≠ .resp s out := by
  intro m hm s out hEq
  subst hEq
  have hMem : HomeMsg.resp s out ∈ l.filter (fun m => match m with | .resp _ _ => true | _ => false) :=
    List.mem_filter.mpr ⟨hm, rfl⟩
  rw [h] at hMem; cases hMem

/-- Replay ending in a specific register state `finalVal`. -/
def ReplayTo {Val : Type} {h : History (RegInput Val) (RegOutput Val)} :
    Val → Val → List (Chosen h) → Prop
  | s, finalVal, [] => s = finalVal
  | s, finalVal, a :: tl => ∃ next, registerStep s a.input a.output next ∧ ReplayTo next finalVal tl

private lemma replayTo_implies_replay {Val : Type} {h : History (RegInput Val) (RegOutput Val)}
    {s f : Val} {ops : List (Chosen h)} (hR : ReplayTo s f ops) :
    Replay registerStep s ops := by
  induction ops generalizing s with
  | nil => trivial
  | cons a tl ih =>
    obtain ⟨next, hStep, hTl⟩ := hR
    exact ⟨next, hStep, ih hTl⟩

private lemma replayTo_append_singleton {Val : Type} {h : History (RegInput Val) (RegOutput Val)}
    {s mid next : Val} {ops : List (Chosen h)} {a : Chosen h}
    (h1 : ReplayTo s mid ops) (h2 : registerStep mid a.input a.output next) :
    ReplayTo s next (ops ++ [a]) := by
  induction ops generalizing s with
  | nil => cases h1; exact ⟨next, h2, rfl⟩
  | cons x tl ih => obtain ⟨m, hm, htl⟩ := h1; exact ⟨m, hm, ih htl⟩

private lemma replayTo_map_liftChosen {Val : Type} {h : History (RegInput Val) (RegOutput Val)}
    (e : HistEvent Val) {s f : Val} {ops : List (Chosen h)} (hR : ReplayTo s f ops) :
    ReplayTo s f (ops.map (liftChosen e)) := by
  induction ops generalizing s with
  | nil => exact hR
  | cons a tl ih => obtain ⟨next, hStep, hTl⟩ := hR; exact ⟨next, hStep, ih hTl⟩

/-- Replace `response := none` with `response := some respIdx` for entries matching key `k`. -/
def attachResponse {Inp Out : Type} {h : History Inp Out}
    (e : DistributedAlgorithms.SharedMemory.AtomicHistory.Event Inp Out)
    (k : Key) (respIdx : Fin (h ++ [e]).length) :
    List (Placed h) → List (Placed (h ++ [e]))
  | [] => []
  | (a, cut) :: tl =>
    let a' := liftChosen e a
    let a'' := if a.key = k then { a' with response := some respIdx } else a'
    (a'', cut) :: attachResponse e k respIdx tl

private lemma attachResponse_map_fst_replayTo {Val : Type}
    {h : History (RegInput Val) (RegOutput Val)}
    (e : HistEvent Val) (k : Key) (respIdx : Fin (h ++ [e]).length)
    {s f : Val} {pts : List (Placed h)}
    (hR : ReplayTo s f (pts.map Prod.fst)) :
    ReplayTo s f ((attachResponse e k respIdx pts).map Prod.fst) := by
  induction pts generalizing s with
  | nil => exact hR
  | cons p tl ih =>
    rcases p with ⟨a, cut⟩
    obtain ⟨next, hStep, hTl⟩ := hR
    refine ⟨next, ?_, ih hTl⟩
    change registerStep s (if a.key = k then { liftChosen e a with response := some respIdx } else liftChosen e a).input
      (if a.key = k then { liftChosen e a with response := some respIdx } else liftChosen e a).output next
    split_ifs <;> exact hStep

private lemma attachResponse_pairwise_cuts {Inp Out : Type} {h : History Inp Out}
    (e : DistributedAlgorithms.SharedMemory.AtomicHistory.Event Inp Out)
    (k : Key) (respIdx : Fin (h ++ [e]).length)
    {pts : List (Placed h)} (hP : pts.Pairwise (fun a b => a.2 ≤ b.2)) :
    (attachResponse e k respIdx pts).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction pts with
  | nil => exact .nil
  | cons p tl ih =>
    rcases p with ⟨a, cut⟩
    rw [List.pairwise_cons] at hP
    refine List.pairwise_cons.mpr ⟨?_, ih hP.2⟩
    intro q hq
    have hMem : ∀ {l : List (Placed h)}, q ∈ attachResponse e k respIdx l → ∃ p' ∈ l, q.2 = p'.2 := by
      intro l hl; induction l with
      | nil => cases hl
      | cons x xs ihx =>
        rcases x with ⟨ax, cx⟩
        rcases List.mem_cons.mp hl with rfl | htl
        · exact ⟨(ax, cx), List.mem_cons_self, rfl⟩
        · obtain ⟨p', hp', heq⟩ := ihx htl
          exact ⟨p', List.mem_cons_of_mem _ hp', heq⟩
    obtain ⟨p', hp', heq⟩ := hMem hq
    rw [heq]; exact hP.1 p' hp'

/-- Inductive linearization invariant parameterized directly by `(h, cfg)`. -/
structure LinState {n : Nat} {Val : Type} (v0 : Val) (home : Fin n)
    (h : History (RegInput Val) (RegOutput Val)) (cfg : HomeConfig n Val) where
  pts : List (Placed h)
  wf : WellFormed h
  valid : ∀ p ∈ pts, p.1.Valid
  nodupInv : ((pts.map Prod.fst).map Chosen.invocation).Nodup
  coversResp : ∀ idx : Fin h.length,
    (h.get idx).isInvocation = false →
    some idx ∈ (pts.map Prod.fst).map Chosen.response
  replay : ReplayTo v0 (node cfg home).regVal (pts.map Prod.fst)
  inWindow : ∀ p ∈ pts, InWindow p
  ordered : pts.Pairwise (fun a b => a.2 ≤ b.2)
  keySeqBound : ∀ (idx : Fin h.length),
    ∃ (i : Fin n),
      (h.get idx).key.process = i.val ∧
      (h.get idx).key.id ≤ (node cfg i).opSeq ∧
      ((h.get idx).key.id = (node cfg i).opSeq →
        (h.get idx).isInvocation = true ∧ (node cfg i).phase ≠ .idle)
  completedBeforeSeq : ∀ (idx : Fin h.length) (i : Fin n),
    (h.get idx).isInvocation = true →
    (h.get idx).key.process = i.val →
    (h.get idx).key.id < (node cfg i).opSeq →
    ∃ rIdx : Fin h.length, idx < rIdx ∧ ObservedResponse h (h.get idx).key rIdx
  activeSending : ∀ (i : Fin n) (inp : RegInput Val),
    (MatchesStage home cfg i (.sending inp) ∨ MatchesStage home cfg i (.reqInFlight inp)) →
    (∃ invIdx : Fin h.length,
      h.get invIdx = .invoke ⟨i.val, (node cfg i).opSeq⟩ inp) ∧
    (∀ p ∈ pts, p.1.key ≠ ⟨i.val, (node cfg i).opSeq⟩)
  activeProcessed : ∀ (i : Fin n) (out : RegOutput Val),
    (MatchesStage home cfg i (.respQueued out) ∨
     MatchesStage home cfg i (.respInFlight out) ∨
     MatchesStage home cfg i (.ready out)) →
    ∃ p ∈ pts, p.1.key = ⟨i.val, (node cfg i).opSeq⟩ ∧ p.1.output = out ∧ p.1.response = none

private lemma build_linState {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home))
    (hWF : WellFormedClient r) :
    ∀ N, Nonempty (LinState v0 home (prefixHistory r N) (r.stateAt N)) := by
  intro N
  induction N with
  | zero =>
    have hInitH : (node (r.stateAt 0) home).regVal = v0 := by
      have h := hExec.1 (.inl home)
      change node (r.stateAt 0) home = initState v0 at h
      simp [h, initState]
    refine ⟨{
      pts := []
      wf := ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      valid := fun _ h => by cases h
      nodupInv := List.nodup_nil
      coversResp := fun i => Fin.elim0 i
      replay := hInitH.symm
      inWindow := fun _ h => by cases h
      ordered := .nil
      keySeqBound := fun i => Fin.elim0 i
      completedBeforeSeq := fun i => Fin.elim0 i
      activeSending := fun i inp hM => by
        have hI : node (r.stateAt 0) i = initState v0 := hExec.1 (.inl i)
        rcases hM with h1 | h1 <;> (have := h1.1; rw [hI] at this; cases this)
      activeProcessed := fun i out hM => by
        have hI : node (r.stateAt 0) i = initState v0 := hExec.1 (.inl i)
        rcases hM with h1 | h1 | h1 <;> (have := h1.1; rw [hI] at this; cases this)
    }⟩
  | succ k ih =>
    obtain ⟨S⟩ := ih
    obtain ⟨hClean, hStage⟩ := homeNode_pipeline_invariant hExec k
    cases hEv : r.events.get? k with
    | none =>
      have hH : prefixHistory r (k + 1) = prefixHistory r k := by
        simp [prefixHistory, historyAt, hEv]
      have hSt : r.stateAt (k + 1) = r.stateAt k := by simp [Path.stateAt, hEv]
      rw [hH, hSt]; exact ⟨S⟩
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      have hStPost : r.stateAt (k + 1) = cfg' := by simp [Path.stateAt, hEv]
      rw [hStPost]
      have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
          node cfg' j = node (r.stateAt k) j := fun j hAbs => by
        have hJ := hStep.2 (.inl j)
        simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        exact hJ
      have hWireSame : ∀ e, (family (endpoints v0 home) (.inr e)).role a = .absent →
          wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
        have hE := hStep.2 (.inr e)
        simp only [Participates, hAbs, ↓reduceIte] at hE
        exact hE
      cases a with
      | invoke j inp =>
        have ⟨hIdleJ, hUnstopJ⟩ := hWF k j inp cfg' hEv
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hJUpd⟩ := hJStep
        simp only [hUnstopJ, hIdleJ] at hJUpd
        have hRegEq : (node cfg' home).regVal = (node (r.stateAt k) home).regVal := by
          by_cases hJH : j = home
          · subst hJH; simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        have hSeqEq : ∀ i, (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := fun i => by
          by_cases hIJ : i = j
          · subst hIJ; simp [hJUpd]
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])]
        let newEv : HistEvent Val := .invoke ⟨j.val, (node (r.stateAt k) j).opSeq⟩ inp
        have hHistNew : prefixHistory r (k + 1) = prefixHistory r k ++ [newEv] := by
          simp [prefixHistory, historyAt, hEv, newEv]
        rw [hHistNew]
        have hFreshKey : ∀ idx : Fin (prefixHistory r k).length,
            ((prefixHistory r k).get idx).key ≠ ⟨j.val, (node (r.stateAt k) j).opSeq⟩ := by
          intro idx hEq
          obtain ⟨i, hP, _, hAt⟩ := S.keySeqBound idx
          have hIJ : i = j := Fin.ext (hP.symm.trans (congrArg Key.process hEq))
          subst hIJ
          exact (hAt (congrArg Key.id hEq)).2 hIdleJ
        have hWF' : WellFormed (prefixHistory r k ++ [newEv]) := by
          refine ⟨?_, ?_, ?_⟩
          · intro idx1 idx2 hK hInv
            by_cases h1 : idx1.val < (prefixHistory r k).length <;>
            by_cases h2 : idx2.val < (prefixHistory r k).length
            · rw [list_get_append_lt h1, list_get_append_lt h2] at hK hInv
              exact Fin.ext (show idx1.val = idx2.val from congrArg (Fin.val : Fin (prefixHistory r k).length → Nat) (S.wf.1 ⟨idx1.val, h1⟩ ⟨idx2.val, h2⟩ hK hInv))
            · have h2Eq := fin_eq_last_of_not_lt h2; subst h2Eq
              rw [list_get_append_lt h1, list_get_append_singleton_last] at hK
              exact absurd hK (hFreshKey ⟨idx1.val, h1⟩)
            · have h1Eq := fin_eq_last_of_not_lt h1; subst h1Eq
              rw [list_get_append_singleton_last, list_get_append_lt h2] at hK
              exact absurd hK.symm (hFreshKey ⟨idx2.val, h2⟩)
            · rw [fin_eq_last_of_not_lt h1, fin_eq_last_of_not_lt h2]
          · intro rIdx hResp
            have hrLt : rIdx.val < (prefixHistory r k).length := by
              by_contra hGe
              rw [fin_eq_last_of_not_lt hGe, list_get_append_singleton_last] at hResp; cases hResp
            rw [list_get_append_lt hrLt] at hResp
            obtain ⟨iIdx, hLt, hK, hI⟩ := S.wf.2.1 ⟨rIdx.val, hrLt⟩ hResp
            exact ⟨iIdx.castLE (by simp), hLt, by rw [list_get_append_left, list_get_append_lt hrLt]; exact hK,
              by rw [list_get_append_left]; exact hI⟩
          · intro i1 i2 ⟨hLt, hI1, hI2, hProc⟩
            have h1Lt : i1.val < (prefixHistory r k).length := by
              have h2Le := i2.isLt; simp only [List.length_append, List.length_singleton] at h2Le; omega
            rw [list_get_append_lt h1Lt] at hI1 hProc
            by_cases h2Lt : i2.val < (prefixHistory r k).length
            · rw [list_get_append_lt h2Lt] at hI2 hProc
              obtain ⟨rIdx, h1r, hr2, hObs⟩ := S.wf.2.2 ⟨i1.val, h1Lt⟩ ⟨i2.val, h2Lt⟩ ⟨hLt, hI1, hI2, hProc⟩
              exact ⟨rIdx.castLE (by simp), h1r, hr2,
                by rw [list_get_append_left, list_get_append_lt h1Lt]; exact hObs.1,
                by rw [list_get_append_left]; exact hObs.2⟩
            · have h2Eq := fin_eq_last_of_not_lt h2Lt; subst h2Eq
              rw [list_get_append_singleton_last] at hProc
              obtain ⟨i, hPi, _, hAt⟩ := S.keySeqBound ⟨i1.val, h1Lt⟩
              have hIJ : i = j := Fin.ext (hPi.symm.trans hProc)
              subst hIJ
              have hLtId : ((prefixHistory r k).get ⟨i1.val, h1Lt⟩).key.id < (node (r.stateAt k) i).opSeq := by
                have hLe := (S.keySeqBound ⟨i1.val, h1Lt⟩).choose_spec
                by_contra hGe
                have hLe' : ((prefixHistory r k).get ⟨i1.val, h1Lt⟩).key.id ≤ (node (r.stateAt k) i).opSeq := by
                  obtain ⟨i', hP', hL', _⟩ := S.keySeqBound ⟨i1.val, h1Lt⟩
                  have : i' = i := Fin.ext (hP'.symm.trans hPi)
                  subst this; exact hL'
                exact (hAt (by omega)).2 hIdleJ
              obtain ⟨rIdx, h1r, hObs⟩ := S.completedBeforeSeq ⟨i1.val, h1Lt⟩ i hI1 hProc hLtId
              exact ⟨rIdx.castLE (by simp), h1r, rIdx.isLt,
                by rw [list_get_append_left, list_get_append_lt h1Lt]; exact hObs.1,
                by rw [list_get_append_left]; exact hObs.2⟩
        let pts' : List (Placed (prefixHistory r k ++ [newEv])) := S.pts.map (liftPlaced newEv)
        have hValid' : ∀ p ∈ pts', p.1.Valid := by
          intro p hp
          obtain ⟨⟨a0, cut0⟩, hMem0, rfl⟩ := List.mem_map.mp hp
          have hV0 := S.valid (a0, cut0) hMem0
          refine ⟨by simpa [liftPlaced, liftChosen, list_get_append_left] using hV0.1, ?_⟩
          cases hr : a0.response with
          | none =>
            simp only [liftPlaced, liftChosen, hr, Option.map_none]
            intro rIdx hObs
            by_cases hrLt : rIdx.val < (prefixHistory r k).length
            · exact (hr ▸ hV0.2) ⟨rIdx.val, hrLt⟩
                ⟨by rw [← list_get_append_lt hrLt]; exact hObs.1, by rw [← list_get_append_lt hrLt]; exact hObs.2⟩
            · have hObs2 := hObs.2
              rw [fin_eq_last_of_not_lt hrLt, list_get_append_singleton_last] at hObs2; cases hObs2
          | some r0 =>
            simp only [liftPlaced, liftChosen, hr, Option.map_some]
            have hV2 := hV0.2; rw [hr] at hV2
            exact ⟨hV2.1, by simpa [list_get_append_left] using hV2.2⟩
        have hNodup' : ((pts'.map Prod.fst).map Chosen.invocation).Nodup := by
          have hMap : (pts'.map Prod.fst).map Chosen.invocation =
              ((S.pts.map Prod.fst).map Chosen.invocation).map (Fin.castLE (by simp)) := by
            simp [pts', liftPlaced, liftChosen, List.map_map]
          rw [hMap]
          exact S.nodupInv.map (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        have hCovers' : ∀ idx : Fin (prefixHistory r k ++ [newEv]).length,
            ((prefixHistory r k ++ [newEv]).get idx).isInvocation = false →
            some idx ∈ (pts'.map Prod.fst).map Chosen.response := by
          intro idx hResp
          have hLt : idx.val < (prefixHistory r k).length := by
            by_contra hGe
            rw [fin_eq_last_of_not_lt hGe, list_get_append_singleton_last] at hResp; cases hResp
          rw [list_get_append_lt hLt] at hResp
          have hMem := S.coversResp ⟨idx.val, hLt⟩ hResp
          rw [List.mem_map] at hMem ⊢
          obtain ⟨a0, ha0, hRes0⟩ := hMem
          rw [List.mem_map] at ha0
          obtain ⟨p0, hp0, rfl⟩ := ha0
          refine ⟨(liftPlaced newEv p0).1, List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨p0, hp0, rfl⟩, rfl⟩, ?_⟩
          simp [liftPlaced, liftChosen, hRes0]
        have hInWin' : ∀ p ∈ pts', InWindow p := by
          intro p hp
          obtain ⟨⟨a0, cut0⟩, hMem0, rfl⟩ := List.mem_map.mp hp
          obtain ⟨hLo, hHi⟩ := S.inWindow (a0, cut0) hMem0
          refine ⟨hLo, ?_⟩
          cases hr : a0.response with
          | none =>
            simp only [liftPlaced, liftChosen, Chosen.upper, hr, Option.map_none, List.length_append, List.length_singleton]
            simp only [Chosen.upper, hr] at hHi; omega
          | some r0 => simpa [liftPlaced, liftChosen, Chosen.upper, hr] using hHi
        have hReplay' : ReplayTo v0 (node cfg' home).regVal (pts'.map Prod.fst) := by
          rw [hRegEq]
          have hMap : pts'.map Prod.fst = (S.pts.map Prod.fst).map (liftChosen newEv) := by
            simp [pts', liftPlaced, List.map_map]
          rw [hMap]; exact replayTo_map_liftChosen newEv S.replay
        refine ⟨{
          pts := pts'
          wf := hWF'
          valid := hValid'
          nodupInv := hNodup'
          coversResp := hCovers'
          replay := hReplay'
          inWindow := hInWin'
          ordered := by rw [List.pairwise_map]; exact S.ordered
          keySeqBound := fun idx => by
            by_cases hLt : idx.val < (prefixHistory r k).length
            · rw [list_get_append_lt hLt]
              obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound ⟨idx.val, hLt⟩
              refine ⟨i, hP, by rw [hSeqEq i]; exact hLe, fun hEq => ?_⟩
              rw [hSeqEq i] at hEq
              obtain ⟨hI, hNe⟩ := hAt hEq
              refine ⟨hI, ?_⟩
              by_cases hIJ : i = j
              · subst hIJ; exact absurd hIdleJ hNe
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])]; exact hNe
            · rw [fin_eq_last_of_not_lt hLt, list_get_append_singleton_last]
              exact ⟨j, rfl, by simp [newEv, Event.key, hSeqEq j], fun _ => ⟨rfl, by simp [hJUpd]⟩⟩
          completedBeforeSeq := fun idx i hInv hProc hLtSeq => by
            by_cases hLt : idx.val < (prefixHistory r k).length
            · rw [list_get_append_lt hLt] at hInv hProc hLtSeq
              obtain ⟨rIdx, hIr, hObs⟩ := S.completedBeforeSeq ⟨idx.val, hLt⟩ i hInv hProc (by rwa [← hSeqEq i])
              exact ⟨rIdx.castLE (by simp), hIr,
                by rw [list_get_append_left, list_get_append_lt hLt]; exact hObs.1,
                by rw [list_get_append_left]; exact hObs.2⟩
            · rw [fin_eq_last_of_not_lt hLt, list_get_append_singleton_last] at hProc hLtSeq
              have hIJ : i = j := Fin.ext hProc.symm
              subst hIJ; simp [newEv, Event.key, hSeqEq i] at hLtSeq
          activeSending := fun i inp' hM => by
            by_cases hIJ : i = j
            · subst hIJ
              have hInpEq : inp' = inp := by
                rcases hM with h1 | h2
                · have := h1.1; simp [hJUpd] at this; exact this.symm
                · have := h2.1; simp [hJUpd] at this
              subst hInpEq
              refine ⟨⟨⟨(prefixHistory r k).length, by simp⟩, by rw [list_get_append_singleton_last, hSeqEq i]⟩, fun p hp hKey => ?_⟩
              obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
              have hV0 := S.valid p0 hp0
              have hK0 : ((prefixHistory r k).get p0.1.invocation).key = p0.1.key := by rw [hV0.1]; rfl
              rw [hSeqEq i] at hKey
              exact hFreshKey p0.1.invocation (hK0.trans hKey)
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
                hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hJH : j = home
                · subst hJH; simp [hJUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
              have hMOld : MatchesStage home (r.stateAt k) i (.sending inp') ∨ MatchesStage home (r.stateAt k) i (.reqInFlight inp') := by
                rcases hM with h1 | h2
                · left; simpa [MatchesStage, hSameI, hWAll, hOutI] using h1
                · right; simpa [MatchesStage, hSameI, hWAll, hOutI] using h2
              obtain ⟨⟨invIdx, hInv⟩, hNotIn⟩ := S.activeSending i inp' hMOld
              refine ⟨⟨invIdx.castLE (by simp), by rw [list_get_append_left, hSameI]; exact hInv⟩, fun p hp => ?_⟩
              obtain ⟨p0, hp0, rfl⟩ := List.mem_map.mp hp
              simpa [liftPlaced, liftChosen, hSameI] using hNotIn p0 hp0
          activeProcessed := fun i out hM => by
            by_cases hIJ : i = j
            · subst hIJ
              rcases hM with h1 | h1 | h1 <;> (have := h1.1; simp [hJUpd] at this)
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
                hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hJH : j = home
                · subst hJH; simp [hJUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
              have hMOld : MatchesStage home (r.stateAt k) i (.respQueued out) ∨
                  MatchesStage home (r.stateAt k) i (.respInFlight out) ∨
                  MatchesStage home (r.stateAt k) i (.ready out) := by
                rcases hM with h1 | h2 | h3
                · left; simpa [MatchesStage, hSameI, hWAll, hOutI] using h1
                · right; left; simpa [MatchesStage, hSameI, hWAll, hOutI] using h2
                · right; right; simpa [MatchesStage, hSameI, hWAll, hOutI] using h3
              obtain ⟨p0, hp0, hK, hO, hR⟩ := S.activeProcessed i out hMOld
              exact ⟨liftPlaced newEv p0, List.mem_map.mpr ⟨p0, hp0, rfl⟩,
                by simpa [liftPlaced, liftChosen, hSameI] using hK, hO,
                by simp [liftPlaced, liftChosen, hR]⟩
        }⟩
      | respond j out =>
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, _, hReadyJ, hJUpd⟩ := hJStep
        have hRegEq : (node cfg' home).regVal = (node (r.stateAt k) home).regVal := by
          by_cases hJH : j = home
          · subst hJH; simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hOutEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := fun i => by
          by_cases hJH : j = home
          · subst hJH; simp [hJUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
        obtain ⟨stJ, hStJ⟩ := hStage j
        have hReadyStage : MatchesStage home (r.stateAt k) j (.ready out) := by
          cases stJ with
          | ready out' =>
            have hEq : out' = out := by have := hStJ.1.symm.trans hReadyJ; injection this
            rwa [← hEq]
          | idle => rw [hStJ.1] at hReadyJ; cases hReadyJ
          | sending _ => rw [hStJ.1] at hReadyJ; cases hReadyJ
          | reqInFlight _ => rw [hStJ.1] at hReadyJ; cases hReadyJ
          | respQueued _ => rw [hStJ.1] at hReadyJ; cases hReadyJ
          | respInFlight _ => rw [hStJ.1] at hReadyJ; cases hReadyJ
          | dropped => rw [hStJ.1] at hReadyJ; cases hReadyJ
        obtain ⟨pJ, hpJ, hKeyJ, hOutJ, hRespNoneJ⟩ := S.activeProcessed j out (Or.inr (Or.inr hReadyStage))
        have hVJ := S.valid pJ hpJ
        let keyJ : Key := ⟨j.val, (node (r.stateAt k) j).opSeq⟩
        let newEv : HistEvent Val := .respond keyJ out
        have hHistNew : prefixHistory r (k + 1) = prefixHistory r k ++ [newEv] := by
          simp [prefixHistory, historyAt, hEv, newEv, keyJ]
        rw [hHistNew]
        let respIdx : Fin (prefixHistory r k ++ [newEv]).length := ⟨(prefixHistory r k).length, by simp⟩
        have hNoPrevResp : ∀ idx : Fin (prefixHistory r k).length,
            ¬ ObservedResponse (prefixHistory r k) keyJ idx := by
          have hV2 := hVJ.2; rw [hRespNoneJ] at hV2; rwa [hKeyJ] at hV2
        have hWF' : WellFormed (prefixHistory r k ++ [newEv]) := by
          refine ⟨?_, ?_, ?_⟩
          · intro idx1 idx2 hK hInv
            by_cases h1 : idx1.val < (prefixHistory r k).length <;>
            by_cases h2 : idx2.val < (prefixHistory r k).length
            · rw [list_get_append_lt h1, list_get_append_lt h2] at hK hInv
              exact Fin.ext (show idx1.val = idx2.val from congrArg (Fin.val : Fin (prefixHistory r k).length → Nat) (S.wf.1 ⟨idx1.val, h1⟩ ⟨idx2.val, h2⟩ hK hInv))
            · have h2Eq := fin_eq_last_of_not_lt h2; subst h2Eq
              rw [list_get_append_lt h1, list_get_append_singleton_last] at hK hInv
              exact absurd ⟨hK, hInv⟩ (hNoPrevResp ⟨idx1.val, h1⟩)
            · have h1Eq := fin_eq_last_of_not_lt h1; subst h1Eq
              rw [list_get_append_singleton_last, list_get_append_lt h2] at hK hInv
              exact absurd ⟨hK.symm, hInv.symm⟩ (hNoPrevResp ⟨idx2.val, h2⟩)
            · rw [fin_eq_last_of_not_lt h1, fin_eq_last_of_not_lt h2]
          · intro rIdx hResp
            by_cases hrLt : rIdx.val < (prefixHistory r k).length
            · rw [list_get_append_lt hrLt] at hResp
              obtain ⟨iIdx, hLt, hK, hI⟩ := S.wf.2.1 ⟨rIdx.val, hrLt⟩ hResp
              exact ⟨iIdx.castLE (by simp), hLt,
                by rw [list_get_append_left, list_get_append_lt hrLt]; exact hK,
                by rw [list_get_append_left]; exact hI⟩
            · rw [fin_eq_last_of_not_lt hrLt]
              refine ⟨pJ.1.invocation.castLE (by simp), pJ.1.invocation.isLt, ?_, ?_⟩
              · rw [list_get_append_left, list_get_append_singleton_last, hVJ.1, hKeyJ]; rfl
              · rw [list_get_append_left, hVJ.1]; rfl
          · intro i1 i2 ⟨hLt, hI1, hI2, hProc⟩
            have h2Lt : i2.val < (prefixHistory r k).length := by
              by_contra hGe
              rw [fin_eq_last_of_not_lt hGe, list_get_append_singleton_last] at hI2; cases hI2
            have h1Lt : i1.val < (prefixHistory r k).length := Nat.lt_trans hLt h2Lt
            rw [list_get_append_lt h1Lt] at hI1 hProc
            rw [list_get_append_lt h2Lt] at hI2 hProc
            obtain ⟨rIdx, h1r, hr2, hObs⟩ := S.wf.2.2 ⟨i1.val, h1Lt⟩ ⟨i2.val, h2Lt⟩ ⟨hLt, hI1, hI2, hProc⟩
            exact ⟨rIdx.castLE (by simp), h1r, hr2,
              by rw [list_get_append_left, list_get_append_lt h1Lt]; exact hObs.1,
              by rw [list_get_append_left]; exact hObs.2⟩
        let pts' : List (Placed (prefixHistory r k ++ [newEv])) := attachResponse newEv keyJ respIdx S.pts
        have hMemAttach : ∀ {l : List (Placed (prefixHistory r k))} {q : Placed (prefixHistory r k ++ [newEv])},
            q ∈ attachResponse newEv keyJ respIdx l →
            ∃ p0 ∈ l, q.2 = p0.2 ∧
              q.1 = if p0.1.key = keyJ then { liftChosen newEv p0.1 with response := some respIdx } else liftChosen newEv p0.1 := by
          intro l q hq; induction l with
          | nil => cases hq
          | cons x xs ihx =>
            rcases x with ⟨ax, cx⟩
            rcases List.mem_cons.mp hq with rfl | htl
            · exact ⟨(ax, cx), List.mem_cons_self, rfl, rfl⟩
            · obtain ⟨p0, hp0, h2, h1⟩ := ihx htl
              exact ⟨p0, List.mem_cons_of_mem _ hp0, h2, h1⟩
        have hValid' : ∀ q ∈ pts', q.1.Valid := by
          intro q hq
          obtain ⟨p0, hp0, _, hQ1⟩ := hMemAttach hq
          have hV0 := S.valid p0 hp0
          rw [hQ1]
          by_cases hK : p0.1.key = keyJ
          · simp only [hK, ↓reduceIte]
            have hInvEq : p0.1.invocation = pJ.1.invocation :=
              S.wf.1 p0.1.invocation pJ.1.invocation
                (by rw [hV0.1, hVJ.1, hK, hKeyJ]; rfl) (by rw [hV0.1, hVJ.1]; rfl)
            have hOutEq0 : p0.1.output = out := by
              have hEqP : p0.1 = pJ.1 := by
                have hNod : ∀ {l : List (Chosen (prefixHistory r k))}, (l.map Chosen.invocation).Nodup →
                    ∀ a ∈ l, ∀ b ∈ l, a.invocation = b.invocation → a = b := by
                  intro l hl a ha b hb hEq; induction l with
                  | nil => cases ha
                  | cons x xs ihx =>
                    rw [List.map_cons, List.nodup_cons] at hl
                    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
                    · rfl
                    · exact absurd (List.mem_map.mpr ⟨b, hb', hEq.symm⟩) hl.1
                    · exact absurd (List.mem_map.mpr ⟨a, ha', hEq⟩) hl.1
                    · exact ihx hl.2 ha' hb'
                exact hNod S.nodupInv p0.1 (List.mem_map.mpr ⟨p0, hp0, rfl⟩) pJ.1 (List.mem_map.mpr ⟨pJ, hpJ, rfl⟩) hInvEq
              rw [hEqP]; exact hOutJ
            refine ⟨by simpa [liftChosen, list_get_append_left] using hV0.1, p0.1.invocation.isLt, ?_⟩
            rw [list_get_append_singleton_last]; simp [liftChosen, newEv, hK, hOutEq0]
          · simp only [hK, ↓reduceIte]
            refine ⟨by simpa [liftChosen, list_get_append_left] using hV0.1, ?_⟩
            cases hr : p0.1.response with
            | none =>
              simp only [liftChosen, hr, Option.map_none]
              intro rIdx hObs
              by_cases hrLt : rIdx.val < (prefixHistory r k).length
              · exact (hr ▸ hV0.2) ⟨rIdx.val, hrLt⟩
                  ⟨by rw [← list_get_append_lt hrLt]; exact hObs.1, by rw [← list_get_append_lt hrLt]; exact hObs.2⟩
              · have hObs1 := hObs.1
                rw [fin_eq_last_of_not_lt hrLt, list_get_append_singleton_last] at hObs1
                exact hK hObs1.symm
            | some r0 =>
              simp only [liftChosen, hr, Option.map_some]
              have hV2 := hV0.2; rw [hr] at hV2
              exact ⟨hV2.1, by simpa [list_get_append_left] using hV2.2⟩
        have hNodup' : ((pts'.map Prod.fst).map Chosen.invocation).Nodup := by
          have hAux : ∀ (l : List (Placed (prefixHistory r k))),
              ((attachResponse newEv keyJ respIdx l).map Prod.fst).map Chosen.invocation =
              ((l.map Prod.fst).map Chosen.invocation).map (Fin.castLE (by simp)) := by
            intro l; induction l with
            | nil => rfl
            | cons x xs ihx =>
              rcases x with ⟨ax, cx⟩
              simp only [attachResponse, List.map_cons, ihx]
              congr 1; split_ifs <;> rfl
          rw [hAux S.pts]
          exact S.nodupInv.map (fun _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
        have hCovers' : ∀ idx : Fin (prefixHistory r k ++ [newEv]).length,
            ((prefixHistory r k ++ [newEv]).get idx).isInvocation = false →
            some idx ∈ (pts'.map Prod.fst).map Chosen.response := by
          intro idx hResp
          by_cases hLt : idx.val < (prefixHistory r k).length
          · rw [list_get_append_lt hLt] at hResp
            have hMem := S.coversResp ⟨idx.val, hLt⟩ hResp
            rw [List.mem_map] at hMem
            obtain ⟨a0, ha0, hRes0⟩ := hMem
            rw [List.mem_map] at ha0
            obtain ⟨p0, hp0, rfl⟩ := ha0
            have hNeK : p0.1.key ≠ keyJ := by
              intro hEq
              have hV0 := S.valid p0 hp0
              have hV2 := hV0.2; rw [hRes0] at hV2
              exact hNoPrevResp ⟨idx.val, hLt⟩ ⟨by rw [hV2.2, hEq]; rfl, by rw [hV2.2]; rfl⟩
            have hIn : (if p0.1.key = keyJ then { liftChosen newEv p0.1 with response := some respIdx } else liftChosen newEv p0.1, p0.2) ∈ pts' := by
              have hAux : ∀ {l : List (Placed (prefixHistory r k))}, p0 ∈ l →
                  (if p0.1.key = keyJ then { liftChosen newEv p0.1 with response := some respIdx } else liftChosen newEv p0.1, p0.2) ∈ attachResponse newEv keyJ respIdx l := by
                intro l hl; induction l with
                | nil => cases hl
                | cons x xs ihx =>
                  rcases x with ⟨ax, cx⟩
                  rcases List.mem_cons.mp hl with rfl | htl
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (ihx htl)
              exact hAux hp0
            refine List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hIn, rfl⟩, ?_⟩
            simp [hNeK, liftChosen, hRes0]
          · rw [fin_eq_last_of_not_lt hLt]
            have hIn : ({ liftChosen newEv pJ.1 with response := some respIdx }, pJ.2) ∈ pts' := by
              have hAux : ∀ {l : List (Placed (prefixHistory r k))}, pJ ∈ l →
                  ({ liftChosen newEv pJ.1 with response := some respIdx }, pJ.2) ∈ attachResponse newEv keyJ respIdx l := by
                intro l hl; induction l with
                | nil => cases hl
                | cons x xs ihx =>
                  rcases x with ⟨ax, cx⟩
                  rcases List.mem_cons.mp hl with rfl | htl
                  · simp only [attachResponse]; split_ifs with h; exact List.mem_cons_self; exact absurd hKeyJ h
                  · exact List.mem_cons_of_mem _ (ihx htl)
              exact hAux hpJ
            exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨_, hIn, rfl⟩, rfl⟩
        have hInWin' : ∀ q ∈ pts', InWindow q := by
          intro q hq
          obtain ⟨p0, hp0, hQ2, hQ1⟩ := hMemAttach hq
          obtain ⟨hLo, hHi⟩ := S.inWindow p0 hp0
          rw [InWindow, hQ2, hQ1]
          by_cases hK : p0.1.key = keyJ
          · simp only [hK, ↓reduceIte, Chosen.lower, Chosen.upper, liftChosen]
            refine ⟨hLo, ?_⟩
            have hV0 := S.valid p0 hp0
            have hResp0 : p0.1.response = none := by
              cases hr : p0.1.response with
              | none => rfl
              | some r0 =>
                have hV2 := hV0.2; rw [hr] at hV2
                exact absurd ⟨by rw [hV2.2, hK]; rfl, by rw [hV2.2]; rfl⟩ (hNoPrevResp r0)
            simpa [Chosen.upper, hResp0, respIdx] using hHi
          · simp only [hK, ↓reduceIte]
            refine ⟨hLo, ?_⟩
            cases hr : p0.1.response with
            | none =>
              simp only [Chosen.upper, liftChosen, hr, Option.map_none, List.length_append, List.length_singleton]
              simp only [Chosen.upper, hr] at hHi; omega
            | some r0 => simpa [Chosen.upper, liftChosen, hr] using hHi
        refine ⟨{
          pts := pts'
          wf := hWF'
          valid := hValid'
          nodupInv := hNodup'
          coversResp := hCovers'
          replay := hRegEq ▸ attachResponse_map_fst_replayTo newEv keyJ respIdx S.replay
          inWindow := hInWin'
          ordered := attachResponse_pairwise_cuts newEv keyJ respIdx S.ordered
          keySeqBound := fun idx => by
            by_cases hLt : idx.val < (prefixHistory r k).length
            · rw [list_get_append_lt hLt]
              obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound ⟨idx.val, hLt⟩
              by_cases hIJ : i = j
              · subst hIJ
                refine ⟨i, hP, by rw [hJUpd]; exact Nat.le_succ_of_le hLe, fun hEq => ?_⟩
                rw [hJUpd] at hEq; simp only at hEq; omega
              · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
                refine ⟨i, hP, by rw [hSameI]; exact hLe, fun hEq => by rw [hSameI] at hEq ⊢; exact hAt hEq⟩
            · rw [fin_eq_last_of_not_lt hLt, list_get_append_singleton_last]
              exact ⟨j, rfl, by rw [hJUpd]; simp [newEv, keyJ, Event.key], fun h => by rw [hJUpd] at h; simp [newEv, keyJ, Event.key] at h⟩
          completedBeforeSeq := fun idx i hInv hProc hLtSeq => by
            have hLt : idx.val < (prefixHistory r k).length := by
              by_contra hGe
              rw [fin_eq_last_of_not_lt hGe, list_get_append_singleton_last] at hInv; cases hInv
            rw [list_get_append_lt hLt] at hInv hProc hLtSeq
            by_cases hIJ : i = j
            · subst hIJ
              simp only [hJUpd] at hLtSeq
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hLtSeq) with hOldLt | hOldEq
              · obtain ⟨rIdx, hIr, hObs⟩ := S.completedBeforeSeq ⟨idx.val, hLt⟩ i hInv hProc hOldLt
                exact ⟨rIdx.castLE (by simp), hIr,
                  by rw [list_get_append_left, list_get_append_lt hLt]; exact hObs.1,
                  by rw [list_get_append_left]; exact hObs.2⟩
              · refine ⟨respIdx, hLt, ?_, by rw [list_get_append_singleton_last]; rfl⟩
                rw [list_get_append_singleton_last, list_get_append_lt hLt]
                cases hK : ((prefixHistory r k).get ⟨idx.val, hLt⟩).key with
                | mk p id0 =>
                  simp only [hK] at hProc hOldEq
                  simp [newEv, keyJ, Event.key, hProc, hOldEq]
            · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              obtain ⟨rIdx, hIr, hObs⟩ := S.completedBeforeSeq ⟨idx.val, hLt⟩ i hInv hProc (by rwa [← hSameI])
              exact ⟨rIdx.castLE (by simp), hIr,
                by rw [list_get_append_left, list_get_append_lt hLt]; exact hObs.1,
                by rw [list_get_append_left]; exact hObs.2⟩
          activeSending := fun i inp' hM => by
            by_cases hIJ : i = j
            · subst hIJ
              rcases hM with h1 | h1 <;> (have := h1.1; simp [hJUpd] at this)
            · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hMOld : MatchesStage home (r.stateAt k) i (.sending inp') ∨ MatchesStage home (r.stateAt k) i (.reqInFlight inp') := by
                rcases hM with h1 | h2
                · left; simpa [MatchesStage, hSameI, hWAll, hOutEq] using h1
                · right; simpa [MatchesStage, hSameI, hWAll, hOutEq] using h2
              obtain ⟨⟨invIdx, hInv⟩, hNotIn⟩ := S.activeSending i inp' hMOld
              refine ⟨⟨invIdx.castLE (by simp), by rw [list_get_append_left, hSameI]; exact hInv⟩, fun q hq => ?_⟩
              obtain ⟨p0, hp0, _, hQ1⟩ := hMemAttach hq
              rw [hQ1]
              by_cases hK : p0.1.key = keyJ
              · simp only [hK, ↓reduceIte, liftChosen, hSameI]
                intro hEq; exact hIJ (Fin.ext (congrArg Key.process hEq).symm)
              · simpa [hK, liftChosen, hSameI] using hNotIn p0 hp0
          activeProcessed := fun i out' hM => by
            by_cases hIJ : i = j
            · subst hIJ
              rcases hM with h1 | h1 | h1 <;> (have := h1.1; simp [hJUpd] at this)
            · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hMOld : MatchesStage home (r.stateAt k) i (.respQueued out') ∨
                  MatchesStage home (r.stateAt k) i (.respInFlight out') ∨
                  MatchesStage home (r.stateAt k) i (.ready out') := by
                rcases hM with h1 | h2 | h3
                · left; simpa [MatchesStage, hSameI, hWAll, hOutEq] using h1
                · right; left; simpa [MatchesStage, hSameI, hWAll, hOutEq] using h2
                · right; right; simpa [MatchesStage, hSameI, hWAll, hOutEq] using h3
              obtain ⟨p0, hp0, hK0, hO0, hR0⟩ := S.activeProcessed i out' hMOld
              have hNeK : p0.1.key ≠ keyJ := fun hEq =>
                hIJ (Fin.ext (congrArg Key.process (hK0.symm.trans hEq)))
              have hIn : (liftChosen newEv p0.1, p0.2) ∈ pts' := by
                have hAux : ∀ {l : List (Placed (prefixHistory r k))}, p0 ∈ l →
                    (liftChosen newEv p0.1, p0.2) ∈ attachResponse newEv keyJ respIdx l := by
                  intro l hl; induction l with
                  | nil => cases hl
                  | cons x xs ihx =>
                    rcases x with ⟨ax, cx⟩
                    rcases List.mem_cons.mp hl with rfl | htl
                    · simp [attachResponse, hNeK]
                    · exact List.mem_cons_of_mem _ (ihx htl)
                exact hAux hp0
              exact ⟨(liftChosen newEv p0.1, p0.2), hIn, by simpa [liftChosen, hSameI] using hK0, hO0,
                by simp [liftChosen, hR0]⟩
        }⟩
      | stop j =>
        have hHistSame : prefixHistory r (k + 1) = prefixHistory r k := by simp [prefixHistory, historyAt, hEv]
        rw [hHistSame]
        have hJStep : (nodeAutomaton v0 home j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
          have hJ := hStep.2 (.inl j)
          have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hJUpd⟩ := hJStep
        have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
          hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
        have hFields : ∀ i, (node cfg' i).phase = (node (r.stateAt k) i).phase ∧
            (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq ∧
            (node cfg' i).regVal = (node (r.stateAt k) i).regVal ∧
            (node cfg' i).outbox = (node (r.stateAt k) i).outbox := fun i => by
          by_cases hIJ : i = j
          · subst hIJ; simp [hJUpd]
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])]; exact ⟨rfl, rfl, rfl, rfl⟩
        refine ⟨{
          pts := S.pts
          wf := S.wf
          valid := S.valid
          nodupInv := S.nodupInv
          coversResp := S.coversResp
          replay := (hFields home).2.2.1.symm ▸ S.replay
          inWindow := S.inWindow
          ordered := S.ordered
          keySeqBound := fun idx => by
            obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound idx
            exact ⟨i, hP, by rw [(hFields i).2.1]; exact hLe, fun h => by
              rw [(hFields i).2.1] at h; rw [(hFields i).1]; exact hAt h⟩
          completedBeforeSeq := fun idx i hI hP hLt => S.completedBeforeSeq idx i hI hP (by rw [← (hFields i).2.1]; exact hLt)
          activeSending := fun i inp' hM => by
            rw [(hFields i).2.1]
            apply S.activeSending i inp'
            rcases hM with h1 | h2
            · left; simpa [MatchesStage, (hFields i).1, (hFields i).2.1, (hFields home).2.2.2, hWAll] using h1
            · right; simpa [MatchesStage, (hFields i).1, (hFields i).2.1, (hFields home).2.2.2, hWAll] using h2
          activeProcessed := fun i out hM => by
            rw [(hFields i).2.1]
            apply S.activeProcessed i out
            rcases hM with h1 | h2 | h3
            · left; simpa [MatchesStage, (hFields i).1, (hFields i).2.1, (hFields home).2.2.2, hWAll] using h1
            · right; left; simpa [MatchesStage, (hFields i).1, (hFields i).2.1, (hFields home).2.2.2, hWAll] using h2
            · right; right; simpa [MatchesStage, (hFields i).1, (hFields i).2.1, (hFields home).2.2.2, hWAll] using h3
        }⟩
      | internal _ e => exact Empty.elim e
      | send e m =>
        have hHistSame : prefixHistory r (k + 1) = prefixHistory r k := by simp [prefixHistory, historyAt, hEv]
        rw [hHistSame]
        have hSrcStep : (nodeAutomaton v0 home e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
          have hJ := hStep.2 (.inl e.1)
          have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hRegEq : (node cfg' home).regVal = (node (r.stateAt k) home).regVal := by
          by_cases hSH : e.1 = home
          · rw [← hSH]; cases m with
            | req _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
            | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
          · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]
        have hSeqEq : ∀ i, (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := fun i => by
          by_cases hIS : i = e.1
          · subst hIS; cases m with
            | req _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
            | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]
        have hNotIdle : ∀ i, (node (r.stateAt k) i).phase ≠ .idle → (node cfg' i).phase ≠ .idle := fun i hNe => by
          by_cases hIS : i = e.1
          · subst hIS; cases m with
            | req _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
            | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simpa [hUpd] using hNe
          · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hNe
        refine ⟨{
          pts := S.pts
          wf := S.wf
          valid := S.valid
          nodupInv := S.nodupInv
          coversResp := S.coversResp
          replay := hRegEq.symm ▸ S.replay
          inWindow := S.inWindow
          ordered := S.ordered
          keySeqBound := fun idx => by
            obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound idx
            exact ⟨i, hP, by rw [hSeqEq i]; exact hLe, fun h => by
              rw [hSeqEq i] at h; exact ⟨(hAt h).1, hNotIdle i (hAt h).2⟩⟩
          completedBeforeSeq := fun idx i hI hP hLt => S.completedBeforeSeq idx i hI hP (by rw [← hSeqEq i]; exact hLt)
          activeSending := fun i inp' hM => by
            rw [hSeqEq i]
            obtain ⟨stOld, hStOld⟩ := hStage i
            cases stOld with
            | sending inp0 =>
              have hInpEq : inp' = inp0 := by
                cases m with
                | req seq inp1 =>
                  obtain ⟨_, _, hE2, hPh, _, hUpd⟩ := hSrcStep
                  by_cases hIS : i = e.1
                  · subst hIS
                    have h01 : inp0 = inp1 := by have := hStOld.1.symm.trans hPh; injection this
                    subst h01
                    rcases hM with h1 | h2
                    · have := h1.1; simp [hUpd] at this
                    · have hF := h2.2.1; have hEEq : (e.1, home) = e := Prod.ext rfl hE2.symm
                      rw [hEEq, hWireE, List.filter_append] at hF
                      erw [filter_req_eq_nil (by rw [← hEEq]; exact hStOld.2.1)] at hF
                      simp at hF; exact hF.2.symm
                  · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])
                    rcases hM with h1 | h2
                    · have := h1.1; rw [hSameI, hStOld.1] at this; injection this with h; exact h.symm
                    · have := h2.1; rw [hSameI, hStOld.1] at this; cases this
                | resp seq out1 =>
                  obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep
                  have hPhI : (node cfg' i).phase = .sending inp0 := by
                    by_cases hIS : i = e.1
                    · subst hIS; simp [hUpd, hStOld.1]
                    · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                  rcases hM with h1 | h2
                  · have := h1.1; rw [hPhI] at this; injection this with h; exact h.symm
                  · have := h2.1; rw [hPhI] at this; cases this
              subst hInpEq; exact S.activeSending i inp' (Or.inl hStOld)
            | reqInFlight inp0 =>
              have hInpEq : inp' = inp0 := by
                cases m with
                | req seq inp1 =>
                  obtain ⟨_, _, _, hPh, _, _⟩ := hSrcStep
                  have hNe : i ≠ e.1 := fun h => by subst h; rw [hStOld.1] at hPh; cases hPh
                  have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) := hWireNe _ (fun h => hNe (congrArg Prod.fst h))
                  have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hNe])
                  rcases hM with h1 | h2
                  · have := h1.1; rw [hSameI, hStOld.1] at this; cases this
                  · have hF := h2.2.1; rw [hW1, hStOld.2.1] at hF; simp at hF; exact hF.2.symm
                | resp seq out1 =>
                  obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep
                  have hPhI : (node cfg' i).phase = .waiting := by
                    by_cases hIS : i = e.1
                    · subst hIS; simp [hUpd, hStOld.1]
                    · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                  have hReqF : (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) =
                      (wire (r.stateAt k) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
                    by_cases hEH : (i, home) = e
                    · rw [hEH, hWireE, List.filter_append]; simp
                    · rw [hWireNe _ hEH]
                  rcases hM with h1 | h2
                  · have := h1.1; rw [hPhI] at this; cases this
                  · have hF := h2.2.1; erw [hReqF] at hF; erw [hStOld.2.1] at hF; simp at hF; exact hF.2.symm
              subst hInpEq; exact S.activeSending i inp' (Or.inr hStOld)
            | idle | respQueued _ | respInFlight _ | ready _ | dropped =>
              exfalso
              have hPhSame : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
                by_cases hIS : i = e.1
                · subst hIS
                  cases m with
                  | req _ _ => obtain ⟨_, _, _, hPh, _, _⟩ := hSrcStep; rw [hStOld.1] at hPh; cases hPh
                  | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
                · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]
              have hReqNil : (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) = [] := by
                by_cases hEH : (i, home) = e
                · cases m with
                  | req _ _ =>
                    obtain ⟨_, _, _, hPh, _, _⟩ := hSrcStep
                    have hIE : i = e.1 := congrArg Prod.fst hEH
                    subst hIE; rw [hStOld.1] at hPh; cases hPh
                  | resp _ _ => rw [hEH, hWireE, List.filter_append]; erw [filter_req_eq_nil (by rw [← hEH]; exact hStOld.2.1)]; rfl
                · rw [hWireNe _ hEH]; exact filter_req_eq_nil hStOld.2.1
              rcases hM with h1 | h2
              · have := h1.1; rw [hPhSame, hStOld.1] at this; cases this
              · have := h2.2.1; erw [hReqNil] at this; cases this
          activeProcessed := fun i out' hM => by
            rw [hSeqEq i]
            obtain ⟨stOld, hStOld⟩ := hStage i
            cases stOld with
            | respQueued out0 =>
              have hOutEq : out' = out0 := by
                cases m with
                | req _ _ =>
                  obtain ⟨_, _, _, hPh, _, hUpd⟩ := hSrcStep
                  have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                    by_cases hSH : e.1 = home
                    · rw [← hSH, hUpd]
                    · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]
                  rcases hM with h1 | h2 | h3
                  · have := h1.2.2.1; rw [hOutI, hStOld.2.2.1] at this; simp at this; exact this.2.symm
                  · have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
                      by_cases hEH : (home, i) = e
                      · rw [hEH, hWireE, List.filter_append]; erw [filter_resp_eq_nil (by rw [← hEH]; exact hStOld.2.2.2)]; rfl
                      · rw [hWireNe _ hEH]; exact filter_resp_eq_nil hStOld.2.2.2
                    have := h2.2.2.2; erw [hRespF] at this; cases this
                  · have hPhI : (node cfg' i).phase = .waiting := by
                      by_cases hIS : i = e.1
                      · subst hIS; rw [hStOld.1] at hPh; cases hPh
                      · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                    have := h3.1; rw [hPhI] at this; cases this
                | resp seq out1 =>
                  obtain ⟨_, _, hE1H, rest, hOutE2, hUpd⟩ := hSrcStep
                  by_cases hID : i = e.2
                  · subst hID
                    have h10 : out1 = out0 := by
                      have h1 := hOutE2.symm.trans (hE1H ▸ hStOld.2.2.1); cases h1; rfl
                    subst h10
                    have hEEq : (home, e.2) = e := Prod.ext hE1H.symm rfl
                    rcases hM with h1 | h2 | h3
                    · have := h1.2.2.1; rw [← hE1H, hUpd] at this
                      have hRest : rest = [] := by have h2 := hOutE2.symm.trans (hE1H ▸ hStOld.2.2.1); cases h2; rfl
                      simp [Function.update_self, hRest] at this
                    · have hF := h2.2.2.2
                      rw [hEEq, hWireE, List.filter_append] at hF
                      erw [filter_resp_eq_nil (by rw [← hEEq]; exact hStOld.2.2.2)] at hF
                      simp at hF; exact hF.2.symm
                    · have hPhI : (node cfg' e.2).phase = .waiting := by
                        by_cases hD1 : e.2 = e.1
                        · rw [hD1, hUpd]; exact hD1 ▸ hStOld.1
                        · rw [hNodeSame e.2 (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hD1])]; exact hStOld.1
                      have := h3.1; rw [hPhI] at this; cases this
                  · have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                      rw [← hE1H, hUpd]; simp [Function.update_of_ne hID]
                    have hW2 : wire cfg' (home, i) = wire (r.stateAt k) (home, i) := hWireNe _ (fun h => hID (congrArg Prod.snd h))
                    rcases hM with h1 | h2 | h3
                    · have := h1.2.2.1; rw [hOutI, hStOld.2.2.1] at this; simp at this; exact this.2.symm
                    · have := h2.2.2.2; rw [hW2] at this; erw [filter_resp_eq_nil hStOld.2.2.2] at this; cases this
                    · have hPhI : (node cfg' i).phase = .waiting := by
                        by_cases hIS : i = e.1
                        · subst hIS; simp [hUpd, hStOld.1]
                        · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                      have := h3.1; rw [hPhI] at this; cases this
              subst hOutEq; exact S.activeProcessed i out' (Or.inl hStOld)
            | respInFlight out0 =>
              have hOutEq : out' = out0 := by
                have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                    (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                  by_cases hEH : (home, i) = e
                  · cases m with
                    | req _ _ => rw [hEH, hWireE, List.filter_append]; simp
                    | resp _ _ =>
                      obtain ⟨_, _, hE1H, _, hOutE2, _⟩ := hSrcStep
                      have hIE : i = e.2 := congrArg Prod.snd hEH
                      subst hIE; rw [hE1H] at hOutE2; rw [hStOld.2.2.1] at hOutE2; cases hOutE2
                  · rw [hWireNe _ hEH]
                have hPhI : (node cfg' i).phase = .waiting := by
                  by_cases hIS : i = e.1
                  · subst hIS
                    cases m with
                    | req _ _ => obtain ⟨_, _, _, hPh, _, _⟩ := hSrcStep; rw [hStOld.1] at hPh; cases hPh
                    | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd, hStOld.1]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                rcases hM with h1 | h2 | h3
                · have hOutI : (node cfg' home).outbox i = [] := by
                    cases m with
                    | req _ _ =>
                      obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep
                      by_cases hSH : e.1 = home
                      · rw [← hSH, hUpd]; simpa [hSH] using hStOld.2.2.1
                      · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]; exact hStOld.2.2.1
                    | resp _ _ =>
                      obtain ⟨_, _, hE1H, _, hOutE2, hUpd⟩ := hSrcStep
                      by_cases hID : i = e.2
                      · subst hID; rw [hE1H] at hOutE2; rw [hStOld.2.2.1] at hOutE2; cases hOutE2
                      · rw [← hE1H, hUpd]; simp [Function.update_of_ne hID, hE1H]; exact hStOld.2.2.1
                  have := h1.2.2.1; rw [hOutI] at this; cases this
                · have := h2.2.2.2; erw [hRespF] at this; erw [hStOld.2.2.2] at this; simp at this; exact this.2.symm
                · have := h3.1; rw [hPhI] at this; cases this
              subst hOutEq; exact S.activeProcessed i out' (Or.inr (Or.inl hStOld))
            | ready out0 =>
              have hOutEq : out' = out0 := by
                have hPhI : (node cfg' i).phase = .ready out0 := by
                  by_cases hIS : i = e.1
                  · subst hIS
                    cases m with
                    | req _ _ => obtain ⟨_, _, _, hPh, _, _⟩ := hSrcStep; rw [hStOld.1] at hPh; cases hPh
                    | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd, hStOld.1]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]; exact hStOld.1
                rcases hM with h1 | h2 | h3
                · have := h1.1; rw [hPhI] at this; cases this
                · have := h2.1; rw [hPhI] at this; cases this
                · have := h3.1; rw [hPhI] at this; injection this with h; exact h.symm
              subst hOutEq; exact S.activeProcessed i out' (Or.inr (Or.inr hStOld))
            | idle | sending _ | reqInFlight _ | dropped =>
              exfalso
              have hOutI : (node cfg' home).outbox i = [] := by
                cases m with
                | req _ _ =>
                  obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep
                  by_cases hSH : e.1 = home
                  · rw [← hSH, hUpd]; simpa [hSH] using hStOld.2.2.1
                  · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]; exact hStOld.2.2.1
                | resp _ _ =>
                  obtain ⟨_, _, hE1H, _, hOutE2, hUpd⟩ := hSrcStep
                  by_cases hID : i = e.2
                  · subst hID; rw [hE1H] at hOutE2; rw [hStOld.2.2.1] at hOutE2; cases hOutE2
                  · rw [← hE1H, hUpd]; simp [Function.update_of_ne hID, hE1H]; exact hStOld.2.2.1
              have hRespNil : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
                by_cases hEH : (home, i) = e
                · cases m with
                  | req _ _ => rw [hEH, hWireE, List.filter_append]; erw [filter_resp_eq_nil (by rw [← hEH]; exact hStOld.2.2.2)]; rfl
                  | resp _ _ =>
                    obtain ⟨_, _, hE1H, _, hOutE2, _⟩ := hSrcStep
                    have hIE : i = e.2 := congrArg Prod.snd hEH
                    subst hIE; rw [hE1H] at hOutE2; rw [hStOld.2.2.1] at hOutE2; cases hOutE2
                · rw [hWireNe _ hEH]; exact filter_resp_eq_nil hStOld.2.2.2
              have hNotReady : (node cfg' i).phase ≠ .ready out' := by
                by_cases hIS : i = e.1
                · subst hIS
                  cases m with
                  | req _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd]
                  | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hSrcStep; simp [hUpd, hStOld.1]
                · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS]), hStOld.1]; intro h; cases h
              rcases hM with h1 | h2 | h3
              · have := h1.2.2.1; rw [hOutI] at this; cases this
              · have := h2.2.2.2; erw [hRespNil] at this; cases this
              · exact hNotReady h3.1
        }⟩
      | receive e m =>
        have hHistSame : prefixHistory r (k + 1) = prefixHistory r k := by simp [prefixHistory, historyAt, hEv]
        rw [hHistSame]
        have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
          have hE := hStep.2 (.inr e)
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
          rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
          simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
        have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
          hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
        have hDstStep : (nodeAutomaton v0 home e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
          have hJ := hStep.2 (.inl e.2)
          have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : HomeAct n Val) ≠ .absent := by
            simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
          simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
        obtain ⟨_, hDstUpd⟩ := hDstStep
        cases m with
        | req seq inp =>
          have hE2Home : e.2 = home := hClean.1 e seq inp (by rw [hWireE]; exact List.mem_cons_self)
          have hEEq : (e.1, home) = e := Prod.ext rfl hE2Home.symm
          obtain ⟨stSrc, hStSrc⟩ := hStage e.1
          have hReqStage : MatchesStage home (r.stateAt k) e.1 (.reqInFlight inp) ∧ seq = (node (r.stateAt k) e.1).opSeq := by
            cases stSrc with
            | reqInFlight inp0 =>
              have hF := hStSrc.2.1; rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq, HomeMsg.req.injEq] at hF
              exact ⟨hF.1.2 ▸ hStSrc, hF.1.1⟩
            | idle => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | sending _ => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | respQueued _ => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | respInFlight _ => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | ready _ => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
            | dropped => exact absurd rfl (hStSrc.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
          obtain ⟨hSrcInFlight, hSeqSrc⟩ := hReqStage
          have hSeqEq : ∀ i, (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := fun i => by
            by_cases hID : i = e.2
            · subst hID; split_ifs at hDstUpd <;> simp [hDstUpd]
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]
          have hPhEq : ∀ i, (node cfg' i).phase = (node (r.stateAt k) i).phase := fun i => by
            by_cases hID : i = e.2
            · subst hID; split_ifs at hDstUpd <;> simp [hDstUpd]
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]
          by_cases hStop : (node (r.stateAt k) home).stopped = true
          · have hStopE2 : (node (r.stateAt k) e.2).stopped = true := by rwa [hE2Home]
            simp only [hStopE2, ↓reduceIte] at hDstUpd
            have hAllSameNode : ∀ i, node cfg' i = node (r.stateAt k) i := fun i => by
              by_cases hID : i = e.2
              · subst hID; exact hDstUpd
              · exact hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
            have hNoReqSrc : ∀ m ∈ wire cfg' (e.1, home), ∀ s inp', m ≠ .req s inp' := by
              have hF := hSrcInFlight.2.1; rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq] at hF
              rw [hEEq]; exact no_req_of_filter_nil hF.2
            refine ⟨{
              pts := S.pts
              wf := S.wf
              valid := S.valid
              nodupInv := S.nodupInv
              coversResp := S.coversResp
              replay := by rw [hAllSameNode home]; exact S.replay
              inWindow := S.inWindow
              ordered := S.ordered
              keySeqBound := fun idx => by simpa [hAllSameNode] using S.keySeqBound idx
              completedBeforeSeq := fun idx i hI hP hLt => S.completedBeforeSeq idx i hI hP (by rw [← hAllSameNode i]; exact hLt)
              activeSending := fun i inp' hM => by
                rw [hAllSameNode i]
                by_cases hIS : i = e.1
                · subst hIS
                  rcases hM with h1 | h2
                  · have := h1.1; rw [hAllSameNode e.1, hSrcInFlight.1] at this; cases this
                  · have := h2.2.1; erw [filter_req_eq_nil hNoReqSrc] at this; cases this
                · have hW1 := hWireNe (i, home) (fun h => hIS (congrArg Prod.fst h))
                  have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                      (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                    by_cases hEH : (home, i) = e
                    · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE; simpa using hF.symm
                    · rw [hWireNe _ hEH]
                  have hNoResp : (∀ m ∈ wire cfg' (home, i), ∀ s out', m ≠ .resp s out') →
                      ∀ m ∈ wire (r.stateAt k) (home, i), ∀ s out', m ≠ .resp s out' := fun hNew =>
                    no_resp_of_filter_nil (by rw [← hRespF]; exact filter_resp_eq_nil hNew)
                  apply S.activeSending i inp'
                  rcases hM with h1 | h2
                  · left; exact ⟨by rw [← hAllSameNode i]; exact h1.1, by rw [← hW1]; exact h1.2.1, by rw [← hAllSameNode home]; exact h1.2.2.1, hNoResp h1.2.2.2⟩
                  · right; exact ⟨by rw [← hAllSameNode i]; exact h2.1, by rw [← hW1, ← hAllSameNode i]; exact h2.2.1, by rw [← hAllSameNode home]; exact h2.2.2.1, hNoResp h2.2.2.2⟩
              activeProcessed := fun i out hM => by
                rw [hAllSameNode i]
                by_cases hIS : i = e.1
                · subst hIS
                  rcases hM with h1 | h2 | h3
                  · have := h1.2.2.1; rw [hAllSameNode home, hSrcInFlight.2.2.1] at this; cases this
                  · have hRespF : (wire cfg' (home, e.1)).filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
                      by_cases hEH : (home, e.1) = e
                      · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE
                        rw [filter_resp_eq_nil (by rw [← hEH]; exact hSrcInFlight.2.2.2)] at hF; simpa using hF.symm
                      · rw [hWireNe _ hEH]; exact filter_resp_eq_nil hSrcInFlight.2.2.2
                    have := h2.2.2.2; erw [hRespF] at this; cases this
                  · have := h3.1; rw [hAllSameNode e.1, hSrcInFlight.1] at this; cases this
                · have hW1 := hWireNe (i, home) (fun h => hIS (congrArg Prod.fst h))
                  have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                      (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                    by_cases hEH : (home, i) = e
                    · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE; simpa using hF.symm
                    · rw [hWireNe _ hEH]
                  have hNoResp : (∀ m ∈ wire cfg' (home, i), ∀ s out', m ≠ .resp s out') →
                      ∀ m ∈ wire (r.stateAt k) (home, i), ∀ s out', m ≠ .resp s out' := fun hNew =>
                    no_resp_of_filter_nil (by rw [← hRespF]; exact filter_resp_eq_nil hNew)
                  apply S.activeProcessed i out
                  rcases hM with h1 | h2 | h3
                  · left; exact ⟨by rw [← hAllSameNode i]; exact h1.1, by rw [← hW1]; exact h1.2.1, by rw [← hAllSameNode home, ← hAllSameNode i]; exact h1.2.2.1, hNoResp h1.2.2.2⟩
                  · right; left; exact ⟨by rw [← hAllSameNode i]; exact h2.1, by rw [← hW1]; exact h2.2.1, by rw [← hAllSameNode home]; exact h2.2.2.1, by erw [← hRespF]; rw [← hAllSameNode i]; exact h2.2.2.2⟩
                  · right; right; exact ⟨by rw [← hAllSameNode i]; exact h3.1, by rw [← hW1]; exact h3.2.1, by rw [← hAllSameNode home]; exact h3.2.2.1, hNoResp h3.2.2.2⟩
            }⟩
          · -- LINEARIZATION POINT: `home` processes `.req seq inp` from `e.1`!
            simp only [hE2Home, hStop, ↓reduceIte] at hDstUpd
            obtain ⟨⟨invIdx, hInvGet⟩, hNotInPts⟩ := S.activeSending e.1 inp (Or.inr hSrcInFlight)
            let res := transition (node (r.stateAt k) home).regVal inp
            let newOp : Chosen (prefixHistory r k) :=
              { key := ⟨e.1.val, (node (r.stateAt k) e.1).opSeq⟩
                input := inp
                output := res.1
                invocation := invIdx
                response := none }
            let newPt : Placed (prefixHistory r k) := (newOp, (prefixHistory r k).length)
            let pts' : List (Placed (prefixHistory r k)) := S.pts ++ [newPt]
            have hNoRespNew : ∀ rIdx : Fin (prefixHistory r k).length, ¬ ObservedResponse (prefixHistory r k) newOp.key rIdx := by
              intro rIdx hObs
              obtain ⟨i, hP, _, hAt⟩ := S.keySeqBound rIdx
              have hIE : i = e.1 := Fin.ext (hP.symm.trans (congrArg Key.process hObs.1))
              subst hIE
              have hIsInv := (hAt (congrArg Key.id hObs.1)).1
              rw [hObs.2] at hIsInv; cases hIsInv
            have hValidNew : newOp.Valid := ⟨hInvGet, hNoRespNew⟩
            have hValid' : ∀ p ∈ pts', p.1.Valid := by
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact S.valid p hp1
              · cases List.mem_singleton.mp hp2; exact hValidNew
            have hNodup' : ((pts'.map Prod.fst).map Chosen.invocation).Nodup := by
              simp only [pts', List.map_append, List.map_singleton]
              rw [List.nodup_append]
              refine ⟨S.nodupInv, List.nodup_singleton _, fun x hx y hy hEq => ?_⟩
              cases List.mem_singleton.mp hy
              rw [List.mem_map] at hx
              obtain ⟨a0, ha0, hInv0⟩ := hx
              rw [List.mem_map] at ha0
              obtain ⟨p0, hp0, rfl⟩ := ha0
              have hV0 := S.valid p0 hp0
              have hK0 : p0.1.key = newOp.key := by
                have h1 := hV0.1
                rw [hInv0, hEq] at h1
                exact congrArg Event.key (h1.symm.trans hInvGet)
              exact hNotInPts p0 hp0 hK0
            have hCovers' : ∀ idx : Fin (prefixHistory r k).length,
                ((prefixHistory r k).get idx).isInvocation = false →
                some idx ∈ (pts'.map Prod.fst).map Chosen.response := by
              intro idx hResp
              simp only [pts', List.map_append, List.mem_append]
              exact Or.inl (S.coversResp idx hResp)
            have hReplay' : ReplayTo v0 (node cfg' home).regVal (pts'.map Prod.fst) := by
              simp only [pts', List.map_append, List.map_singleton]
              have hReg' : (node cfg' home).regVal = res.2 := by rw [hDstUpd]
              rw [hReg']
              exact replayTo_append_singleton S.replay (show transition (node (r.stateAt k) home).regVal inp = (res.1, res.2) from rfl)
            have hInWin' : ∀ p ∈ pts', InWindow p := by
              intro p hp
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact S.inWindow p hp1
              · cases List.mem_singleton.mp hp2
                exact ⟨invIdx.isLt, le_rfl⟩
            have hOrd' : pts'.Pairwise (fun a b => a.2 ≤ b.2) := by
              rw [List.pairwise_append]
              refine ⟨S.ordered, List.pairwise_singleton _ _, fun p0 hp0 p1 hp1 => ?_⟩
              cases List.mem_singleton.mp hp1
              have hW := (S.inWindow p0 hp0).2
              cases hr : p0.1.response with
              | none => simpa [Chosen.upper, hr] using hW
              | some r0 => simp only [Chosen.upper, hr] at hW; exact hW.trans (Nat.le_of_lt r0.isLt)
            have hNoReqSrc : ∀ m ∈ wire cfg' (e.1, home), ∀ s inp', m ≠ .req s inp' := by
              have hF := hSrcInFlight.2.1; rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq] at hF
              rw [hEEq]; exact no_req_of_filter_nil hF.2
            refine ⟨{
              pts := pts'
              wf := S.wf
              valid := hValid'
              nodupInv := hNodup'
              coversResp := hCovers'
              replay := hReplay'
              inWindow := hInWin'
              ordered := hOrd'
              keySeqBound := fun idx => by
                obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound idx
                exact ⟨i, hP, by rw [hSeqEq i]; exact hLe, fun h => by
                  rw [hSeqEq i] at h; rw [hPhEq i]; exact hAt h⟩
              completedBeforeSeq := fun idx i hI hP hLt => S.completedBeforeSeq idx i hI hP (by rw [← hSeqEq i]; exact hLt)
              activeSending := fun i inp' hM => by
                rw [hSeqEq i]
                by_cases hIS : i = e.1
                · subst hIS
                  rcases hM with h1 | h2
                  · have := h1.1; rw [hPhEq e.1, hSrcInFlight.1] at this; cases this
                  · have := h2.2.1; erw [filter_req_eq_nil hNoReqSrc] at this; cases this
                · have hW1 := hWireNe (i, home) (fun h => hIS (congrArg Prod.fst h))
                  have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                    rw [hDstUpd]; simp [Function.update_of_ne hIS]
                  have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                      (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                    by_cases hEH : (home, i) = e
                    · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE; simpa using hF.symm
                    · rw [hWireNe _ hEH]
                  have hNoResp : (∀ m ∈ wire cfg' (home, i), ∀ s out', m ≠ .resp s out') →
                      ∀ m ∈ wire (r.stateAt k) (home, i), ∀ s out', m ≠ .resp s out' := fun hNew =>
                    no_resp_of_filter_nil (by rw [← hRespF]; exact filter_resp_eq_nil hNew)
                  have hMOld : MatchesStage home (r.stateAt k) i (.sending inp') ∨ MatchesStage home (r.stateAt k) i (.reqInFlight inp') := by
                    rcases hM with h1 | h2
                    · left; exact ⟨by rw [← hPhEq i]; exact h1.1, by rw [← hW1]; exact h1.2.1, by rw [← hOutI]; exact h1.2.2.1, hNoResp h1.2.2.2⟩
                    · right; exact ⟨by rw [← hPhEq i]; exact h2.1, by rw [← hW1, ← hSeqEq i]; exact h2.2.1, by rw [← hOutI]; exact h2.2.2.1, hNoResp h2.2.2.2⟩
                  obtain ⟨hInv', hNotIn'⟩ := S.activeSending i inp' hMOld
                  refine ⟨hInv', fun p hp => ?_⟩
                  rcases List.mem_append.mp hp with hp1 | hp2
                  · exact hNotIn' p hp1
                  · cases List.mem_singleton.mp hp2
                    intro hEq; exact hIS (Fin.ext (congrArg Key.process hEq).symm)
              activeProcessed := fun i out' hM => by
                rw [hSeqEq i]
                by_cases hIS : i = e.1
                · subst hIS
                  have hOutEq : out' = res.1 := by
                    rcases hM with h1 | h2 | h3
                    · have hO := h1.2.2.1
                      rw [hDstUpd] at hO
                      simp [Function.update_self, hSrcInFlight.2.2.1] at hO
                      exact hO.2.symm
                    · have hRespF : (wire cfg' (home, e.1)).filter (fun m => match m with | .resp _ _ => true | _ => false) = [] := by
                        by_cases hEH : (home, e.1) = e
                        · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE
                          rw [filter_resp_eq_nil (by rw [← hEH]; exact hSrcInFlight.2.2.2)] at hF; simpa using hF.symm
                        · rw [hWireNe _ hEH]; exact filter_resp_eq_nil hSrcInFlight.2.2.2
                      have := h2.2.2.2; erw [hRespF] at this; cases this
                    · have := h3.1; rw [hPhEq e.1, hSrcInFlight.1] at this; cases this
                  subst hOutEq
                  exact ⟨newPt, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl⟩
                · have hW1 := hWireNe (i, home) (fun h => hIS (congrArg Prod.fst h))
                  have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                    rw [hDstUpd]; simp [Function.update_of_ne hIS]
                  have hRespF : (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) =
                      (wire (r.stateAt k) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
                    by_cases hEH : (home, i) = e
                    · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .resp _ _ => true | _ => false)) hWireE; simpa using hF.symm
                    · rw [hWireNe _ hEH]
                  have hNoResp : (∀ m ∈ wire cfg' (home, i), ∀ s out', m ≠ .resp s out') →
                      ∀ m ∈ wire (r.stateAt k) (home, i), ∀ s out', m ≠ .resp s out' := fun hNew =>
                    no_resp_of_filter_nil (by rw [← hRespF]; exact filter_resp_eq_nil hNew)
                  have hMOld : MatchesStage home (r.stateAt k) i (.respQueued out') ∨
                      MatchesStage home (r.stateAt k) i (.respInFlight out') ∨
                      MatchesStage home (r.stateAt k) i (.ready out') := by
                    rcases hM with h1 | h2 | h3
                    · left; exact ⟨by rw [← hPhEq i]; exact h1.1, by rw [← hW1]; exact h1.2.1, by rw [← hOutI, ← hSeqEq i]; exact h1.2.2.1, hNoResp h1.2.2.2⟩
                    · right; left; exact ⟨by rw [← hPhEq i]; exact h2.1, by rw [← hW1]; exact h2.2.1, by rw [← hOutI]; exact h2.2.2.1, by erw [← hRespF]; rw [← hSeqEq i]; exact h2.2.2.2⟩
                    · right; right; exact ⟨by rw [← hPhEq i]; exact h3.1, by rw [← hW1]; exact h3.2.1, by rw [← hOutI]; exact h3.2.2.1, hNoResp h3.2.2.2⟩
                  obtain ⟨p0, hp0, hK, hO, hR⟩ := S.activeProcessed i out' hMOld
                  exact ⟨p0, List.mem_append_left _ hp0, hK, hO, hR⟩
            }⟩
        | resp seq out =>
          have hE1Home : e.1 = home := hClean.2 e seq out (by rw [hWireE]; exact List.mem_cons_self)
          have hEEq : (home, e.2) = e := Prod.ext hE1Home.symm rfl
          have hSeqEq : ∀ i, (node cfg' i).opSeq = (node (r.stateAt k) i).opSeq := fun i => by
            by_cases hID : i = e.2
            · subst hID
              by_cases hStp : (node (r.stateAt k) e.2).stopped = true
              · simp [hStp] at hDstUpd; simp [hDstUpd]
              · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                  (try split_ifs at hDstUpd) <;> simp [hDstUpd]
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]
          have hRegEq : (node cfg' home).regVal = (node (r.stateAt k) home).regVal := by
            by_cases hDH : e.2 = home
            · rw [← hDH]
              by_cases hStp : (node (r.stateAt k) e.2).stopped = true
              · simp [hStp] at hDstUpd; simp [hDstUpd]
              · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                  (try split_ifs at hDstUpd) <;> simp [hDstUpd]
            · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDH])]
          have hOutEq : ∀ i, (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := fun i => by
            by_cases hDH : e.2 = home
            · rw [← hDH]
              by_cases hStp : (node (r.stateAt k) e.2).stopped = true
              · simp [hStp] at hDstUpd; simp [hDstUpd]
              · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                  (try split_ifs at hDstUpd) <;> simp [hDstUpd]
            · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDH])]
          have hNotIdle : ∀ i, (node (r.stateAt k) i).phase ≠ .idle → (node cfg' i).phase ≠ .idle := fun i hNe => by
            by_cases hID : i = e.2
            · subst hID
              by_cases hStp : (node (r.stateAt k) e.2).stopped = true
              · simp [hStp] at hDstUpd; rwa [hDstUpd]
              · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                  (try split_ifs at hDstUpd) <;> simp [hDstUpd, hPh] at hNe ⊢
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]; exact hNe
          obtain ⟨stDst, hStDst⟩ := hStage e.2
          have hDstInFlight : MatchesStage home (r.stateAt k) e.2 (.respInFlight out) ∧ seq = (node (r.stateAt k) e.2).opSeq := by
            cases stDst with
            | respInFlight out0 =>
              have hF := hStDst.2.2.2; rw [hEEq, hWireE] at hF
              simp only [List.filter_cons, ↓reduceIte, List.cons.injEq, HomeMsg.resp.injEq] at hF
              exact ⟨hF.1.2 ▸ hStDst, hF.1.1⟩
            | idle => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | sending _ => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | reqInFlight _ => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | respQueued _ => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | ready _ => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
            | dropped => exact absurd rfl (hStDst.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
          obtain ⟨hDstStage, hSeqDst⟩ := hDstInFlight
          have hReqF : ∀ i, (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) =
              (wire (r.stateAt k) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := fun i => by
            by_cases hEH : (i, home) = e
            · rw [hEH]; have hF := congrArg (List.filter (fun m => match m with | .req _ _ => true | _ => false)) hWireE; simpa using hF.symm
            · rw [hWireNe _ hEH]
          have hNoReqBack : ∀ i, (∀ m ∈ wire cfg' (i, home), ∀ s inp', m ≠ .req s inp') →
              ∀ m ∈ wire (r.stateAt k) (i, home), ∀ s inp', m ≠ .req s inp' := fun i hNew =>
            no_req_of_filter_nil (by rw [← hReqF i]; exact filter_req_eq_nil hNew)
          refine ⟨{
            pts := S.pts
            wf := S.wf
            valid := S.valid
            nodupInv := S.nodupInv
            coversResp := S.coversResp
            replay := hRegEq.symm ▸ S.replay
            inWindow := S.inWindow
            ordered := S.ordered
            keySeqBound := fun idx => by
              obtain ⟨i, hP, hLe, hAt⟩ := S.keySeqBound idx
              exact ⟨i, hP, by rw [hSeqEq i]; exact hLe, fun h => by
                rw [hSeqEq i] at h; exact ⟨(hAt h).1, hNotIdle i (hAt h).2⟩⟩
            completedBeforeSeq := fun idx i hI hP hLt => S.completedBeforeSeq idx i hI hP (by rw [← hSeqEq i]; exact hLt)
            activeSending := fun i inp' hM => by
              rw [hSeqEq i]
              by_cases hID : i = e.2
              · subst hID
                rcases hM with h1 | h2
                · exfalso
                  by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                  · simp [hStp] at hDstUpd; have := h1.1; rw [hDstUpd, hDstStage.1] at this; cases this
                  · simp [hStp, hDstStage.1, hE1Home, hSeqDst] at hDstUpd; have := h1.1; rw [hDstUpd] at this; cases this
                · exfalso
                  have := h2.2.1; erw [hReqF e.2] at this; rw [filter_req_eq_nil hDstStage.2.1] at this; cases this
              · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
                have hW2 := hWireNe (home, i) (fun h => hID (congrArg Prod.snd h))
                apply S.activeSending i inp'
                rcases hM with h1 | h2
                · left; exact ⟨by rw [← hSameI]; exact h1.1, hNoReqBack i h1.2.1, by rw [← hOutEq i]; exact h1.2.2.1, by rw [← hW2]; exact h1.2.2.2⟩
                · right; exact ⟨by rw [← hSameI]; exact h2.1, by erw [← hReqF i]; rw [← hSameI]; exact h2.2.1, by rw [← hOutEq i]; exact h2.2.2.1, by rw [← hW2]; exact h2.2.2.2⟩
            activeProcessed := fun i out' hM => by
              rw [hSeqEq i]
              by_cases hID : i = e.2
              · subst hID
                have hOutEq' : out' = out := by
                  rcases hM with h1 | h2 | h3
                  · have := h1.2.2.1; rw [hOutEq e.2, hDstStage.2.2.1] at this; cases this
                  · have hF := hDstStage.2.2.2; rw [hEEq, hWireE] at hF
                    simp only [List.filter_cons, ↓reduceIte, List.cons.injEq] at hF
                    have := h2.2.2.2; rw [hEEq, hF.2] at this; cases this
                  · by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                    · simp [hStp] at hDstUpd; have := h3.1; rw [hDstUpd, hDstStage.1] at this; cases this
                    · simp [hStp, hDstStage.1, hE1Home, hSeqDst] at hDstUpd
                      have := h3.1; rw [hDstUpd] at this; injection this with h; exact h.symm
                subst hOutEq'
                exact S.activeProcessed e.2 out' (Or.inr (Or.inl hDstStage))
              · have hSameI := hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
                have hW2 := hWireNe (home, i) (fun h => hID (congrArg Prod.snd h))
                apply S.activeProcessed i out'
                rcases hM with h1 | h2 | h3
                · left; exact ⟨by rw [← hSameI]; exact h1.1, hNoReqBack i h1.2.1, by rw [← hOutEq i, ← hSameI]; exact h1.2.2.1, by rw [← hW2]; exact h1.2.2.2⟩
                · right; left; exact ⟨by rw [← hSameI]; exact h2.1, hNoReqBack i h2.2.1, by rw [← hOutEq i]; exact h2.2.2.1, by rw [← hW2, ← hSameI]; exact h2.2.2.2⟩
                · right; right; exact ⟨by rw [← hSameI]; exact h3.1, hNoReqBack i h3.2.1, by rw [← hOutEq i]; exact h3.2.2.1, by rw [← hW2]; exact h3.2.2.2⟩
          }⟩

/-- **§17.2 Flagship Atomicity / Linearizability Theorem**:
for every finite prefix `N` of every well-formed execution `r` of `HomeNode.network v0 home`
(unconditionally — no fairness and no `NoStops` required!), `prefixHistory r N` admits an
`AtomicHistory.IntervalWitness` and an `AtomicHistory.Linearization registerStep v0`. -/
theorem homeNode_linearizable {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home))
    (hWF : WellFormedClient r) (N : Nat) :
    ∃ ops : List (Chosen (prefixHistory r N)),
      Linearization registerStep v0 (prefixHistory r N) ops := by
  obtain ⟨S⟩ := build_linState hExec hWF N
  have hIW : IntervalWitness registerStep v0 (prefixHistory r N) S.pts :=
    ⟨⟨S.wf, fun a ha => by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
        exact S.valid p hp, S.nodupInv, S.coversResp⟩,
     replayTo_implies_replay S.replay,
     ⟨S.inWindow, S.ordered⟩⟩
  exact ⟨S.pts.map Prod.fst, interval_sound hIW⟩

/-! ## §17.2.2 Generic Stage Advancement, Wait-Free Liveness & `3ℓ + 2d` Round-Trip Time -/

private lemma unstopped_of_noStops {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) (hNoStops : NoStops r) :
    ∀ k (i : Fin n), (node (r.stateAt k) i).stopped = false := by
  intro k
  induction k with
  | zero =>
    intro i; have hI : node (r.stateAt 0) i = initState v0 := hExec.1 (.inl i); simp [hI, initState]
  | succ k ih =>
    intro i
    cases hEv : r.events.get? k with
    | none => simp only [Path.stateAt, hEv]; exact ih i
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 k a cfg' hEv
      simp only [Path.stateAt, hEv]
      have hJ := hStep.2 (.inl i)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' i = node (r.stateAt k) i at hJ; rw [hJ]; exact ih i
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton v0 home i).step (node (r.stateAt k) i) a (node cfg' i) at hJ
        cases a with
        | invoke j inp =>
          obtain ⟨_, hUpd⟩ := hJ
          cases hP : (node (r.stateAt k) i).phase <;> simp [ih i, hP] at hUpd <;> rw [hUpd] <;> simp [ih i]
        | respond j out => obtain ⟨_, _, _, hUpd⟩ := hJ; simp [hUpd, ih i]
        | stop j => exact absurd hEv (hNoStops k j cfg')
        | internal _ e => exact Empty.elim e
        | send e m =>
          cases m with
          | req _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hJ; simp [hUpd, ih i]
          | resp _ _ => obtain ⟨_, _, _, _, _, hUpd⟩ := hJ; simp [hUpd, ih i]
        | receive e m =>
          obtain ⟨_, hUpd⟩ := hJ
          cases m with
          | req _ _ =>
            simp only [ih i, Bool.false_eq_true, ↓reduceIte] at hUpd
            split_ifs at hUpd <;> simp [hUpd, ih i]
          | resp _ _ =>
            simp only [ih i, Bool.false_eq_true, ↓reduceIte] at hUpd
            cases hP : (node (r.stateAt k) i).phase <;> simp [hP] at hUpd <;>
              (try split_ifs at hUpd) <;> simp [hUpd, ih i]

/-- Generic timed single-stage advancement lemma: if `Pcur` enables task `c` (with deadline `≤ d`),
every step from `Pcur` either stays in `Pcur` or enters `Pnext`, and firing `c` from `Pcur` always
enters `Pnext`, then `Pcur` at `k0` reaches `Pnext` at some `k1 ≥ k0` with `time k1 ≤ time k0 + d`. -/
private lemma timed_stage_advance {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    {bound : (tasks v0 home).Task → Option Duration}
    {time : Nat → ℝ≥0} {d : ℝ≥0}
    (clock : r.Admissible (tasks v0 home) bound time)
    {c : (tasks v0 home).Task} {b : Duration} (hb : bound c = some b) (hbd : b.val ≤ d)
    {Pcur Pnext : Nat → Prop}
    (hEn : ∀ m, Pcur m → (tasks v0 home).Enabled c (r.stateAt m))
    (hStep : ∀ m, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hFire : ∀ m a cfg', Pcur m → r.events.get? m = some (a, cfg') → (tasks v0 home).member c a → Pnext (m + 1))
    {k0 : Nat} (h0 : Pcur k0) :
    ∃ k1 ≥ k0, Pnext k1 ∧ time k1 ≤ time k0 + d := by
  obtain ⟨j, hkj, hClose, hDue⟩ := clock.wait c k0 b hb (hEn k0 h0)
  have hReach : ∀ m, k0 ≤ m → (∃ k1, k0 ≤ k1 ∧ k1 ≤ m ∧ Pnext k1) ∨ Pcur m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact Or.inr h0
    | succ m' hm' ih =>
      rcases ih with ⟨k1, hk01, hk1m, hPn⟩ | hPc
      · exact Or.inl ⟨k1, hk01, Nat.le_succ_of_le hk1m, hPn⟩
      · rcases hStep m' hPc with hPc' | hPn'
        · exact Or.inr hPc'
        · exact Or.inl ⟨m' + 1, Nat.le_succ_of_le hm', le_rfl, hPn'⟩
  rcases hReach j hkj with ⟨k1, hk01, hk1j, hPn⟩ | hPcJ
  · exact ⟨k1, hk01, hPn, (clock.mono (Nat.le_succ_of_le hk1j)).trans (hDue.trans (add_le_add_right hbd _))⟩
  · obtain ⟨a, cfg', hEv, hMem | hDis⟩ := hClose
    · exact ⟨j + 1, Nat.le_succ_of_le hkj, hFire j a cfg' hPcJ hEv hMem,
        hDue.trans (add_le_add_right hbd _)⟩
    · rcases hStep j hPcJ with hPcJ1 | hPnJ1
      · exact absurd (by simpa [Path.stateAt, hEv] using hEn (j + 1) hPcJ1) hDis
      · exact ⟨j + 1, Nat.le_succ_of_le hkj, hPnJ1, hDue.trans (add_le_add_right hbd _)⟩

/-- Generic untimed weak-fairness single-stage advancement lemma. -/
private lemma fair_stage_advance {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (fair : r.IsFairExecution (tasks v0 home))
    {c : (tasks v0 home).Task}
    {Pcur Pnext : Nat → Prop}
    (hEn : ∀ m, Pcur m → (tasks v0 home).Enabled c (r.stateAt m))
    (hStep : ∀ m, Pcur m → Pcur (m + 1) ∨ Pnext (m + 1))
    (hFire : ∀ m a cfg', Pcur m → r.events.get? m = some (a, cfg') → (tasks v0 home).member c a → Pnext (m + 1))
    {k0 : Nat} (h0 : Pcur k0) :
    ∃ k1 ≥ k0, Pnext k1 := by
  by_contra hNone
  push Not at hNone
  have hAlways : ∀ m ≥ k0, Pcur m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h0
    | succ m' hm' ih =>
      rcases hStep m' ih with hPc | hPn
      · exact hPc
      · exact absurd hPn (hNone (m' + 1) (Nat.le_succ_of_le hm'))
  rcases fair.2 c with hOcc | hDis
  · obtain ⟨j, hkj, a, cfg', hEv, hMem⟩ := hOcc k0
    exact hNone (j + 1) (Nat.le_succ_of_le hkj) (hFire j a cfg' (hAlways j hkj) hEv hMem)
  · obtain ⟨j, hkj, hNotEn⟩ := hDis k0
    exact hNotEn (hEn j (hAlways j hkj))

private lemma net_role_ne_absent {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    (a : HomeAct n Val) :
    familyRole (family (endpoints v0 home)) a ≠ .absent := by
  intro hAbs
  have hAll := (familyRole_absent_iff (A := family (endpoints v0 home)) a).mp hAbs
  cases a with
  | invoke i x => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | respond i y => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this
  | stop i => have := hAll (.inl i); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | internal _ e => exact Empty.elim e
  | send e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control, listener] at this
  | receive e m => have := hAll (.inr e); rw [family_role] at this; simp [PointToPoint.role, PointToPoint.control] at this

/-- Helper: when a FIFO channel `e` has `wire cfg e = m :: rest`, the FIFO delivery task
`⟨.inr e, ()⟩` is enabled at `cfg`! -/
private lemma fifo_enabled_of_head {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {cfg : HomeConfig n Val} {e : Fin n × Fin n} {m : HomeMsg Val} {rest : List (HomeMsg Val)}
    (hHead : wire cfg e = m :: rest) :
    (tasks v0 home).Enabled ⟨.inr e, ()⟩ cfg := by
  have hDstIn : (nodeAutomaton v0 home e.2).role (.receive e m) = .input := by
    simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo]
  have hDstNext := (nodeAutomaton v0 home e.2).input_enabled (node cfg e.2) (.receive e m) hDstIn
  refine ⟨.receive e m,
    fun c => match c with
      | .inl j => if hj : j = e.2 then hj ▸ hDstNext.choose else node cfg j
      | .inr d => if d = e then rest else wire cfg d,
    by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask]; exact ⟨m, by simp [port]⟩,
    ⟨net_role_ne_absent (.receive e m), fun c => ?_⟩⟩
  cases c with
  | inl j =>
    by_cases hj : j = e.2
    · subst hj
      simp only [Participates, family, endpoints, hDstIn, reduceCtorEq, ↓reduceIte, ↓reduceDIte]
      exact hDstNext.choose_spec
    · have hAbs : (nodeAutomaton v0 home j).role (.receive e m) = .absent := by
        simp [nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hj]
      simp [Participates, family, endpoints, hAbs, hj, node]
  | inr d =>
    by_cases hd : d = e
    · subst hd
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq]
      exact ⟨(.receive, m), rfl, by simp [wire] at hHead ⊢; exact hHead⟩
    · simp [Participates, family, fifo, LabeledFIFO.channel, port, Ne.symm hd, hd, wire]

private lemma node_step_of_participates {n : Nat} {Val : Type} {v0 : Val} {home i : Fin n}
    {cfg cfg' : HomeConfig n Val} {a : HomeAct n Val}
    (h : Participates (family (endpoints v0 home) (.inl i)) (cfg (.inl i)) a (cfg' (.inl i)))
    (hR : PointToPoint.role (completeTopo n) (.inl i) a ≠ .absent) :
    (nodeAutomaton v0 home i).step (node cfg i) a (node cfg' i) := by
  simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using h

/-- Every non-empty wire with length `≤ 1` containing `m` has `wire = [m]`. -/
private lemma wire_eq_singleton_of_mem_le_one {Val : Type} {l : List (HomeMsg Val)} {m : HomeMsg Val}
    (hLen : l.length ≤ 1) (hMem : m ∈ l) : l = [m] := by
  cases l with
  | nil => cases hMem
  | cons x tl =>
    cases tl with
    | nil => rcases List.mem_singleton.mp hMem with rfl; rfl
    | cons _ _ => simp at hLen

/-- Helper: build the 5-stage transitions from `MatchesStage` under `hExec` and `hNoStops`. -/
private lemma homeNode_five_stage_witness {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home))
    (hNoStops : NoStops r) (i : Fin n) :
    -- Stage 1: `sending inp` -> `reqInFlight inp` via task `⟨.inl i, .inl ()⟩`
    (∀ inp m, MatchesStage home (r.stateAt m) i (.sending inp) →
      (tasks v0 home).Enabled ⟨.inl i, .inl ()⟩ (r.stateAt m)) ∧
    (∀ inp m, MatchesStage home (r.stateAt m) i (.sending inp) →
      MatchesStage home (r.stateAt (m + 1)) i (.sending inp) ∨ MatchesStage home (r.stateAt (m + 1)) i (.reqInFlight inp)) ∧
    (∀ inp m a cfg', MatchesStage home (r.stateAt m) i (.sending inp) →
      r.events.get? m = some (a, cfg') → (tasks v0 home).member ⟨.inl i, .inl ()⟩ a →
      MatchesStage home (r.stateAt (m + 1)) i (.reqInFlight inp)) ∧
    -- Stage 2: `reqInFlight inp` -> `∃ out, respQueued out` via task `⟨.inr (i, home), ()⟩`
    (∀ inp m, MatchesStage home (r.stateAt m) i (.reqInFlight inp) →
      (tasks v0 home).Enabled ⟨.inr (i, home), ()⟩ (r.stateAt m)) ∧
    (∀ inp m, MatchesStage home (r.stateAt m) i (.reqInFlight inp) →
      MatchesStage home (r.stateAt (m + 1)) i (.reqInFlight inp) ∨ ∃ out, MatchesStage home (r.stateAt (m + 1)) i (.respQueued out)) ∧
    (∀ inp m a cfg', MatchesStage home (r.stateAt m) i (.reqInFlight inp) →
      r.events.get? m = some (a, cfg') → (tasks v0 home).member ⟨.inr (i, home), ()⟩ a →
      ∃ out, MatchesStage home (r.stateAt (m + 1)) i (.respQueued out)) ∧
    -- Stage 3: `respQueued out` -> `respInFlight out` via task `⟨.inl home, .inr (.inr i)⟩`
    (∀ out m, MatchesStage home (r.stateAt m) i (.respQueued out) →
      (tasks v0 home).Enabled ⟨.inl home, .inr (.inr i)⟩ (r.stateAt m)) ∧
    (∀ out m, MatchesStage home (r.stateAt m) i (.respQueued out) →
      MatchesStage home (r.stateAt (m + 1)) i (.respQueued out) ∨ MatchesStage home (r.stateAt (m + 1)) i (.respInFlight out)) ∧
    (∀ out m a cfg', MatchesStage home (r.stateAt m) i (.respQueued out) →
      r.events.get? m = some (a, cfg') → (tasks v0 home).member ⟨.inl home, .inr (.inr i)⟩ a →
      MatchesStage home (r.stateAt (m + 1)) i (.respInFlight out)) ∧
    -- Stage 4: `respInFlight out` -> `ready out` via task `⟨.inr (home, i), ()⟩`
    (∀ out m, MatchesStage home (r.stateAt m) i (.respInFlight out) →
      (tasks v0 home).Enabled ⟨.inr (home, i), ()⟩ (r.stateAt m)) ∧
    (∀ out m, MatchesStage home (r.stateAt m) i (.respInFlight out) →
      MatchesStage home (r.stateAt (m + 1)) i (.respInFlight out) ∨ MatchesStage home (r.stateAt (m + 1)) i (.ready out)) ∧
    (∀ out m a cfg', MatchesStage home (r.stateAt m) i (.respInFlight out) →
      r.events.get? m = some (a, cfg') → (tasks v0 home).member ⟨.inr (home, i), ()⟩ a →
      MatchesStage home (r.stateAt (m + 1)) i (.ready out)) ∧
    -- Stage 5: `ready out` -> `.respond i out` occurred at `m` via task `⟨.inl i, .inr (.inl ())⟩`
    (∀ out m, MatchesStage home (r.stateAt m) i (.ready out) →
      (tasks v0 home).Enabled ⟨.inl i, .inr (.inl ())⟩ (r.stateAt m)) ∧
    (∀ out m, MatchesStage home (r.stateAt m) i (.ready out) →
      MatchesStage home (r.stateAt (m + 1)) i (.ready out) ∨ ∃ cfg', r.events.get? m = some (.respond i out, cfg')) ∧
    (∀ out m a cfg', MatchesStage home (r.stateAt m) i (.ready out) →
      r.events.get? m = some (a, cfg') → (tasks v0 home).member ⟨.inl i, .inr (.inl ())⟩ a →
      ∃ cfg'', r.events.get? m = some (.respond i out, cfg'')) := by
  have hUnstop := unstopped_of_noStops hExec hNoStops
  -- Prove each of the 15 clean obligations!
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1a: sending -> enabled send req
    intro inp m hSt
    refine ⟨.send (i, home) (.req (node (r.stateAt m) i).opSeq inp),
      fun c => match c with
        | .inl j => if j = i then { node (r.stateAt m) i with phase := .waiting } else node (r.stateAt m) j
        | .inr e => if e = (i, home) then wire (r.stateAt m) e ++ [.req (node (r.stateAt m) i).opSeq inp] else wire (r.stateAt m) e,
      by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition],
      ⟨net_role_ne_absent _, fun c => ?_⟩⟩
    cases c with
    | inl j =>
      by_cases hji : j = i
      · subst hji; simp only [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ↓reduceIte, reduceCtorEq]
        exact ⟨trivial, hUnstop m j, trivial, hSt.1, rfl, rfl⟩
      · simp [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hji, hji, node]
    | inr e =>
      by_cases he : e = (i, home)
      · subst he; simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq]
        exact ⟨(.send, .req (node (r.stateAt m) i).opSeq inp), rfl, rfl⟩
      · simp [Participates, family, fifo, LabeledFIFO.channel, port, Ne.symm he, he, wire]
  · -- 1b: sending step -> sending ∨ reqInFlight
    intro inp m hSt
    cases hEv : r.events.get? m with
    | none => left; simpa [Path.stateAt, hEv] using hSt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 m a cfg' hEv
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      have hJ := hStep.2 (.inl i)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' i = node (r.stateAt m) i at hJ
        cases st' with
        | sending inp' =>
          have hEq : inp' = inp := by
            have h1 := hSt'.1; rw [hJ, hSt.1] at h1; injection h1 with h; exact h.symm
          left; rwa [← hEq]
        | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
          have := hSt'.1; rw [hJ, hSt.1] at this; cases this
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton v0 home i).step (node (r.stateAt m) i) a (node cfg' i) at hJ
        cases a with
        | send e msg =>
          cases msg with
          | req s' inp' =>
            obtain ⟨hS1, _, hS2, hPh, _, hUpd⟩ := hJ
            have hEq : inp' = inp := by have := hPh.symm.trans hSt.1; injection this
            cases hEq
            have hEEq : e = (i, home) := Prod.ext hS1 hS2
            have hW := hStep.2 (.inr (i, home))
            rw [hEEq] at hW
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
            rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
            change wire cfg' (i, home) = wire (r.stateAt m) (i, home) ++ [.req s' inp] at hEqW
            cases st' with
            | reqInFlight inp'' =>
              have hMem : HomeMsg.req s' inp ∈ (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
                rw [hEqW, List.filter_append]; simp
              erw [hSt'.2.1] at hMem; simp at hMem; right; exact hMem.2 ▸ hSt'
            | idle | sending _ | respQueued _ | respInFlight _ | ready _ | dropped =>
              exact absurd rfl (hSt'.2.1 (.req s' inp) (by rw [hEqW]; exact List.mem_append_right _ List.mem_cons_self) s' inp)
          | resp _ _ =>
            obtain ⟨_, _, _, _, _, hUpd⟩ := hJ
            cases st' with
            | sending inp' =>
              have hEq : inp' = inp := by
                have h1 := hSt'.1; rw [hUpd] at h1; simp only [hSt.1] at h1; injection h1 with h; exact h.symm
              left; rwa [← hEq]
            | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
              have := hSt'.1; simp [hUpd, hSt.1] at this
        | invoke _ _ =>
          obtain ⟨_, hUpd⟩ := hJ; simp [hUnstop m i, hSt.1] at hUpd
          cases st' with
          | sending inp' =>
            have hEq : inp' = inp := by
              have h1 := hSt'.1; rw [hUpd, hSt.1] at h1; injection h1 with h; exact h.symm
            left; rwa [← hEq]
          | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
            have := hSt'.1; rw [hUpd, hSt.1] at this; cases this
        | respond _ _ => obtain ⟨_, _, hR, _⟩ := hJ; rw [hSt.1] at hR; cases hR
        | stop j => exact absurd hEv (hNoStops m j cfg')
        | internal _ e => exact Empty.elim e
        | receive _ msg =>
          obtain ⟨_, hUpd⟩ := hJ
          have hPh : (node cfg' i).phase = .sending inp := by
            cases msg with
            | req _ _ => simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte] at hUpd; split_ifs at hUpd <;> simp [hUpd, hSt.1]
            | resp _ _ => simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte, hSt.1] at hUpd; rw [hUpd]; exact hSt.1
          cases st' with
          | sending inp' =>
            have hEq : inp' = inp := by have := hSt'.1.symm.trans hPh; injection this
            left; rwa [← hEq]
          | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
            have := hSt'.1; rw [hPh] at this; cases this
  · -- 1c: sending fires req -> reqInFlight
    intro inp m a cfg' hSt hEv hMem
    simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition] at hMem
    cases a with
    | send e msg =>
      cases msg with
      | req s' inp' =>
        have hStep := hExec.2 m _ cfg' hEv
        have hR : PointToPoint.role (completeTopo n) (.inl i) (.send e (.req s' inp') : HomeAct n Val) ≠ .absent := by
          simp [PointToPoint.role, PointToPoint.control, completeTopo, hMem]
        have hJ := hStep.2 (.inl i)
        simp only [Participates, family, endpoints, nodeAutomaton, hR, ↓reduceIte] at hJ
        change (nodeAutomaton v0 home i).step (node (r.stateAt m) i) (.send e (.req s' inp')) (node cfg' i) at hJ
        obtain ⟨hS1, _, hS2, hPh, _, _⟩ := hJ
        have hEq : inp' = inp := by have := hPh.symm.trans hSt.1; injection this
        cases hEq
        have hEEq : e = (i, home) := Prod.ext hS1 hS2
        have hW := hStep.2 (.inr (i, home))
        rw [hEEq] at hW
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
        rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
        change wire cfg' (i, home) = wire (r.stateAt m) (i, home) ++ [.req s' inp] at hEqW
        obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
        simp only [Path.stateAt, hEv] at hSt' ⊢
        cases st' with
        | reqInFlight inp'' =>
          have hM : HomeMsg.req s' inp ∈ (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
            rw [hEqW, List.filter_append]; simp
          erw [hSt'.2.1] at hM; simp at hM; exact hM.2 ▸ hSt'
        | idle | sending _ | respQueued _ | respInFlight _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.1 (.req s' inp) (by rw [hEqW]; exact List.mem_append_right _ List.mem_cons_self) s' inp)
      | resp _ _ => cases hMem
    | _ => cases hMem
  · -- 2a: reqInFlight -> FIFO (i, home) enabled
    intro inp m hSt
    have hMem : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ wire (r.stateAt m) (i, home) := by
      have hF : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈
          (wire (r.stateAt m) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
        erw [hSt.2.1]; exact List.mem_cons_self
      exact (List.mem_filter.mp hF).1
    exact fifo_enabled_of_head (wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (i, home)) hMem)
  · -- 2b: reqInFlight step -> reqInFlight ∨ ∃ out, respQueued out
    intro inp m hSt
    cases hEv : r.events.get? m with
    | none => left; simpa [Path.stateAt, hEv] using hSt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 m a cfg' hEv
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      have hMem : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ wire (r.stateAt m) (i, home) := by
        have hF : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈
            (wire (r.stateAt m) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
          erw [hSt.2.1]; exact List.mem_cons_self
        exact (List.mem_filter.mp hF).1
      have hSing := wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (i, home)) hMem
      cases a with
      | receive e msg =>
        by_cases hE : e = (i, home)
        · subst hE
          have hW := hStep.2 (.inr (i, home))
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
          rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqW
          rw [wire] at hSing; rw [hSing] at hEqW
          cases List.cons.inj hEqW |>.1
          have hHStep := node_step_of_participates (hStep.2 (.inl home)) (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo])
          obtain ⟨_, hHUpd⟩ := hHStep
          simp only [hUnstop m home, Bool.false_eq_true, ↓reduceIte] at hHUpd
          cases st' with
          | respQueued out' => exact Or.inr ⟨out', hSt'⟩
          | idle | sending _ | reqInFlight _ | respInFlight _ | ready _ | dropped =>
            have hOut := hSt'.2.2.1; rw [hHUpd] at hOut; simp [Function.update_self] at hOut
        · have hW := hStep.2 (.inr (i, home))
          have hAbs : (family (endpoints v0 home) (.inr (i, home))).role (.receive e msg) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hE]
          simp only [Participates, hAbs, ↓reduceIte] at hW
          cases st' with
          | reqInFlight inp' =>
            have hM : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
              change wire cfg' (i, home) = wire (r.stateAt m) (i, home) at hW; rw [hW, hSing]; simp
            erw [hSt'.2.1] at hM; simp at hM; left; exact hM.2 ▸ hSt'
          | idle | sending _ | respQueued _ | respInFlight _ | ready _ | dropped =>
            exact absurd rfl (hSt'.2.1 (.req (node (r.stateAt m) i).opSeq inp) (by change wire cfg' (i, home) = wire (r.stateAt m) (i, home) at hW; rw [hW, hSing]; exact List.mem_cons_self) _ _)
      | send e msg =>
        have hStillIn : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ wire cfg' (i, home) := by
          by_cases hE : e = (i, home)
          · subst hE
            have hW := hStep.2 (.inr (i, home))
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
            rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
            change wire cfg' (i, home) = wire (r.stateAt m) (i, home) ++ [msg] at hEqW
            rw [hEqW, hSing]; exact List.mem_cons_self
          · have hW := hStep.2 (.inr (i, home))
            have hAbs : (family (endpoints v0 home) (.inr (i, home))).role (.send e msg) = .absent := by
              simp [family, fifo, LabeledFIFO.channel, port, hE]
            simp only [Participates, hAbs, ↓reduceIte] at hW
            change wire cfg' (i, home) = wire (r.stateAt m) (i, home) at hW
            rw [hW, hSing]; exact List.mem_cons_self
        cases st' with
        | reqInFlight inp' =>
          have hM : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) :=
            List.mem_filter.mpr ⟨hStillIn, rfl⟩
          erw [hSt'.2.1] at hM; simp at hM; left; exact hM.2 ▸ hSt'
        | idle | sending _ | respQueued _ | respInFlight _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.1 _ hStillIn _ _)
      | invoke _ _ | respond _ _ | stop _ =>
        have hW := hStep.2 (.inr (i, home))
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte] at hW
        cases st' with
        | reqInFlight inp' =>
          have hM : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ (wire cfg' (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
            change wire cfg' (i, home) = wire (r.stateAt m) (i, home) at hW; rw [hW, hSing]; simp
          erw [hSt'.2.1] at hM; simp at hM; left; exact hM.2 ▸ hSt'
        | idle | sending _ | respQueued _ | respInFlight _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.1 _ (by change wire cfg' (i, home) = wire (r.stateAt m) (i, home) at hW; rw [hW, hSing]; exact List.mem_cons_self) _ _)
      | internal _ e => exact Empty.elim e
  · -- 2c: reqInFlight fires FIFO (i, home) -> ∃ out, respQueued out
    intro inp m a cfg' hSt hEv hMem
    simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask] at hMem
    cases a with
    | receive e msg =>
      have hE : e = (i, home) := by
        obtain ⟨_, hP⟩ := hMem
        by_contra hNe; simp [port, hNe] at hP
      subst hE
      have hStep := hExec.2 m _ cfg' hEv
      have hM0 : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈ wire (r.stateAt m) (i, home) := by
        have hF : HomeMsg.req (node (r.stateAt m) i).opSeq inp ∈
            (wire (r.stateAt m) (i, home)).filter (fun m => match m with | .req _ _ => true | _ => false) := by
          erw [hSt.2.1]; exact List.mem_cons_self
        exact (List.mem_filter.mp hF).1
      have hSing := wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (i, home)) hM0
      have hW := hStep.2 (.inr (i, home))
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
      rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqW
      rw [wire] at hSing; rw [hSing] at hEqW
      cases (List.cons.inj hEqW).1
      have hHStep := node_step_of_participates (hStep.2 (.inl home)) (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo])
      obtain ⟨_, hHUpd⟩ := hHStep
      simp only [hUnstop m home, Bool.false_eq_true, ↓reduceIte] at hHUpd
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      cases st' with
      | respQueued out' => exact ⟨out', hSt'⟩
      | idle | sending _ | reqInFlight _ | respInFlight _ | ready _ | dropped =>
        have hOut := hSt'.2.2.1; rw [hHUpd] at hOut; simp [Function.update_self] at hOut
    | send _ _ => obtain ⟨_, hP⟩ := hMem; simp [port] at hP
    | invoke _ _ | respond _ _ | stop _ => obtain ⟨_, hP⟩ := hMem; simp [port] at hP
    | internal _ e => exact Empty.elim e
  · -- 3a: respQueued out -> home reply task enabled
    intro out m hSt
    refine ⟨.send (home, i) (.resp (node (r.stateAt m) i).opSeq out),
      fun c => match c with
        | .inl j => if j = home then { node (r.stateAt m) home with outbox := Function.update (node (r.stateAt m) home).outbox i [] } else node (r.stateAt m) j
        | .inr e => if e = (home, i) then wire (r.stateAt m) e ++ [.resp (node (r.stateAt m) i).opSeq out] else wire (r.stateAt m) e,
      by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition],
      ⟨net_role_ne_absent _, fun c => ?_⟩⟩
    cases c with
    | inl j =>
      by_cases hj : j = home
      · subst hj; simp only [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, completeTopo, ↓reduceIte, reduceCtorEq]
        exact ⟨trivial, hUnstop m j, trivial, [], hSt.2.2.1, rfl⟩
      · simp [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hj, hj, node]
    | inr e =>
      by_cases he : e = (home, i)
      · subst he; simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq]
        exact ⟨(.send, .resp (node (r.stateAt m) i).opSeq out), rfl, rfl⟩
      · simp [Participates, family, fifo, LabeledFIFO.channel, port, Ne.symm he, he, wire]
  · -- 3b: respQueued step -> respQueued ∨ respInFlight
    intro out m hSt
    cases hEv : r.events.get? m with
    | none => left; simpa [Path.stateAt, hEv] using hSt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 m a cfg' hEv
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      -- Either `a = .send (home, i) (.resp seq out)` (giving `respInFlight out`), or `(node cfg' home).outbox i = [(seq, out)]` (giving `respQueued out`)!
      have hKeepOrSend : (node cfg' home).outbox i = [((node (r.stateAt m) i).opSeq, out)] ∨
          HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ wire cfg' (home, i) := by
        have hH := hStep.2 (.inl home)
        by_cases hAbs : PointToPoint.role (completeTopo n) (.inl home) a = .absent
        · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hH
          change node cfg' home = node (r.stateAt m) home at hH
          left; rw [hH]; exact hSt.2.2.1
        · have hH := node_step_of_participates (hStep.2 (.inl home)) hAbs
          cases a with
          | send e msg =>
            cases msg with
            | req _ _ => obtain ⟨_, _, _, _, _, hU⟩ := hH; left; simp [hU, hSt.2.2.1]
            | resp s' out' =>
              obtain ⟨hS1, _, _, rest, hOutE2, hU⟩ := hH
              by_cases hE2 : e.2 = i
              · subst hE2
                have hP : (s', out') = ((node (r.stateAt m) e.2).opSeq, out) := by
                  have h1 := hOutE2.symm.trans hSt.2.2.1; cases h1; rfl
                have hSEq : s' = (node (r.stateAt m) e.2).opSeq := congrArg Prod.fst hP
                have hOEq : out' = out := congrArg Prod.snd hP
                subst hSEq; subst hOEq
                have hEEq : e = (home, e.2) := Prod.ext hS1 rfl
                have hW := hStep.2 (.inr (home, e.2))
                rw [hEEq] at hW
                simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
                rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
                right; rw [wire, hEqW]; exact List.mem_append_right _ List.mem_cons_self
              · left; rw [hU]; simp [Function.update_of_ne (Ne.symm hE2), hSt.2.2.1]
          | invoke _ _ =>
            obtain ⟨_, hU⟩ := hH
            cases hP : (node (r.stateAt m) home).phase <;> simp [hUnstop m home, hP] at hU <;> (left; simp [hU, hSt.2.2.1])
          | respond _ _ => obtain ⟨_, _, _, hU⟩ := hH; left; simp [hU, hSt.2.2.1]
          | stop j => exact absurd hEv (hNoStops m j cfg')
          | internal _ e => exact Empty.elim e
          | receive e msg =>
            obtain ⟨_, hU⟩ := hH
            cases msg with
            | req _ _ =>
              simp only [hUnstop m home, Bool.false_eq_true, ↓reduceIte] at hU
              by_cases hE1 : e.1 = i
              · subst hE1
                have hW := hStep.2 (.inr e)
                have hE2 : e.2 = home := by
                  have hR : PointToPoint.role (completeTopo n) (.inl home) (.receive e (.req _ _) : HomeAct n Val) ≠ .absent := hAbs
                  simp [PointToPoint.role, PointToPoint.control, listener, completeTopo] at hR; exact hR
                have hEEq : e = (e.1, home) := Prod.ext rfl hE2
                rw [hEEq] at hW
                simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
                rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqW
                exact absurd rfl (hSt.2.1 _ (by rw [wire, hEqW]; exact List.mem_cons_self) _ _)
              · left; rw [hU]; simp [Function.update_of_ne (Ne.symm hE1), hSt.2.2.1]
            | resp _ _ =>
              simp only [hUnstop m home, Bool.false_eq_true, ↓reduceIte] at hU
              cases hP : (node (r.stateAt m) home).phase <;> simp [hP] at hU <;>
                (try split_ifs at hU) <;> (left; simp [hU, hSt.2.2.1])
      rcases hKeepOrSend with hOut | hInW
      · cases st' with
        | respQueued out' =>
          have hEq : out' = out := congrArg Prod.snd (List.cons.inj (hSt'.2.2.1.symm.trans hOut)).1
          left; rwa [← hEq]
        | idle | sending _ | reqInFlight _ | respInFlight _ | ready _ | dropped =>
          rw [hSt'.2.2.1] at hOut; cases hOut
      · cases st' with
        | respInFlight out' =>
          have hM : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈
              (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) :=
            List.mem_filter.mpr ⟨hInW, rfl⟩
          erw [hSt'.2.2.2] at hM; simp at hM; right; exact hM.2 ▸ hSt'
        | idle | sending _ | reqInFlight _ | respQueued _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.2.2 _ hInW _ _)
  · -- 3c: respQueued fires home reply -> respInFlight out
    intro out m a cfg' hSt hEv hMem
    simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition] at hMem
    cases a with
    | send e msg =>
      cases msg with
      | resp s' out' =>
        obtain ⟨hS1, hS2⟩ := hMem
        have hEEq : e = (home, i) := Prod.ext hS1 hS2
        subst hEEq
        have hStep := hExec.2 m _ cfg' hEv
        have hH := node_step_of_participates (hStep.2 (.inl home)) (by simp [PointToPoint.role, PointToPoint.control, completeTopo])
        obtain ⟨_, _, _, _, hOutE2, _⟩ := hH
        have hP : (s', out') = ((node (r.stateAt m) i).opSeq, out) := by
          have h1 := hOutE2.symm.trans hSt.2.2.1; cases h1; rfl
        have hOEq : out' = out := congrArg Prod.snd hP
        cases hOEq
        have hW := hStep.2 (.inr (home, i))
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
        rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
        change wire cfg' (home, i) = wire (r.stateAt m) (home, i) ++ [.resp s' out] at hEqW
        obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
        simp only [Path.stateAt, hEv] at hSt' ⊢
        cases st' with
        | respInFlight out'' =>
          have hM : HomeMsg.resp s' out ∈ (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
            rw [hEqW, List.filter_append]; simp
          erw [hSt'.2.2.2] at hM; simp at hM; exact hM.2 ▸ hSt'
        | idle | sending _ | reqInFlight _ | respQueued _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.2.2 (.resp s' out) (by rw [hEqW]; exact List.mem_append_right _ List.mem_cons_self) s' out)
      | req _ _ => cases hMem
    | _ => cases hMem
  · -- 4a: respInFlight out -> FIFO (home, i) enabled
    intro out m hSt
    have hMem : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ wire (r.stateAt m) (home, i) := by
      have hF : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈
          (wire (r.stateAt m) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
        erw [hSt.2.2.2]; exact List.mem_cons_self
      exact (List.mem_filter.mp hF).1
    exact fifo_enabled_of_head (wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (home, i)) hMem)
  · -- 4b: respInFlight step -> respInFlight ∨ ready
    intro out m hSt
    cases hEv : r.events.get? m with
    | none => left; simpa [Path.stateAt, hEv] using hSt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 m a cfg' hEv
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      have hMem : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ wire (r.stateAt m) (home, i) := by
        have hF : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈
            (wire (r.stateAt m) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
          erw [hSt.2.2.2]; exact List.mem_cons_self
        exact (List.mem_filter.mp hF).1
      have hSing := wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (home, i)) hMem
      cases a with
      | receive e msg =>
        by_cases hE : e = (home, i)
        · subst hE
          have hW := hStep.2 (.inr (home, i))
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
          rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqW
          rw [wire] at hSing; rw [hSing] at hEqW
          cases (List.cons.inj hEqW).1
          have hIStep := node_step_of_participates (hStep.2 (.inl i)) (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo])
          obtain ⟨_, hIUpd⟩ := hIStep
          simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte, hSt.1, and_self] at hIUpd
          cases st' with
          | ready out' =>
            have hEq : out' = out := by have h1 := hSt'.1; rw [hIUpd] at h1; injection h1 with h; exact h.symm
            right; rwa [← hEq]
          | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
            have := hSt'.1; simp [hIUpd] at this
        · have hW := hStep.2 (.inr (home, i))
          have hAbs : (family (endpoints v0 home) (.inr (home, i))).role (.receive e msg) = .absent := by
            simp [family, fifo, LabeledFIFO.channel, port, hE]
          simp only [Participates, hAbs, ↓reduceIte] at hW
          cases st' with
          | respInFlight out' =>
            have hM : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
              change wire cfg' (home, i) = wire (r.stateAt m) (home, i) at hW; rw [hW, hSing]; simp
            erw [hSt'.2.2.2] at hM; simp at hM; left; exact hM.2 ▸ hSt'
          | idle | sending _ | reqInFlight _ | respQueued _ | ready _ | dropped =>
            exact absurd rfl (hSt'.2.2.2 _ (by change wire cfg' (home, i) = wire (r.stateAt m) (home, i) at hW; rw [hW, hSing]; exact List.mem_cons_self) _ _)
      | send e msg =>
        have hStillIn : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ wire cfg' (home, i) := by
          by_cases hE : e = (home, i)
          · subst hE
            have hW := hStep.2 (.inr (home, i))
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
            rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [↓reduceIte] at hEqW
            change wire cfg' (home, i) = wire (r.stateAt m) (home, i) ++ [msg] at hEqW
            rw [hEqW, hSing]; exact List.mem_cons_self
          · have hW := hStep.2 (.inr (home, i))
            have hAbs : (family (endpoints v0 home) (.inr (home, i))).role (.send e msg) = .absent := by
              simp [family, fifo, LabeledFIFO.channel, port, hE]
            simp only [Participates, hAbs, ↓reduceIte] at hW
            change wire cfg' (home, i) = wire (r.stateAt m) (home, i) at hW
            rw [hW, hSing]; exact List.mem_cons_self
        cases st' with
        | respInFlight out' =>
          have hM : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) :=
            List.mem_filter.mpr ⟨hStillIn, rfl⟩
          erw [hSt'.2.2.2] at hM; simp at hM; left; exact hM.2 ▸ hSt'
        | idle | sending _ | reqInFlight _ | respQueued _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.2.2 _ hStillIn _ _)
      | invoke _ _ | respond _ _ | stop _ =>
        have hW := hStep.2 (.inr (home, i))
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte] at hW
        cases st' with
        | respInFlight out' =>
          have hM : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ (wire cfg' (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
            change wire cfg' (home, i) = wire (r.stateAt m) (home, i) at hW; rw [hW, hSing]; simp
          erw [hSt'.2.2.2] at hM; simp at hM; left; exact hM.2 ▸ hSt'
        | idle | sending _ | reqInFlight _ | respQueued _ | ready _ | dropped =>
          exact absurd rfl (hSt'.2.2.2 _ (by change wire cfg' (home, i) = wire (r.stateAt m) (home, i) at hW; rw [hW, hSing]; exact List.mem_cons_self) _ _)
      | internal _ e => exact Empty.elim e
  · -- 4c: respInFlight fires FIFO (home, i) -> ready out
    intro out m a cfg' hSt hEv hMem
    simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, LabeledFIFO.deliveryTask] at hMem
    cases a with
    | receive e msg =>
      have hE : e = (home, i) := by
        obtain ⟨_, hP⟩ := hMem
        by_contra hNe; simp [port, hNe] at hP
      subst hE
      have hStep := hExec.2 m _ cfg' hEv
      have hM0 : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈ wire (r.stateAt m) (home, i) := by
        have hF : HomeMsg.resp (node (r.stateAt m) i).opSeq out ∈
            (wire (r.stateAt m) (home, i)).filter (fun m => match m with | .resp _ _ => true | _ => false) := by
          erw [hSt.2.2.2]; exact List.mem_cons_self
        exact (List.mem_filter.mp hF).1
      have hSing := wire_eq_singleton_of_mem_le_one (homeNode_wire_length_le_one hExec m (home, i)) hM0
      have hW := hStep.2 (.inr (home, i))
      simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hW
      rcases hW with ⟨p, hp, hEqW⟩; cases Option.some.inj hp; simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqW
      rw [wire] at hSing; rw [hSing] at hEqW
      cases (List.cons.inj hEqW).1
      have hIStep := node_step_of_participates (hStep.2 (.inl i)) (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo])
      obtain ⟨_, hIUpd⟩ := hIStep
      simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte, hSt.1, and_self] at hIUpd
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      cases st' with
      | ready out' =>
        have hEq : out' = out := by have h1 := hSt'.1; rw [hIUpd] at h1; injection h1 with h; exact h.symm
        rwa [← hEq]
      | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
        have := hSt'.1; simp [hIUpd] at this
    | send _ _ => obtain ⟨_, hP⟩ := hMem; simp [port] at hP
    | invoke _ _ | respond _ _ | stop _ => obtain ⟨_, hP⟩ := hMem; simp [port] at hP
    | internal _ e => exact Empty.elim e
  · -- 5a: ready out -> respond task enabled
    intro out m hSt
    refine ⟨.respond i out,
      fun c => match c with
        | .inl j => if j = i then { node (r.stateAt m) i with phase := .idle, opSeq := (node (r.stateAt m) i).opSeq + 1 } else node (r.stateAt m) j
        | .inr e => wire (r.stateAt m) e,
      by simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition],
      ⟨net_role_ne_absent _, fun c => ?_⟩⟩
    cases c with
    | inl j =>
      by_cases hji : j = i
      · subst hji; simp only [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, ↓reduceIte, reduceCtorEq]
        exact ⟨trivial, hUnstop m j, hSt.1, rfl⟩
      · simp [Participates, family, endpoints, nodeAutomaton, PointToPoint.role, PointToPoint.control, listener, Ne.symm hji, hji, node]
    | inr e => simp [Participates, family, fifo, LabeledFIFO.channel, port, wire]
  · -- 5b: ready out step -> ready out ∨ respond i out
    intro out m hSt
    cases hEv : r.events.get? m with
    | none => left; simpa [Path.stateAt, hEv] using hSt
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      have hStep := hExec.2 m a cfg' hEv
      obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (m + 1)).2 i
      simp only [Path.stateAt, hEv] at hSt' ⊢
      have hJ := hStep.2 (.inl i)
      by_cases hAbs : PointToPoint.role (completeTopo n) (.inl i) a = .absent
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change node cfg' i = node (r.stateAt m) i at hJ
        cases st' with
        | ready out' =>
          have hEq : out' = out := by
            have h1 := hSt'.1; rw [hJ, hSt.1] at h1; injection h1 with h; exact h.symm
          left; rwa [← hEq]
        | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
          have := hSt'.1; rw [hJ, hSt.1] at this; cases this
      · simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
        change (nodeAutomaton v0 home i).step (node (r.stateAt m) i) a (node cfg' i) at hJ
        cases a with
        | respond j out' =>
          obtain ⟨rfl, _, hR, _⟩ := hJ
          have hEq : out' = out := by have := hR.symm.trans hSt.1; injection this
          rcases hEq with rfl; exact Or.inr ⟨cfg', rfl⟩
        | invoke _ _ =>
          obtain ⟨_, hU⟩ := hJ; simp [hUnstop m i, hSt.1] at hU
          cases st' with
          | ready out' =>
            have hEq : out' = out := by
              have h1 := hSt'.1; rw [hU, hSt.1] at h1; injection h1 with h; exact h.symm
            left; rwa [← hEq]
          | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
            have := hSt'.1; rw [hU, hSt.1] at this; cases this
        | stop j => exact absurd hEv (hNoStops m j cfg')
        | internal _ e => exact Empty.elim e
        | send _ msg =>
          cases msg with
          | req _ _ => obtain ⟨_, _, _, hPh, _, _⟩ := hJ; rw [hSt.1] at hPh; cases hPh
          | resp _ _ =>
            obtain ⟨_, _, _, _, _, hU⟩ := hJ
            cases st' with
            | ready out' =>
              have hEq : out' = out := by
                have h1 := hSt'.1; rw [hU] at h1; simp only [hSt.1] at h1; injection h1 with h; exact h.symm
              left; rwa [← hEq]
            | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
              have := hSt'.1; simp [hU, hSt.1] at this
        | receive _ msg =>
          obtain ⟨_, hU⟩ := hJ
          have hPh : (node cfg' i).phase = .ready out := by
            cases msg with
            | req _ _ => simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte] at hU; split_ifs at hU <;> simp [hU, hSt.1]
            | resp _ _ => simp only [hUnstop m i, Bool.false_eq_true, ↓reduceIte, hSt.1] at hU; rw [hU]; exact hSt.1
          cases st' with
          | ready out' =>
            have hEq : out' = out := by have := hSt'.1.symm.trans hPh; injection this
            left; rwa [← hEq]
          | idle | sending _ | reqInFlight _ | respQueued _ | respInFlight _ | dropped =>
            have := hSt'.1; rw [hPh] at this; cases this
  · -- 5c: ready out fires respond task -> r.events.get? m = some (.respond i out, cfg')
    intro out m a cfg' hSt hEv hMem
    simp [tasks, PointToPoint.tasks, familyTaskPartition, PointToPoint.localTasks, nodeTaskPartition] at hMem
    cases a with
    | respond j out' =>
      subst hMem
      have hStep := node_step_of_participates ((hExec.2 m _ cfg' hEv).2 (.inl j)) (by simp [PointToPoint.role, PointToPoint.control])
      obtain ⟨_, _, hRd, _⟩ := hStep
      have hEq : out' = out := by have := hRd.symm.trans hSt.1; injection this
      subst hEq; exact ⟨cfg', hEv⟩
    | _ => cases hMem

/-- **§17.2 Wait-Free Liveness**:
under weak fairness (`r.IsFairExecution (tasks v0 home)`) and `NoStops r`, whenever client `i`
has an active invocation at step `k0` (`phase = .sending inp`), client `i` eventually emits
`.respond i out` at some step `k ≥ k0`. -/
theorem homeNode_eventually_responds {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (fair : r.IsFairExecution (tasks v0 home))
    (hNoStops : NoStops r)
    {k0 : Nat} {i : Fin n} {inp : RegInput Val}
    (hSending : (node (r.stateAt k0) i).phase = .sending inp) :
    ∃ k ≥ k0, ∃ out cfg', r.events.get? k = some (.respond i out, cfg') := by
  have hExec := fair.1
  obtain ⟨st0, hSt0⟩ := (homeNode_pipeline_invariant hExec k0).2 i
  have hS0 : MatchesStage home (r.stateAt k0) i (.sending inp) := by
    cases st0 with
    | sending inp' =>
      have hEq : inp' = inp := by have := hSt0.1.symm.trans hSending; injection this
      rwa [← hEq]
    | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
      rw [hSt0.1] at hSending; cases hSending
  obtain ⟨h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c⟩ :=
    homeNode_five_stage_witness hExec hNoStops i
  obtain ⟨k1, hk01, hS1⟩ := fair_stage_advance fair (Pnext := fun m => MatchesStage home (r.stateAt m) i (.reqInFlight inp)) (h1a inp) (h1b inp) (h1c inp) hS0
  obtain ⟨k2, hk12, out, hS2⟩ := fair_stage_advance fair (Pnext := fun m => ∃ out, MatchesStage home (r.stateAt m) i (.respQueued out)) (h2a inp) (h2b inp) (h2c inp) hS1
  obtain ⟨k3, hk23, hS3⟩ := fair_stage_advance fair (Pnext := fun m => MatchesStage home (r.stateAt m) i (.respInFlight out)) (h3a out) (h3b out) (h3c out) hS2
  obtain ⟨k4, hk34, hS4⟩ := fair_stage_advance fair (Pnext := fun m => MatchesStage home (r.stateAt m) i (.ready out)) (h4a out) (h4b out) (h4c out) hS3
  obtain ⟨k5, hk45, hS5⟩ :=
    fair_stage_advance fair
      (Pcur := fun m => k4 ≤ m ∧ MatchesStage home (r.stateAt m) i (.ready out))
      (Pnext := fun m => ∃ k ≥ k4, k < m ∧ ∃ cfg', r.events.get? k = some (.respond i out, cfg'))
      (fun m hM => h5a out m hM.2)
      (fun m hM => by
        rcases h5b out m hM.2 with hKeep | ⟨cfg', hEv⟩
        · exact Or.inl ⟨Nat.le_succ_of_le hM.1, hKeep⟩
        · exact Or.inr ⟨m, hM.1, Nat.lt_succ_self m, cfg', hEv⟩)
      (fun m a cfg' hM hEv hMem => by
        obtain ⟨cfg'', hEv'⟩ := h5c out m a cfg' hM.2 hEv hMem
        exact ⟨m, hM.1, Nat.lt_succ_self m, cfg'', hEv'⟩)
      ⟨le_rfl, hS4⟩
  obtain ⟨k, hk4, _, cfg', hEv⟩ := hS5
  exact ⟨k, hk01.trans (hk12.trans (hk23.trans (hk34.trans hk4))), out, cfg', hEv⟩

/-- **§17.2 Concrete Round-Trip Elapsed-Time Bound (`3ℓ + 2d`)**:
under any admissible timed schedule with local task deadlines `≤ ell`, concrete FIFO channel
delivery caps `≤ d_wire`, and `NoStops r`:
whenever client `i` has an active invocation at step `k0` (`phase = .sending inp`), client `i`
emits `.respond i out` at some step `k ≥ k0` with `time (k + 1) ≤ time k0 + 3 * ell + 2 * d_wire`
(with zero head-of-line delay thanks to `homeNode_wire_length_le_one`). -/
theorem homeNode_round_trip_time {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    {bound : (tasks v0 home).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hExec : r.IsExecution (network v0 home))
    (hNoStops : NoStops r)
    (clock : r.Admissible (tasks v0 home) bound time)
    (reqSendCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inl ()⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inl ())⟩ = some b ∧ b.val ≤ ell)
    (homeReplyCap : ∀ i : Fin n, ∃ b, bound ⟨.inl home, .inr (.inr i)⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : Fin n × Fin n, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    {k0 : Nat} {i : Fin n} {inp : RegInput Val}
    (hSending : (node (r.stateAt k0) i).phase = .sending inp) :
    ∃ k ≥ k0, ∃ out cfg',
      r.events.get? k = some (.respond i out, cfg') ∧
      time (k + 1) ≤ time k0 + 3 * ell + 2 * d_wire := by
  obtain ⟨st0, hSt0⟩ := (homeNode_pipeline_invariant hExec k0).2 i
  have hS0 : MatchesStage home (r.stateAt k0) i (.sending inp) := by
    cases st0 with
    | sending inp' =>
      have hEq : inp' = inp := by have := hSt0.1.symm.trans hSending; injection this
      rwa [← hEq]
    | idle | reqInFlight _ | respQueued _ | respInFlight _ | ready _ | dropped =>
      rw [hSt0.1] at hSending; cases hSending
  obtain ⟨h1a, h1b, h1c, h2a, h2b, h2c, h3a, h3b, h3c, h4a, h4b, h4c, h5a, h5b, h5c⟩ :=
    homeNode_five_stage_witness hExec hNoStops i
  obtain ⟨b1, hb1, hle1⟩ := reqSendCap i
  obtain ⟨b2, hb2, hle2⟩ := fifoCap (i, home)
  obtain ⟨b3, hb3, hle3⟩ := homeReplyCap i
  obtain ⟨b4, hb4, hle4⟩ := fifoCap (home, i)
  obtain ⟨b5, hb5, hle5⟩ := respCap i
  obtain ⟨k1, hk01, hS1, hT1⟩ := timed_stage_advance clock hb1 hle1 (Pnext := fun m => MatchesStage home (r.stateAt m) i (.reqInFlight inp)) (h1a inp) (h1b inp) (h1c inp) hS0
  obtain ⟨k2, hk12, ⟨out, hS2⟩, hT2⟩ := timed_stage_advance clock hb2 hle2 (Pnext := fun m => ∃ out, MatchesStage home (r.stateAt m) i (.respQueued out)) (h2a inp) (h2b inp) (h2c inp) hS1
  obtain ⟨k3, hk23, hS3, hT3⟩ := timed_stage_advance clock hb3 hle3 (Pnext := fun m => MatchesStage home (r.stateAt m) i (.respInFlight out)) (h3a out) (h3b out) (h3c out) hS2
  obtain ⟨k4, hk34, hS4, hT4⟩ := timed_stage_advance clock hb4 hle4 (Pnext := fun m => MatchesStage home (r.stateAt m) i (.ready out)) (h4a out) (h4b out) (h4c out) hS3
  obtain ⟨k5, _, ⟨k, hk4, hkLt, cfg', hEv⟩, hT5⟩ :=
    timed_stage_advance clock hb5 hle5
      (Pcur := fun m => k4 ≤ m ∧ MatchesStage home (r.stateAt m) i (.ready out))
      (Pnext := fun m => ∃ k ≥ k4, k < m ∧ ∃ cfg', r.events.get? k = some (.respond i out, cfg'))
      (fun m hM => h5a out m hM.2)
      (fun m hM => by
        rcases h5b out m hM.2 with hKeep | ⟨cfg', hEv⟩
        · exact Or.inl ⟨Nat.le_succ_of_le hM.1, hKeep⟩
        · exact Or.inr ⟨m, hM.1, Nat.lt_succ_self m, cfg', hEv⟩)
      (fun m a cfg' hM hEv hMem => by
        obtain ⟨cfg'', hEv'⟩ := h5c out m a cfg' hM.2 hEv hMem
        exact ⟨m, hM.1, Nat.lt_succ_self m, cfg'', hEv'⟩)
      ⟨le_rfl, hS4⟩
  refine ⟨k, hk01.trans (hk12.trans (hk23.trans (hk34.trans hk4))), out, cfg', hEv, ?_⟩
  have hTk : time (k + 1) ≤ time k5 := clock.mono hkLt
  calc time (k + 1)
      ≤ time k5 := hTk
    _ ≤ time k4 + ell := hT5
    _ ≤ (time k3 + d_wire) + ell := add_le_add_left hT4 _
    _ ≤ ((time k2 + ell) + d_wire) + ell := add_le_add_left (add_le_add_left hT3 _) _
    _ ≤ (((time k1 + d_wire) + ell) + d_wire) + ell := add_le_add_left (add_le_add_left (add_le_add_left hT2 _) _) _
    _ ≤ ((((time k0 + ell) + d_wire) + ell) + d_wire) + ell :=
        add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left hT1 _) _) _) _
    _ = time k0 + 3 * ell + 2 * d_wire := by ring


end DistributedAlgorithms.SharedMemoryVsNetworks.HomeNode
