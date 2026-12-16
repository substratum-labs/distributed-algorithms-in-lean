import DistributedAlgorithms.IOA.AsyncChandyLamport

/-!
# Stable Properties, Quiescence, and Deadlock Detection (§§19.3–19.4a)

This module formalizes Lynch (1996) §§19.3–19.4a on top of the verified
Chandy–Lamport snapshot algorithm in `AsyncChandyLamport`:

1. **Stable Properties (§19.3)**:
   - `StableProperty P Q`: a predicate `Q` over global configurations of
     `PointToPoint.network P` that is preserved by every valid transition.
   - `stableProperty_preserved_finExec`: stability persists along any
     suffix of a finite execution `FinExec P`.
   - `chandyLamport_stable_property_detection` (Lynch §19.2.3):
     For any completed Chandy–Lamport snapshot execution `ex` with recorded
     snapshot configuration `S* = clRecordedConfig ex`, ANY pre-snapshot
     initiation index `tInit` (where `∀ u, (ex.nodeAt tInit u).snapped = false`),
     and final projected configuration `S_final = clProjectConfig (ex.states final)`:
     - **Safety (No False Positives)**: `Q S* → Q S_final`.
     - **Completeness (No False Negatives once stable at snapshot initiation)**:
       `Q (clProjectConfig (ex.states tInit)) → Q S*`.

2. **Application 1 — Termination / Quiescence (§19.4a)**:
   - `DiffusingProcessSpec P active`: standard diffusing-computation
     discipline where a passive node (`active u s = false`) cannot send
     messages and cannot become active via internal, invoke, respond, or
     stop transitions (it may only wake up upon receiving a message).
   - `QuiescentConfig active cfg`: every node is passive and every FIFO
     channel is empty.
   - `quiescentConfig_is_stable`: under `DiffusingProcessSpec`,
     `QuiescentConfig` is a `StableProperty`.
   - `chandyLamport_detects_quiescence`: specialization of Chandy–Lamport
     stable-property detection (safety + completeness from any pre-snapshot
     initiation state `tInit`) to global quiescence.

3. **Application 2 — Wait-For Cycle Deadlock (§19.4a)**:
   - `WaitForSpec P waitingOn`: process-level specification of a
     resource/wait-for graph where a blocked node `u` waiting on `v`
     (`waitingOn u s = some v`) cannot send messages, cannot unblock or
     change its wait-for target on non-receive steps, and cannot unblock
     upon receiving a message from any node other than `v`.
   - `WaitForCycleDeadlock G waitingOn cfg`: there exists a nonempty finite
     cycle `C : List Node` such that every `C[i]` is blocked waiting on its
     cyclic successor `C[(i + 1) % C.length]` and every FIFO channel from
     that successor to `C[i]` is empty.
   - `waitForCycleDeadlock_is_stable`: under `WaitForSpec`,
     `WaitForCycleDeadlock` is a `StableProperty`.
   - `chandyLamport_detects_waitForDeadlock`: specialization of Chandy–Lamport
     stable-property detection (safety + completeness from any pre-snapshot
     initiation state `tInit`) to wait-for cycle deadlock.
-/

namespace DistributedAlgorithms.GlobalSnapshots.StableProperties

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.LogicalTime.LamportClocks
open DistributedAlgorithms.GlobalSnapshots.ChandyLamport

section CoreStableProperties

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- A predicate `Q` on global configurations of `PointToPoint.network P`
    is **stable** if every valid network transition preserves `Q`. -/
def StableProperty (P : Endpoints G State M Input Output Local)
    (Q : ((c : Component Node Edge) → LocalState State M c) → Prop) : Prop :=
  ∀ s a s', (PointToPoint.network P).step s a s' → Q s → Q s'

/-- Along any finite execution `ex` of `PointToPoint.network P`, if a
    stable property `Q` holds at step `i` and `i ≤ j`, then `Q` holds
    at step `j`. -/
theorem stableProperty_preserved_finExec
    {P : Endpoints G State M Input Output Local}
    {Q : ((c : Component Node Edge) → LocalState State M c) → Prop}
    (hStable : StableProperty P Q)
    (ex : FinExec P)
    {i j : Fin (ex.acts.length + 1)}
    (hij : i.1 ≤ j.1)
    (hi : Q (ex.states i)) :
    Q (ex.states j) := by
  have hStep : ∀ d (hd : i.1 + d ≤ ex.acts.length),
      Q (ex.states ⟨i.1 + d, Nat.lt_succ_of_le hd⟩) := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hi
    | succ d ih =>
      intro hd
      have hd' : i.1 + d < ex.acts.length := by omega
      have hPrev : Q (ex.states ⟨i.1 + d, Nat.lt_succ_of_lt hd'⟩) := ih (Nat.le_of_lt hd')
      have hTrans := ex.step ⟨i.1 + d, hd'⟩
      exact hStable _ _ _ hTrans hPrev
  have hjLe : j.1 ≤ ex.acts.length := Nat.lt_succ_iff.mp j.2
  have hEq : j = ⟨i.1 + (j.1 - i.1), Nat.lt_succ_of_le (by omega)⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hEq]
  exact hStep (j.1 - i.1) (by omega)

/-! ### Prefix-to-Cut Reachability for Stable Properties -/

private lemma cl_snapped_step_mono
    {P : Endpoints G State M Input Output Local}
    {u : Node} {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') (hSn : s.snapped = true) :
    s'.snapped = true := by
  cases a with
  | send e cm =>
    cases cm with
    | base m => exact hStep.2.2.2.1 ▸ hSn
    | marker => rw [hStep.2.2.2]; exact hSn
  | receive e cm =>
    cases cm with
    | base m => exact hStep.2.2.1 ▸ hSn
    | marker =>
      rw [hStep.2]
      split_ifs with hF
      · rfl
      · exact hSn
  | invoke _ _ => exact hStep.2.2.1 ▸ hSn
  | respond _ _ => exact hStep.2.2.1 ▸ hSn
  | stop _ => exact hStep.2.2.1 ▸ hSn
  | internal _ cl =>
    cases cl with
    | base l => exact hStep.2.2.1 ▸ hSn
    | snapInit => exact absurd hSn (by simp [hStep.2.1])

private lemma cl_snapped_mono_finExec
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (u : Node)
    {t1 t2 : Fin (ex.acts.length + 1)} (hle : t1.1 ≤ t2.1)
    (hSn : (ex.nodeAt t1 u).snapped = true) :
    (ex.nodeAt t2 u).snapped = true := by
  have hStep : ∀ d (hd : t1.1 + d ≤ ex.acts.length),
      (ex.nodeAt ⟨t1.1 + d, Nat.lt_succ_of_le hd⟩ u).snapped = true := by
    intro d
    induction d with
    | zero => intro _; simpa using hSn
    | succ d ih =>
      intro hd
      have hd' : t1.1 + d < ex.acts.length := by omega
      have hPrev := ih (Nat.le_of_lt hd')
      have hNS := ex.node_step_at ⟨t1.1 + d, hd'⟩ u
      by_cases hOwn : owner G ex.acts[t1.1 + d] = u
      · simp only [hOwn, ↓reduceIte] at hNS
        exact cl_snapped_step_mono hNS hPrev
      · simp only [hOwn, ↓reduceIte] at hNS
        exact (congrArg (fun st => st.snapped) hNS).trans hPrev
  have ht2Le : t2.1 ≤ ex.acts.length := Nat.lt_succ_iff.mp t2.2
  have hEq : t2 = ⟨t1.1 + (t2.1 - t1.1), Nat.lt_succ_of_le (by omega)⟩ :=
    Fin.ext (by dsimp; omega)
  rw [hEq]
  exact hStep (t2.1 - t1.1) (by omega)

private lemma filterMap_length_eq_filter_isSome_length {α β : Type} (f : α → Option β) (l : List α) :
    (l.filterMap f).length = (l.filter (fun x => (f x).isSome)).length := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    cases h : f a with
    | none => simp [h, ih]
    | some b => simp [h, ih]

private lemma node_idle_stay
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (u : Node) (a b : Nat) (ha : a ≤ b) (hb : b ≤ ex.acts.length)
    (hNo : ∀ m, a ≤ m → (hm : m < b) → owner G (ex.acts[m]'(Nat.lt_of_lt_of_le hm hb)) ≠ u) :
    ex.nodeAt ⟨b, Nat.lt_succ_of_le hb⟩ u = ex.nodeAt ⟨a, Nat.lt_succ_of_le (le_trans ha hb)⟩ u := by
  induction b, ha using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hmLt : m < ex.acts.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hb
    have hNS := ex.node_step_at ⟨m, hmLt⟩ u
    have hNe : owner G ex.acts[m] ≠ u := hNo m hm (Nat.lt_succ_self m)
    simp only [hNe, ↓reduceIte] at hNS
    have hEq2 := ih (Nat.le_of_lt hmLt) (fun k hk1 hk2 => hNo k hk1 (Nat.lt_succ_of_lt hk2))
    exact hNS.trans hEq2

omit [DecidableEq Node] in
private lemma edgeSends_append {e : Edge}
    (l1 l2 : List (Action Node Edge M Input Output Local)) :
    edgeSends e (l1 ++ l2) = edgeSends e l1 ++ edgeSends e l2 := by
  unfold edgeSends; exact List.filterMap_append

omit [DecidableEq Node] in
private lemma edgeRecvs_append {e : Edge}
    (l1 l2 : List (Action Node Edge M Input Output Local)) :
    edgeRecvs e (l1 ++ l2) = edgeRecvs e l1 ++ edgeRecvs e l2 := by
  unfold edgeRecvs; exact List.filterMap_append

private lemma mem_drop_finRange {n m : Nat} {p : Fin n} :
    p ∈ (List.finRange n).drop m ↔ m ≤ p.1 := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hi' : m + i < n := by simp [List.length_drop, List.length_finRange] at hi; omega
    have hGet : ((List.finRange n).drop m)[i]'hi = ⟨m + i, hi'⟩ := by
      simp [List.getElem_drop, List.getElem_finRange]
    rw [hGet] at hEq
    have hV := congrArg Fin.val hEq
    dsimp at hV; omega
  · intro hGe
    refine ⟨p.1 - m, by simp [List.length_drop, List.length_finRange]; omega, ?_⟩
    simp only [List.getElem_drop, List.getElem_finRange]
    exact Fin.ext (by dsimp; omega)

private lemma mem_take_finRange' {n m : Nat} {p : Fin n} :
    p ∈ (List.finRange n).take m ↔ p.1 < m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hi' : i < min m n := by simpa [List.length_take, List.length_finRange] using hi
    have hV : i = p.1 := by
      have h1 := congrArg Fin.val hEq
      simpa [List.getElem_take, List.getElem_finRange] using h1
    omega
  · intro hLt
    refine ⟨p.1, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
    simp [List.getElem_take, List.getElem_finRange]

private lemma take_eq_map_finRange {α : Type} (l : List α) (m : Nat) :
    l.take m = ((List.finRange l.length).take m).map (fun p => l[p.1]) := by
  apply List.ext_getElem <;> simp

private lemma filterMap_eq_of_filter_isSome_eq {α β : Type} (f : α → Option β) (l1 l2 : List α)
    (hEq : l1.filter (fun p => (f p).isSome) = l2.filter (fun p => (f p).isSome)) :
    l1.filterMap f = l2.filterMap f := by
  induction l1 generalizing l2 with
  | nil =>
    induction l2 with
    | nil => rfl
    | cons y tl2 ih2 =>
      cases hy : f y with
      | none =>
        simp only [List.filter_cons, hy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEq
        simp only [List.filterMap_cons, hy]
        exact ih2 hEq
      | some v =>
        simp only [List.filter_cons, hy, Option.isSome_some, ↓reduceIte] at hEq
        cases hEq
  | cons x tl1 ih1 =>
    cases hx : f x with
    | none =>
      simp only [List.filter_cons, hx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEq
      simp only [List.filterMap_cons, hx]
      exact ih1 l2 hEq
    | some v =>
      simp only [List.filter_cons, hx, Option.isSome_some, ↓reduceIte] at hEq
      simp only [List.filterMap_cons, hx]
      induction l2 with
      | nil => cases hEq
      | cons y tl2 ih2 =>
        cases hy : f y with
        | none =>
          simp only [List.filter_cons, hy, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hEq
          simp only [List.filterMap_cons, hy]
          exact ih2 hEq
        | some w =>
          simp only [List.filter_cons, hy, Option.isSome_some, ↓reduceIte] at hEq
          injection hEq with hXY hTl
          subst hXY
          rw [hx] at hy; injection hy with hVW; subst hVW
          simp only [List.filterMap_cons, hx]
          exact congrArg (v :: ·) (ih1 tl2 hTl)

private def replayWire
    (acts : List (Action Node Edge M Input Output Local))
    (midIdx : List (Fin acts.length))
    (initW : Edge → List M) : Nat → Edge → List M
  | 0, e => initW e
  | k + 1, e =>
    if hk : k < midIdx.length then
      match acts[(midIdx[k]'hk).1] with
      | .send e' m => if e' = e then replayWire acts midIdx initW k e ++ [m] else replayWire acts midIdx initW k e
      | .receive e' _ => if e' = e then (replayWire acts midIdx initW k e).tail else replayWire acts midIdx initW k e
      | _ => replayWire acts midIdx initW k e
    else replayWire acts midIdx initW k e

set_option maxHeartbeats 600000 in
/-- Core prefix-to-cut stability transfer: given a base execution `exB : FinExec P`,
    a consistent cut `C`, and any prefix boundary `bInit ≤ exB.acts.length` whose
    events all lie inside `C` (`∀ i < bInit, C i = true`), any configuration `sCut`
    matching `exB`'s `C`-cut (per-node frontier states and FIFO wire cut equation)
    is reachable from `exB.states ⟨bInit, _⟩` by a valid sequence of transitions of
    `PointToPoint.network P`. Consequently, any stable property `Q` holding at
    `exB.states ⟨bInit, _⟩` also holds at `sCut`. -/
private lemma stableProperty_cut_from_prefix
    {P : Endpoints G State M Input Output Local}
    {Q : ((c : Component Node Edge) → LocalState State M c) → Prop}
    (hStable : StableProperty P Q)
    (exB : FinExec P)
    (C : Fin exB.acts.length → Bool)
    (hCut : ConsistentCut G exB.acts C)
    (bInit : Nat) (hbInit : bInit ≤ exB.acts.length)
    (hPrefixInCut : ∀ i : Fin exB.acts.length, i.1 < bInit → C i = true)
    (sCut : (c : Component Node Edge) → LocalState State M c)
    (sCutWire : Edge → List M)
    (hCutWireEq : ∀ e : Edge, sCut (.inr e) = sCutWire e)
    (hNodeCut : ∀ u : Node, ∃ t : Fin (exB.acts.length + 1),
      (∀ i : Fin exB.acts.length, owner G exB.acts[i.1] = u → (C i = true ↔ i.1 < t.1)) ∧
      sCut (.inl u) = exB.nodeAt t u)
    (hWireCut : ∀ e : Edge,
      let preActs := ((List.finRange exB.acts.length).filter C).map (fun i => exB.acts[i.1])
      edgeSends e preActs = edgeRecvs e preActs ++ sCutWire e)
    (hQInit : Q (exB.states ⟨bInit, Nat.lt_succ_of_le hbInit⟩)) :
    Q sCut := by
  let midIdx : List (Fin exB.acts.length) := ((List.finRange exB.acts.length).drop bInit).filter C
  have hFinPw : (List.finRange exB.acts.length).Pairwise (fun a b : Fin exB.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hlt
    simp [List.getElem_finRange, hlt]
  have hMidPw : midIdx.Pairwise (fun a b : Fin exB.acts.length => a.1 < b.1) :=
    (hFinPw.sublist (List.drop_sublist bInit _)).filter C
  have hMidMem : ∀ p : Fin exB.acts.length, p ∈ midIdx ↔ bInit ≤ p.1 ∧ C p = true := by
    intro p; simp [midIdx, List.mem_filter, mem_drop_finRange]
  -- Prefix actions up to `k ≤ midIdx.length`
  let prefActs : Nat → List (Action Node Edge M Input Output Local) := fun k =>
    exB.acts.take bInit ++ (midIdx.take k).map (fun i => exB.acts[i.1])
  -- Prefix indices up to `k ≤ midIdx.length`
  let prefIdx : Nat → List (Fin exB.acts.length) := fun k =>
    (List.finRange exB.acts.length).take bInit ++ midIdx.take k
  have hPrefMap : ∀ k, prefActs k = (prefIdx k).map (fun i => exB.acts[i.1]) := by
    intro k
    dsimp only [prefActs, prefIdx]
    rw [List.map_append]
    congr 1
    exact take_eq_map_finRange exB.acts bInit
  -- `prefIdx midIdx.length` equals `(List.finRange exB.acts.length).filter C`!
  have hPrefFull : prefIdx midIdx.length = (List.finRange exB.acts.length).filter C := by
    dsimp only [prefIdx]
    rw [List.take_length]
    have hTakeFilter : (List.finRange exB.acts.length).take bInit =
        ((List.finRange exB.acts.length).take bInit).filter C := by
      symm; rw [List.filter_eq_self]
      intro p hp
      exact hPrefixInCut p (mem_take_finRange'.mp hp)
    rw [hTakeFilter]
    dsimp only [midIdx]
    rw [← List.filter_append, List.take_append_drop]
  -- Last index (plus 1) of node `u` in `midIdx.take k`, defaulting to `bInit`.
  let lastU : Nat → Node → Fin (exB.acts.length + 1) := fun k u =>
    match ((midIdx.take k).filter (fun i => decide (owner G exB.acts[i.1] = u))).getLast? with
    | none => ⟨bInit, Nat.lt_succ_of_le hbInit⟩
    | some iLast => ⟨iLast.1 + 1, Nat.succ_lt_succ iLast.2⟩
  -- For any `k ≤ midIdx.length` and `u`, no `u`-event in `exB` lies in `[bInit, lastU k u)` outside `midIdx.take k`,
  -- AND if `k < midIdx.length` and `i = midIdx[k]` has `owner i = u`, then `lastU k u ≤ i.1` and
  -- no `u`-event lies in `[lastU k u, i.1)`!
  have hLastU_le_next : ∀ (k : Nat) (hk : k < midIdx.length),
      let i := midIdx[k]'hk
      let u := owner G exB.acts[i.1]
      (lastU k u).1 ≤ i.1 ∧
      (∀ m, (lastU k u).1 ≤ m → (hm : m < i.1) → owner G (exB.acts[m]'(Nat.lt_trans hm i.2)) ≠ u) := by
    intro k hk i u
    have hiMem : i ∈ midIdx := List.getElem_mem hk
    have hiGeB : bInit ≤ i.1 := (hMidMem i).mp hiMem |>.1
    have hiCut : C i = true := (hMidMem i).mp hiMem |>.2
    have hLtInTake : ∀ p ∈ midIdx.take k, p.1 < i.1 := by
      intro p hp
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hp
      have hidxLt : idx < k := by simp [List.length_take] at hidx; omega
      have hGet : (midIdx.take k)[idx]'hidx = midIdx[idx]'(lt_trans hidxLt hk) := List.getElem_take
      rw [hGet] at hEq
      rw [← hEq]
      exact (List.pairwise_iff_getElem.mp hMidPw) idx k (lt_trans hidxLt hk) hk hidxLt
    -- Any `m` with `bInit ≤ m < i.1` and `owner m = u` has `C m = true` (by process order in `HB`!),
    -- hence `⟨m, _⟩ ∈ midIdx`, hence `⟨m, _⟩ ∈ midIdx.take k`!
    have hInTakeOfLt : ∀ m (hm : m < i.1), bInit ≤ m →
        owner G (exB.acts[m]'(Nat.lt_trans hm i.2)) = u →
        (⟨m, Nat.lt_trans hm i.2⟩ : Fin exB.acts.length) ∈ midIdx.take k := by
      intro m hm hmGe hOwnM
      have hHB : HB G exB.acts ⟨m, Nat.lt_trans hm i.2⟩ i :=
        Relation.TransGen.single (Or.inl ⟨hm, hOwnM⟩)
      have hCm : C ⟨m, Nat.lt_trans hm i.2⟩ = true := hCut _ _ hHB hiCut
      have hmInMid : (⟨m, Nat.lt_trans hm i.2⟩ : Fin exB.acts.length) ∈ midIdx :=
        (hMidMem _).mpr ⟨hmGe, hCm⟩
      obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hmInMid
      have hidxLt : idx < k := by
        by_contra hGe
        have hLe : k ≤ idx := Nat.le_of_not_lt hGe
        rcases Nat.eq_or_lt_of_le hLe with rfl | hGt
        · have : m = i.1 := congrArg Fin.val hEq.symm; omega
        · have hLt2 := (List.pairwise_iff_getElem.mp hMidPw) k idx hk hidx hGt
          have : m = (midIdx[idx]'hidx).1 := congrArg Fin.val hEq.symm
          omega
      rw [List.mem_iff_getElem]
      refine ⟨idx, by simp [List.length_take]; omega, ?_⟩
      simpa [List.getElem_take] using hEq
    dsimp only [lastU]
    cases hLast : ((midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u))).getLast? with
    | none =>
      refine ⟨hiGeB, fun m hm1 hm2 hOwnM => ?_⟩
      have hMemF : (⟨m, Nat.lt_trans hm2 i.2⟩ : Fin exB.acts.length) ∈
          (midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)) := by
        simp [List.mem_filter, hInTakeOfLt m hm2 hm1 hOwnM, hOwnM]
      have hNil := List.getLast?_eq_none_iff.mp hLast
      rw [hNil] at hMemF; cases hMemF
    | some iLast =>
      have hiLastMem : iLast ∈ (midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)) :=
        List.mem_of_getLast? hLast
      have hiLastInTake : iLast ∈ midIdx.take k := (List.mem_filter.mp hiLastMem).1
      have hiLastLt : iLast.1 < i.1 := hLtInTake iLast hiLastInTake
      refine ⟨Nat.succ_le_of_lt hiLastLt, fun m hm1 hm2 hOwnM => ?_⟩
      dsimp only at hm1
      have hiLastGeB : bInit ≤ iLast.1 := (hMidMem iLast).mp (List.mem_of_mem_take hiLastInTake) |>.1
      have hMemF : (⟨m, Nat.lt_trans hm2 i.2⟩ : Fin exB.acts.length) ∈
          (midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)) := by
        simp [List.mem_filter, hInTakeOfLt m hm2 (by omega) hOwnM, hOwnM]
      -- Since the filtered list is strictly increasing and `iLast` is its last element, `m ≤ iLast.1`!
      have hPwF : ((midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u))).Pairwise
          (fun a b : Fin exB.acts.length => a.1 < b.1) :=
        (hMidPw.sublist (List.take_sublist k _)).filter _
      have hLeLast : m ≤ iLast.1 := by
        obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hMemF
        have hLenPos : 0 < ((midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u))).length := by omega
        have hLastEq : ((midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)))[((midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u))).length - 1]'(Nat.sub_lt hLenPos Nat.zero_lt_one) = iLast := by
          rw [List.getLast?_eq_some_iff] at hLast
          obtain ⟨init, hInit⟩ := hLast
          simp [hInit]
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with hEqIdx | hLtIdx
        · have hIdxEq : (⟨m, Nat.lt_trans hm2 i.2⟩ : Fin exB.acts.length) = iLast := by
            rw [← hEq, ← hLastEq]; congr 1
          have hValEq := congrArg Fin.val hIdxEq; dsimp at hValEq; omega
        · have hLt2 := (List.pairwise_iff_getElem.mp hPwF) idx _ hidx (Nat.sub_lt hLenPos Nat.zero_lt_one) hLtIdx
          rw [hEq, hLastEq] at hLt2; dsimp at hLt2; omega
      omega
  -- Construct wire state recursively along `k ≤ midIdx.length`
  let wireSeq : Nat → Edge → List M :=
    replayWire exB.acts midIdx (fun e => exB.wireAt ⟨bInit, Nat.lt_succ_of_le hbInit⟩ e)
  let cfg : Nat → (c : Component Node Edge) → LocalState State M c := fun k c =>
    match c with
    | .inl u => exB.nodeAt (lastU k u) u
    | .inr e => wireSeq k e
  -- Prove wire invariant + step validity + `Q (cfg k)` by induction on `k ≤ midIdx.length`!
  have hStepAndInv : ∀ k (hk : k ≤ midIdx.length),
      (∀ e : Edge, edgeRecvs e (prefActs k) ++ wireSeq k e = edgeSends e (prefActs k)) ∧
      Q (cfg k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun e => ?_, ?_⟩
      · dsimp only [prefActs, wireSeq, replayWire]
        rw [List.take_zero, List.map_nil, List.append_nil]
        exact exB.fifo_balance e ⟨bInit, Nat.lt_succ_of_le hbInit⟩
      · have hCfg0 : cfg 0 = exB.states ⟨bInit, Nat.lt_succ_of_le hbInit⟩ := by
          funext c
          cases c with
          | inl u => simp [cfg, lastU, FinExec.nodeAt]
          | inr e => simp [cfg, wireSeq, replayWire, FinExec.wireAt]
        rw [hCfg0]; exact hQInit
    | succ k ih =>
      intro hkSucc
      have hkLt : k < midIdx.length := Nat.lt_of_succ_le hkSucc
      obtain ⟨hWireK, hQK⟩ := ih (Nat.le_of_lt hkLt)
      let i := midIdx[k]'hkLt
      let a := exB.acts[i.1]
      have hTakeSucc : midIdx.take (k + 1) = midIdx.take k ++ [i] := by
        rw [List.take_succ_eq_append_getElem hkLt]
      have hPrefSucc : prefActs (k + 1) = prefActs k ++ [a] := by
        dsimp only [prefActs]
        rw [hTakeSucc, List.map_append, List.map_singleton, List.append_assoc]
      -- Show `wireSeq (k + 1)` preserves the wire balance AND for `.receive e m`, `wireSeq k e = m :: (wireSeq k e).tail`!
      have hRecvHead : ∀ e m, a = .receive e m → wireSeq k e = m :: (wireSeq k e).tail := by
        intro e m hActE
        have hiCut : C i = true := (hMidMem i).mp (List.getElem_mem hkLt) |>.2
        -- 1. Show `edgeRecvs e (prefActs k) = edgeRecvs e (exB.acts.take i.1)`!
        have hRecvEq : edgeRecvs e (prefActs k) = edgeRecvs e (exB.acts.take i.1) := by
          let fR : Fin exB.acts.length → Option M := fun p =>
            match exB.acts[p.1] with
            | .receive e' m' => if e' = e then some m' else none
            | _ => none
          have hMapR : ∀ l : List (Fin exB.acts.length),
              edgeRecvs e (l.map (fun p => exB.acts[p.1])) = l.filterMap fR := by
            intro l; induction l with
            | nil => rfl
            | cons x tl ihL =>
              rw [List.map_cons, List.filterMap_cons]
              unfold edgeRecvs at ihL ⊢
              rw [List.filterMap_cons, ihL]; rfl
          have hActsTake : exB.acts.take i.1 = ((List.finRange exB.acts.length).take i.1).map (fun p => exB.acts[p.1]) :=
            take_eq_map_finRange exB.acts i.1
          rw [hPrefMap k, hActsTake, hMapR, hMapR]
          apply filterMap_eq_of_filter_isSome_eq
          have hPw1 : (prefIdx k).Pairwise (fun x y : Fin exB.acts.length => x.1 < y.1) := by
            rw [List.pairwise_append]
            refine ⟨hFinPw.sublist (List.take_sublist bInit _), hMidPw.sublist (List.take_sublist k _), ?_⟩
            intro x hx y hy
            have hxLt := mem_take_finRange'.mp hx
            have hyGe := (hMidMem y).mp (List.mem_of_mem_take hy) |>.1
            omega
          have hPw2 : ((List.finRange exB.acts.length).take i.1).Pairwise (fun x y : Fin exB.acts.length => x.1 < y.1) :=
            hFinPw.sublist (List.take_sublist i.1 _)
          have hPw1F := hPw1.filter (fun p => (fR p).isSome)
          have hPw2F := hPw2.filter (fun p => (fR p).isSome)
          have hPerm : ((prefIdx k).filter (fun p => (fR p).isSome)).Perm
              (((List.finRange exB.acts.length).take i.1).filter (fun p => (fR p).isSome)) := by
            rw [List.perm_ext_iff_of_nodup (hPw1F.imp fun h => Fin.ne_of_lt h)
                  (hPw2F.imp fun h => Fin.ne_of_lt h)]
            intro q
            simp only [List.mem_filter, prefIdx, List.mem_append, mem_take_finRange']
            constructor
            · rintro ⟨hq1 | hq2, hSome⟩
              · have hiGeB := (hMidMem i).mp (List.getElem_mem hkLt) |>.1
                exact ⟨by omega, hSome⟩
              · obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hq2
                have hidxLt : idx < k := by simp [List.length_take] at hidx; omega
                have hGet : (midIdx.take k)[idx]'hidx = midIdx[idx]'(lt_trans hidxLt hkLt) := List.getElem_take
                rw [hGet] at hEq
                exact ⟨by rw [← hEq]; exact (List.pairwise_iff_getElem.mp hMidPw) idx k (lt_trans hidxLt hkLt) hkLt hidxLt, hSome⟩
            · rintro ⟨hqLt, hSome⟩
              refine ⟨?_, hSome⟩
              by_cases hqB : q.1 < bInit
              · left; exact hqB
              · right
                -- `fR q` is `some` means `exB.acts[q.1] = .receive e _` so `owner = G.target e = owner i`!
                have hOwnQ : owner G exB.acts[q.1] = owner G exB.acts[i.1] := by
                  have hOwnI : owner G exB.acts[i.1] = G.target e := by rw [show exB.acts[i.1] = a from rfl, hActE]; rfl
                  rw [hOwnI]
                  cases hAq : exB.acts[q.1] with
                  | receive e' m' =>
                    simp only [fR, hAq] at hSome
                    by_cases he' : e' = e
                    · subst he'; rfl
                    · simp [he'] at hSome
                  | _ => simp [fR, hAq] at hSome
                have hCq : C q = true := hCut q i (Relation.TransGen.single (Or.inl ⟨hqLt, hOwnQ⟩)) hiCut
                have hqMid : q ∈ midIdx := (hMidMem q).mpr ⟨Nat.le_of_not_lt hqB, hCq⟩
                obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hqMid
                have hidxLt : idx < k := by
                  by_contra hGe
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
                  · have : q.1 = i.1 := congrArg Fin.val hEq.symm; omega
                  · have hLt2 := (List.pairwise_iff_getElem.mp hMidPw) k idx hkLt hidx hGt
                    have : q.1 = (midIdx[idx]'hidx).1 := congrArg Fin.val hEq.symm; omega
                rw [List.mem_iff_getElem]
                refine ⟨idx, by simp [List.length_take]; omega, ?_⟩
                simpa [List.getElem_take] using hEq
          exact hPerm.eq_of_pairwise (fun x y _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1F hPw2F
        -- 2. Find matching send `s < i` in `exB` via `exB.fifo_matching_send`!
        obtain ⟨s, hsLt, hsAct, hRankEq, hHBStep⟩ := exB.fifo_matching_send (j := i) (e := e) (m := m) hActE
        have hHBs : HB G exB.acts s i := Relation.TransGen.single hHBStep
        have hCs : C s = true := hCut s i hHBs hiCut
        -- Every send on `e` at index `≤ s.1` is in `prefIdx k`!
        have hSendsPref : ∃ tailS : List M,
            edgeSends e (prefActs k) = edgeSends e (exB.acts.take (s.1 + 1)) ++ tailS := by
          -- Every send `q ≤ s` on `e` is in `prefIdx k` (since `q ≤ s < i`, process order gives `C q = true`),
          -- and every element of `prefIdx k` is either `≤ s` or `> s`!
          let fS : Fin exB.acts.length → Option M := fun p =>
            match exB.acts[p.1] with
            | .send e' m' => if e' = e then some m' else none
            | _ => none
          have hMapS : ∀ l : List (Fin exB.acts.length),
              edgeSends e (l.map (fun p => exB.acts[p.1])) = l.filterMap fS := by
            intro l; induction l with
            | nil => rfl
            | cons x tl ihL =>
              rw [List.map_cons, List.filterMap_cons]
              unfold edgeSends at ihL ⊢
              rw [List.filterMap_cons, ihL]; rfl
          have hActsTakeS : exB.acts.take (s.1 + 1) =
              ((List.finRange exB.acts.length).take (s.1 + 1)).map (fun p => exB.acts[p.1]) :=
            take_eq_map_finRange exB.acts (s.1 + 1)
          rw [hPrefMap k, hActsTakeS, hMapS, hMapS]
          -- Split `prefIdx k` into `(filter (· ≤ s)) ++ (filter (· > s))`!
          have hPw1 : (prefIdx k).Pairwise (fun x y : Fin exB.acts.length => x.1 < y.1) := by
            rw [List.pairwise_append]
            refine ⟨hFinPw.sublist (List.take_sublist bInit _), hMidPw.sublist (List.take_sublist k _), ?_⟩
            intro x hx y hy
            have hxLt := mem_take_finRange'.mp hx
            have hyGe := (hMidMem y).mp (List.mem_of_mem_take hy) |>.1
            omega
          have hSplitP : prefIdx k = (prefIdx k).filter (fun p => decide (p.1 ≤ s.1)) ++
              (prefIdx k).filter (fun p => decide (s.1 < p.1)) := by
            have hPwA := hPw1.filter (fun p => decide (p.1 ≤ s.1))
            have hPwB := hPw1.filter (fun p => decide (s.1 < p.1))
            have hPwAB : ((prefIdx k).filter (fun p => decide (p.1 ≤ s.1)) ++
                (prefIdx k).filter (fun p => decide (s.1 < p.1))).Pairwise (fun x y => x.1 < y.1) := by
              rw [List.pairwise_append]
              refine ⟨hPwA, hPwB, fun x hx y hy => ?_⟩
              simp only [List.mem_filter, decide_eq_true_eq] at hx hy; omega
            have hPerm : (prefIdx k).Perm ((prefIdx k).filter (fun p => decide (p.1 ≤ s.1)) ++
                (prefIdx k).filter (fun p => decide (s.1 < p.1))) := by
              rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
                    (hPwAB.imp fun h => Fin.ne_of_lt h)]
              intro q; simp only [List.mem_append, List.mem_filter, decide_eq_true_eq]
              constructor
              · intro hq; rcases le_or_gt q.1 s.1 with h | h
                · exact Or.inl ⟨hq, h⟩
                · exact Or.inr ⟨hq, h⟩
              · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
            exact hPerm.eq_of_pairwise (fun x y _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPwAB
          rw [hSplitP, List.filterMap_append]
          refine ⟨((prefIdx k).filter (fun p => decide (s.1 < p.1))).filterMap fS, ?_⟩
          congr 1
          apply filterMap_eq_of_filter_isSome_eq
          have hPwL := (hPw1.filter (fun p => decide (p.1 ≤ s.1))).filter (fun p => (fS p).isSome)
          have hPwR := (hFinPw.sublist (List.take_sublist (s.1 + 1) _)).filter (fun p => (fS p).isSome)
          have hPerm : (((prefIdx k).filter (fun p => decide (p.1 ≤ s.1))).filter (fun p => (fS p).isSome)).Perm
              (((List.finRange exB.acts.length).take (s.1 + 1)).filter (fun p => (fS p).isSome)) := by
            rw [List.perm_ext_iff_of_nodup (hPwL.imp fun h => Fin.ne_of_lt h)
                  (hPwR.imp fun h => Fin.ne_of_lt h)]
            intro q
            simp only [List.mem_filter, decide_eq_true_eq, mem_take_finRange']
            constructor
            · rintro ⟨⟨_, hqLe⟩, hSome⟩; exact ⟨Nat.lt_succ_of_le hqLe, hSome⟩
            · rintro ⟨hqLtS, hSome⟩
              have hqLeS : q.1 ≤ s.1 := Nat.lt_succ_iff.mp hqLtS
              refine ⟨⟨?_, hqLeS⟩, hSome⟩
              dsimp only [prefIdx]; rw [List.mem_append]
              by_cases hqB : q.1 < bInit
              · left; exact mem_take_finRange'.mpr hqB
              · right
                have hCq : C q = true := by
                  rcases Nat.eq_or_lt_of_le hqLeS with hEq | hLt
                  · have : q = s := Fin.ext hEq; subst this; exact hCs
                  · have hOwnQ : owner G exB.acts[q.1] = owner G exB.acts[s.1] := by
                      have hOwnS : owner G exB.acts[s.1] = G.source e := by rw [hsAct]; rfl
                      rw [hOwnS]
                      cases hAq : exB.acts[q.1] with
                      | send e' m' =>
                        simp only [fS, hAq] at hSome
                        by_cases he' : e' = e
                        · subst he'; rfl
                        · simp [he'] at hSome
                      | _ => simp [fS, hAq] at hSome
                    exact hCut q s (Relation.TransGen.single (Or.inl ⟨hLt, hOwnQ⟩)) hCs
                have hqMid : q ∈ midIdx := (hMidMem q).mpr ⟨Nat.le_of_not_lt hqB, hCq⟩
                obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hqMid
                have hidxLt : idx < k := by
                  by_contra hGe
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
                  · have : q.1 = i.1 := congrArg Fin.val hEq.symm; omega
                  · have hLt2 := (List.pairwise_iff_getElem.mp hMidPw) k idx hkLt hidx hGt
                    have : q.1 = (midIdx[idx]'hidx).1 := congrArg Fin.val hEq.symm; omega
                rw [List.mem_iff_getElem]
                refine ⟨idx, by simp [List.length_take]; omega, ?_⟩
                simpa [List.getElem_take] using hEq
          exact hPerm.eq_of_pairwise (fun x y _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwL hPwR
        -- 3. Combine `hWireK e`, `hRecvEq`, `hSendsPref`, and `s`'s send rank = `i`'s recv rank!
        obtain ⟨tailS, hSendsEq⟩ := hSendsPref
        have hSendsStep : edgeSends e (exB.acts.take (s.1 + 1)) = edgeSends e (exB.acts.take s.1) ++ [m] := by
          rw [List.take_succ_eq_append_getElem s.2, edgeSends_append, hsAct]
          simp [edgeSends]
        have hLenEq : (edgeRecvs e (exB.acts.take i.1)).length = (edgeSends e (exB.acts.take s.1)).length := by
          rw [FinExec.edgeRecvs_length_eq_recvRank, FinExec.edgeSends_length_eq_sendRank, hRankEq]
        have hBalK := hWireK e
        rw [hRecvEq, hSendsEq, hSendsStep, List.append_assoc] at hBalK
        -- Now `(edgeRecvs e (exB.acts.take i.1)) ++ wireSeq k e = (edgeSends e (exB.acts.take s.1)) ++ (m :: tailS)`
        -- and both prefixes have the SAME length! Hence `wireSeq k e = m :: tailS`!
        have hEqRight : wireSeq k e = m :: tailS := by
          have h1 := congrArg (List.drop (edgeRecvs e (exB.acts.take i.1)).length) hBalK
          rw [List.drop_left, hLenEq, List.drop_left] at h1
          exact h1
        rw [hEqRight]; rfl
      -- Prove wire balance at `k + 1`!
      have hWireSucc : ∀ e : Edge, edgeRecvs e (prefActs (k + 1)) ++ wireSeq (k + 1) e = edgeSends e (prefActs (k + 1)) := by
        intro e
        rw [hPrefSucc, edgeRecvs_append, edgeSends_append]
        have hBalK := hWireK e
        dsimp only [wireSeq, replayWire] at hBalK ⊢
        simp only [hkLt, ↓reduceDIte]
        cases hA : exB.acts[i.1] with
        | send e' m =>
          dsimp only
          by_cases he : e' = e
          · subst he
            have hR1 : edgeRecvs e' [a] = [] := by simp [edgeRecvs, show a = .send e' m from hA]
            have hS1 : edgeSends e' [a] = [m] := by simp [edgeSends, show a = .send e' m from hA]
            rw [hR1, hS1, List.append_nil]; simp only [↓reduceIte]; rw [← List.append_assoc, hBalK]
          · have hR1 : edgeRecvs e [a] = [] := by simp [edgeRecvs, show a = .send e' m from hA]
            have hS1 : edgeSends e [a] = [] := by simp [edgeSends, show a = .send e' m from hA, he]
            rw [hR1, hS1, List.append_nil, List.append_nil]; simp only [he, ↓reduceIte]; exact hBalK
        | receive e' m =>
          dsimp only
          by_cases he : e' = e
          · subst he
            have hHead := hRecvHead e' m hA
            dsimp only [wireSeq] at hHead
            have hR1 : edgeRecvs e' [a] = [m] := by simp [edgeRecvs, show a = .receive e' m from hA]
            have hS1 : edgeSends e' [a] = [] := by simp [edgeSends, show a = .receive e' m from hA]
            rw [hR1, hS1, List.append_nil]; simp only [↓reduceIte]; rw [List.append_assoc, List.singleton_append, ← hHead, hBalK]
          · have hR1 : edgeRecvs e [a] = [] := by simp [edgeRecvs, show a = .receive e' m from hA, he]
            have hS1 : edgeSends e [a] = [] := by simp [edgeSends, show a = .receive e' m from hA]
            rw [hR1, hS1, List.append_nil, List.append_nil]; simp only [he, ↓reduceIte]; exact hBalK
        | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
          dsimp only
          have hR1 : edgeRecvs e [a] = [] := by simp [edgeRecvs, show a = exB.acts[i.1] from rfl, hA]
          have hS1 : edgeSends e [a] = [] := by simp [edgeSends, show a = exB.acts[i.1] from rfl, hA]
          rw [hR1, hS1, List.append_nil, List.append_nil, hBalK]
      -- Prove `(PointToPoint.network P).step (cfg k) a (cfg (k + 1))`!
      have hNetStep : (PointToPoint.network P).step (cfg k) a (cfg (k + 1)) := by
        refine ⟨(exB.step i).1, ?_⟩
        intro c
        cases c with
        | inl u =>
          by_cases hOwn : owner G a = u
          · have hRole : (family P (.inl u)).role a ≠ .absent :=
              (FinExec.owner_eq_iff_role_ne_absent P u a).mpr hOwn
            simp only [Participates, hRole, ↓reduceIte]
            dsimp only [family]
            -- `cfg k (.inl u) = exB.nodeAt (lastU k u) u = exB.nodeAt ⟨i.1, _⟩ u`!
            obtain ⟨hLeI, hNoU⟩ := hLastU_le_next k hkLt
            have hNodeK : cfg k (.inl u) = exB.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ u := by
              dsimp only [cfg]
              have hIdle := node_idle_stay exB u (lastU k u).1 i.1 (by rw [← hOwn]; exact hLeI)
                (Nat.le_of_lt i.2) (by rw [← hOwn]; exact hNoU)
              exact hIdle.symm
            -- `cfg (k + 1) (.inl u) = exB.nodeAt ⟨i.1 + 1, _⟩ u`!
            have hOwn' : owner G exB.acts[i.1] = u := hOwn
            have hNodeSucc : cfg (k + 1) (.inl u) = exB.nodeAt ⟨i.1 + 1, Nat.succ_lt_succ i.2⟩ u := by
              dsimp only [cfg, lastU]
              have hF : (midIdx.take (k + 1)).filter (fun j => decide (owner G exB.acts[j.1] = u)) =
                  (midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)) ++ [i] := by
                rw [hTakeSucc, List.filter_append]; simp [hOwn']
              rw [hF, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
              rfl
            rw [hNodeK, hNodeSucc]
            have hNS := exB.node_step_at i u
            simp only [hOwn', ↓reduceIte] at hNS
            exact hNS
          · have hRole : (family P (.inl u)).role a = .absent :=
              Classical.byContradiction fun h => hOwn ((FinExec.owner_eq_iff_role_ne_absent P u a).mp h)
            simp only [Participates, hRole, ↓reduceIte]
            have hOwn' : owner G exB.acts[i.1] ≠ u := hOwn
            dsimp only [cfg, lastU]
            have hF : (midIdx.take (k + 1)).filter (fun j => decide (owner G exB.acts[j.1] = u)) =
                (midIdx.take k).filter (fun j => decide (owner G exB.acts[j.1] = u)) := by
              rw [hTakeSucc, List.filter_append]; simp [hOwn']
            rw [hF]
        | inr e =>
          dsimp only [cfg, wireSeq, replayWire]
          simp only [hkLt, ↓reduceDIte]
          cases hA : exB.acts[i.1] with
          | send e' m =>
            dsimp only
            by_cases he : e' = e
            · subst he
              rw [show a = .send e' m from hA]
              simp only [Participates, family, fifo, LabeledFIFO.channel, port,
                SerialFIFO.single, SerialFIFO.channel, ↓reduceIte]
              exact ⟨(.send, m), rfl, rfl⟩
            · have hRole : (family P (.inr e)).role (.send e' m) = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [show a = .send e' m from hA]
              simp only [Participates, hRole, he, ↓reduceIte]; rfl
          | receive e' m =>
            dsimp only
            by_cases he : e' = e
            · subst he
              have hHead := hRecvHead e' m hA
              dsimp only [wireSeq] at hHead
              rw [show a = .receive e' m from hA]
              simp only [Participates, family, fifo, LabeledFIFO.channel, port,
                SerialFIFO.single, SerialFIFO.channel, ↓reduceIte]
              exact ⟨(.receive, m), rfl, ⟨rfl, hHead⟩⟩
            · have hRole : (family P (.inr e)).role (.receive e' m) = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [show a = .receive e' m from hA]
              simp only [Participates, hRole, he, ↓reduceIte]; rfl
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            dsimp only
            have hRole : (family P (.inr e)).role a = .absent := by
              rw [family_role, show a = exB.acts[i.1] from rfl, hA]
              simp [role, PointToPoint.control, listener]
            simp only [Participates, hRole, ↓reduceIte]; rfl
      exact ⟨hWireSucc, hStable _ _ _ hNetStep hQK⟩
  -- Finally, show `cfg midIdx.length = sCut`!
  obtain ⟨hWireEnd, hQEnd⟩ := hStepAndInv midIdx.length le_rfl
  have hCfgEq : cfg midIdx.length = sCut := by
    funext c
    cases c with
    | inl u =>
      obtain ⟨t, htCut, htNode⟩ := hNodeCut u
      rw [htNode]
      dsimp only [cfg, lastU]
      rw [List.take_length]
      cases hLast : (midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u))).getLast? with
      | none =>
        -- No `u`-event in `midIdx`: so `bInit ≤ t.1` or `t.1 ≤ bInit`, and no `u`-event lies between `bInit` and `t.1`!
        have hNoBetween : ∀ m (hm : m < exB.acts.length),
            (bInit ≤ m ∧ m < t.1 ∨ t.1 ≤ m ∧ m < bInit) → owner G exB.acts[m] ≠ u := by
          intro m hm hRng hOwnM
          rcases hRng with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hCm : C ⟨m, hm⟩ = true := (htCut ⟨m, hm⟩ hOwnM).mpr h2
            have hMemF : (⟨m, hm⟩ : Fin exB.acts.length) ∈ midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u)) := by
              simp [List.mem_filter, hMidMem, h1, hCm, hOwnM]
            have hNil := List.getLast?_eq_none_iff.mp hLast
            rw [hNil] at hMemF; cases hMemF
          · have hCm : C ⟨m, hm⟩ = true := hPrefixInCut ⟨m, hm⟩ h2
            have hLtT : m < t.1 := (htCut ⟨m, hm⟩ hOwnM).mp hCm
            omega
        rcases le_or_gt bInit t.1 with hLe | hGt
        · exact (node_idle_stay exB u bInit t.1 hLe (Nat.lt_succ_iff.mp t.2)
            (fun m hm1 hm2 => hNoBetween m (Nat.lt_of_lt_of_le hm2 (Nat.lt_succ_iff.mp t.2)) (Or.inl ⟨hm1, hm2⟩))).symm
        · exact node_idle_stay exB u t.1 bInit (Nat.le_of_lt hGt) hbInit
            (fun m hm1 hm2 => hNoBetween m (Nat.lt_of_lt_of_le hm2 hbInit) (Or.inr ⟨hm1, hm2⟩))
      | some iLast =>
        have hiLastMem := List.mem_of_getLast? hLast
        have hiLastMid : iLast ∈ midIdx := (List.mem_filter.mp hiLastMem).1
        have hiLastOwn : owner G exB.acts[iLast.1] = u := of_decide_eq_true (List.mem_filter.mp hiLastMem).2
        have hiLastCut : C iLast = true := (hMidMem iLast).mp hiLastMid |>.2
        have hiLastLtT : iLast.1 < t.1 := (htCut iLast hiLastOwn).mp hiLastCut
        have hPwF : (midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u))).Pairwise
            (fun a b : Fin exB.acts.length => a.1 < b.1) := hMidPw.filter _
        refine (node_idle_stay exB u (iLast.1 + 1) t.1 (Nat.succ_le_of_lt hiLastLtT) (Nat.lt_succ_iff.mp t.2) ?_).symm
        intro m hm1 hm2 hOwnM
        have hmLt : m < exB.acts.length := Nat.lt_of_lt_of_le hm2 (Nat.lt_succ_iff.mp t.2)
        have hCm : C ⟨m, hmLt⟩ = true := (htCut ⟨m, hmLt⟩ hOwnM).mpr hm2
        have hiLastGeB : bInit ≤ iLast.1 := (hMidMem iLast).mp hiLastMid |>.1
        have hMemF : (⟨m, hmLt⟩ : Fin exB.acts.length) ∈ midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u)) := by
          simp [List.mem_filter, hMidMem, show bInit ≤ m by omega, hCm, hOwnM]
        obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hMemF
        have hLenPos : 0 < (midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u))).length := by omega
        have hLastEq : (midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u)))[(midIdx.filter (fun i => decide (owner G exB.acts[i.1] = u))).length - 1]'(Nat.sub_lt hLenPos Nat.zero_lt_one) = iLast := by
          rw [List.getLast?_eq_some_iff] at hLast
          obtain ⟨init, hInit⟩ := hLast
          simp [hInit]
        rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hidx) with hEqIdx | hLtIdx
        · have : (⟨m, hmLt⟩ : Fin exB.acts.length) = iLast := by rw [← hEq, ← hLastEq]; congr 1
          have := congrArg Fin.val this; dsimp at this; omega
        · have hLt2 := (List.pairwise_iff_getElem.mp hPwF) idx _ hidx (Nat.sub_lt hLenPos Nat.zero_lt_one) hLtIdx
          rw [hEq, hLastEq] at hLt2; dsimp at hLt2; omega
    | inr e =>
      have hBal1 := hWireEnd e
      have hPrefEq : prefActs midIdx.length = ((List.finRange exB.acts.length).filter C).map (fun i => exB.acts[i.1]) := by
        rw [hPrefMap midIdx.length, hPrefFull]
      rw [hPrefEq] at hBal1
      have hBal2 := hWireCut e
      have hBoth : edgeRecvs e (((List.finRange exB.acts.length).filter C).map (fun i => exB.acts[i.1])) ++ wireSeq midIdx.length e =
          edgeRecvs e (((List.finRange exB.acts.length).filter C).map (fun i => exB.acts[i.1])) ++ sCutWire e := by
        rw [hBal1, hBal2]
      have hEqW : wireSeq midIdx.length e = sCutWire e := List.append_cancel_left hBoth
      exact hEqW.trans (hCutWireEq e).symm
  exact hCfgEq ▸ hQEnd

/-- **Lynch §19.2.3 — Chandy–Lamport Stable Property Detection**:
    Let `ex` be any finite execution of the Chandy–Lamport snapshot
    algorithm over base system `P` in which all nodes have snapped and
    all channels have delivered their markers, and let `tInit` be ANY
    pre-snapshot initiation configuration (`∀ u, (ex.nodeAt tInit u).snapped = false`).
    Let `Q` be any stable property of `PointToPoint.network P`. Then:
    1. **Safety**: If `Q` holds in the recorded snapshot configuration
       `clRecordedConfig ex`, then `Q` holds in the final projected
       configuration `clProjectConfig (ex.states final)`.
    2. **Completeness**: If `Q` holds in the projected configuration
       `clProjectConfig (ex.states tInit)` at snapshot initiation, then
       `Q` holds in the recorded snapshot configuration `clRecordedConfig ex`. -/
theorem chandyLamport_stable_property_detection
    {P : Endpoints G State M Input Output Local}
    {Q : ((c : Component Node Edge) → LocalState State M c) → Prop}
    (hStable : StableProperty P Q)
    (ex : FinExec (clEndpoints P))
    (tInit : Fin (ex.acts.length + 1))
    (hPreInit : ∀ u : Node, (ex.nodeAt tInit u).snapped = false)
    (hAllSnapped : ∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapped = true)
    (hAllMarkers : ∀ e : Edge, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).markerRecvd e = true) :
    (Q (clRecordedConfig ex) →
      Q (clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩))) ∧
    (Q (clProjectConfig (ex.states tInit)) →
      Q (clRecordedConfig ex)) := by
  obtain ⟨exB', kCut, _, hFinB', _, hRecEq, _⟩ :=
    chandyLamport_recorded_eq_cut_config ex hAllSnapped hAllMarkers
  constructor
  · intro hQRec
    have hQK : Q (exB'.states kCut) := hRecEq ▸ hQRec
    have hQFinB' : Q (exB'.states ⟨exB'.acts.length, Nat.lt_succ_self _⟩) :=
      stableProperty_preserved_finExec hStable exB' (Nat.lt_succ_iff.mp kCut.2) hQK
    exact hFinB' ▸ hQFinB'
  · intro hQInit
    obtain ⟨exB, _, hLen, _, hActsB, hStepProj, hNodeFront, hWireCutRec, _, _, _, _, _⟩ :=
      chandyLamport_recorded_cut_spec ex hAllSnapped hAllMarkers
    let C := clPreSnapCut ex exB hLen
    have hCut : ConsistentCut G exB.acts C := chandyLamport_preSnap_is_consistentCut ex exB hActsB hLen
    let bInit := (List.filterMap clProjectAct (ex.acts.take tInit.1)).length
    obtain ⟨hbInit, hInitEq⟩ := hStepProj tInit
    -- Every base event `i < bInit` in `exB` originates before `tInit`, where `snapped = false`!
    have hPrefixInCut : ∀ i : Fin exB.acts.length, i.1 < bInit → C i = true := by
      intro i hiLt
      let orig := (baseIndices ex)[i.1]'(hLen.symm ▸ i.2)
      have hOrigLt : orig.1 < tInit.1 := by
        have hBasePw : (baseIndices ex).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
          unfold baseIndices
          have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]; intro x y _ _ hlt; simp [List.getElem_finRange, hlt]
          exact hFinPw.filter _
        have hCntEq : ((baseIndices ex).filter (fun p => decide (p.1 < tInit.1))).length = bInit := by
          dsimp only [bInit, baseIndices]
          have hActsTake : ex.acts.take tInit.1 = ((List.finRange ex.acts.length).take tInit.1).map (fun p => ex.acts[p.1]) :=
            take_eq_map_finRange ex.acts tInit.1
          rw [hActsTake, List.filterMap_map, filterMap_length_eq_filter_isSome_length]
          congr 1
          have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]; intro x y _ _ hlt; simp [List.getElem_finRange, hlt]
          have hPw1 := (hFinPw.filter (fun p => (clProjectAct ex.acts[p.1]).isSome)).filter
            (fun p => decide (p.1 < tInit.1))
          have hPw2 := (hFinPw.sublist (List.take_sublist tInit.1 _)).filter
            (fun p => (clProjectAct ex.acts[p.1]).isSome)
          have hPerm : (((List.finRange ex.acts.length).filter (fun p => (clProjectAct ex.acts[p.1]).isSome)).filter
              (fun p => decide (p.1 < tInit.1))).Perm
              (((List.finRange ex.acts.length).take tInit.1).filter (fun p => (clProjectAct ex.acts[p.1]).isSome)) := by
            rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
                  (hPw2.imp fun h => Fin.ne_of_lt h)]
            intro q; simp [List.mem_filter, mem_take_finRange']
          exact hPerm.eq_of_pairwise (fun x y _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPw2
        by_contra hGe
        have hGeT : tInit.1 ≤ orig.1 := Nat.le_of_not_lt hGe
        have hSub : (baseIndices ex).filter (fun p => decide (p.1 < tInit.1)) ⊆ (baseIndices ex).take i.1 := by
          intro p hp
          simp only [List.mem_filter, decide_eq_true_eq] at hp
          obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.mp hp.1
          have hidxLt : idx < i.1 := by
            by_contra hGeI
            rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGeI) with rfl | hGtI
            · have : p.1 = orig.1 := congrArg Fin.val hEq.symm; omega
            · have hLt2 := (List.pairwise_iff_getElem.mp hBasePw) i.1 idx (hLen.symm ▸ i.2) hidx hGtI
              have : p.1 = ((baseIndices ex)[idx]'hidx).1 := congrArg Fin.val hEq.symm; omega
          rw [List.mem_iff_getElem]
          refine ⟨idx, by simp [List.length_take]; omega, ?_⟩
          simpa [List.getElem_take] using hEq
        have hNodup : ((baseIndices ex).filter (fun p => decide (p.1 < tInit.1))).Nodup :=
          (hBasePw.filter _).imp fun h => Fin.ne_of_lt h
        have hCardLe : ((baseIndices ex).filter (fun p => decide (p.1 < tInit.1))).length ≤ ((baseIndices ex).take i.1).length :=
          List.Subperm.length_le (List.subperm_of_subset hNodup hSub)
        have hTakeLen : ((baseIndices ex).take i.1).length = i.1 := by
          rw [List.length_take]; exact Nat.min_eq_left (by omega)
        omega
      simp only [C, clPreSnapCut, Bool.not_eq_true']
      cases hSn : (ex.nodeAt ⟨orig.1, Nat.lt_succ_of_lt orig.2⟩ (owner G ex.acts[orig.1])).snapped with
      | false => rfl
      | true =>
        have hAtT := cl_snapped_mono_finExec ex (owner G ex.acts[orig.1]) (Nat.le_of_lt hOrigLt) hSn
        exact absurd hAtT (by simp [hPreInit _])
    exact stableProperty_cut_from_prefix hStable exB C hCut bInit hbInit hPrefixInCut
      (clRecordedConfig ex)
      (fun e => (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e)
      (fun _ => rfl)
      hNodeFront hWireCutRec (hInitEq.symm ▸ hQInit)

private lemma node_step_of_role_ne_absent
    {P : Endpoints G State M Input Output Local}
    {s s' : (c : Component Node Edge) → LocalState State M c}
    {a : Action Node Edge M Input Output Local} {u : Node}
    (hStep : (PointToPoint.network P).step s a s')
    (hRole : PointToPoint.role G (.inl u) a ≠ .absent) :
    (P.process u).step (s (.inl u)) a (s' (.inl u)) := by
  have hP := hStep.2 (.inl u)
  have hR : (family P (.inl u)).role a ≠ .absent := by
    rw [family_role]; exact hRole
  simp only [Participates, hR, ↓reduceIte] at hP
  exact hP

private lemma node_unchanged_of_role_absent
    {P : Endpoints G State M Input Output Local}
    {s s' : (c : Component Node Edge) → LocalState State M c}
    {a : Action Node Edge M Input Output Local} {u : Node}
    (hStep : (PointToPoint.network P).step s a s')
    (hRole : PointToPoint.role G (.inl u) a = .absent) :
    s' (.inl u) = s (.inl u) := by
  have hP := hStep.2 (.inl u)
  have hR : (family P (.inl u)).role a = .absent := by
    rw [family_role]; exact hRole
  simp only [Participates, hR, ↓reduceIte] at hP
  exact hP

private lemma wire_unchanged_of_role_absent
    {P : Endpoints G State M Input Output Local}
    {s s' : (c : Component Node Edge) → LocalState State M c}
    {a : Action Node Edge M Input Output Local} {e : Edge}
    (hStep : (PointToPoint.network P).step s a s')
    (hRole : PointToPoint.role G (.inr e) a = .absent) :
    (s' (.inr e) : List M) = (s (.inr e) : List M) := by
  have hP := hStep.2 (.inr e)
  have hR : (family P (.inr e)).role a = .absent := by
    rw [family_role]; exact hRole
  simp only [Participates, hR, ↓reduceIte] at hP
  exact hP

private lemma wire_nonempty_of_receive
    {P : Endpoints G State M Input Output Local}
    {s s' : (c : Component Node Edge) → LocalState State M c}
    {e : Edge} {m : M}
    (hStep : (PointToPoint.network P).step s (.receive e m) s') :
    @Eq (List M) (s (.inr e)) (m :: s' (.inr e)) := by
  have hW := hStep.2 (.inr e)
  simp only [Participates, family, fifo, LabeledFIFO.channel,
    port, SerialFIFO.single, SerialFIFO.channel] at hW
  simpa using hW

end CoreStableProperties

/-! ### §19.4a Application 1: Global Quiescence / Termination -/

section Quiescence

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- A base asynchronous network `P` satisfies `DiffusingProcessSpec P active`
    if passive nodes (`active u s = false`) cannot send messages and cannot
    become active on any non-receive step (`invoke`, `respond`, `stop`,
    `internal`). Thus, a passive node can only become active upon receiving
    a message from a non-empty incoming FIFO channel. -/
structure DiffusingProcessSpec
    (P : Endpoints G State M Input Output Local)
    (active : ∀ u : Node, State u → Bool) : Prop where
  passive_no_send :
    ∀ (u : Node) (e : Edge) (m : M) (s s' : State u),
      G.source e = u →
      active u s = false →
      ¬ (P.process u).step s (.send e m) s'
  passive_stays_passive_on_non_recv :
    ∀ (u : Node) (a : Action Node Edge M Input Output Local) (s s' : State u),
      (∀ e m, a ≠ .receive e m) →
      active u s = false →
      (P.process u).step s a s' →
      active u s' = false

/-- Global quiescence (termination): every node is passive and every
    FIFO channel is empty. -/
def QuiescentConfig
    (active : ∀ u : Node, State u → Bool)
    (cfg : (c : Component Node Edge) → LocalState State M c) : Prop :=
  (∀ u : Node, active u (cfg (.inl u)) = false) ∧
  (∀ e : Edge, (cfg (.inr e) : List M) = [])

/-- Under `DiffusingProcessSpec`, `QuiescentConfig` is a stable property
    of `PointToPoint.network P`. -/
theorem quiescentConfig_is_stable
    {P : Endpoints G State M Input Output Local}
    {active : ∀ u : Node, State u → Bool}
    (hDiff : DiffusingProcessSpec P active) :
    StableProperty P (QuiescentConfig active) := by
  intro s a s' hStep ⟨hPassive, hEmpty⟩
  cases a with
  | send e m =>
    have hNS := node_step_of_role_ne_absent hStep (u := G.source e) (by simp [role, PointToPoint.control])
    exact False.elim (hDiff.passive_no_send (G.source e) e m _ _ rfl (hPassive (G.source e)) hNS)
  | receive e m =>
    have hW := wire_nonempty_of_receive hStep
    rw [hEmpty e] at hW
    cases hW
  | invoke u i =>
    refine ⟨fun v => ?_, fun e => ?_⟩
    · by_cases hv : v = u
      · subst hv
        have hNS := node_step_of_role_ne_absent hStep (u := v) (by simp [role, PointToPoint.control, listener])
        exact hDiff.passive_stays_passive_on_non_recv v (.invoke v i) _ _ (by intro _ _ h; cases h) (hPassive v) hNS
      · have hEq := node_unchanged_of_role_absent hStep (u := v) (by simp [role, PointToPoint.control, listener, Ne.symm hv])
        rw [hEq]; exact hPassive v
    · have hEq := wire_unchanged_of_role_absent hStep (e := e) (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hEmpty e
  | respond u o =>
    refine ⟨fun v => ?_, fun e => ?_⟩
    · by_cases hv : v = u
      · subst hv
        have hNS := node_step_of_role_ne_absent hStep (u := v) (by simp [role, PointToPoint.control])
        exact hDiff.passive_stays_passive_on_non_recv v (.respond v o) _ _ (by intro _ _ h; cases h) (hPassive v) hNS
      · have hEq := node_unchanged_of_role_absent hStep (u := v) (by simp [role, PointToPoint.control, listener, Ne.symm hv])
        rw [hEq]; exact hPassive v
    · have hEq := wire_unchanged_of_role_absent hStep (e := e) (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hEmpty e
  | stop u =>
    refine ⟨fun v => ?_, fun e => ?_⟩
    · by_cases hv : v = u
      · subst hv
        have hNS := node_step_of_role_ne_absent hStep (u := v) (by simp [role, PointToPoint.control, listener])
        exact hDiff.passive_stays_passive_on_non_recv v (.stop v) _ _ (by intro _ _ h; cases h) (hPassive v) hNS
      · have hEq := node_unchanged_of_role_absent hStep (u := v) (by simp [role, PointToPoint.control, listener, Ne.symm hv])
        rw [hEq]; exact hPassive v
    · have hEq := wire_unchanged_of_role_absent hStep (e := e) (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hEmpty e
  | internal u l =>
    refine ⟨fun v => ?_, fun e => ?_⟩
    · by_cases hv : v = u
      · subst hv
        have hNS := node_step_of_role_ne_absent hStep (u := v) (by simp [role, PointToPoint.control])
        exact hDiff.passive_stays_passive_on_non_recv v (.internal v l) _ _ (by intro _ _ h; cases h) (hPassive v) hNS
      · have hEq := node_unchanged_of_role_absent hStep (u := v) (by simp [role, PointToPoint.control, listener, Ne.symm hv])
        rw [hEq]; exact hPassive v
    · have hEq := wire_unchanged_of_role_absent hStep (e := e) (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hEmpty e

/-- Chandy–Lamport global snapshot detects global quiescence (safety and
    completeness from any pre-snapshot initiation state `tInit`) for any
    diffusing-computation network. -/
theorem chandyLamport_detects_quiescence
    {P : Endpoints G State M Input Output Local}
    {active : ∀ u : Node, State u → Bool}
    (hDiff : DiffusingProcessSpec P active)
    (ex : FinExec (clEndpoints P))
    (tInit : Fin (ex.acts.length + 1))
    (hPreInit : ∀ u : Node, (ex.nodeAt tInit u).snapped = false)
    (hAllSnapped : ∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapped = true)
    (hAllMarkers : ∀ e : Edge, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).markerRecvd e = true) :
    (QuiescentConfig active (clRecordedConfig ex) →
      QuiescentConfig active (clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩))) ∧
    (QuiescentConfig active (clProjectConfig (ex.states tInit)) →
      QuiescentConfig active (clRecordedConfig ex)) :=
  chandyLamport_stable_property_detection (quiescentConfig_is_stable hDiff) ex tInit hPreInit hAllSnapped hAllMarkers

end Quiescence

/-! ### §19.4a Application 2: Wait-For Cycle Deadlock -/

section Deadlock

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- A base asynchronous network `P` satisfies `WaitForSpec P waitingOn` if
    a node `u` that is currently blocked waiting on `v` (`waitingOn u s = some v`):
    1. Cannot send any message (so in particular cannot grant a resource or
       send a wakeup to any other node).
    2. Cannot clear or change its `waitingOn` target on any non-receive step
       (`invoke`, `respond`, `stop`, `internal`).
    3. Can only change its `waitingOn` target upon receiving a message along
       an edge `e` whose source is `v` (`G.source e = v`, `G.target e = u`). -/
structure WaitForSpec
    (P : Endpoints G State M Input Output Local)
    (waitingOn : ∀ u : Node, State u → Option Node) : Prop where
  blocked_no_send :
    ∀ (u v : Node) (e : Edge) (m : M) (s s' : State u),
      G.source e = u →
      waitingOn u s = some v →
      ¬ (P.process u).step s (.send e m) s'
  blocked_persists_non_recv :
    ∀ (u v : Node) (a : Action Node Edge M Input Output Local) (s s' : State u),
      (∀ e m, a ≠ .receive e m) →
      waitingOn u s = some v →
      (P.process u).step s a s' →
      waitingOn u s' = some v
  blocked_persists_other_recv :
    ∀ (u v : Node) (e : Edge) (m : M) (s s' : State u),
      G.target e = u →
      G.source e ≠ v →
      waitingOn u s = some v →
      (P.process u).step s (.receive e m) s' →
      waitingOn u s' = some v

/-- A configuration exhibits a **wait-for cycle deadlock** if there exists a
    nonempty list of nodes `C` forming a directed wait-for cycle
    (`C[i]` is blocked waiting on `C[(i + 1) % C.length]`), and every FIFO
    channel from `C[(i + 1) % C.length]` to `C[i]` is empty (so no grant
    message from the awaited node is in transit). -/
def WaitForCycleDeadlock
    (G : Topology Node Edge)
    (waitingOn : ∀ u : Node, State u → Option Node)
    (cfg : (c : Component Node Edge) → LocalState State M c) : Prop :=
  ∃ (C : List Node) (hNe : C ≠ []),
    (∀ i : Fin C.length,
      let u := C[i.1]'i.2
      let v := C[(i.1 + 1) % C.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hNe))
      waitingOn u (cfg (.inl u)) = some v ∧
      ∀ e : Edge, G.source e = v → G.target e = u → (cfg (.inr e) : List M) = [])

/-- Under `WaitForSpec`, `WaitForCycleDeadlock` is a stable property of
    `PointToPoint.network P`. -/
theorem waitForCycleDeadlock_is_stable
    {P : Endpoints G State M Input Output Local}
    {waitingOn : ∀ u : Node, State u → Option Node}
    (hWF : WaitForSpec P waitingOn) :
    StableProperty P (WaitForCycleDeadlock G waitingOn) := by
  intro s a s' hStep ⟨C, hNe, hCycle⟩
  refine ⟨C, hNe, ?_⟩
  have hLenPos : 0 < C.length := List.length_pos_of_ne_nil hNe
  intro i
  let u := C[i.1]'i.2
  let v := C[(i.1 + 1) % C.length]'(Nat.mod_lt _ hLenPos)
  have hPrev := hCycle i
  let j : Fin C.length := ⟨(i.1 + 1) % C.length, Nat.mod_lt _ hLenPos⟩
  let w := C[(j.1 + 1) % C.length]'(Nat.mod_lt _ hLenPos)
  have hVBlocked : waitingOn v (s (.inl v)) = some w := (hCycle j).1
  cases a with
  | send e m =>
    have hSrcNeV : G.source e ≠ v := by
      intro hEq
      have hVS := node_step_of_role_ne_absent hStep (u := v) (by simp [role, PointToPoint.control, hEq])
      exact hWF.blocked_no_send v w e m _ _ hEq hVBlocked hVS
    have hSrcNeU : G.source e ≠ u := by
      intro hEq
      have hUS := node_step_of_role_ne_absent hStep (u := u) (by simp [role, PointToPoint.control, hEq])
      exact hWF.blocked_no_send u v e m _ _ hEq hPrev.1 hUS
    constructor
    · have hEq := node_unchanged_of_role_absent hStep (u := u)
        (by simp [role, PointToPoint.control, listener, hSrcNeU])
      rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      have hNeE : e' ≠ e := by intro hEq; subst hEq; exact hSrcNeV hSrc
      have hEq := wire_unchanged_of_role_absent hStep (e := e')
        (by simp [role, PointToPoint.control, listener, Ne.symm hNeE])
      rw [hEq]; exact hPrev.2 e' hSrc hTgt
  | receive e m =>
    constructor
    · by_cases hTgt : G.target e = u
      · have hSrcNeV : G.source e ≠ v := by
          intro hSrc
          have hW := wire_nonempty_of_receive hStep
          rw [hPrev.2 e hSrc hTgt] at hW
          cases hW
        have hUS := node_step_of_role_ne_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, hTgt])
        exact hWF.blocked_persists_other_recv u v e m _ _ hTgt hSrcNeV hPrev.1 hUS
      · have hEq := node_unchanged_of_role_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, hTgt])
        rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      by_cases he : e' = e
      · subst he
        have hW := wire_nonempty_of_receive hStep
        rw [hPrev.2 e' hSrc hTgt] at hW
        cases hW
      · have hEq := wire_unchanged_of_role_absent hStep (e := e')
          (by simp [role, PointToPoint.control, listener, Ne.symm he])
        rw [hEq]; exact hPrev.2 e' hSrc hTgt
  | invoke x inp =>
    constructor
    · by_cases hxu : u = x
      · subst hxu
        have hUS := node_step_of_role_ne_absent hStep (u := u) (by simp [role, PointToPoint.control, listener])
        exact hWF.blocked_persists_non_recv u v (.invoke u inp) _ _ (by intro _ _ h; cases h) hPrev.1 hUS
      · have hEq := node_unchanged_of_role_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, Ne.symm hxu])
        rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      have hEq := wire_unchanged_of_role_absent hStep (e := e') (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hPrev.2 e' hSrc hTgt
  | respond x out =>
    constructor
    · by_cases hxu : u = x
      · subst hxu
        have hUS := node_step_of_role_ne_absent hStep (u := u) (by simp [role, PointToPoint.control])
        exact hWF.blocked_persists_non_recv u v (.respond u out) _ _ (by intro _ _ h; cases h) hPrev.1 hUS
      · have hEq := node_unchanged_of_role_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, Ne.symm hxu])
        rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      have hEq := wire_unchanged_of_role_absent hStep (e := e') (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hPrev.2 e' hSrc hTgt
  | stop x =>
    constructor
    · by_cases hxu : u = x
      · subst hxu
        have hUS := node_step_of_role_ne_absent hStep (u := u) (by simp [role, PointToPoint.control, listener])
        exact hWF.blocked_persists_non_recv u v (.stop u) _ _ (by intro _ _ h; cases h) hPrev.1 hUS
      · have hEq := node_unchanged_of_role_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, Ne.symm hxu])
        rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      have hEq := wire_unchanged_of_role_absent hStep (e := e') (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hPrev.2 e' hSrc hTgt
  | internal x l =>
    constructor
    · by_cases hxu : u = x
      · subst hxu
        have hUS := node_step_of_role_ne_absent hStep (u := u) (by simp [role, PointToPoint.control])
        exact hWF.blocked_persists_non_recv u v (.internal u l) _ _ (by intro _ _ h; cases h) hPrev.1 hUS
      · have hEq := node_unchanged_of_role_absent hStep (u := u)
          (by simp [role, PointToPoint.control, listener, Ne.symm hxu])
        rw [hEq]; exact hPrev.1
    · intro e' hSrc hTgt
      have hEq := wire_unchanged_of_role_absent hStep (e := e') (by simp [role, PointToPoint.control, listener])
      rw [hEq]; exact hPrev.2 e' hSrc hTgt

/-- Chandy–Lamport global snapshot detects wait-for cycle deadlocks
    (safety and completeness from any pre-snapshot initiation state `tInit`)
    for any network satisfying `WaitForSpec`. -/
theorem chandyLamport_detects_waitForDeadlock
    {P : Endpoints G State M Input Output Local}
    {waitingOn : ∀ u : Node, State u → Option Node}
    (hWF : WaitForSpec P waitingOn)
    (ex : FinExec (clEndpoints P))
    (tInit : Fin (ex.acts.length + 1))
    (hPreInit : ∀ u : Node, (ex.nodeAt tInit u).snapped = false)
    (hAllSnapped : ∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapped = true)
    (hAllMarkers : ∀ e : Edge, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).markerRecvd e = true) :
    (WaitForCycleDeadlock G waitingOn (clRecordedConfig ex) →
      WaitForCycleDeadlock G waitingOn (clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩))) ∧
    (WaitForCycleDeadlock G waitingOn (clProjectConfig (ex.states tInit)) →
      WaitForCycleDeadlock G waitingOn (clRecordedConfig ex)) :=
  chandyLamport_stable_property_detection (waitForCycleDeadlock_is_stable hWF) ex tInit hPreInit hAllSnapped hAllMarkers

end Deadlock

end DistributedAlgorithms.GlobalSnapshots.StableProperties
