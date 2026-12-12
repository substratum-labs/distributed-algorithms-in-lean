import Mathlib.Data.Finset.Card
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic
import DistributedAlgorithms.IOA.PointToPoint
import DistributedAlgorithms.IOA.AsyncLamportClocks

/-!
# Chapter 19 — §§19.1–19.2 Consistent Cuts and the Chandy–Lamport Global Snapshot Algorithm

Formalizes consistent cuts and the Chandy–Lamport (1985) distributed snapshot algorithm
(Lynch 1996, Chapter 19 §§19.1–19.2) over arbitrary asynchronous point-to-point FIFO networks
(`PointToPoint.network P`):

1. **Consistent Cuts & Reachable Cut Configurations (`ConsistentCut`, `consistentCut_reordering_reachable`)**:
   - A cut `C : Fin ex.acts.length → Bool` is **consistent** if it is downward-closed under
     happened-before `HB G ex.acts`.
   - Every consistent cut `C` of a finite execution `ex : FinExec P` (without assuming process
     determinism) admits a causally equivalent reordered execution `ex' : FinExec P` placing all
     `C`-events first (in original order) and all `¬ C`-events second (in original order), with
     identical initial/final configurations and per-node local traces.
   - Its intermediate configuration `s* = ex'.states ⟨kCut, _⟩` is reachable from `ex.states 0`,
     reaches `ex.states final`, matches every node's local state at any cut boundary separating
     `u`'s `C`-events from `¬ C`-events, and satisfies the FIFO channel cut equation
     `edgeSends e pre = edgeRecvs e pre ++ s* (.inr e)`.
2. **Chandy–Lamport IOA Transformer (`clProcess`, `clEndpoints`, `clNetwork`)**:
   - Wraps any asynchronous point-to-point FIFO network `P` with `.marker` messages and `.snapInit`
     triggers, enforcing the Chandy–Lamport FIFO rule that no post-snap base message is sent on
     an outgoing edge `e` before `.marker` is sent on `e`.
   - `chandyLamport_projects_to_base`: erasing marker and snapshot-init actions yields a valid
     execution `exB : FinExec P` of the underlying protocol.
   - `chandyLamport_preSnap_is_consistentCut`: the pre-snap base events form a `ConsistentCut`
     in `exB`.
   - `chandyLamport_recorded_eq_cut_config` (**Lynch Theorem 19.1 / Chandy–Lamport 1985**):
     when every node has snapped and every edge has received `.marker`, the recorded global
     snapshot `(snapState u, chanLog e)` equals the reachable cut configuration
     `exB'.states ⟨kCut, _⟩` of a causally equivalent reordered base execution `exB'`.
3. **Weak-Fairness Snapshot Termination (`chandyLamport_eventually_completes`)**:
   - On any finite strongly connected directed graph `G`, under per-edge marker-send fairness and
     FIFO delivery fairness, once any node initiates a snapshot, all nodes eventually snap and all
     edges eventually receive `.marker`.
-/

namespace DistributedAlgorithms.GlobalSnapshots.ChandyLamport

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.LogicalTime.LamportClocks

/-! ## §1. Consistent Cuts and Reachable Cut Configurations -/

section ConsistentCuts

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- A cut `C : Fin acts.length → Bool` is **consistent** if it is downward-closed under the
happened-before relation `HB G acts`. -/
def ConsistentCut (G : Topology Node Edge)
    (acts : List (Action Node Edge M Input Output Local))
    (C : Fin acts.length → Bool) : Prop :=
  ∀ i j : Fin acts.length, HB G acts i j → C j = true → C i = true

/-- FIFO channel invariant at any prefix step `k`: the messages sent on edge `e` in `ex.acts.take k`
equal the messages received on `e` in `ex.acts.take k` concatenated with the current wire contents
`ex.wireAt k e`. -/
theorem fifo_cut_equation {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (e : Edge) (k : Fin (ex.acts.length + 1)) :
    edgeSends e (ex.acts.take k.1) =
      edgeRecvs e (ex.acts.take k.1) ++ ex.wireAt k e :=
  (ex.fifo_balance e k).symm

private lemma mem_take_finRange {n m : Nat} {p : Fin n} :
    p ∈ (List.finRange n).take m ↔ p.1 < m := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, hEq⟩
    have hi' : i < min m n := by simpa [List.length_take, List.length_finRange] using hi
    have hV : i = p.1 := by
      have h1 := congrArg Fin.val hEq
      simpa [List.getElem_take, List.getElem_finRange] using h1
    omega
  · intro hlt
    refine ⟨p.1, by rw [List.length_take, List.length_finRange]; omega, ?_⟩
    rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl

/-- Helper: count of actions in `acts.take t` owned by `u`. -/
private def nodeActCount (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) (t : Nat) : Nat :=
  (nodeActs G u (acts.take t)).length

omit [DecidableEq Edge] in
private lemma nodeActCount_zero (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) :
    nodeActCount G u acts 0 = 0 := by
  simp [nodeActCount, nodeActs]

omit [DecidableEq Edge] in
private lemma nodeActCount_succ (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) {t : Nat} (ht : t < acts.length) :
    nodeActCount G u acts (t + 1) =
      nodeActCount G u acts t + if owner G acts[t] = u then 1 else 0 := by
  unfold nodeActCount nodeActs
  rw [List.take_succ_eq_append_getElem ht, List.filter_append, List.length_append]
  by_cases h : owner G acts[t] = u <;> simp [h]

omit [DecidableEq Edge] in
private lemma nodeActCount_le_total (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) (t : Nat) :
    nodeActCount G u acts t ≤ (nodeActs G u acts).length := by
  unfold nodeActCount nodeActs
  exact ((List.take_sublist t acts).filter _).length_le

omit [DecidableEq Edge] in
private lemma nodeActCount_mono (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) {a b : Nat} (hab : a ≤ b) :
    nodeActCount G u acts a ≤ nodeActCount G u acts b := by
  unfold nodeActCount nodeActs
  have hSub : (acts.take a).Sublist (acts.take b) := by
    have hEq : acts.take a = (acts.take b).take a := by
      rw [List.take_take, Nat.min_eq_left hab]
    rw [hEq]
    exact List.take_sublist a (acts.take b)
  exact (hSub.filter _).length_le

/-- If two steps `t1 ≤ t2` in `ex` have the same `nodeActCount` at node `u`, then `u`'s local
state did not change between `t1` and `t2`. -/
private lemma nodeAt_eq_of_same_count {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (u : Node) {t1 t2 : Fin (ex.acts.length + 1)}
    (hLe : t1.1 ≤ t2.1)
    (hCnt : nodeActCount G u ex.acts t1.1 = nodeActCount G u ex.acts t2.1) :
    ex.nodeAt t1 u = ex.nodeAt t2 u := by
  rcases t1 with ⟨a, ha⟩
  rcases t2 with ⟨b, hb⟩
  dsimp only at hLe hCnt
  induction b with
  | zero =>
    have : a = 0 := Nat.le_zero.mp hLe
    subst this; rfl
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
    · rfl
    · have haLe : a ≤ m := Nat.lt_succ_iff.mp hLt
      have hm : m < ex.acts.length := Nat.lt_of_succ_lt_succ hb
      have hStepCnt := nodeActCount_succ G u ex.acts hm
      have hMono := nodeActCount_mono G u ex.acts haLe
      have hNotOwn : owner G ex.acts[m] ≠ u := by
        intro hOwn
        simp only [hOwn, ↓reduceIte] at hStepCnt
        omega
      have hEqM : nodeActCount G u ex.acts a = nodeActCount G u ex.acts m := by
        simp only [hNotOwn, ↓reduceIte] at hStepCnt; omega
      have hPrev := ih (Nat.lt_succ_of_lt hm) haLe hEqM
      have hStep := ex.node_step_at ⟨m, hm⟩ u; dsimp only at hStep
      simp only [hNotOwn, ↓reduceIte] at hStep
      exact hPrev.trans hStep.symm

/-- Position in `ex.acts` right after the `r`-th action of node `u` (or `0` when `r = 0`). -/
private def nthNodePos (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) (r : Nat) : Nat :=
  if r = 0 then 0
  else
    match ((List.finRange acts.length).filter (fun i => decide (owner G acts[i.1] = u)))[r - 1]? with
    | some idx => idx.1 + 1
    | none => acts.length

omit [DecidableEq Edge] in
private lemma nthNodePos_le (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) (r : Nat) :
    nthNodePos G u acts r ≤ acts.length := by
  unfold nthNodePos
  split
  · exact Nat.zero_le _
  · split
    · rename_i idx _
      exact Nat.succ_le_of_lt idx.2
    · exact le_rfl

omit [DecidableEq Edge] in
private lemma filter_finRange_length_eq_nodeActs (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) :
    ((List.finRange acts.length).filter (fun i => decide (owner G acts[i.1] = u))).length =
      (nodeActs G u acts).length := by
  have hActsFin : acts = (List.finRange acts.length).map (fun i => acts[i.1]) := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  unfold nodeActs
  conv_rhs => rw [hActsFin]
  rw [List.filter_map, List.length_map]
  rfl

omit [DecidableEq Edge] in
private lemma nodeActCount_eq_filter_finRange (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) (t : Nat) :
    nodeActCount G u acts t =
      (((List.finRange acts.length).take t).filter (fun i => decide (owner G acts[i.1] = u))).length := by
  have hActsFin : acts = (List.finRange acts.length).map (fun i => acts[i.1]) := by
    apply List.ext_getElem
    · simp
    · intro i _ _; simp
  unfold nodeActCount nodeActs
  have hTake : acts.take t = ((List.finRange acts.length).take t).map (fun i => acts[i.1]) := by
    rw [List.map_take, ← hActsFin]
  rw [hTake, List.filter_map, List.length_map]
  rfl

omit [DecidableEq Edge] in
private lemma nthNodePos_count (G : Topology Node Edge) (u : Node)
    (acts : List (Action Node Edge M Input Output Local)) {r : Nat}
    (hr : r ≤ (nodeActs G u acts).length) :
    nodeActCount G u acts (nthNodePos G u acts r) = r := by
  cases r with
  | zero => simp [nthNodePos, nodeActCount_zero]
  | succ m =>
    have hLen : m < ((List.finRange acts.length).filter (fun i => decide (owner G acts[i.1] = u))).length := by
      rw [filter_finRange_length_eq_nodeActs]; omega
    let L := (List.finRange acts.length).filter (fun i => decide (owner G acts[i.1] = u))
    have hGet : L[m]? = some L[m] := List.getElem?_eq_getElem hLen
    have hPos : nthNodePos G u acts (m + 1) = (L[m]).1 + 1 := by
      unfold nthNodePos
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      change (match L[m]? with | some idx => idx.1 + 1 | none => acts.length) = (L[m]).1 + 1
      rw [hGet]
    rw [hPos, nodeActCount_eq_filter_finRange]
    have hFinPw : (List.finRange acts.length).Pairwise (fun a b : Fin acts.length => a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
    have hLPw : L.Pairwise (fun a b : Fin acts.length => a.1 < b.1) := hFinPw.filter _
    have hMemTake : ∀ (k : Nat) (p : Fin acts.length),
        p ∈ (List.finRange acts.length).take k ↔ p.1 < k := by
      intro k p
      rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, hEq⟩
        rw [List.length_take, List.length_finRange] at hi
        rw [List.getElem_take, List.getElem_finRange] at hEq
        have hVal : i = p.1 := congrArg Fin.val hEq
        omega
      · intro hlt
        refine ⟨p.1, ?_, ?_⟩
        · rw [List.length_take, List.length_finRange]; omega
        · rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
    let A := ((List.finRange acts.length).take ((L[m]).1 + 1)).filter
      (fun i => decide (owner G acts[i.1] = u))
    let B := L.take (m + 1)
    have hPwA : A.Pairwise (fun a b : Fin acts.length => a.1 < b.1) :=
      (hFinPw.sublist (List.take_sublist _ _)).filter _
    have hPwB : B.Pairwise (fun a b : Fin acts.length => a.1 < b.1) :=
      hLPw.sublist (List.take_sublist _ _)
    have hNodupA : A.Nodup := hPwA.imp (fun h => Fin.ne_of_lt h)
    have hNodupB : B.Nodup := hPwB.imp (fun h => Fin.ne_of_lt h)
    have hPerm : A.Perm B := by
      rw [List.perm_ext_iff_of_nodup hNodupA hNodupB]
      intro q
      constructor
      · intro hq
        simp only [A, List.mem_filter, hMemTake, decide_eq_true_eq] at hq
        have hqL : q ∈ L := by simp [L, hq.2]
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqL
        have hjLe : j ≤ m := by
          by_contra hGt
          have hLt : m < j := Nat.lt_of_not_le hGt
          have hValLt : (L[m]).1 < (L[j]).1 := (List.pairwise_iff_getElem.mp hLPw) m j hLen hj hLt
          omega
        exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      · intro hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [List.length_take] at hj
        have hjL : j < L.length := by omega
        have hGetJ : B[j] = L[j] := List.getElem_take
        rw [hGetJ]
        have hOwnJ : owner G acts[(L[j]).1] = u := by
          have hMem : L[j] ∈ L := List.getElem_mem hjL
          simp only [L, List.mem_filter, decide_eq_true_eq] at hMem
          exact hMem.2
        have hValLe : (L[j]).1 ≤ (L[m]).1 := by
          rcases Nat.lt_or_eq_of_le (show j ≤ m by omega) with hlt | rfl
          · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hLPw) j m hjL hLen hlt)
          · exact le_rfl
        simp only [A, List.mem_filter, hMemTake, decide_eq_true_eq]
        exact ⟨by omega, hOwnJ⟩
    have hEqAB : A = B :=
      hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwA hPwB
    change A.length = m + 1
    rw [hEqAB, List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hLen)]

/-- **Consistent-Cut Reachable Reordering Theorem (Lynch §19.1)**:
Given any finite execution `ex : FinExec P` (without assuming process determinism) and any
consistent cut `C : Fin ex.acts.length → Bool`, there exists a causally equivalent reordered
execution `ex' : FinExec P` such that:
1. `ex'` has the same length, initial state, final state, and per-node local histories as `ex`;
2. its prefix of length `kCut = #{i | C i = true}` is the exact `C`-filtered subsequence of `ex.acts`;
3. at step `kCut`, every node `u`'s state `ex'.nodeAt ⟨kCut, _⟩ u` equals `ex.nodeAt t u` for every
   cut boundary step `t` in `ex` that separates `u`'s `C`-actions from `u`'s `¬ C`-actions;
4. at step `kCut`, every FIFO wire `e` satisfies `edgeSends e pre = edgeRecvs e pre ++ ex'.wireAt ⟨kCut, _⟩ e`. -/
theorem consistentCut_reordering_reachable
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (C : Fin ex.acts.length → Bool)
    (hCut : ConsistentCut G ex.acts C) :
    let preIdx := (List.finRange ex.acts.length).filter (fun i => C i)
    let postIdx := (List.finRange ex.acts.length).filter (fun i => !C i)
    let preActs := preIdx.map (fun i => ex.acts[i.1])
    let postActs := postIdx.map (fun i => ex.acts[i.1])
    ∃ ex' : FinExec P,
      ex'.acts = preActs ++ postActs ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ =
        ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      (∃ (hkCut : preActs.length ≤ ex'.acts.length),
        (∀ (u : Node) (t : Fin (ex.acts.length + 1)),
          (∀ i : Fin ex.acts.length, owner G ex.acts[i.1] = u → (C i = true ↔ i.1 < t.1)) →
          ex'.nodeAt ⟨preActs.length, Nat.lt_succ_of_le hkCut⟩ u = ex.nodeAt t u) ∧
        (∀ e : Edge,
          edgeSends e preActs =
            edgeRecvs e preActs ++ ex'.wireAt ⟨preActs.length, Nat.lt_succ_of_le hkCut⟩ e)) := by
  intro preIdx postIdx preActs postActs
  let key : Fin ex.acts.length → Lex (Bool × Nat) := fun i => toLex (!C i, i.1)
  have hKeyLT : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → key i < key j := by
    intro i j hHB
    have hLt : i.1 < j.1 := hb_lt hHB
    dsimp only [key]
    rw [Prod.Lex.lt_iff]
    by_cases hCj : C j = true
    · have hCi : C i = true := hCut i j hHB hCj
      right; exact ⟨by simp [hCi, hCj], hLt⟩
    · have hCjF : C j = false := Bool.eq_false_iff.mpr hCj
      by_cases hCi : C i = true
      · left; simp [hCi, hCjF]
      · have hCiF : C i = false := Bool.eq_false_iff.mpr hCi
        right; exact ⟨by simp [hCiF, hCjF], hLt⟩
  let σ : Equiv.Perm (Fin ex.acts.length) := Tuple.sort key
  have hKeyInj : Function.Injective key := by
    intro i j hEq
    have h2 : i.1 = j.1 := congrArg (fun x => (ofLex x).2) hEq
    exact Fin.ext h2
  have hStrict : StrictMono (key ∘ σ) :=
    (Tuple.monotone_sort key).strictMono_of_injective (hKeyInj.comp σ.injective)
  have hIdxEq : (List.finRange ex.acts.length).map σ = preIdx ++ postIdx := by
    have hPwL : ((List.finRange ex.acts.length).map σ).Pairwise (fun a b => key a < key b) := by
      rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_finRange]
      exact hStrict (show (⟨i, by simpa using hi⟩ : Fin ex.acts.length) < ⟨j, by simpa using hj⟩ from hij)
    have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
    have hPwPre : preIdx.Pairwise (fun a b => key a < key b) := by
      refine (hFinPw.filter _).imp_of_mem ?_
      intro a b ha hb hab
      simp only [List.mem_filter] at ha hb
      dsimp only [key]; rw [Prod.Lex.lt_iff]; right; exact ⟨by simp [ha.2, hb.2], hab⟩
    have hPwPost : postIdx.Pairwise (fun a b => key a < key b) := by
      refine (hFinPw.filter _).imp_of_mem ?_
      intro a b ha hb hab
      simp only [List.mem_filter, Bool.not_eq_true'] at ha hb
      dsimp only [key]; rw [Prod.Lex.lt_iff]; right; exact ⟨by simp [ha.2, hb.2], hab⟩
    have hPwR : (preIdx ++ postIdx).Pairwise (fun a b => key a < key b) := by
      rw [List.pairwise_append]
      refine ⟨hPwPre, hPwPost, ?_⟩
      intro a ha b hb
      simp only [preIdx, postIdx, List.mem_filter, Bool.not_eq_true'] at ha hb
      dsimp only [key]; rw [Prod.Lex.lt_iff]; left; simp [ha.2, hb.2]
    have hNodupL : ((List.finRange ex.acts.length).map σ).Nodup :=
      hPwL.imp (fun h hEq => by subst hEq; exact lt_irrefl _ h)
    have hNodupR : (preIdx ++ postIdx).Nodup :=
      hPwR.imp (fun h hEq => by subst hEq; exact lt_irrefl _ h)
    have hPerm : ((List.finRange ex.acts.length).map σ).Perm (preIdx ++ postIdx) := by
      rw [List.perm_ext_iff_of_nodup hNodupL hNodupR]
      intro q
      constructor
      · intro _
        rw [List.mem_append]
        cases hCq : C q
        · right; simp [postIdx, hCq]
        · left; simp [preIdx, hCq]
      · intro _
        exact List.mem_map.mpr ⟨σ.symm q, List.mem_finRange _, σ.apply_symm_apply q⟩
    exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwL hPwR
  have hActsEq : reorderActs ex.acts σ.symm = preActs ++ postActs := by
    unfold reorderActs
    rw [List.ofFn_eq_map]
    have hMap : (List.finRange ex.acts.length).map (fun k => ex.acts[(σ.symm.symm k).1]) =
        ((List.finRange ex.acts.length).map σ).map (fun i => ex.acts[i.1]) := by
      rw [List.map_map]; rfl
    rw [hMap, hIdxEq, List.map_append]
  have hResp : RespectsHB G ex.acts σ.symm := by
    intro i j hHB
    have hLt := hKeyLT i j hHB
    by_contra hNotLt
    have hLe : (σ.symm j).1 ≤ (σ.symm i).1 := Nat.le_of_not_lt hNotLt
    have hMono : key (σ (σ.symm j)) ≤ key (σ (σ.symm i)) := Tuple.monotone_sort key hLe
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hMono
    exact not_le.mpr hLt hMono
  obtain ⟨ex0, h0Acts, h0Init, h0Fin, h0Node⟩ := causal_reordering_valid_execution ex σ.symm hResp
  let acts' := preActs ++ postActs
  have hActs0Eq : ex0.acts = acts' := h0Acts.trans hActsEq
  have hLen0 : ex0.acts.length = acts'.length := congrArg List.length hActs0Eq
  have hNodeActsEq : ∀ u, nodeActs G u acts' = nodeActs G u ex.acts := by
    intro u; rw [← hActs0Eq]; exact h0Node u
  let states' : Fin (acts'.length + 1) →
      ((c : Component Node Edge) → LocalState State M c) :=
    fun t c =>
      match c with
      | .inl u => ex.nodeAt ⟨nthNodePos G u ex.acts (nodeActCount G u acts' t.1),
          Nat.lt_succ_of_le (nthNodePos_le G u ex.acts _)⟩ u
      | .inr e => ex0.wireAt ⟨t.1, by omega⟩ e
  have hInit' : states' 0 = ex.states 0 := by
    funext c
    cases c with
    | inl u =>
      rfl
    | inr e =>
      exact congrFun h0Init (.inr e)
  have hFinal' : states' ⟨acts'.length, Nat.lt_succ_self _⟩ =
      ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ := by
    funext c
    cases c with
    | inl u =>
      simp only [states']
      have hFull : nodeActCount G u acts' acts'.length = (nodeActs G u ex.acts).length := by
        unfold nodeActCount
        rw [List.take_length, hNodeActsEq u]
      have hCntEq : nodeActCount G u ex.acts (nthNodePos G u ex.acts (nodeActCount G u acts' acts'.length)) =
          nodeActCount G u ex.acts ex.acts.length := by
        rw [hFull, nthNodePos_count G u ex.acts le_rfl]
        unfold nodeActCount; rw [List.take_length]
      exact nodeAt_eq_of_same_count ex u (nthNodePos_le G u ex.acts _) hCntEq
    | inr e =>
      have hF := congrFun h0Fin (.inr e)
      change ex0.wireAt ⟨acts'.length, _⟩ e = ex.wireAt ⟨ex.acts.length, _⟩ e
      have hEq : ex0.wireAt ⟨acts'.length, by omega⟩ e =
          ex0.wireAt ⟨ex0.acts.length, Nat.lt_succ_self _⟩ e := by
        congr 1; exact Fin.ext hLen0.symm
      exact hEq.trans hF
  have hSteps' : ∀ k : Fin acts'.length,
      (PointToPoint.network P).step
        (states' ⟨k.1, Nat.lt_succ_of_lt k.2⟩)
        acts'[k.1]
        (states' ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
    intro k
    have hk0 : k.1 < ex0.acts.length := by omega
    have hAct0 : ex0.acts[k.1]'hk0 = acts'[k.1] := by
      have h1 : ex0.acts[k.1]? = acts'[k.1]? := congrArg (fun l => l[k.1]?) hActs0Eq
      rw [List.getElem?_eq_getElem hk0, List.getElem?_eq_getElem k.2] at h1
      exact Option.some.inj h1
    have hWire0 := ex0.step ⟨k.1, hk0⟩
    refine ⟨?_, ?_⟩
    · have hSig := hWire0.1
      rwa [hAct0] at hSig
    · intro c
      cases c with
      | inr e =>
        have hC := hWire0.2 (.inr e)
        rw [hAct0] at hC
        exact hC
      | inl u =>
        have hCntStep := nodeActCount_succ G u acts' k.2
        have hPartIff := FinExec.owner_eq_iff_role_ne_absent P u acts'[k.1]
        by_cases hOwn : owner G acts'[k.1] = u
        · have hPart : (family P (.inl u)).role acts'[k.1] ≠ .absent := hPartIff.mpr hOwn
          simp only [Participates, hPart, ↓reduceIte]
          let r := nodeActCount G u acts' k.1
          have hCntSucc : nodeActCount G u acts' (k.1 + 1) = r + 1 := by
            rw [hCntStep]; simp [hOwn, r]
          have hrLt : r < (nodeActs G u ex.acts).length := by
            have := nodeActCount_le_total G u acts' (k.1 + 1)
            rw [hNodeActsEq u, hCntSucc] at this; omega
          let L := (List.finRange ex.acts.length).filter (fun i => decide (owner G ex.acts[i.1] = u))
          have hLLen : L.length = (nodeActs G u ex.acts).length :=
            filter_finRange_length_eq_nodeActs G u ex.acts
          have hrL : r < L.length := hLLen ▸ hrLt
          let idx : Fin ex.acts.length := L[r]
          have hIdxPos : nthNodePos G u ex.acts (r + 1) = idx.1 + 1 := by
            unfold nthNodePos
            simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
            rw [List.getElem?_eq_getElem hrL]
          have hPrevCount : nodeActCount G u ex.acts (nthNodePos G u ex.acts r) = r :=
            nthNodePos_count G u ex.acts (Nat.le_of_lt hrLt)
          have hIdxOwn : owner G ex.acts[idx.1] = u := by
            have hMem : idx ∈ L := List.getElem_mem hrL
            simp only [L, List.mem_filter, decide_eq_true_eq] at hMem; exact hMem.2
          have hIdxCount : nodeActCount G u ex.acts idx.1 = r := by
            have hS := nodeActCount_succ G u ex.acts idx.2
            simp only [hIdxOwn, ↓reduceIte] at hS
            have hSucc := nthNodePos_count G u ex.acts (Nat.succ_le_of_lt hrLt)
            rw [hIdxPos] at hSucc
            omega
          have hPosLeIdx : nthNodePos G u ex.acts r ≤ idx.1 := by
            cases hR : r with
            | zero => simp [nthNodePos]
            | succ m =>
              have hm1L : m + 1 < L.length := hR ▸ hrL
              have hmL : m < L.length := Nat.lt_trans (Nat.lt_succ_self m) hm1L
              have hPosM : nthNodePos G u ex.acts (m + 1) = (L[m]).1 + 1 := by
                unfold nthNodePos
                simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
                rw [List.getElem?_eq_getElem hmL]
              have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
                rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
              have hLPw : L.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hFinPw.filter _
              have hLt : (L[m]).1 < (L[m + 1]).1 :=
                (List.pairwise_iff_getElem.mp hLPw) m (m + 1) hmL hm1L (Nat.lt_succ_self m)
              have hIdxEq : idx = L[m + 1] := by dsimp only [idx]; congr 1
              rw [hPosM, hIdxEq]; exact Nat.succ_le_of_lt hLt
          have hStateEqPre : ex.nodeAt ⟨nthNodePos G u ex.acts r, Nat.lt_succ_of_le (nthNodePos_le G u ex.acts r)⟩ u =
              ex.nodeAt ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ u :=
            nodeAt_eq_of_same_count ex u hPosLeIdx (hPrevCount.trans hIdxCount.symm)
          have hActEq : acts'[k.1] = ex.acts[idx.1] := by
            have hNodeActs_k : (nodeActs G u acts')[r]'(by rw [hNodeActsEq u]; exact hrLt) = acts'[k.1] := by
              have hSplit : acts' = acts'.take k.1 ++ [acts'[k.1]] ++ acts'.drop (k.1 + 1) := by
                rw [← List.take_succ_eq_append_getElem k.2, List.take_append_drop]
              have hFilt : nodeActs G u acts' =
                  nodeActs G u (acts'.take k.1) ++ [acts'[k.1]] ++ nodeActs G u (acts'.drop (k.1 + 1)) := by
                unfold nodeActs
                conv_lhs => rw [hSplit]
                rw [List.filter_append, List.filter_append]
                simp [hOwn]
              have hLenPre : (nodeActs G u (acts'.take k.1)).length = r := rfl
              have h1 : (nodeActs G u acts')[r]'(by rw [hNodeActsEq u]; exact hrLt) =
                  (nodeActs G u (acts'.take k.1) ++ ([acts'[k.1]] ++ nodeActs G u (acts'.drop (k.1 + 1))))[r]'(by
                    rw [← List.append_assoc, ← hFilt, hNodeActsEq u]; exact hrLt) := by
                congr 1; rw [hFilt, List.append_assoc]
              rw [h1, List.getElem_append_right (by omega)]
              simp [hLenPre]
            have hNodeActs_ex : (nodeActs G u ex.acts)[r]'hrLt = ex.acts[idx.1] := by
              have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
                apply List.ext_getElem <;> simp
              have hMapL : nodeActs G u ex.acts = L.map (fun i => ex.acts[i.1]) := by
                unfold nodeActs
                conv_lhs => rw [hActsFin]
                rw [List.filter_map]; rfl
              have h1 : (nodeActs G u ex.acts)[r]'hrLt =
                  (L.map (fun i => ex.acts[i.1]))[r]'(by rw [← hMapL]; exact hrLt) := by
                congr 1
              rw [h1, List.getElem_map]
            rw [← hNodeActs_k, ← hNodeActs_ex]
            congr 1; exact hNodeActsEq u
          have hExStep := ex.node_step_at idx u
          simp only [hIdxOwn, ↓reduceIte] at hExStep
          rw [← hActEq] at hExStep
          have hPost : ex.nodeAt ⟨nthNodePos G u ex.acts (nodeActCount G u acts' (k.1 + 1)),
              Nat.lt_succ_of_le (nthNodePos_le G u ex.acts _)⟩ u =
              ex.nodeAt ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩ u := by
            congr 1; apply Fin.ext; dsimp only; rw [hCntSucc, hIdxPos]
          change (P.process u).step
            (ex.nodeAt ⟨nthNodePos G u ex.acts r, _⟩ u)
            acts'[k.1]
            (ex.nodeAt ⟨nthNodePos G u ex.acts (nodeActCount G u acts' (k.1 + 1)), _⟩ u)
          rw [hStateEqPre, hPost]
          exact hExStep
        · have hNotPart : (family P (.inl u)).role acts'[k.1] = .absent :=
            Classical.byContradiction fun hP => hOwn (hPartIff.mp hP)
          simp only [Participates, hNotPart, ↓reduceIte, states']
          have hCntEq : nodeActCount G u acts' (k.1 + 1) = nodeActCount G u acts' k.1 := by
            rw [hCntStep]; simp [hOwn]
          congr 1; exact Fin.ext (by rw [hCntEq])
  let ex' : FinExec P := ⟨acts', states', hInit'.symm ▸ ex.init, hSteps'⟩
  have hkCut : preActs.length ≤ ex'.acts.length := by
    change preActs.length ≤ (preActs ++ postActs).length
    rw [List.length_append]; omega
  refine ⟨ex', rfl, hInit', hFinal', hNodeActsEq, hkCut, ?_, ?_⟩
  · intro u t hBoundary
    have hPreTake : ex'.acts.take preActs.length = preActs := List.take_left
    have hCntPre : nodeActCount G u acts' preActs.length = nodeActCount G u ex.acts t.1 := by
      rw [nodeActCount_eq_filter_finRange G u ex.acts t.1]
      unfold nodeActCount nodeActs
      rw [show acts'.take preActs.length = preActs from List.take_left]
      dsimp only [preActs, preIdx]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
        rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
      have hMemTake : ∀ (p : Fin ex.acts.length),
          p ∈ (List.finRange ex.acts.length).take t.1 ↔ p.1 < t.1 := by
        intro p
        rw [List.mem_iff_getElem]
        constructor
        · rintro ⟨i, hi, hEq⟩
          rw [List.length_take, List.length_finRange] at hi
          rw [List.getElem_take, List.getElem_finRange] at hEq
          have hVal : i = p.1 := congrArg Fin.val hEq
          omega
        · intro hlt
          refine ⟨p.1, ?_, ?_⟩
          · rw [List.length_take, List.length_finRange]; omega
          · rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
      let L1 := (List.finRange ex.acts.length).filter
        (fun i => (fun a => decide (owner G a = u)) ex.acts[i.1] && C i)
      let L2 := ((List.finRange ex.acts.length).take t.1).filter
        (fun i => decide (owner G ex.acts[i.1] = u))
      have hPw1 : L1.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hFinPw.filter _
      have hPw2 : L2.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
        (hFinPw.sublist (List.take_sublist _ _)).filter _
      have hPerm : L1.Perm L2 := by
        rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
              (hPw2.imp fun h => Fin.ne_of_lt h)]
        intro q
        simp only [L1, L2, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true,
          decide_eq_true_eq, hMemTake]
        constructor
        · rintro ⟨hOwn, hCq⟩; exact ⟨(hBoundary q hOwn).mp hCq, hOwn⟩
        · rintro ⟨hqLt, hOwn⟩; exact ⟨hOwn, (hBoundary q hOwn).mpr hqLt⟩
      exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPw2
    change ex.nodeAt ⟨nthNodePos G u ex.acts (nodeActCount G u acts' preActs.length), _⟩ u = ex.nodeAt t u
    have hCntPos : nodeActCount G u ex.acts (nthNodePos G u ex.acts (nodeActCount G u acts' preActs.length)) =
        nodeActCount G u ex.acts t.1 := by
      rw [hCntPre]
      exact nthNodePos_count G u ex.acts (nodeActCount_le_total G u ex.acts t.1)
    have hPosLeT : nthNodePos G u ex.acts (nodeActCount G u acts' preActs.length) ≤ t.1 := by
      rw [hCntPre]
      cases hR : nodeActCount G u ex.acts t.1 with
      | zero => simp [nthNodePos]
      | succ m =>
        have hLt : m < (nodeActs G u ex.acts).length := by
          have := nodeActCount_le_total G u ex.acts t.1; omega
        let L := (List.finRange ex.acts.length).filter (fun i => decide (owner G ex.acts[i.1] = u))
        have hmL : m < L.length := by rw [filter_finRange_length_eq_nodeActs]; exact hLt
        have hPosM : nthNodePos G u ex.acts (m + 1) = (L[m]).1 + 1 := by
          unfold nthNodePos
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem hmL]
        rw [hPosM]
        by_contra hGt
        have htLe : t.1 ≤ (L[m]).1 := Nat.le_of_not_lt (by omega)
        have hMono := nodeActCount_mono G u ex.acts htLe
        have hOwnM : owner G ex.acts[(L[m]).1] = u := by
          have hMem : L[m] ∈ L := List.getElem_mem hmL
          simp only [L, List.mem_filter, decide_eq_true_eq] at hMem; exact hMem.2
        have hStepM := nodeActCount_succ G u ex.acts (L[m]).2
        simp only [hOwnM, ↓reduceIte] at hStepM
        have hSuccM := nthNodePos_count G u ex.acts (Nat.succ_le_of_lt hLt)
        rw [hPosM] at hSuccM
        omega
    exact nodeAt_eq_of_same_count ex u hPosLeT hCntPos
  · intro e
    have hEq := (ex'.fifo_balance e ⟨preActs.length, Nat.lt_succ_of_le hkCut⟩).symm
    have hPreTake : ex'.acts.take preActs.length = preActs := List.take_left
    rwa [hPreTake] at hEq

end ConsistentCuts

/-! ## §2. Chandy–Lamport Global Snapshot IOA Transformer -/

section ChandyLamportTransformer

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]

/-- Wire messages of the Chandy–Lamport snapshot transformer: either a base protocol message
or a snapshot `.marker`. -/
inductive CLMsg (M : Type) where
  | base (m : M)
  | marker
  deriving DecidableEq

/-- Local (internal) actions of the Chandy–Lamport snapshot transformer: either a base internal
action or local snapshot initiation `.snapInit`. -/
inductive CLLocal (Local : Type) where
  | base (l : Local)
  | snapInit
  deriving DecidableEq

/-- Per-node state wrapped by the Chandy–Lamport snapshot transformer. -/
structure CLState (Edge M S : Type) where
  base : S
  snapped : Bool
  snapState : Option S
  markerSent : Edge → Bool
  markerRecvd : Edge → Bool
  chanLog : Edge → List M

/-- Project a Chandy–Lamport action to an optional base action (`none` for `.snapInit` and
`.marker` sends/receives). -/
def clProjectAct : Action Node Edge (CLMsg M) Input Output (CLLocal Local) →
    Option (Action Node Edge M Input Output Local)
  | .send e (.base m) => some (.send e m)
  | .send _ .marker => none
  | .receive e (.base m) => some (.receive e m)
  | .receive _ .marker => none
  | .invoke v x => some (.invoke v x)
  | .respond v y => some (.respond v y)
  | .stop v => some (.stop v)
  | .internal v (.base l) => some (.internal v l)
  | .internal _ .snapInit => none

/-- Project a Chandy–Lamport wire queue to its base messages (dropping `.marker` tokens). -/
def clProjectWire (q : List (CLMsg M)) : List M :=
  q.filterMap fun msg => match msg with | .base m => some m | .marker => none

/-- Project a Chandy–Lamport global configuration to a base network configuration. -/
def clProjectConfig {State : Node → Type}
    (cfg : (c : Component Node Edge) → LocalState (fun v => CLState Edge M (State v)) (CLMsg M) c) :
    (c : Component Node Edge) → LocalState State M c
  | .inl u => (cfg (.inl u)).base
  | .inr e => clProjectWire (cfg (.inr e))

/-- Chandy–Lamport wrapped process automaton at node `u`. -/
def clProcess {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) (u : Node) :
    Automaton (CLState Edge M (State u)) (Action Node Edge (CLMsg M) Input Output (CLLocal Local)) where
  role a := PointToPoint.role G (.inl u) a
  initial s :=
    (P.process u).initial s.base ∧
    s.snapped = false ∧
    s.snapState = none ∧
    s.markerSent = (fun _ => false) ∧
    s.markerRecvd = (fun _ => false) ∧
    s.chanLog = (fun _ => [])
  initialized := by
    obtain ⟨b0, hb0⟩ := (P.process u).initialized
    exact ⟨⟨b0, false, none, fun _ => false, fun _ => false, fun _ => []⟩,
      hb0, rfl, rfl, rfl, rfl, rfl⟩
  step s a s' :=
    match a with
    | .send e (.base m) =>
      G.source e = u ∧
      (s.snapped = true → s.markerSent e = true) ∧
      (P.process u).step s.base (.send e m) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog = s.chanLog
    | .send e .marker =>
      G.source e = u ∧
      s.snapped = true ∧
      s.markerSent e = false ∧
      s' = { s with markerSent := Function.update s.markerSent e true }
    | .receive e (.base m) =>
      G.target e = u ∧
      (P.process u).step s.base (.receive e m) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog =
        if s.snapped = true ∧ s.markerRecvd e = false then
          Function.update s.chanLog e (s.chanLog e ++ [m])
        else s.chanLog
    | .receive e .marker =>
      G.target e = u ∧
      s' =
        if s.snapped = false then
          { s with
            snapped := true
            snapState := some s.base
            markerRecvd := Function.update s.markerRecvd e true }
        else
          { s with
            markerRecvd := Function.update s.markerRecvd e true }
    | .invoke v x =>
      v = u ∧
      (P.process u).step s.base (.invoke v x) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog = s.chanLog
    | .respond v y =>
      v = u ∧
      (P.process u).step s.base (.respond v y) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog = s.chanLog
    | .stop v =>
      v = u ∧
      (P.process u).step s.base (.stop v) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog = s.chanLog
    | .internal v (.base l) =>
      v = u ∧
      (P.process u).step s.base (.internal v l) s'.base ∧
      s'.snapped = s.snapped ∧
      s'.snapState = s.snapState ∧
      s'.markerSent = s.markerSent ∧
      s'.markerRecvd = s.markerRecvd ∧
      s'.chanLog = s.chanLog
    | .internal v .snapInit =>
      v = u ∧
      s.snapped = false ∧
      s' = { s with snapped := true, snapState := some s.base }
  step_labeled := by
    intro s a s' h
    cases a with
    | send e cm =>
      cases cm with
      | base _ => simp [role, PointToPoint.control, h.1]
      | marker => simp [role, PointToPoint.control, h.1]
    | receive e cm =>
      cases cm with
      | base _ => simp [role, PointToPoint.control, listener, h.1]
      | marker => simp [role, PointToPoint.control, listener, h.1]
    | invoke v x => simp [role, PointToPoint.control, listener, h.1]
    | respond v y => simp [role, PointToPoint.control, h.1]
    | stop v => simp [role, PointToPoint.control, listener, h.1]
    | internal v cl =>
      cases cl with
      | base _ => simp [role, PointToPoint.control, h.1]
      | snapInit => simp [role, PointToPoint.control, h.1]
  input_enabled := by
    intro s a hRole
    cases a with
    | send e _ =>
      by_cases hEq : G.source e = u <;> simp [role, PointToPoint.control, listener, hEq] at hRole
    | receive e cm =>
      have hTgt : G.target e = u := by
        simp [role, PointToPoint.control, listener] at hRole; exact hRole
      cases cm with
      | base m =>
        have hBaseRole : (P.process u).role (.receive e m) = .input := by
          rw [P.interface u]; simp [role, PointToPoint.control, listener, hTgt]
        obtain ⟨b', hb'⟩ := (P.process u).input_enabled s.base (.receive e m) hBaseRole
        exact ⟨{ s with
          base := b'
          chanLog := if s.snapped = true ∧ s.markerRecvd e = false then
            Function.update s.chanLog e (s.chanLog e ++ [m]) else s.chanLog },
          hTgt, hb', rfl, rfl, rfl, rfl, rfl⟩
      | marker =>
        exact ⟨if s.snapped = false then
            { s with snapped := true, snapState := some s.base,
                     markerRecvd := Function.update s.markerRecvd e true }
          else
            { s with markerRecvd := Function.update s.markerRecvd e true },
          hTgt, rfl⟩
    | invoke v x =>
      have hv : v = u := by
        simp [role, PointToPoint.control, listener] at hRole; exact hRole
      have hBaseRole : (P.process u).role (.invoke v x) = .input := by
        rw [P.interface u]; simp [role, PointToPoint.control, listener, hv]
      obtain ⟨b', hb'⟩ := (P.process u).input_enabled s.base (.invoke v x) hBaseRole
      exact ⟨{ s with base := b' }, hv, hb', rfl, rfl, rfl, rfl, rfl⟩
    | respond v y =>
      by_cases hEq : v = u <;> simp [role, PointToPoint.control, listener, hEq] at hRole
    | stop v =>
      have hv : v = u := by
        simp [role, PointToPoint.control, listener] at hRole; exact hRole
      have hBaseRole : (P.process u).role (.stop v) = .input := by
        rw [P.interface u]; simp [role, PointToPoint.control, listener, hv]
      obtain ⟨b', hb'⟩ := (P.process u).input_enabled s.base (.stop v) hBaseRole
      exact ⟨{ s with base := b' }, hv, hb', rfl, rfl, rfl, rfl, rfl⟩
    | internal v _ =>
      by_cases hEq : v = u <;> simp [role, PointToPoint.control, listener, hEq] at hRole

/-- Chandy–Lamport wrapped `Endpoints` over any base `Endpoints P`. -/
def clEndpoints {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) :
    Endpoints G (fun u => CLState Edge M (State u)) (CLMsg M) Input Output (CLLocal Local) where
  process := clProcess P
  interface _ _ := rfl

/-- Chandy–Lamport wrapped asynchronous FIFO network automaton. -/
noncomputable def clNetwork {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) :=
  PointToPoint.network (clEndpoints P)

/-! ### Projection to Base Network -/

omit [DecidableEq Node] [DecidableEq Edge] in
private lemma clProjectAct_owner {G : Topology Node Edge}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    {b : Action Node Edge M Input Output Local}
    (h : clProjectAct a = some b) :
    owner G b = owner G a := by
  cases a with
  | send e cm => cases cm <;> simp [clProjectAct] at h; subst h; rfl
  | receive e cm => cases cm <;> simp [clProjectAct] at h; subst h; rfl
  | invoke v x => simp [clProjectAct] at h; subst h; rfl
  | respond v y => simp [clProjectAct] at h; subst h; rfl
  | stop v => simp [clProjectAct] at h; subst h; rfl
  | internal v cl => cases cl <;> simp [clProjectAct] at h; subst h; rfl

/-- Single-step projection: a Chandy–Lamport step either projects to a valid base network step
(when `clProjectAct a = some b`) or leaves `clProjectConfig` unchanged (when `clProjectAct a = none`). -/
private lemma network_familyRole_ne_absent {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) (a : Action Node Edge M Input Output Local) :
    familyRole (family P) a ≠ .absent := by
  classical
  unfold familyRole
  split
  · simp
  · split
    · simp
    · split
      · simp
      · rename_i h1 h2 h3
        exfalso
        cases a with
        | send e m => exact h1 ⟨.inl (G.source e), by rw [family_role]; simp [role, PointToPoint.control]⟩
        | receive e m => exact h1 ⟨.inr e, by rw [family_role]; simp [role, PointToPoint.control]⟩
        | invoke v x => exact h3 ⟨.inl v, by rw [family_role]; simp [role, PointToPoint.control, listener]⟩
        | respond v y => exact h1 ⟨.inl v, by rw [family_role]; simp [role, PointToPoint.control]⟩
        | stop v => exact h3 ⟨.inl v, by rw [family_role]; simp [role, PointToPoint.control, listener]⟩
        | internal v l => exact h2 ⟨.inl v, by rw [family_role]; simp [role, PointToPoint.control]⟩

private lemma cl_step_projects {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    {s s' : (c : Component Node Edge) → LocalState (fun v => CLState Edge M (State v)) (CLMsg M) c}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clNetwork P).step s a s') :
    match clProjectAct a with
    | some b => (PointToPoint.network P).step (clProjectConfig s) b (clProjectConfig s')
    | none => clProjectConfig s' = clProjectConfig s := by
  have hComp := hStep.2
  cases a with
  | send e cm =>
    cases cm with
    | base m =>
      simp only [clProjectAct]
      refine ⟨?_, ?_⟩
      · exact network_familyRole_ne_absent P (.send e m)
      · intro c
        have hc := hComp c
        cases c with
        | inl u =>
          have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.send e (.base m))
          have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.send e m)
          by_cases hSrc : G.source e = u
          · have h1 : (family (clEndpoints P) (.inl u)).role (.send e (.base m)) ≠ .absent := hP1.mpr hSrc
            have h2 : (family P (.inl u)).role (.send e m) ≠ .absent := hP2.mpr hSrc
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact hc.2.2.1
          · have h1 : (family (clEndpoints P) (.inl u)).role (.send e (.base m)) = .absent :=
              Classical.byContradiction fun h => hSrc (hP1.mp h)
            have h2 : (family P (.inl u)).role (.send e m) = .absent :=
              Classical.byContradiction fun h => hSrc (hP2.mp h)
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact congrArg CLState.base hc
        | inr e' =>
          by_cases he : e' = e
          · subst he
            have h1 : (family (clEndpoints P) (.inr e')).role (.send e' (.base m)) ≠ .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener]
            have h2 : (family P (.inr e')).role (.send e' m) ≠ .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener]
            let q : List (CLMsg M) := s (.inr e')
            let q' : List (CLMsg M) := s' (.inr e')
            have hcEq : q' = q ++ [CLMsg.base m] := by
              simpa [q, q', Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hc
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel, clProjectConfig, ↓reduceIte]
            exact ⟨(.send, m), rfl, by change clProjectWire q' = clProjectWire q ++ [m]; rw [hcEq, clProjectWire, List.filterMap_append]; rfl⟩
          · have h1 : (family (clEndpoints P) (.inr e')).role (.send e (.base m))  = .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
            have h2 : (family P (.inr e')).role (.send e m) = .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact congrArg clProjectWire hc
    | marker =>
      simp only [clProjectAct]
      funext c
      have hc := hComp c
      cases c with
      | inl u =>
        have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.send e .marker)
        by_cases hSrc : G.source e = u
        · have h1 : (family (clEndpoints P) (.inl u)).role (.send e .marker) ≠ .absent := hP1.mpr hSrc
          simp only [Participates, h1, ↓reduceIte] at hc; simp only [family, clEndpoints, clProcess] at hc
          simp only [clProjectConfig]; rw [hc.2.2.2]
        · have h1 : (family (clEndpoints P) (.inl u)).role (.send e .marker)  = .absent :=
            Classical.byContradiction fun h => hSrc (hP1.mp h)
          simp only [Participates, h1, ↓reduceIte] at hc
          exact congrArg CLState.base hc
      | inr e' =>
        by_cases he : e' = e
        · subst he
          have h1 : (family (clEndpoints P) (.inr e')).role (.send e' .marker) ≠ .absent := by
            rw [family_role]; simp [role, PointToPoint.control, listener]
          let q : List (CLMsg M) := s (.inr e')
          let q' : List (CLMsg M) := s' (.inr e')
          have hcEq : q' = q ++ [CLMsg.marker] := by
            simpa [q, q', Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hc
          change clProjectWire q' = clProjectWire q
          rw [hcEq, clProjectWire, List.filterMap_append]; simp [clProjectWire]
        · have h1 : (family (clEndpoints P) (.inr e')).role (.send e .marker)  = .absent := by
            rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
          simp only [Participates, h1, ↓reduceIte] at hc
          exact congrArg clProjectWire hc
  | receive e cm =>
    cases cm with
    | base m =>
      simp only [clProjectAct]
      refine ⟨?_, ?_⟩
      · exact network_familyRole_ne_absent P (.receive e m)
      · intro c
        have hc := hComp c
        cases c with
        | inl u =>
          have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.receive e (.base m))
          have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.receive e m)
          by_cases hTgt : G.target e = u
          · have h1 : (family (clEndpoints P) (.inl u)).role (.receive e (.base m)) ≠ .absent := hP1.mpr hTgt
            have h2 : (family P (.inl u)).role (.receive e m) ≠ .absent := hP2.mpr hTgt
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact hc.2.1
          · have h1 : (family (clEndpoints P) (.inl u)).role (.receive e (.base m))  = .absent :=
              Classical.byContradiction fun h => hTgt (hP1.mp h)
            have h2 : (family P (.inl u)).role (.receive e m) = .absent :=
              Classical.byContradiction fun h => hTgt (hP2.mp h)
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact congrArg CLState.base hc
        | inr e' =>
          by_cases he : e' = e
          · subst he
            let q : List (CLMsg M) := s (.inr e')
            let q' : List (CLMsg M) := s' (.inr e')
            have hcEq : q = CLMsg.base m :: q' := by
              simpa [q, q', Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hc
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel, clProjectConfig, ↓reduceIte]
            exact ⟨(.receive, m), rfl, by simp [clProjectWire, show s (.inr e') = q from rfl, show s' (.inr e') = q' from rfl, hcEq]⟩
          · have h1 : (family (clEndpoints P) (.inr e')).role (.receive e (.base m))  = .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
            have h2 : (family P (.inr e')).role (.receive e m) = .absent := by
              rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
            simp only [Participates, h1, ↓reduceIte] at hc
            simp only [Participates, h2, ↓reduceIte, clProjectConfig]
            exact congrArg clProjectWire hc
    | marker =>
      simp only [clProjectAct]
      funext c
      have hc := hComp c
      cases c with
      | inl u =>
        have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.receive e .marker)
        by_cases hTgt : G.target e = u
        · have h1 : (family (clEndpoints P) (.inl u)).role (.receive e .marker) ≠ .absent := hP1.mpr hTgt
          simp only [Participates, h1, ↓reduceIte] at hc; simp only [family, clEndpoints, clProcess] at hc
          simp only [clProjectConfig]; rw [hc.2]; split_ifs <;> rfl
        · have h1 : (family (clEndpoints P) (.inl u)).role (.receive e .marker)  = .absent :=
            Classical.byContradiction fun h => hTgt (hP1.mp h)
          simp only [Participates, h1, ↓reduceIte] at hc
          exact congrArg CLState.base hc
      | inr e' =>
        by_cases he : e' = e
        · subst he
          let q : List (CLMsg M) := s (.inr e')
          let q' : List (CLMsg M) := s' (.inr e')
          have hcEq : q = CLMsg.marker :: q' := by
            simpa [q, q', Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hc
          change clProjectWire q' = clProjectWire q
          rw [hcEq]; simp [clProjectWire]
        · have h1 : (family (clEndpoints P) (.inr e')).role (.receive e .marker)  = .absent := by
            rw [family_role]; simp [role, PointToPoint.control, listener, Ne.symm he]
          simp only [Participates, h1, ↓reduceIte] at hc
          exact congrArg clProjectWire hc
  | invoke v x =>
    simp only [clProjectAct]
    refine ⟨network_familyRole_ne_absent P _, ?_⟩
    intro c; have hc := hComp c
    cases c with
    | inl u =>
      have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.invoke v x)
      have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.invoke v x)
      by_cases hv : v = u
      · have h1 := hP1.mpr hv; have h2 := hP2.mpr hv
        simp only [Participates, h1, ↓reduceIte] at hc
        simp only [Participates, h2, ↓reduceIte, clProjectConfig]; exact hc.2.1
      · have h1 : (family (clEndpoints P) (.inl u)).role (.invoke v x)  = .absent := Classical.byContradiction fun h => hv (hP1.mp h)
        have h2 : (family P (.inl u)).role (.invoke v x) = .absent := Classical.byContradiction fun h => hv (hP2.mp h)
        simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
        exact congrArg CLState.base hc
    | inr e' =>
      have h1 : (family (clEndpoints P) (.inr e')).role (.invoke v x)  = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      have h2 : (family P (.inr e')).role (.invoke v x) = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
      exact congrArg clProjectWire hc
  | respond v y =>
    simp only [clProjectAct]
    refine ⟨network_familyRole_ne_absent P _, ?_⟩
    intro c; have hc := hComp c
    cases c with
    | inl u =>
      have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.respond v y)
      have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.respond v y)
      by_cases hv : v = u
      · have h1 := hP1.mpr hv; have h2 := hP2.mpr hv
        simp only [Participates, h1, ↓reduceIte] at hc
        simp only [Participates, h2, ↓reduceIte, clProjectConfig]; exact hc.2.1
      · have h1 : (family (clEndpoints P) (.inl u)).role (.respond v y)  = .absent := Classical.byContradiction fun h => hv (hP1.mp h)
        have h2 : (family P (.inl u)).role (.respond v y) = .absent := Classical.byContradiction fun h => hv (hP2.mp h)
        simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
        exact congrArg CLState.base hc
    | inr e' =>
      have h1 : (family (clEndpoints P) (.inr e')).role (.respond v y)  = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      have h2 : (family P (.inr e')).role (.respond v y) = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
      exact congrArg clProjectWire hc
  | stop v =>
    simp only [clProjectAct]
    refine ⟨network_familyRole_ne_absent P _, ?_⟩
    intro c; have hc := hComp c
    cases c with
    | inl u =>
      have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.stop v)
      have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.stop v)
      by_cases hv : v = u
      · have h1 := hP1.mpr hv; have h2 := hP2.mpr hv
        simp only [Participates, h1, ↓reduceIte] at hc
        simp only [Participates, h2, ↓reduceIte, clProjectConfig]; exact hc.2.1
      · have h1 : (family (clEndpoints P) (.inl u)).role (.stop v)  = .absent := Classical.byContradiction fun h => hv (hP1.mp h)
        have h2 : (family P (.inl u)).role (.stop v) = .absent := Classical.byContradiction fun h => hv (hP2.mp h)
        simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
        exact congrArg CLState.base hc
    | inr e' =>
      have h1 : (family (clEndpoints P) (.inr e')).role (.stop v)  = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      have h2 : (family P (.inr e')).role (.stop v) = .absent := by
        rw [family_role]; simp [role, PointToPoint.control, listener]
      simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
      exact congrArg clProjectWire hc
  | internal v cl =>
    cases cl with
    | base l =>
      simp only [clProjectAct]
      refine ⟨network_familyRole_ne_absent P _, ?_⟩
      intro c; have hc := hComp c
      cases c with
      | inl u =>
        have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.internal v (.base l))
        have hP2 := FinExec.owner_eq_iff_role_ne_absent P u (.internal v l)
        by_cases hv : v = u
        · have h1 := hP1.mpr hv; have h2 := hP2.mpr hv
          simp only [Participates, h1, ↓reduceIte] at hc
          simp only [Participates, h2, ↓reduceIte, clProjectConfig]; exact hc.2.1
        · have h1 : (family (clEndpoints P) (.inl u)).role (.internal v (.base l))  = .absent :=
            Classical.byContradiction fun h => hv (hP1.mp h)
          have h2 : (family P (.inl u)).role (.internal v l) = .absent :=
            Classical.byContradiction fun h => hv (hP2.mp h)
          simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
          exact congrArg CLState.base hc
      | inr e' =>
        have h1 : (family (clEndpoints P) (.inr e')).role (.internal v (.base l))  = .absent := by
          rw [family_role]; simp [role, PointToPoint.control, listener]
        have h2 : (family P (.inr e')).role (.internal v l) = .absent := by
          rw [family_role]; simp [role, PointToPoint.control, listener]
        simp only [Participates, h1, ↓reduceIte] at hc; simp only [Participates, h2, ↓reduceIte, clProjectConfig]
        exact congrArg clProjectWire hc
    | snapInit =>
      simp only [clProjectAct]
      funext c; have hc := hComp c
      cases c with
      | inl u =>
        have hP1 := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (.internal v .snapInit)
        by_cases hv : v = u
        · have h1 := hP1.mpr hv
          simp only [Participates, h1, ↓reduceIte] at hc
          simp only [family, clEndpoints, clProcess] at hc
          simp only [clProjectConfig]; rw [hc.2.2]
        · have h1 : (family (clEndpoints P) (.inl u)).role (.internal v .snapInit)  = .absent :=
            Classical.byContradiction fun h => hv (hP1.mp h)
          simp only [Participates, h1, ↓reduceIte] at hc
          exact congrArg CLState.base hc
      | inr e' =>
        have h1 : (family (clEndpoints P) (.inr e')).role (.internal v .snapInit)  = .absent := by
          rw [family_role]; simp [role, PointToPoint.control, listener]
        simp only [Participates, h1, ↓reduceIte] at hc
        exact congrArg clProjectWire hc

/-- Indices in `ex.acts` that project to base actions (`clProjectAct ≠ none`). -/
def baseIndices {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) : List (Fin ex.acts.length) :=
  (List.finRange ex.acts.length).filter (fun i => (clProjectAct ex.acts[i.1]).isSome)

private lemma baseIndices_length {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) :
    (baseIndices ex).length = (ex.acts.filterMap clProjectAct).length := by
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
    apply List.ext_getElem <;> simp
  unfold baseIndices
  conv_rhs => rw [hActsFin]
  rw [List.filterMap_map]
  induction (List.finRange ex.acts.length) with
  | nil => rfl
  | cons a tl ih =>
    simp only [List.filter_cons, List.filterMap_cons, Function.comp_apply]
    cases clProjectAct ex.acts[a.1] <;> simp [ih]

/-- **Chandy–Lamport Base Projection Theorem**:
Every finite execution `ex : FinExec (clEndpoints P)` projects (by erasing `.snapInit` and
`.marker` actions) to a valid finite execution `exB : FinExec P` whose states match
`clProjectConfig` at every corresponding step, including initial and final configurations. -/
theorem chandyLamport_projects_to_base {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) :
    ∃ exB : FinExec P,
      exB.acts = ex.acts.filterMap clProjectAct ∧
      exB.states 0 = clProjectConfig (ex.states 0) ∧
      exB.states ⟨exB.acts.length, Nat.lt_succ_self _⟩ =
        clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩) ∧
      (∀ (k : Fin (ex.acts.length + 1)),
        let bk := ((ex.acts.take k.1).filterMap clProjectAct).length
        ∃ (hbk : bk ≤ exB.acts.length),
          exB.states ⟨bk, Nat.lt_succ_of_le hbk⟩ = clProjectConfig (ex.states k)) := by
  let idxList := baseIndices ex
  let bActs := ex.acts.filterMap clProjectAct
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
    apply List.ext_getElem <;> simp
  have hLenIdx : idxList.length = bActs.length := baseIndices_length ex
  let toOrig (m : Nat) : Nat :=
    if m = 0 then 0
    else match idxList[m - 1]? with
      | some idx => idx.1 + 1
      | none => ex.acts.length
  have hToOrigLe : ∀ m, toOrig m ≤ ex.acts.length := by
    intro m; unfold toOrig; split
    · exact Nat.zero_le _
    · split
      · rename_i idx _; exact Nat.succ_le_of_lt idx.2
      · exact le_rfl
  have hConstNone : ∀ (a b : Fin (ex.acts.length + 1)), a.1 ≤ b.1 →
      (∀ i : Fin ex.acts.length, a.1 ≤ i.1 → i.1 < b.1 → clProjectAct ex.acts[i.1] = none) →
      clProjectConfig (ex.states a) = clProjectConfig (ex.states b) := by
    intro ⟨a, ha⟩ ⟨b, hb⟩ hLe hNone
    dsimp only at hLe hNone
    induction b with
    | zero =>
      have : a = 0 := Nat.le_zero.mp hLe; subst this; rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
      · rfl
      · have hm : m < ex.acts.length := Nat.lt_of_succ_lt_succ hb
        have hPrev := ih (Nat.lt_succ_of_lt hm) (Nat.lt_succ_iff.mp hLt)
          (fun i hi1 hi2 => hNone i hi1 (Nat.lt_succ_of_lt hi2))
        have hStep := cl_step_projects (ex.step ⟨m, hm⟩)
        rw [hNone ⟨m, hm⟩ (Nat.lt_succ_iff.mp hLt) (Nat.lt_succ_self m)] at hStep
        exact hPrev.trans hStep.symm
  have hCountTake : ∀ t, ((ex.acts.take t).filterMap clProjectAct).length =
      (((List.finRange ex.acts.length).take t).filter (fun i => (clProjectAct ex.acts[i.1]).isSome)).length := by
    intro t
    have hTake : ex.acts.take t = ((List.finRange ex.acts.length).take t).map (fun i => ex.acts[i.1]) := by
      rw [List.map_take, ← hActsFin]
    rw [hTake, List.filterMap_map]
    have hAux : ∀ l : List (Fin ex.acts.length),
        (l.filterMap (fun i => clProjectAct ex.acts[i.1])).length =
          (l.filter (fun i => (clProjectAct ex.acts[i.1]).isSome)).length := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filter_cons, List.filterMap_cons]
        cases hP : clProjectAct ex.acts[a.1] <;> simp [ih]
    exact hAux _
  have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
  have hIdxPw : idxList.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hFinPw.filter _
  have hBActGet : ∀ (m : Nat) (hm : m < bActs.length),
      clProjectAct ex.acts[(idxList[m]'(hLenIdx.symm ▸ hm)).1] = some bActs[m] := by
    have hGen : ∀ (l : List (Fin ex.acts.length)) (m : Nat)
        (hm : m < (l.filterMap (fun i => clProjectAct ex.acts[i.1])).length)
        (hm' : m < (l.filter (fun i => (clProjectAct ex.acts[i.1]).isSome)).length),
        clProjectAct ex.acts[((l.filter (fun i => (clProjectAct ex.acts[i.1]).isSome))[m]'hm').1] =
          some ((l.filterMap (fun i => clProjectAct ex.acts[i.1]))[m]'hm) := by
      intro l; induction l with
      | nil => intro m hm; simp at hm
      | cons a tl ih =>
        intro m hm hm'
        cases hP : clProjectAct ex.acts[a.1] with
        | none =>
          simp only [List.filter_cons, List.filterMap_cons, hP, Option.isSome_none, Bool.false_eq_true,
            ↓reduceIte] at hm hm' ⊢
          exact ih m hm hm'
        | some b =>
          simp only [List.filter_cons, List.filterMap_cons, hP, Option.isSome_some, ↓reduceIte] at hm hm' ⊢
          cases m with
          | zero => exact hP
          | succ m' => exact ih m' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hm')
    intro m hm
    have hEq : bActs = (List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]) := by
      change ex.acts.filterMap clProjectAct = _
      have hFM : (List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]) =
          ((List.finRange ex.acts.length).map (fun i => ex.acts[i.1])).filterMap clProjectAct := by
        rw [List.filterMap_map]; rfl
      rw [hFM, ← hActsFin]
    have h1 := hGen (List.finRange ex.acts.length) m (by rw [← hEq]; exact hm) (hLenIdx.symm ▸ hm)
    have h2 : ((List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]))[m]'(by rw [← hEq]; exact hm) =
        bActs[m]'hm := by
      have hG := congrArg (fun l => l[m]?) hEq
      rw [List.getElem?_eq_getElem hm, List.getElem?_eq_getElem (by rw [← hEq]; exact hm)] at hG
      exact (Option.some.inj hG).symm
    rw [h2] at h1; exact h1
  let statesB : Fin (bActs.length + 1) → ((c : Component Node Edge) → LocalState State M c) :=
    fun m => clProjectConfig (ex.states ⟨toOrig m.1, Nat.lt_succ_of_le (hToOrigLe m.1)⟩)
  have hInitB : (PointToPoint.network P).initial (statesB 0) := by
    intro c
    cases c with
    | inl u =>
      simp only [statesB, toOrig, clProjectConfig, family]
      exact (ex.init (.inl u)).1
    | inr e =>
      simp only [statesB, toOrig, clProjectConfig, family, fifo, LabeledFIFO.channel]
      have h0 : ex.wireAt 0 e = [] := ex.init (.inr e)
      change clProjectWire (ex.wireAt 0 e) = []
      rw [h0]; rfl
  have hStepsB : ∀ m : Fin bActs.length,
      (PointToPoint.network P).step
        (statesB ⟨m.1, Nat.lt_succ_of_lt m.2⟩)
        bActs[m.1]
        (statesB ⟨m.1 + 1, Nat.succ_lt_succ m.2⟩) := by
    intro m
    have hmIdx : m.1 < idxList.length := hLenIdx.symm ▸ m.2
    let idx := idxList[m.1]
    have hSuccOrig : toOrig (m.1 + 1) = idx.1 + 1 := by
      unfold toOrig
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem hmIdx]
    have hPreLe : toOrig m.1 ≤ idx.1 := by
      cases hM : m.1 with
      | zero => simp [toOrig]
      | succ p =>
        have hpIdx : p < idxList.length := by omega
        have hPreOrig : toOrig (p + 1) = (idxList[p]).1 + 1 := by
          unfold toOrig
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem hpIdx]
        rw [hPreOrig]
        have hLt : (idxList[p]).1 < (idxList[m.1]).1 :=
          (List.pairwise_iff_getElem.mp hIdxPw) p m.1 hpIdx hmIdx (by omega)
        exact Nat.succ_le_of_lt hLt
    have hNoneBetween : ∀ i : Fin ex.acts.length, toOrig m.1 ≤ i.1 → i.1 < idx.1 →
        clProjectAct ex.acts[i.1] = none := by
      intro i hi1 hi2
      by_contra hNe
      have hSome : (clProjectAct ex.acts[i.1]).isSome = true := Option.isSome_iff_ne_none.mpr hNe
      have hiMem : i ∈ idxList := by simp [idxList, baseIndices, hSome]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiMem
      have hjLt : j < m.1 := by
        by_contra hGe
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
        · exact Nat.lt_irrefl _ hi2
        · have := (List.pairwise_iff_getElem.mp hIdxPw) m.1 j hmIdx hj hGt
          omega
      cases hM : m.1 with
      | zero => omega
      | succ p =>
        have hpIdx : p < idxList.length := by omega
        have hPreOrig : toOrig (p + 1) = (idxList[p]).1 + 1 := by
          unfold toOrig
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem hpIdx]
        rw [hM, hPreOrig] at hi1
        rcases Nat.eq_or_lt_of_le (show j ≤ p by omega) with rfl | hjLtP
        · omega
        · have := (List.pairwise_iff_getElem.mp hIdxPw) j p hj hpIdx hjLtP
          omega
    have hEqPre := hConstNone ⟨toOrig m.1, Nat.lt_succ_of_le (hToOrigLe m.1)⟩
      ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ hPreLe hNoneBetween
    have hProj := cl_step_projects (ex.step idx)
    rw [hBActGet m.1 m.2] at hProj
    change (PointToPoint.network P).step
      (clProjectConfig (ex.states ⟨toOrig m.1, _⟩))
      bActs[m.1]
      (clProjectConfig (ex.states ⟨toOrig (m.1 + 1), _⟩))
    rw [hEqPre]
    have hPostEq : ex.states ⟨toOrig (m.1 + 1), Nat.lt_succ_of_le (hToOrigLe (m.1 + 1))⟩ =
        ex.states ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩ := by
      congr 1; exact Fin.ext hSuccOrig
    rw [hPostEq]
    exact hProj
  let exB : FinExec P := ⟨bActs, statesB, hInitB, hStepsB⟩
  have hFinB : exB.states ⟨exB.acts.length, Nat.lt_succ_self _⟩ =
      clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩) := by
    apply hConstNone
    · exact hToOrigLe bActs.length
    · intro i hi1 _
      by_contra hNe
      have hSome : (clProjectAct ex.acts[i.1]).isSome = true := Option.isSome_iff_ne_none.mpr hNe
      have hiMem : i ∈ idxList := by simp [idxList, baseIndices, hSome]
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiMem
      cases hL : bActs.length with
      | zero => rw [hLenIdx, hL] at hj; omega
      | succ p =>
        have hpIdx : p < idxList.length := by rw [hLenIdx, hL]; omega
        have hEndOrig : toOrig (p + 1) = (idxList[p]).1 + 1 := by
          unfold toOrig
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          rw [List.getElem?_eq_getElem hpIdx]
        have hHi1 : toOrig bActs.length ≤ (idxList[j]'hj).1 := hi1
        rw [hL, hEndOrig] at hHi1
        rcases Nat.eq_or_lt_of_le (show j ≤ p by rw [hLenIdx, hL] at hj; omega) with rfl | hjLt
        · omega
        · have := (List.pairwise_iff_getElem.mp hIdxPw) j p hj hpIdx hjLt
          omega
  refine ⟨exB, rfl, rfl, hFinB, ?_⟩
  intro k
  let bk := ((ex.acts.take k.1).filterMap clProjectAct).length
  have hbk : bk ≤ exB.acts.length := by
    change ((ex.acts.take k.1).filterMap clProjectAct).length ≤ (ex.acts.filterMap clProjectAct).length
    exact ((List.take_sublist k.1 ex.acts).filterMap _).length_le
  refine ⟨hbk, ?_⟩
  have hMemTake : ∀ (p : Fin ex.acts.length),
      p ∈ (List.finRange ex.acts.length).take k.1 ↔ p.1 < k.1 := by
    intro p
    rw [List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, hEq⟩
      rw [List.length_take, List.length_finRange] at hi
      rw [List.getElem_take, List.getElem_finRange] at hEq
      have hVal : i = p.1 := congrArg Fin.val hEq
      omega
    · intro hlt
      refine ⟨p.1, ?_, ?_⟩
      · rw [List.length_take, List.length_finRange]; omega
      · rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl
  let preB := ((List.finRange ex.acts.length).take k.1).filter
    (fun i => (clProjectAct ex.acts[i.1]).isSome)
  have hPreBLen : preB.length = bk := (hCountTake k.1).symm
  have hPreBEq : preB = idxList.take bk := by
    have hPw1 : preB.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
      (hFinPw.sublist (List.take_sublist _ _)).filter _
    have hPw2 : (idxList.take bk).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
      hIdxPw.sublist (List.take_sublist _ _)
    have hSub : preB.Sublist idxList := (List.take_sublist k.1 _).filter _
    have hPerm : preB.Perm (idxList.take bk) := by
      rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
            (hPw2.imp fun h => Fin.ne_of_lt h)]
      intro q
      constructor
      · intro hq
        have hqIdx : q ∈ idxList := hSub.subset hq
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hqIdx
        have hrLt : r < bk := by
          by_contra hGe
          have hSub2 : ∀ x ∈ idxList.take (r + 1), x ∈ preB := by
            intro x hx
            obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hx
            rw [List.length_take] at hs
            have hsIdx : s < idxList.length := by omega
            have hGetS : (idxList.take (r + 1))[s] = idxList[s] := List.getElem_take
            rw [hGetS]
            have hLeR : (idxList[s]).1 ≤ (idxList[r]).1 := by
              rcases Nat.eq_or_lt_of_le (show s ≤ r by omega) with rfl | hlt
              · exact le_rfl
              · exact Nat.le_of_lt ((List.pairwise_iff_getElem.mp hIdxPw) s r hsIdx hr hlt)
            have hRLt : (idxList[r]).1 < k.1 := by
              simp only [preB, List.mem_filter, hMemTake] at hq; exact hq.1
            have hSomeS : (clProjectAct ex.acts[(idxList[s]).1]).isSome = true := by
              have hM : idxList[s] ∈ idxList := List.getElem_mem hsIdx
              simp only [idxList, baseIndices, List.mem_filter] at hM; exact hM.2
            simp only [preB, List.mem_filter, hMemTake]
            exact ⟨by omega, hSomeS⟩
          have hNodupT : (idxList.take (r + 1)).Nodup :=
            (hIdxPw.sublist (List.take_sublist _ _)).imp (fun h => Fin.ne_of_lt h)
          have hCardLe := List.Subperm.length_le (List.subperm_of_subset hNodupT hSub2)
          rw [List.length_take, Nat.min_eq_left (Nat.succ_le_of_lt hr), hPreBLen] at hCardLe
          omega
        exact List.mem_iff_getElem.mpr ⟨r, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      · intro hq
        obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
        rw [List.length_take] at hr
        have hrIdx : r < idxList.length := by omega
        have hGetR : (idxList.take bk)[r] = idxList[r] := List.getElem_take
        rw [hGetR]
        have hSomeR : (clProjectAct ex.acts[(idxList[r]).1]).isSome = true := by
          have hM : idxList[r] ∈ idxList := List.getElem_mem hrIdx
          simp only [idxList, baseIndices, List.mem_filter] at hM; exact hM.2
        have hRLt : (idxList[r]).1 < k.1 := by
          by_contra hGe
          have hSub2 : ∀ x ∈ preB, x ∈ idxList.take r := by
            intro x hx
            have hxIdx : x ∈ idxList := hSub.subset hx
            obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp hxIdx
            have hxLt : (idxList[s]).1 < k.1 := by
              simp only [preB, List.mem_filter, hMemTake] at hx; exact hx.1
            have hsLt : s < r := by
              by_contra hSGe
              rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hSGe) with rfl | hGt
              · omega
              · have := (List.pairwise_iff_getElem.mp hIdxPw) r s hrIdx hs hGt
                omega
            exact List.mem_iff_getElem.mpr ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
          have hCardLe := List.Subperm.length_le (List.subperm_of_subset (hPw1.imp fun h => Fin.ne_of_lt h) hSub2)
          rw [hPreBLen, List.length_take, Nat.min_eq_left (by omega)] at hCardLe
          omega
        simp only [preB, List.mem_filter, hMemTake]
        exact ⟨hRLt, hSomeR⟩
    exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPw2
  have hOrigLeK : toOrig bk ≤ k.1 := by
    cases hBK : bk with
    | zero => simp [toOrig]
    | succ p =>
      have hbk' : bk ≤ bActs.length := hbk
      have hpIdx : p < idxList.length := by rw [hLenIdx]; omega
      have hOrig : toOrig (p + 1) = (idxList[p]).1 + 1 := by
        unfold toOrig
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        rw [List.getElem?_eq_getElem hpIdx]
      rw [hOrig]
      have hMem : idxList[p] ∈ preB := by
        rw [hPreBEq]
        exact List.mem_iff_getElem.mpr ⟨p, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      simp only [preB, List.mem_filter, hMemTake] at hMem
      exact Nat.succ_le_of_lt hMem.1
  apply hConstNone ⟨toOrig bk, Nat.lt_succ_of_le (hToOrigLe bk)⟩ k hOrigLeK
  intro i hi1 hi2
  by_contra hNe
  have hSome : (clProjectAct ex.acts[i.1]).isSome = true := Option.isSome_iff_ne_none.mpr hNe
  have hiPre : i ∈ preB := by simp only [preB, List.mem_filter, hMemTake]; exact ⟨hi2, hSome⟩
  rw [hPreBEq] at hiPre
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiPre
  have hjLen : j < min bk idxList.length := by simpa [List.length_take] using hj
  have hHi1 : toOrig bk ≤ ((idxList.take bk)[j]'hj).1 := hi1
  rw [List.getElem_take] at hHi1
  cases hBK : bk with
  | zero => simp [hBK] at hjLen
  | succ p =>
    have hbk' : bk ≤ bActs.length := hbk
    have hpIdx : p < idxList.length := by rw [hLenIdx]; omega
    have hOrig : toOrig (p + 1) = (idxList[p]).1 + 1 := by
      unfold toOrig
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rw [List.getElem?_eq_getElem hpIdx]
    have hOrig' : toOrig bk = (idxList[p]).1 + 1 := by rw [hBK, hOrig]
    rw [hOrig'] at hHi1
    rw [hBK] at hjLen
    rcases Nat.eq_or_lt_of_le (show j ≤ p by omega) with rfl | hjLt
    · omega
    · have := (List.pairwise_iff_getElem.mp hIdxPw) j p (by omega) hpIdx hjLt
      omega

/-! ### Chandy–Lamport Invariants & Main Correctness Theorem (Lynch Theorem 19.1) -/

/-- Single-step monotonicity of `snapped` and permanence of `snapState` for `clProcess`. -/
private lemma clProcess_snapped_step {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local} {u : Node}
    {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') (hS : s.snapped = true) :
    s'.snapped = true ∧ s'.snapState = s.snapState := by
  cases a with
  | send _ cm =>
    cases cm with
    | base _ => exact ⟨hStep.2.2.2.1.trans hS, hStep.2.2.2.2.1⟩
    | marker => rw [hStep.2.2.2]; exact ⟨hS, rfl⟩
  | receive _ cm =>
    cases cm with
    | base _ => exact ⟨hStep.2.2.1.trans hS, hStep.2.2.2.1⟩
    | marker =>
      rw [hStep.2]; simp [hS]
  | invoke _ _ => exact ⟨hStep.2.2.1.trans hS, hStep.2.2.2.1⟩
  | respond _ _ => exact ⟨hStep.2.2.1.trans hS, hStep.2.2.2.1⟩
  | stop _ => exact ⟨hStep.2.2.1.trans hS, hStep.2.2.2.1⟩
  | internal _ cl =>
    cases cl with
    | base _ => exact ⟨hStep.2.2.1.trans hS, hStep.2.2.2.1⟩
    | snapInit => exact absurd hS (by rw [hStep.2.1]; decide)

private lemma clProcess_markerSent_step {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local} {u : Node} (e : Edge)
    {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') :
    (s.markerSent e = true → s'.markerSent e = true) ∧
    (s.markerSent e = false → s'.markerSent e = true → a = .send e .marker) := by
  cases a with
  | send e' cm =>
    cases cm with
    | base _ =>
      have hEq := hStep.2.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | marker =>
      rw [hStep.2.2.2]
      by_cases he : e' = e
      · subst he; exact ⟨fun _ => by simp [Function.update], fun _ _ => rfl⟩
      · exact ⟨fun h => by simp [Function.update, Ne.symm he, h], fun h1 h2 => by simp [Function.update, Ne.symm he, h1] at h2⟩
  | receive _ cm =>
    cases cm with
    | base _ =>
      have hEq := hStep.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | marker =>
      rw [hStep.2]; split_ifs
      · exact ⟨id, fun h1 h2 => by rw [h1] at h2; simp at h2⟩
      · exact ⟨id, fun h1 h2 => by rw [h1] at h2; simp at h2⟩
  | invoke _ _ =>
    have hEq := hStep.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | respond _ _ =>
    have hEq := hStep.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | stop _ =>
    have hEq := hStep.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | internal _ cl =>
    cases cl with
    | base _ =>
      have hEq := hStep.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | snapInit =>
      rw [hStep.2.2]
      exact ⟨id, fun h1 h2 => by rw [h1] at h2; simp at h2⟩

private lemma clProcess_markerRecvd_step {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local} {u : Node} (e : Edge)
    {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') :
    (s.markerRecvd e = true → s'.markerRecvd e = true) ∧
    (s.markerRecvd e = false → s'.markerRecvd e = true → a = .receive e .marker) := by
  cases a with
  | send _ cm =>
    cases cm with
    | base _ =>
      have hEq := hStep.2.2.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | marker =>
      rw [hStep.2.2.2]
      exact ⟨id, fun h1 h2 => by rw [h1] at h2; simp at h2⟩
  | receive e' cm =>
    cases cm with
    | base _ =>
      have hEq := hStep.2.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | marker =>
      rw [hStep.2]; split_ifs
      · by_cases he : e' = e
        · subst he; exact ⟨fun _ => by simp [Function.update], fun _ _ => rfl⟩
        · exact ⟨fun h => by simp [Function.update, Ne.symm he, h], fun h1 h2 => by simp [Function.update, Ne.symm he, h1] at h2⟩
      · by_cases he : e' = e
        · subst he; exact ⟨fun _ => by simp [Function.update], fun _ _ => rfl⟩
        · exact ⟨fun h => by simp [Function.update, Ne.symm he, h], fun h1 h2 => by simp [Function.update, Ne.symm he, h1] at h2⟩
  | invoke _ _ =>
    have hEq := hStep.2.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | respond _ _ =>
    have hEq := hStep.2.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | stop _ =>
    have hEq := hStep.2.2.2.2.2.1
    exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
  | internal _ cl =>
    cases cl with
    | base _ =>
      have hEq := hStep.2.2.2.2.2.1
      exact ⟨fun h => by rw [hEq]; exact h, fun h1 h2 => by rw [hEq, h1] at h2; simp at h2⟩
    | snapInit =>
      rw [hStep.2.2]
      exact ⟨id, fun h1 h2 => by rw [h1] at h2; simp at h2⟩

private lemma cl_snapped_mono {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (u : Node) {t1 t2 : Fin (ex.acts.length + 1)}
    (hLe : t1.1 ≤ t2.1) (hSnap : (ex.nodeAt t1 u).snapped = true) :
    (ex.nodeAt t2 u).snapped = true ∧ (ex.nodeAt t2 u).snapState = (ex.nodeAt t1 u).snapState := by
  rcases t1 with ⟨a, ha⟩; rcases t2 with ⟨b, hb⟩; dsimp only at hLe hSnap ⊢
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hLe; subst this; exact ⟨hSnap, rfl⟩
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
    · exact ⟨hSnap, rfl⟩
    · have hm : m < ex.acts.length := Nat.lt_of_succ_lt_succ hb
      obtain ⟨hSM, hStateM⟩ := ih (Nat.lt_succ_of_lt hm) (Nat.lt_succ_iff.mp hLt)
      have hStep := ex.node_step_at ⟨m, hm⟩ u
      by_cases hOwn : owner G ex.acts[m] = u
      · simp only [hOwn, ↓reduceIte] at hStep
        obtain ⟨h1, h2⟩ := clProcess_snapped_step hStep hSM
        exact ⟨h1, h2.trans hStateM⟩
      · simp only [hOwn, ↓reduceIte] at hStep
        exact ⟨(congrArg CLState.snapped hStep).trans hSM, (congrArg CLState.snapState hStep).trans hStateM⟩

private lemma cl_markerSent_has_send {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) (t : Fin (ex.acts.length + 1))
    (hSent : (ex.nodeAt t (G.source e)).markerSent e = true) :
    ∃ s : Fin ex.acts.length, s.1 < t.1 ∧ ex.acts[s.1] = .send e .marker := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (ex.nodeAt 0 (G.source e)).markerSent = fun _ => false := (ex.init (.inl (G.source e))).2.2.2.1
    exact absurd hSent (by simp [h0])
  | succ k ih =>
    have hk : k < ex.acts.length := Nat.lt_of_succ_lt_succ hm
    by_cases hPrev : (ex.nodeAt ⟨k, Nat.lt_succ_of_lt hk⟩ (G.source e)).markerSent e = true
    · obtain ⟨s, hsLt, hsAct⟩ := ih (Nat.lt_succ_of_lt hk) hPrev
      exact ⟨s, Nat.lt_succ_of_lt hsLt, hsAct⟩
    · have hPrevF : (ex.nodeAt ⟨k, Nat.lt_succ_of_lt hk⟩ (G.source e)).markerSent e = false :=
        Bool.eq_false_iff.mpr hPrev
      have hStep := ex.node_step_at ⟨k, hk⟩ (G.source e)
      by_cases hOwn : owner G ex.acts[k] = G.source e
      · simp only [hOwn, ↓reduceIte] at hStep
        exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, (clProcess_markerSent_step e hStep).2 hPrevF hSent⟩
      · simp only [hOwn, ↓reduceIte] at hStep
        have hEq := congrArg (fun st => st.markerSent e) hStep
        exact absurd (hEq.symm.trans hSent) (by simp [hPrevF])

private lemma cl_markerRecvd_has_recv {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) (t : Fin (ex.acts.length + 1))
    (hRecvd : (ex.nodeAt t (G.target e)).markerRecvd e = true) :
    ∃ r : Fin ex.acts.length, r.1 < t.1 ∧ ex.acts[r.1] = .receive e .marker := by
  rcases t with ⟨m, hm⟩
  induction m with
  | zero =>
    have h0 : (ex.nodeAt 0 (G.target e)).markerRecvd = fun _ => false := (ex.init (.inl (G.target e))).2.2.2.2.1
    exact absurd hRecvd (by simp [h0])
  | succ k ih =>
    have hk : k < ex.acts.length := Nat.lt_of_succ_lt_succ hm
    by_cases hPrev : (ex.nodeAt ⟨k, Nat.lt_succ_of_lt hk⟩ (G.target e)).markerRecvd e = true
    · obtain ⟨r, hrLt, hrAct⟩ := ih (Nat.lt_succ_of_lt hk) hPrev
      exact ⟨r, Nat.lt_succ_of_lt hrLt, hrAct⟩
    · have hPrevF : (ex.nodeAt ⟨k, Nat.lt_succ_of_lt hk⟩ (G.target e)).markerRecvd e = false :=
        Bool.eq_false_iff.mpr hPrev
      have hStep := ex.node_step_at ⟨k, hk⟩ (G.target e)
      by_cases hOwn : owner G ex.acts[k] = G.target e
      · simp only [hOwn, ↓reduceIte] at hStep
        exact ⟨⟨k, hk⟩, Nat.lt_succ_self k, (clProcess_markerRecvd_step e hStep).2 hPrevF hRecvd⟩
      · simp only [hOwn, ↓reduceIte] at hStep
        have hEq := congrArg (fun st => st.markerRecvd e) hStep
        exact absurd (hEq.symm.trans hRecvd) (by simp [hPrevF])

private lemma cl_markerSent_mono {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) {t1 t2 : Fin (ex.acts.length + 1)}
    (hLe : t1.1 ≤ t2.1) (hS : (ex.nodeAt t1 (G.source e)).markerSent e = true) :
    (ex.nodeAt t2 (G.source e)).markerSent e = true := by
  rcases t1 with ⟨a, ha⟩; rcases t2 with ⟨b, hb⟩; dsimp only at hLe hS ⊢
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hLe; subst this; exact hS
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
    · exact hS
    · have hk : k < ex.acts.length := Nat.lt_of_succ_lt_succ hb
      have hPrev := ih (Nat.lt_succ_of_lt hk) (Nat.lt_succ_iff.mp hLt)
      have hStep := ex.node_step_at ⟨k, hk⟩ (G.source e)
      by_cases hOwn : owner G ex.acts[k] = G.source e
      · simp only [hOwn, ↓reduceIte] at hStep
        exact (clProcess_markerSent_step e hStep).1 hPrev
      · simp only [hOwn, ↓reduceIte] at hStep
        exact (congrArg (fun st => st.markerSent e) hStep).trans hPrev

private lemma cl_markerRecvd_mono {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) {t1 t2 : Fin (ex.acts.length + 1)}
    (hLe : t1.1 ≤ t2.1) (hR : (ex.nodeAt t1 (G.target e)).markerRecvd e = true) :
    (ex.nodeAt t2 (G.target e)).markerRecvd e = true := by
  rcases t1 with ⟨a, ha⟩; rcases t2 with ⟨b, hb⟩; dsimp only at hLe hR ⊢
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hLe; subst this; exact hR
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hLe with rfl | hLt
    · exact hR
    · have hk : k < ex.acts.length := Nat.lt_of_succ_lt_succ hb
      have hPrev := ih (Nat.lt_succ_of_lt hk) (Nat.lt_succ_iff.mp hLt)
      have hStep := ex.node_step_at ⟨k, hk⟩ (G.target e)
      by_cases hOwn : owner G ex.acts[k] = G.target e
      · simp only [hOwn, ↓reduceIte] at hStep
        exact (clProcess_markerRecvd_step e hStep).1 hPrev
      · simp only [hOwn, ↓reduceIte] at hStep
        exact (congrArg (fun st => st.markerRecvd e) hStep).trans hPrev

private lemma cl_marker_send_unique {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) {s1 s2 : Fin ex.acts.length}
    (h1 : ex.acts[s1.1] = .send e .marker) (h2 : ex.acts[s2.1] = .send e .marker) :
    s1 = s2 := by
  by_contra hNe
  have hAux : ∀ a b : Fin ex.acts.length, a.1 < b.1 →
      ex.acts[a.1] = .send e .marker → ex.acts[b.1] = .send e .marker → False := by
    intro a b hLt ha hb
    have hStepA := ex.node_step_at a (G.source e)
    rw [ha] at hStepA
    simp only [owner, ↓reduceIte, clEndpoints, clProcess] at hStepA
    have hSentA : (ex.nodeAt ⟨a.1 + 1, Nat.succ_lt_succ a.2⟩ (G.source e)).markerSent e = true :=
      (congrArg (fun st => st.markerSent e) hStepA.2.2.2).trans (Function.update_self ..)
    have hSentB := cl_markerSent_mono ex e (t2 := ⟨b.1, Nat.lt_succ_of_lt b.2⟩) (Nat.succ_le_of_lt hLt) hSentA
    have hStepB := ex.node_step_at b (G.source e)
    rw [hb] at hStepB
    simp only [owner, ↓reduceIte, clEndpoints, clProcess] at hStepB
    have hF : (ex.nodeAt ⟨b.1, Nat.lt_succ_of_lt b.2⟩ (G.source e)).markerSent e = false := hStepB.2.2.1
    exact absurd hSentB (by rw [hF]; decide)
  rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with hLt | hGt
  · exact hAux s1 s2 hLt h1 h2
  · exact hAux s2 s1 hGt h2 h1

private lemma cl_marker_recv_unique {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) {r1 r2 : Fin ex.acts.length}
    (h1 : ex.acts[r1.1] = .receive e .marker) (h2 : ex.acts[r2.1] = .receive e .marker) :
    r1 = r2 := by
  obtain ⟨s1, _, hs1, hRank1, _⟩ := ex.fifo_matching_send h1
  obtain ⟨s2, _, hs2, hRank2, _⟩ := ex.fifo_matching_send h2
  have hSameS : s1 = s2 := cl_marker_send_unique ex e hs1 hs2
  subst hSameS
  by_contra hNe
  have hAux : ∀ a b : Fin ex.acts.length, a.1 < b.1 →
      ex.acts[a.1] = .receive e .marker → recvRank e ex.acts a.1 < recvRank e ex.acts b.1 := by
    intro a b hLt ha
    unfold recvRank
    have hTake : ex.acts.take b.1 =
        ex.acts.take a.1 ++ [ex.acts[a.1]] ++ (ex.acts.take b.1).drop (a.1 + 1) := by
      have hT := (List.take_append_drop (a.1 + 1) (ex.acts.take b.1)).symm
      rwa [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hLt), List.take_succ_eq_append_getElem a.2] at hT
    rw [hTake, List.filter_append, List.filter_append, List.length_append, List.length_append, ha]; simp; omega
  rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with hLt | hGt
  · have := hAux r1 r2 hLt h1; omega
  · have := hAux r2 r1 hGt h2; omega

private lemma cl_receive_marker_sets_snapped {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) {r : Fin ex.acts.length}
    (hR : ex.acts[r.1] = .receive e .marker) :
    (ex.nodeAt ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (G.target e)).snapped = true ∧
    (ex.nodeAt ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (G.target e)).markerRecvd e = true := by
  have hStep := ex.node_step_at r (G.target e)
  have hOwn : owner G ex.acts[r.1] = G.target e := by rw [hR]; rfl
  simp only [hOwn, ↓reduceIte] at hStep
  rw [hR] at hStep
  have hEq : ex.nodeAt ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩ (G.target e) =
      if (ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e)).snapped = false then
        { ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e) with
          snapped := true
          snapState := some (ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e)).base
          markerRecvd := Function.update (ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e)).markerRecvd e true }
      else
        { ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e) with
          markerRecvd := Function.update (ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e)).markerRecvd e true } :=
    hStep.2
  by_cases hF : (ex.nodeAt ⟨r.1, Nat.lt_succ_of_lt r.2⟩ (G.target e)).snapped = false
  · simp only [hF, ↓reduceIte] at hEq
    exact ⟨congrArg CLState.snapped hEq, (congrArg (fun st => st.markerRecvd e) hEq).trans (Function.update_self ..)⟩
  · have hT := Bool.eq_true_of_not_eq_false hF
    simp only [hT] at hEq
    exact ⟨congrArg CLState.snapped hEq,
           (congrArg (fun st => st.markerRecvd e) hEq).trans (Function.update_self ..)⟩

/-- Pre-snap indicator on the projected base execution `exB` (indexed by `baseIndices ex`). -/
def clPreSnapCut {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (exB : FinExec P)
    (hLen : (baseIndices ex).length = exB.acts.length) :
    Fin exB.acts.length → Bool :=
  fun k =>
    let orig := (baseIndices ex)[k.1]'(hLen.symm ▸ k.2)
    !(ex.nodeAt ⟨orig.1, Nat.lt_succ_of_lt orig.2⟩ (owner G ex.acts[orig.1])).snapped

private lemma fifo_earlier_send_received_earlier {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) {e : Edge} {m1 m2 : M}
    {s1 s2 r2 : Fin ex.acts.length}
    (hsLt : s1.1 < s2.1)
    (hs1 : ex.acts[s1.1] = .send e m1)
    (hs2 : ex.acts[s2.1] = .send e m2)
    (hr2 : ex.acts[r2.1] = .receive e m2)
    (hRank : sendRank e ex.acts s2.1 = recvRank e ex.acts r2.1) :
    ∃ r1 : Fin ex.acts.length, r1.1 < r2.1 ∧ ex.acts[r1.1] = .receive e m1 ∧
      sendRank e ex.acts s1.1 = recvRank e ex.acts r1.1 := by
  have hRankLt : sendRank e ex.acts s1.1 < sendRank e ex.acts s2.1 := by
    unfold sendRank
    have hTake : ex.acts.take s2.1 =
        ex.acts.take s1.1 ++ [ex.acts[s1.1]] ++ (ex.acts.take s2.1).drop (s1.1 + 1) := by
      have h1 := (List.take_append_drop (s1.1 + 1) (ex.acts.take s2.1)).symm
      rwa [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hsLt), List.take_succ_eq_append_getElem s1.2] at h1
    rw [hTake, List.filter_append, List.filter_append, List.length_append, List.length_append, hs1]
    simp; omega
  have hRecvLt : sendRank e ex.acts s1.1 < recvRank e ex.acts r2.1 := hRank ▸ hRankLt
  let recIdx := ((List.finRange ex.acts.length).take r2.1).filter
    (fun i => match ex.acts[i.1] with | .receive e' _ => decide (e' = e) | _ => false)
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
    apply List.ext_getElem <;> simp
  have hRecLen : recIdx.length = recvRank e ex.acts r2.1 := by
    unfold recvRank
    have hTake : ex.acts.take r2.1 = ((List.finRange ex.acts.length).take r2.1).map (fun i => ex.acts[i.1]) := by
      rw [List.map_take, ← hActsFin]
    rw [hTake, List.filter_map, List.length_map]; rfl
  let r1 := recIdx[sendRank e ex.acts s1.1]'(hRecLen.symm ▸ hRecvLt)
  have hr1Mem : r1 ∈ recIdx := List.getElem_mem _
  have hr1Lt : r1.1 < r2.1 := by
    have hT := (List.mem_filter.mp hr1Mem).1
    obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hT
    rw [List.length_take, List.length_finRange] at hj
    rw [List.getElem_take, List.getElem_finRange] at hEq
    have hVal : j = r1.1 := congrArg Fin.val hEq
    omega
  have hr1Act : ∃ m', ex.acts[r1.1] = .receive e m' := by
    have hF := (List.mem_filter.mp hr1Mem).2
    cases hA : ex.acts[r1.1] with
    | receive e' m' =>
      rw [hA] at hF; simp only [decide_eq_true_eq] at hF; subst hF; exact ⟨m', rfl⟩
    | _ => rw [hA] at hF; simp at hF
  obtain ⟨m', hm'⟩ := hr1Act
  have hRank1 : recvRank e ex.acts r1.1 = sendRank e ex.acts s1.1 := by
    have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
      rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
    have hRecPw : recIdx.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
      (hFinPw.sublist (List.take_sublist _ _)).filter _
    let A := ((List.finRange ex.acts.length).take r1.1).filter
      (fun i => match ex.acts[i.1] with | .receive e' _ => decide (e' = e) | _ => false)
    let B := recIdx.take (sendRank e ex.acts s1.1)
    have hALen : A.length = recvRank e ex.acts r1.1 := by
      unfold recvRank
      have hTake : ex.acts.take r1.1 = ((List.finRange ex.acts.length).take r1.1).map (fun i => ex.acts[i.1]) := by
        rw [List.map_take, ← hActsFin]
      rw [hTake, List.filter_map, List.length_map]; rfl
    have hMemTake : ∀ (m : Nat) (p : Fin ex.acts.length),
        p ∈ (List.finRange ex.acts.length).take m ↔ p.1 < m := by
      intro m p; rw [List.mem_iff_getElem]
      constructor
      · rintro ⟨i, hi, hEq⟩
        rw [List.length_take, List.length_finRange] at hi
        rw [List.getElem_take, List.getElem_finRange] at hEq
        have hV : i = p.1 := congrArg Fin.val hEq
        omega
      · intro hlt; exact ⟨p.1, by rw [List.length_take, List.length_finRange]; omega,
          by rw [List.getElem_take, List.getElem_finRange]; exact Fin.ext rfl⟩
    have hPwA : A.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
      (hFinPw.sublist (List.take_sublist _ _)).filter _
    have hPwB : B.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
      hRecPw.sublist (List.take_sublist _ _)
    have hPerm : A.Perm B := by
      rw [List.perm_ext_iff_of_nodup (hPwA.imp fun h => Fin.ne_of_lt h)
            (hPwB.imp fun h => Fin.ne_of_lt h)]
      intro q
      constructor
      · intro hq
        simp only [A, List.mem_filter, hMemTake] at hq
        have hqRec : q ∈ recIdx := by
          simp only [recIdx, List.mem_filter, hMemTake]; exact ⟨by omega, hq.2⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hqRec
        have hjLt : j < sendRank e ex.acts s1.1 := by
          by_contra hGe
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
          · exact Nat.lt_irrefl _ hq.1
          · have := (List.pairwise_iff_getElem.mp hRecPw) (sendRank e ex.acts s1.1) j
              (hRecLen.symm ▸ hRecvLt) hj hGt
            omega
        exact List.mem_iff_getElem.mpr ⟨j, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      · intro hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        have hjLen : j < min (sendRank e ex.acts s1.1) recIdx.length := by
          have h1 : j < (recIdx.take (sendRank e ex.acts s1.1)).length := hj
          rwa [List.length_take] at h1
        have hjRec : j < recIdx.length := by omega
        have hGetJ : B[j] = recIdx[j] := List.getElem_take
        rw [hGetJ]
        have hLt : (recIdx[j]).1 < r1.1 :=
          (List.pairwise_iff_getElem.mp hRecPw) j (sendRank e ex.acts s1.1) hjRec (hRecLen.symm ▸ hRecvLt) (by omega)
        have hF : (match ex.acts[(recIdx[j]).1] with | .receive e' _ => decide (e' = e) | _ => false) = true :=
          (List.mem_filter.mp (List.getElem_mem hjRec)).2
        simp only [A, List.mem_filter, hMemTake]
        exact ⟨hLt, hF⟩
    have hEqAB := hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwA hPwB
    rw [← hALen, hEqAB, List.length_take, Nat.min_eq_left (Nat.le_of_lt (hRecLen.symm ▸ hRecvLt))]
  obtain ⟨s1', _, hs1', hRank1', _⟩ := ex.fifo_matching_send hm'
  have hSameS : s1' = s1 := by
    by_contra hNe
    have hAux : ∀ a b : Fin ex.acts.length, a.1 < b.1 →
        (∃ m, ex.acts[a.1] = .send e m) → sendRank e ex.acts a.1 < sendRank e ex.acts b.1 := by
      intro a b hLt ⟨ma, hma⟩
      unfold sendRank
      have hTake : ex.acts.take b.1 =
          ex.acts.take a.1 ++ [ex.acts[a.1]] ++ (ex.acts.take b.1).drop (a.1 + 1) := by
        have h1 := (List.take_append_drop (a.1 + 1) (ex.acts.take b.1)).symm
        rwa [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hLt), List.take_succ_eq_append_getElem a.2] at h1
      rw [hTake, List.filter_append, List.filter_append, List.length_append, List.length_append, hma]; simp; omega
    rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with hLt | hGt
    · have := hAux s1' s1 hLt ⟨m', hs1'⟩; omega
    · have := hAux s1 s1' hGt ⟨m1, hs1⟩; omega
  subst hSameS
  have hmEq : m' = m1 := by
    rw [hs1] at hs1'; injection hs1' with _ hM; exact hM.symm
  subst hmEq
  exact ⟨r1, hr1Lt, hm', hRank1.symm⟩

/-- FIFO prefix equality: if `s < r` are matching send/receive indices on `e` (`sendRank s = recvRank r`),
then `edgeRecvs e (ex.acts.take r) = edgeSends e (ex.acts.take s)`. -/
private lemma fifo_matching_prefix_eq {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) {e : Edge} {s r : Fin ex.acts.length}
    (hsLt : s.1 < r.1) (hRank : sendRank e ex.acts s.1 = recvRank e ex.acts r.1) :
    edgeRecvs e (ex.acts.take r.1) = edgeSends e (ex.acts.take s.1) := by
  have hCutR := (ex.fifo_balance e ⟨r.1, Nat.lt_succ_of_lt r.2⟩).symm
  have hSubS : edgeSends e (ex.acts.take r.1) =
      edgeSends e (ex.acts.take s.1) ++ edgeSends e ((ex.acts.take r.1).drop s.1) := by
    have hT : ex.acts.take r.1 = ex.acts.take s.1 ++ (ex.acts.take r.1).drop s.1 := by
      have h1 := (List.take_append_drop s.1 (ex.acts.take r.1)).symm
      rwa [List.take_take, Nat.min_eq_left (Nat.le_of_lt hsLt)] at h1
    conv_lhs => rw [hT]
    exact List.filterMap_append
  have hLenS : (edgeSends e (ex.acts.take s.1)).length = sendRank e ex.acts s.1 := by
    unfold edgeSends sendRank
    induction (ex.acts.take s.1) with
    | nil => rfl
    | cons a tl ih =>
      cases a with
      | send e' _ => by_cases he : e' = e <;> simp [he, ih]
      | _ => simp [ih]
  have hLenR : (edgeRecvs e (ex.acts.take r.1)).length = recvRank e ex.acts r.1 := by
    unfold edgeRecvs recvRank
    induction (ex.acts.take r.1) with
    | nil => rfl
    | cons a tl ih =>
      cases a with
      | receive e' _ => by_cases he : e' = e <;> simp [he, ih]
      | _ => simp [ih]
  have hBoth := hCutR.symm.trans hSubS
  have hEqLen : (edgeRecvs e (ex.acts.take r.1)).length = (edgeSends e (ex.acts.take s.1)).length := by
    rw [hLenR, hLenS, hRank]
  have hT1 := congrArg (List.take (edgeRecvs e (ex.acts.take r.1)).length) hBoth
  rw [List.take_left, hEqLen, List.take_left] at hT1
  exact hT1

private lemma baseIndices_proj_at {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (exB : FinExec P)
    (hActsB : exB.acts = ex.acts.filterMap clProjectAct)
    (hLen : (baseIndices ex).length = exB.acts.length)
    (k : Fin exB.acts.length) :
    clProjectAct ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] = some exB.acts[k.1] := by
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
    apply List.ext_getElem <;> simp
  have hGen : ∀ (l : List (Fin ex.acts.length)) (m : Nat)
      (hm : m < (l.filterMap (fun i => clProjectAct ex.acts[i.1])).length)
      (hm' : m < (l.filter (fun i => (clProjectAct ex.acts[i.1]).isSome)).length),
      clProjectAct ex.acts[((l.filter (fun i => (clProjectAct ex.acts[i.1]).isSome))[m]'hm').1] =
        some ((l.filterMap (fun i => clProjectAct ex.acts[i.1]))[m]'hm) := by
    intro l; induction l with
    | nil => intro m hm; simp at hm
    | cons a tl ih =>
      intro m hm hm'
      cases hP : clProjectAct ex.acts[a.1] with
      | none =>
        simp only [List.filter_cons, List.filterMap_cons, hP, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hm hm' ⊢
        exact ih m hm hm'
      | some b =>
        simp only [List.filter_cons, List.filterMap_cons, hP, Option.isSome_some, ↓reduceIte] at hm hm' ⊢
        cases m with
        | zero => exact hP
        | succ m' => exact ih m' (Nat.lt_of_succ_lt_succ hm) (Nat.lt_of_succ_lt_succ hm')
  have hEq : exB.acts = (List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]) := by
    rw [hActsB]
    have hFM : (List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]) =
        ((List.finRange ex.acts.length).map (fun i => ex.acts[i.1])).filterMap clProjectAct := by
      rw [List.filterMap_map]; rfl
    rw [hFM, ← hActsFin]
  have h1 := hGen (List.finRange ex.acts.length) k.1 (by rw [← hEq]; exact k.2) (hLen.symm ▸ k.2)
  have h2 : ((List.finRange ex.acts.length).filterMap (fun i => clProjectAct ex.acts[i.1]))[k.1]'(by rw [← hEq]; exact k.2) =
      exB.acts[k.1] := by
    have hG := congrArg (fun l => l[k.1]?) hEq
    rw [List.getElem?_eq_getElem k.2, List.getElem?_eq_getElem (by rw [← hEq]; exact k.2)] at hG
    exact (Option.some.inj hG).symm
  rw [h2] at h1; exact h1

private lemma baseIndices_take_proj {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (exB : FinExec P)
    (hActsB : exB.acts = ex.acts.filterMap clProjectAct)
    (hLen : (baseIndices ex).length = exB.acts.length)
    (p : Fin exB.acts.length) :
    (ex.acts.take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1).filterMap clProjectAct =
      exB.acts.take p.1 := by
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun x => ex.acts[x.1]) := by
    apply List.ext_getElem <;> simp
  have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
  have hIdxPw : (baseIndices ex).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hFinPw.filter _
  have hSubGen : ∀ (n : Nat) (l : List (Action Node Edge (CLMsg M) Input Output (CLLocal Local))),
      (l.take n).filterMap clProjectAct = (l.filterMap clProjectAct).take ((l.take n).filterMap clProjectAct).length := by
    intro n l
    have h1 : l.filterMap clProjectAct = (l.take n).filterMap clProjectAct ++ (l.drop n).filterMap clProjectAct := by
      rw [← List.filterMap_append, List.take_append_drop]
    rw [h1, List.take_left]
  have hSub := hSubGen ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1 ex.acts
  rw [hSub, ← hActsB]
  congr 1
  have hTakeMap : ex.acts.take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1 =
      ((List.finRange ex.acts.length).take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1).map
        (fun x => ex.acts[x.1]) := by
    rw [List.map_take, ← hActsFin]
  rw [hTakeMap, List.filterMap_map]
  have hLenF : ∀ (l : List (Fin ex.acts.length)),
      (l.filterMap (fun x => clProjectAct ex.acts[x.1])).length =
        (l.filter (fun x => (clProjectAct ex.acts[x.1]).isSome)).length := by
    intro l; induction l with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      cases clProjectAct ex.acts[a.1] <;> simp [ih]
  have hEqF := hLenF ((List.finRange ex.acts.length).take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1)
  change (List.filterMap (fun x => clProjectAct ex.acts[x.1]) ((List.finRange ex.acts.length).take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1)).length = p.1
  rw [hEqF]
  let A := ((List.finRange ex.acts.length).take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1).filter
    (fun x => (clProjectAct ex.acts[x.1]).isSome)
  let B := (baseIndices ex).take p.1
  have hMemTake : ∀ (m : Nat) (q : Fin ex.acts.length),
      q ∈ (List.finRange ex.acts.length).take m ↔ q.1 < m := fun _ _ => mem_take_finRange
  have hPwA : A.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
    (hFinPw.sublist (List.take_sublist _ _)).filter _
  have hPwB : B.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
    hIdxPw.sublist (List.take_sublist _ _)
  have hPerm : A.Perm B := by
    rw [List.perm_ext_iff_of_nodup (hPwA.imp fun h => Fin.ne_of_lt h)
          (hPwB.imp fun h => Fin.ne_of_lt h)]
    intro q
    constructor
    · intro hq
      simp only [A, List.mem_filter, hMemTake] at hq
      have hqB : q ∈ baseIndices ex := by simp [baseIndices, hq.2]
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hqB
      have hrLt : r < p.1 := by
        by_contra hGe
        rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
        · exact Nat.lt_irrefl _ hq.1
        · have := (List.pairwise_iff_getElem.mp hIdxPw) p.1 r (hLen.symm ▸ p.2) hr hGt
          omega
      exact List.mem_iff_getElem.mpr ⟨r, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
    · intro hq
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hq
      have hrLen : r < min p.1 (baseIndices ex).length := by
        have h1 : r < ((baseIndices ex).take p.1).length := hr
        rwa [List.length_take] at h1
      have hrIdx : r < (baseIndices ex).length := by omega
      have hGetR : B[r] = (baseIndices ex)[r] := List.getElem_take
      rw [hGetR]
      have hLt := (List.pairwise_iff_getElem.mp hIdxPw) r p.1 hrIdx (hLen.symm ▸ p.2) (by omega)
      have hSomeR : (clProjectAct ex.acts[((baseIndices ex)[r]).1]).isSome = true :=
        (List.mem_filter.mp (List.getElem_mem hrIdx)).2
      simp only [A, List.mem_filter, hMemTake]
      exact ⟨hLt, hSomeR⟩
  have hEqAB := hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwA hPwB
  change A.length = p.1
  rw [hEqAB, List.length_take, Nat.min_eq_left (Nat.le_of_lt (hLen.symm ▸ p.2))]

/-- **Chandy–Lamport Pre-Snap Cut Consistency Theorem**:
In any execution `ex : FinExec (clEndpoints P)` and its projected base execution `exB : FinExec P`,
the pre-snap base events (`clPreSnapCut ex exB hLen`) form a **consistent cut** of `exB`. -/
theorem chandyLamport_preSnap_is_consistentCut {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (exB : FinExec P)
    (hActsB : exB.acts = ex.acts.filterMap clProjectAct)
    (hLen : (baseIndices ex).length = exB.acts.length) :
    ConsistentCut G exB.acts (clPreSnapCut ex exB hLen) := by
  have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
  have hIdxPw : (baseIndices ex).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
    hFinPw.filter _
  have hStepClosed : ∀ (i j : Fin exB.acts.length),
      HBStep G exB.acts i j →
      clPreSnapCut ex exB hLen j = true → clPreSnapCut ex exB hLen i = true := by
    intro i j hStep hCj
    let oi := (baseIndices ex)[i.1]'(hLen.symm ▸ i.2)
    let oj := (baseIndices ex)[j.1]'(hLen.symm ▸ j.2)
    have hOwnI : owner G exB.acts[i.1] = owner G ex.acts[oi.1] :=
      clProjectAct_owner (baseIndices_proj_at ex exB hActsB hLen i)
    have hOwnJ : owner G exB.acts[j.1] = owner G ex.acts[oj.1] :=
      clProjectAct_owner (baseIndices_proj_at ex exB hActsB hLen j)
    rcases hStep with ⟨hijLt, hSameOwn⟩ | ⟨hijLt, e, ms, mr, hSendB, hRecvB, hRankB⟩
    · have hOiLtOj : oi.1 < oj.1 :=
        (List.pairwise_iff_getElem.mp hIdxPw) i.1 j.1 (hLen.symm ▸ i.2) (hLen.symm ▸ j.2) hijLt
      simp only [clPreSnapCut, Bool.not_eq_true'] at hCj ⊢
      by_contra hSnapI
      have hSnapIT : (ex.nodeAt ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ (owner G ex.acts[oi.1])).snapped = true :=
        Bool.eq_true_of_not_eq_false hSnapI
      have hOwnEq : owner G ex.acts[oi.1] = owner G ex.acts[oj.1] := by rw [← hOwnI, hSameOwn, hOwnJ]
      rw [hOwnEq] at hSnapIT
      have hSnapJ := (cl_snapped_mono ex (owner G ex.acts[oj.1]) (t2 := ⟨oj.1, Nat.lt_succ_of_lt oj.2⟩) (Nat.le_of_lt hOiLtOj) hSnapIT).1
      exact absurd hSnapJ (by rw [hCj]; decide)
    · have hSendCL : ex.acts[oi.1] = .send e (.base ms) := by
        have hP := baseIndices_proj_at ex exB hActsB hLen i; rw [hSendB] at hP
        cases hA : ex.acts[oi.1] with
        | send e' cm =>
          rw [hA] at hP; cases cm with
          | base m' => simp [clProjectAct] at hP; rcases hP with ⟨rfl, rfl⟩; rfl
          | marker => simp [clProjectAct] at hP
        | receive _ cm => rw [hA] at hP; cases cm <;> simp [clProjectAct] at hP
        | invoke _ _ => rw [hA] at hP; simp [clProjectAct] at hP
        | respond _ _ => rw [hA] at hP; simp [clProjectAct] at hP
        | stop _ => rw [hA] at hP; simp [clProjectAct] at hP
        | internal _ cl => rw [hA] at hP; cases cl <;> simp [clProjectAct] at hP
      have hRecvCL : ex.acts[oj.1] = .receive e (.base mr) := by
        have hP := baseIndices_proj_at ex exB hActsB hLen j; rw [hRecvB] at hP
        cases hA : ex.acts[oj.1] with
        | receive e' cm =>
          rw [hA] at hP; cases cm with
          | base m' => simp [clProjectAct] at hP; rcases hP with ⟨rfl, rfl⟩; rfl
          | marker => simp [clProjectAct] at hP
        | send _ cm => rw [hA] at hP; cases cm <;> simp [clProjectAct] at hP
        | invoke _ _ => rw [hA] at hP; simp [clProjectAct] at hP
        | respond _ _ => rw [hA] at hP; simp [clProjectAct] at hP
        | stop _ => rw [hA] at hP; simp [clProjectAct] at hP
        | internal _ cl => rw [hA] at hP; cases cl <;> simp [clProjectAct] at hP
      obtain ⟨sMatch, hsMatchLt, hSendMatch, hRankMatch, _⟩ := ex.fifo_matching_send hRecvCL
      have hSameSend : sMatch = oi := by
        have hsMem : sMatch ∈ baseIndices ex := by
          simp [baseIndices, hSendMatch, clProjectAct]
        obtain ⟨kS, hkS, hkSEq⟩ := List.mem_iff_getElem.mp hsMem
        have hkSB : kS < exB.acts.length := hLen ▸ hkS
        have hBaseSendAux : ∀ l : List (Action Node Edge (CLMsg M) Input Output (CLLocal Local)),
            ((l.filterMap clProjectAct).filter (fun a => match a with | .send e' _ => decide (e' = e) | _ => false)).length =
              (l.filter (fun a => match a with | .send e' (.base _) => decide (e' = e) | _ => false)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            cases a with
            | send e' cm => cases cm with
              | base _ => by_cases he : e' = e <;> simp only [List.filterMap_cons, List.filter_cons, clProjectAct, he, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
              | marker => exact ih
            | receive _ cm => cases cm <;> exact ih
            | invoke _ _ => exact ih
            | respond _ _ => exact ih
            | stop _ => exact ih
            | internal _ cl => cases cl <;> exact ih
        have hBaseRecvAux : ∀ l : List (Action Node Edge (CLMsg M) Input Output (CLLocal Local)),
            ((l.filterMap clProjectAct).filter (fun a => match a with | .receive e' _ => decide (e' = e) | _ => false)).length =
              (l.filter (fun a => match a with | .receive e' (.base _) => decide (e' = e) | _ => false)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            cases a with
            | send _ cm => cases cm <;> exact ih
            | receive e' cm => cases cm with
              | base _ => by_cases he : e' = e <;> simp only [List.filterMap_cons, List.filter_cons, clProjectAct, he, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, ih]
              | marker => exact ih
            | invoke _ _ => exact ih
            | respond _ _ => exact ih
            | stop _ => exact ih
            | internal _ cl => cases cl <;> exact ih
        have hBaseSendCount : ∀ (p : Fin exB.acts.length),
            sendRank e exB.acts p.1 =
              ((ex.acts.take ((baseIndices ex)[p.1]'(hLen.symm ▸ p.2)).1).filter
                (fun a => match a with | .send e' (.base _) => decide (e' = e) | _ => false)).length := by
          intro p; unfold sendRank
          rw [← baseIndices_take_proj ex exB hActsB hLen p]; exact hBaseSendAux _
        have hBaseRecvCount :
            recvRank e exB.acts j.1 =
              ((ex.acts.take oj.1).filter
                (fun a => match a with | .receive e' (.base _) => decide (e' = e) | _ => false)).length := by
          unfold recvRank
          rw [← baseIndices_take_proj ex exB hActsB hLen j]; exact hBaseRecvAux _
        have hPrefixEq := fifo_matching_prefix_eq ex hsMatchLt hRankMatch
        have hProjLen : (clProjectWire (edgeRecvs e (ex.acts.take oj.1))).length =
            (clProjectWire (edgeSends e (ex.acts.take sMatch.1))).length :=
          congrArg (fun l => (clProjectWire l).length) hPrefixEq
        have hSendWireLen : ∀ l : List (Action Node Edge (CLMsg M) Input Output (CLLocal Local)), (clProjectWire (edgeSends e l)).length =
            (l.filter (fun a => match a with | .send e' (.base _) => decide (e' = e) | _ => false)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            cases a with
            | send e' cm =>
              cases cm with
              | base m => by_cases he : e' = e <;> simp [edgeSends, clProjectWire, he, ← ih]
              | marker => by_cases he : e' = e <;> simp [edgeSends, clProjectWire, he, ← ih]
            | receive _ _ => exact ih
            | invoke _ _ => exact ih
            | respond _ _ => exact ih
            | stop _ => exact ih
            | internal _ _ => exact ih
        have hRecvWireLen : ∀ l : List (Action Node Edge (CLMsg M) Input Output (CLLocal Local)), (clProjectWire (edgeRecvs e l)).length =
            (l.filter (fun a => match a with | .receive e' (.base _) => decide (e' = e) | _ => false)).length := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            cases a with
            | receive e' cm =>
              cases cm with
              | base m => by_cases he : e' = e <;> simp [edgeRecvs, clProjectWire, he, ← ih]
              | marker => by_cases he : e' = e <;> simp [edgeRecvs, clProjectWire, he, ← ih]
            | send _ _ => exact ih
            | invoke _ _ => exact ih
            | respond _ _ => exact ih
            | stop _ => exact ih
            | internal _ _ => exact ih
        have hRankKS : sendRank e exB.acts kS = sendRank e exB.acts i.1 := by
          have h1 := hBaseSendCount ⟨kS, hkSB⟩
          simp only [hkSEq] at h1
          rw [h1, ← hSendWireLen, ← hProjLen, hRecvWireLen, ← hBaseRecvCount, ← hRankB]
        have hSendKS : exB.acts[kS]'hkSB = .send e mr := by
          have hP := baseIndices_proj_at ex exB hActsB hLen ⟨kS, hkSB⟩
          simp only [hkSEq, hSendMatch, clProjectAct] at hP
          injection hP with hEq; exact hEq.symm
        have hkSEqI : kS = i.1 := by
          by_contra hNe
          have hAux : ∀ a b : Fin exB.acts.length, a.1 < b.1 →
              (∃ m, exB.acts[a.1] = .send e m) → sendRank e exB.acts a.1 < sendRank e exB.acts b.1 := by
            intro a b hLt ⟨ma, hma⟩
            unfold sendRank
            have hTake : exB.acts.take b.1 =
                exB.acts.take a.1 ++ [exB.acts[a.1]] ++ (exB.acts.take b.1).drop (a.1 + 1) := by
              have h1 := (List.take_append_drop (a.1 + 1) (exB.acts.take b.1)).symm
              rwa [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hLt), List.take_succ_eq_append_getElem a.2] at h1
            rw [hTake, List.filter_append, List.filter_append, List.length_append, List.length_append, hma]; simp; omega
          rcases Nat.lt_or_gt_of_ne hNe with hLt | hGt
          · have hL : sendRank e exB.acts kS < sendRank e exB.acts i.1 := hAux ⟨kS, hkSB⟩ i hLt ⟨mr, hSendKS⟩; omega
          · have hG : sendRank e exB.acts i.1 < sendRank e exB.acts kS := hAux i ⟨kS, hkSB⟩ hGt ⟨ms, hSendB⟩; omega
        rw [← hkSEq]; congr 1
      subst hSameSend
      simp only [clPreSnapCut, Bool.not_eq_true'] at hCj ⊢
      by_contra hSnapI
      have hSnapIT : (ex.nodeAt ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ (G.source e)).snapped = true := by
        have h1 : (ex.nodeAt ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ (owner G ex.acts[oi.1])).snapped = true :=
          Bool.eq_true_of_not_eq_false hSnapI
        have hOwnS : owner G ex.acts[oi.1] = G.source e := by rw [hSendCL]; rfl
        rwa [hOwnS] at h1
      have hStepI := ex.node_step_at oi (G.source e)
      rw [hSendCL] at hStepI
      simp only [owner, ↓reduceIte, clEndpoints, clProcess] at hStepI
      have hMarkerSent : (ex.nodeAt ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ (G.source e)).markerSent e = true :=
        hStepI.2.1 hSnapIT
      obtain ⟨sm, hsmLt, hsmAct⟩ := cl_markerSent_has_send ex e ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ hMarkerSent
      obtain ⟨rm, hrmLt, hrmAct, _⟩ :=
        fifo_earlier_send_received_earlier ex hsmLt hsmAct hSendMatch hRecvCL hRankMatch
      have hSnapRm := (cl_receive_marker_sets_snapped ex e hrmAct).1
      have hSnapOj := (cl_snapped_mono ex (G.target e) (t2 := ⟨oj.1, Nat.lt_succ_of_lt oj.2⟩) (Nat.succ_le_of_lt hrmLt) hSnapRm).1
      have hOwnR : owner G ex.acts[oj.1] = G.target e := by rw [hRecvCL]; rfl
      have hCj' : (ex.nodeAt ⟨oj.1, Nat.lt_succ_of_lt oj.2⟩ (G.target e)).snapped = false := by
        have h0 : (ex.nodeAt ⟨oj.1, Nat.lt_succ_of_lt oj.2⟩ (owner G ex.acts[oj.1])).snapped = false := hCj
        rwa [hOwnR] at h0
      exact absurd hSnapOj (by simp [hCj'])
  intro i j hHB hCj
  induction hHB with
  | single hStep => exact hStepClosed _ _ hStep hCj
  | tail _ hStep ih => exact ih (hStepClosed _ _ hStep hCj)

/-- Recorded global configuration of a Chandy–Lamport execution at its final step:
node `u` records `snapState` (falling back to `base` only if unsnapped) and edge `e` records `chanLog e`. -/
def clRecordedConfig {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) :
    (c : Component Node Edge) → LocalState State M c
  | .inl u =>
    let st := ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u
    st.snapState.getD st.base
  | .inr e =>
    (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e

/-- **Chandy–Lamport Global Snapshot Correctness Theorem (Chandy & Lamport 1985; Lynch Theorem 19.1)**:
Suppose `ex : FinExec (clEndpoints P)` has completed a snapshot (every node has `snapped = true`
and every edge has `markerRecvd e = true` at the final step). Then there exists a valid reordered
base execution `exB' : FinExec P` and an intermediate step `kCut ≤ exB'.acts.length` such that:
1. `exB'.states 0 = clProjectConfig (ex.states 0)` (same initial configuration),
2. `exB'.states final = clProjectConfig (ex.states final)` (same final configuration),
3. `∀ u, nodeActs G u exB'.acts = nodeActs G u (ex.acts.filterMap clProjectAct)` (same local histories),
4. **`exB'.states ⟨kCut, _⟩ = clRecordedConfig ex`** (the recorded snapshot is literally equal to
   a reachable intermediate configuration between the initial and final base configurations!),
   and every node `u` has `(ex.nodeAt final u).snapState = some (exB'.nodeAt ⟨kCut, _⟩ u)`. -/
private lemma clProcess_snap_transition {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local} {u : Node}
    {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') (hF : s.snapped = false) (hT : s'.snapped = true) :
    s'.snapState = some s.base ∧ clProjectAct a = none := by
  cases a with
  | send _ cm =>
    cases cm with
    | base _ => rw [hStep.2.2.2.1, hF] at hT; simp at hT
    | marker => rw [hStep.2.2.2] at hT; simp [hF] at hT
  | receive _ cm =>
    cases cm with
    | base _ => rw [hStep.2.2.1, hF] at hT; simp at hT
    | marker => rw [hStep.2]; simp [hF, clProjectAct]
  | invoke _ _ => rw [hStep.2.2.1, hF] at hT; simp at hT
  | respond _ _ => rw [hStep.2.2.1, hF] at hT; simp at hT
  | stop _ => rw [hStep.2.2.1, hF] at hT; simp at hT
  | internal _ cl =>
    cases cl with
    | base _ => rw [hStep.2.2.1, hF] at hT; simp at hT
    | snapInit => rw [hStep.2.2]; simp [clProjectAct]

private lemma clProcess_chanLog_step {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local} {u : Node} (e : Edge)
    {s s' : CLState Edge M (State u)}
    {a : Action Node Edge (CLMsg M) Input Output (CLLocal Local)}
    (hStep : (clProcess P u).step s a s') :
    match a with
    | .receive e' (.base msg) =>
      if e' = e ∧ s.snapped = true ∧ s.markerRecvd e = false then
        s'.chanLog e = s.chanLog e ++ [msg]
      else s'.chanLog e = s.chanLog e
    | _ => s'.chanLog e = s.chanLog e := by
  cases a with
  | send _ cm =>
    cases cm with
    | base _ => exact congrFun hStep.2.2.2.2.2.2.2 e
    | marker => exact congrArg (fun st => st.chanLog e) hStep.2.2.2
  | receive e' cm =>
    cases cm with
    | base msg =>
      have hEq := congrFun hStep.2.2.2.2.2.2 e
      by_cases he : e' = e
      · subst he
        by_cases hCond : s.snapped = true ∧ s.markerRecvd e' = false
        · simp only [true_and, hCond, ↓reduceIte] at hEq ⊢
          exact hEq.trans (Function.update_self ..)
        · simp only [true_and, hCond, ↓reduceIte] at hEq ⊢
          exact hEq
      · simp only [he, false_and, ↓reduceIte]
        split_ifs at hEq
        · exact hEq.trans (Function.update_of_ne (Ne.symm he) ..)
        · exact hEq
    | marker =>
      have hEq := congrArg (fun st => st.chanLog e) hStep.2
      by_cases hF : s.snapped = false <;> simpa [hF] using hEq
  | invoke _ _ => exact congrFun hStep.2.2.2.2.2.2 e
  | respond _ _ => exact congrFun hStep.2.2.2.2.2.2 e
  | stop _ => exact congrFun hStep.2.2.2.2.2.2 e
  | internal _ cl =>
    cases cl with
    | base _ => exact congrFun hStep.2.2.2.2.2.2 e
    | snapInit => exact congrArg (fun st => st.chanLog e) hStep.2.2

private lemma cl_chanLog_eq_filterMap {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P)) (e : Edge) (rM : Fin ex.acts.length)
    (hrMAct : ex.acts[rM.1] = .receive e .marker) :
    let fRecv : Fin ex.acts.length → Option M := fun i =>
      match ex.acts[i.1] with | .receive e' (.base m) => if e' = e then some m else none | _ => none
    ∀ (t : Nat) (ht : t ≤ ex.acts.length),
      (ex.nodeAt ⟨t, Nat.lt_succ_of_le ht⟩ (G.target e)).chanLog e =
        (((List.finRange ex.acts.length).take t).filter
          (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filterMap fRecv := by
  intro fRecv t ht
  induction t with
  | zero =>
    have h0 : (ex.nodeAt 0 (G.target e)).chanLog = fun _ => [] := (ex.init (.inl (G.target e))).2.2.2.2.2
    exact congrFun h0 e
  | succ m ih =>
    have hm : m < ex.acts.length := Nat.lt_of_succ_le ht
    have hTake : (List.finRange ex.acts.length).take (m + 1) =
        (List.finRange ex.acts.length).take m ++ [⟨m, hm⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hm]), List.getElem_finRange]; rfl
    rw [hTake, List.filter_append, List.filterMap_append, ← ih (Nat.le_of_lt hm)]
    have hStep := ex.node_step_at ⟨m, hm⟩ (G.target e)
    -- Helper to close any non-matching step where `chanLog e` is unchanged and `fRecv ⟨m, hm⟩ = none`:
    have hCloseNoOp : ∀ (hEq : (ex.nodeAt ⟨m + 1, Nat.lt_succ_of_le ht⟩ (G.target e)).chanLog e =
          (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e)).chanLog e)
        (hF : fRecv ⟨m, hm⟩ = none),
        (ex.nodeAt ⟨m + 1, Nat.lt_succ_of_le ht⟩ (G.target e)).chanLog e =
          (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e)).chanLog e ++
            (([⟨m, hm⟩] : List (Fin ex.acts.length)).filter
              (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filterMap fRecv := by
      intro hEq hF
      rw [hEq]
      have hTail : (([⟨m, hm⟩] : List (Fin ex.acts.length)).filter
          (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filterMap fRecv = [] := by
        simp only [List.filter_cons, List.filter_nil]
        split_ifs
        · simp [hF]
        · rfl
      rw [hTail, List.append_nil]
    by_cases hOwn : owner G ex.acts[m] = G.target e
    · simp only [hOwn, ↓reduceIte] at hStep
      cases hA : ex.acts[m] with
      | receive e' cm =>
        rw [hA] at hStep
        have hCL := clProcess_chanLog_step e hStep
        cases cm with
        | base msg =>
          by_cases he : e' = e
          · subst he
            have hmNe : m ≠ rM.1 := by
              intro hEq; have hA' : ex.acts[m] = ex.acts[rM.1] := by congr 1
              rw [hA', hrMAct] at hA; simp at hA
            have hMRiff : (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).markerRecvd e' = false ↔ m < rM.1 := by
              constructor
              · intro hF
                by_contra hGe
                have hrMLt : rM.1 < m := by omega
                have hSet := (cl_receive_marker_sets_snapped ex e' hrMAct).2
                have hM := cl_markerRecvd_mono ex e' (t2 := ⟨m, Nat.lt_succ_of_lt hm⟩) (Nat.succ_le_of_lt hrMLt) hSet
                exact absurd hM (by rw [hF]; decide)
              · intro hmLt
                by_contra hT
                have hTrue := Bool.eq_true_of_not_eq_false hT
                obtain ⟨r', hr'Lt, hr'Act⟩ := cl_markerRecvd_has_recv ex e' ⟨m, Nat.lt_succ_of_lt hm⟩ hTrue
                have hr'Lt' : r'.1 < m := hr'Lt
                have hSame := cl_marker_recv_unique ex e' hr'Act hrMAct
                subst hSame; omega
            by_cases hCond : (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).snapped = true ∧
                (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).markerRecvd e' = false
            · have hmLt : m < rM.1 := hMRiff.mp hCond.2
              simp only [true_and, hCond, ↓reduceIte] at hCL
              have hStepEq : (ex.nodeAt ⟨m + 1, Nat.lt_succ_of_le ht⟩ (G.target e')).chanLog e' =
                  (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).chanLog e' ++ [msg] := hCL
              rw [hStepEq]
              have hFilt1 : ([⟨m, hm⟩] : List (Fin ex.acts.length)).filter
                  (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e')).snapped) = [⟨m, hm⟩] := by
                simp only [List.filter_cons, List.filter_nil, Bool.and_eq_true, decide_eq_true_eq, hmLt, hCond.1, and_self, ↓reduceIte]
              rw [hFilt1]
              simp only [List.filterMap_cons, List.filterMap_nil, fRecv, hA, ↓reduceIte]
            · simp only [true_and, hCond, ↓reduceIte] at hCL
              have hStepEq : (ex.nodeAt ⟨m + 1, Nat.lt_succ_of_le ht⟩ (G.target e')).chanLog e' =
                  (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).chanLog e' := hCL
              have hFilt0 : ([⟨m, hm⟩] : List (Fin ex.acts.length)).filter
                  (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e')).snapped) = [] := by
                have hFalse : (decide (m < rM.1) && (ex.nodeAt ⟨m, Nat.lt_succ_of_lt hm⟩ (G.target e')).snapped) = false := by
                  by_contra hB
                  have hBT := Bool.eq_true_of_not_eq_false hB
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBT
                  exact hCond ⟨hBT.2, hMRiff.mpr hBT.1⟩
                simp only [List.filter_cons, List.filter_nil, hFalse, Bool.false_eq_true, ↓reduceIte]
              rw [hStepEq, hFilt0]; simp
          · simp only [he, false_and, ↓reduceIte] at hCL
            exact hCloseNoOp hCL (by simp [fRecv, hA, he])
        | marker => exact hCloseNoOp hCL (by simp [fRecv, hA])
      | send _ _ =>
        rw [hA] at hStep; exact hCloseNoOp (clProcess_chanLog_step e hStep) (by simp [fRecv, hA])
      | invoke _ _ =>
        rw [hA] at hStep; exact hCloseNoOp (clProcess_chanLog_step e hStep) (by simp [fRecv, hA])
      | respond _ _ =>
        rw [hA] at hStep; exact hCloseNoOp (clProcess_chanLog_step e hStep) (by simp [fRecv, hA])
      | stop _ =>
        rw [hA] at hStep; exact hCloseNoOp (clProcess_chanLog_step e hStep) (by simp [fRecv, hA])
      | internal _ _ =>
        rw [hA] at hStep; exact hCloseNoOp (clProcess_chanLog_step e hStep) (by simp [fRecv, hA])
    · simp only [hOwn, ↓reduceIte] at hStep
      refine hCloseNoOp (congrArg (fun st => st.chanLog e) hStep) ?_
      cases hA : ex.acts[m] with
      | receive e' cm =>
        cases cm with
        | base _ =>
          by_cases he : e' = e
          · subst he; exact absurd (by rw [hA]; rfl) hOwn
          · simp [fRecv, hA, he]
        | marker => simp [fRecv, hA]
      | _ => simp [fRecv, hA]

set_option maxHeartbeats 600000 in
/-- Extended cut characterization of `clRecordedConfig ex`, exposing the projected base execution `exB`,
    per-node cut frontiers `b0`, and the FIFO cut equation for `clRecordedConfig ex` alongside the
    reordered execution `exB'`. Used by `AsyncStableProperties` to prove completeness from any
    pre-snapshot initiation state `tInit`. -/
theorem chandyLamport_recorded_cut_spec {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P))
    (hAllSnapped : ∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapped = true)
    (hAllMarkers : ∀ e : Edge, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).markerRecvd e = true) :
    ∃ (exB exB' : FinExec P) (hLen : (baseIndices ex).length = exB.acts.length) (kCut : Fin (exB'.acts.length + 1)),
      exB.acts = ex.acts.filterMap clProjectAct ∧
      (∀ k : Fin (ex.acts.length + 1),
        let bk := (List.filterMap clProjectAct (ex.acts.take k.1)).length
        ∃ hbk : bk ≤ exB.acts.length, exB.states ⟨bk, Nat.lt_succ_of_le hbk⟩ = clProjectConfig (ex.states k)) ∧
      (∀ u : Node, ∃ b0 : Fin (exB.acts.length + 1),
        (∀ i : Fin exB.acts.length, owner G exB.acts[i.1] = u → (clPreSnapCut ex exB hLen i = true ↔ i.1 < b0.1)) ∧
        clRecordedConfig ex (.inl u) = exB.nodeAt b0 u) ∧
      (∀ e : Edge,
        let preActs := ((List.finRange exB.acts.length).filter (clPreSnapCut ex exB hLen)).map (fun i => exB.acts[i.1])
        edgeSends e preActs = edgeRecvs e preActs ++ (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e) ∧
      exB'.states 0 = clProjectConfig (ex.states 0) ∧
      exB'.states ⟨exB'.acts.length, Nat.lt_succ_self _⟩ =
        clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩) ∧
      (∀ u : Node, nodeActs G u exB'.acts = nodeActs G u (ex.acts.filterMap clProjectAct)) ∧
      exB'.states kCut = clRecordedConfig ex ∧
      (∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapState =
        some (exB'.nodeAt kCut u)) := by
  obtain ⟨exB, hActsB, hInitB, hFinB, hStepProj⟩ := chandyLamport_projects_to_base ex
  have hLen : (baseIndices ex).length = exB.acts.length := by
    rw [baseIndices_length, hActsB]
  let C := clPreSnapCut ex exB hLen
  have hCut : ConsistentCut G exB.acts C := chandyLamport_preSnap_is_consistentCut ex exB hActsB hLen
  obtain ⟨exB', hActsB', hInitB', hFinB', hNodeB', hkCut, hNodeCut, hWireCut⟩ :=
    consistentCut_reordering_reachable exB C hCut
  let preIdx := (List.finRange exB.acts.length).filter (fun i => C i)
  let preActs := preIdx.map (fun i => exB.acts[i.1])
  let kCut : Fin (exB'.acts.length + 1) := ⟨preActs.length, Nat.lt_succ_of_le hkCut⟩
  have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]; intro i j _ _ hij; simp [hij]
  have hIdxPw : (baseIndices ex).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hFinPw.filter _
  -- Step 1: Prove node state equality and frontier for every node `u`!
  have hNodeSnapAndFront : ∀ u : Node,
      (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapState = some (exB'.nodeAt kCut u) ∧
      ∃ b0 : Fin (exB.acts.length + 1),
        (∀ i : Fin exB.acts.length, owner G exB.acts[i.1] = u → (C i = true ↔ i.1 < b0.1)) ∧
        clRecordedConfig ex (.inl u) = exB.nodeAt b0 u := by
    intro u
    -- Find the exact transition step `tSnap` where `u` first becomes snapped (`snapped : false → true`).
    have hExSnap : ∃ m : Nat, ∃ hm : m ≤ ex.acts.length,
        (ex.nodeAt ⟨m, Nat.lt_succ_of_le hm⟩ u).snapped = true :=
      ⟨ex.acts.length, le_rfl, hAllSnapped u⟩
    classical
    let mSnap := Nat.find hExSnap
    have hmSnapSpec : ∃ hm : mSnap ≤ ex.acts.length, (ex.nodeAt ⟨mSnap, Nat.lt_succ_of_le hm⟩ u).snapped = true :=
      Nat.find_spec hExSnap
    obtain ⟨hmLe, hmTrue⟩ := hmSnapSpec
    have hmPos : 0 < mSnap := by
      by_contra hZ
      have h0 : mSnap = 0 := Nat.eq_zero_of_not_pos hZ
      have hInitF : (ex.nodeAt 0 u).snapped = false := (ex.init (.inl u)).2.1
      have : (ex.nodeAt ⟨mSnap, Nat.lt_succ_of_le hmLe⟩ u).snapped = false := by
        simpa [h0] using hInitF
      exact absurd hmTrue (by simp [this])
    let t0 : Nat := mSnap - 1
    have ht0Lt : t0 < ex.acts.length := by omega
    have ht0Succ : t0 + 1 = mSnap := Nat.sub_add_cancel hmPos
    have ht0False : (ex.nodeAt ⟨t0, Nat.lt_succ_of_lt ht0Lt⟩ u).snapped = false := by
      by_contra hT
      have hTrue := Bool.eq_true_of_not_eq_false hT
      have hMin := Nat.find_min hExSnap (show t0 < mSnap by omega)
      exact hMin ⟨Nat.le_of_lt ht0Lt, hTrue⟩
    -- At step `t0`, `u` transitions `snapped : false → true`, so `snapState = some base` and `clProjectAct = none`!
    have hSnapAndNone : (ex.nodeAt ⟨mSnap, Nat.lt_succ_of_le hmLe⟩ u).snapState =
          some (ex.nodeAt ⟨t0, Nat.lt_succ_of_lt ht0Lt⟩ u).base ∧
        clProjectAct ex.acts[t0] = none := by
      have hStep := ex.node_step_at ⟨t0, ht0Lt⟩ u
      have hPostEq : ex.nodeAt ⟨t0 + 1, Nat.succ_lt_succ ht0Lt⟩ u =
          ex.nodeAt ⟨mSnap, Nat.lt_succ_of_le hmLe⟩ u := by
        congr 1; exact Fin.ext ht0Succ
      rw [hPostEq] at hStep
      by_cases hOwn : owner G ex.acts[t0] = u
      · simp only [hOwn, ↓reduceIte] at hStep
        exact clProcess_snap_transition hStep ht0False hmTrue
      · simp only [hOwn, ↓reduceIte] at hStep
        exact absurd ((congrArg CLState.snapped hStep).symm.trans hmTrue) (by rw [ht0False]; decide)
    have hSnapSet := hSnapAndNone.1
    have ht0None := hSnapAndNone.2
    have hSnapFinal : (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapState =
        some (ex.nodeAt ⟨t0, Nat.lt_succ_of_lt ht0Lt⟩ u).base := by
      rw [(cl_snapped_mono ex u (t2 := ⟨ex.acts.length, Nat.lt_succ_self _⟩) hmLe hmTrue).2, hSnapSet]
    obtain ⟨hb0Le, hb0Eq⟩ := hStepProj ⟨t0, Nat.lt_succ_of_lt ht0Lt⟩
    let b0 : Fin (exB.acts.length + 1) := ⟨((ex.acts.take t0).filterMap clProjectAct).length, Nat.lt_succ_of_le hb0Le⟩
    have hBaseEq : exB.nodeAt b0 u = (ex.nodeAt ⟨t0, Nat.lt_succ_of_lt ht0Lt⟩ u).base :=
      congrFun hb0Eq (.inl u)
    have hBound : ∀ i : Fin exB.acts.length, owner G exB.acts[i.1] = u → (C i = true ↔ i.1 < b0.1) := by
      intro i hOwnI
      let oi := (baseIndices ex)[i.1]'(hLen.symm ▸ i.2)
      have hOwnOrig : owner G ex.acts[oi.1] = u := (clProjectAct_owner (baseIndices_proj_at ex exB hActsB hLen i)).symm.trans hOwnI
      have hOiNeT0 : oi.1 ≠ t0 := by
        intro hEq
        have hP : clProjectAct ex.acts[oi.1] = some exB.acts[i.1] := baseIndices_proj_at ex exB hActsB hLen i
        have hActEq : ex.acts[oi.1] = ex.acts[t0] := by congr 1
        rw [hActEq, ht0None] at hP; simp at hP
      -- Also `C i = true ↔ oi.1 ≤ t0` (hence `↔ oi.1 < t0` since `oi.1 ≠ t0`)!
      have hCiffOi : C i = true ↔ oi.1 < t0 := by
        simp only [C, clPreSnapCut, Bool.not_eq_true']; rw [hOwnOrig]
        constructor
        · intro hF
          by_contra hGe
          have hMt : mSnap ≤ oi.1 := by omega
          have hSn := (cl_snapped_mono ex u (t2 := ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩) hMt hmTrue).1
          exact absurd hSn (by rw [hF]; decide)
        · intro hLt
          by_contra hT
          have hTrue := Bool.eq_true_of_not_eq_false hT
          have hMin := Nat.find_min hExSnap (show oi.1 < mSnap by omega)
          exact hMin ⟨Nat.le_of_lt oi.2, by simpa using hTrue⟩
      rw [hCiffOi]
      -- Now prove `oi.1 < t0 ↔ i.1 < b0.1`!
      have hTakeLen : ((ex.acts.take oi.1).filterMap clProjectAct).length = i.1 := by
        have h1 := congrArg List.length (baseIndices_take_proj ex exB hActsB hLen i)
        simpa [List.length_take, Nat.min_eq_left (Nat.le_of_lt i.2)] using h1
      constructor
      · intro hOiLt
        have hSub : (ex.acts.take (oi.1 + 1)).Sublist (ex.acts.take t0) := by
          have hEq : ex.acts.take (oi.1 + 1) = (ex.acts.take t0).take (oi.1 + 1) := by
            rw [List.take_take, Nat.min_eq_left (Nat.succ_le_of_lt hOiLt)]
          rw [hEq]; exact List.take_sublist _ _
        have hLe := (hSub.filterMap clProjectAct).length_le
        have hSuccTake : ex.acts.take (oi.1 + 1) = ex.acts.take oi.1 ++ [ex.acts[oi.1]] :=
          List.take_succ_eq_append_getElem oi.2
        rw [hSuccTake, List.filterMap_append, List.length_append, hTakeLen] at hLe
        have hP' : clProjectAct ex.acts[oi.1] = some exB.acts[i.1] := baseIndices_proj_at ex exB hActsB hLen i
        have hOne : ([ex.acts[oi.1]].filterMap clProjectAct).length = 1 := by simp [hP']
        rw [hOne] at hLe
        dsimp only [b0]; omega
      · intro hiLt
        by_contra hGe
        have ht0Le : t0 ≤ oi.1 := Nat.le_of_not_lt hGe
        have hSub : (ex.acts.take t0).Sublist (ex.acts.take oi.1) := by
          have hEq : ex.acts.take t0 = (ex.acts.take oi.1).take t0 := by
            rw [List.take_take, Nat.min_eq_left ht0Le]
          rw [hEq]; exact List.take_sublist _ _
        have hLe := (hSub.filterMap clProjectAct).length_le
        rw [hTakeLen] at hLe
        dsimp only [b0] at hiLt; omega
    have hCutEq := hNodeCut u b0 hBound
    refine ⟨by rw [hSnapFinal, hCutEq, hBaseEq], b0, hBound, ?_⟩
    simp only [clRecordedConfig, hSnapFinal, Option.getD_some, hBaseEq]; rfl
  have hNodeSnap : ∀ u : Node,
      (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapState = some (exB'.nodeAt kCut u) :=
    fun u => (hNodeSnapAndFront u).1
  have hNodeFront : ∀ u : Node, ∃ b0 : Fin (exB.acts.length + 1),
      (∀ i : Fin exB.acts.length, owner G exB.acts[i.1] = u → (C i = true ↔ i.1 < b0.1)) ∧
      clRecordedConfig ex (.inl u) = exB.nodeAt b0 u :=
    fun u => (hNodeSnapAndFront u).2
  -- Step 2: Prove channel state equality `exB'.wireAt kCut e = (ex.nodeAt final (G.target e)).chanLog e`!
  have hWireSnap : ∀ e : Edge,
      exB'.wireAt kCut e = (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e := by
    intro e
    -- Get the unique `.receive e .marker` step `rM` and its unique matching `.send e .marker` step `sM < rM`.
    obtain ⟨rM, _, hrMAct⟩ := cl_markerRecvd_has_recv ex e ⟨ex.acts.length, Nat.lt_succ_self _⟩ (hAllMarkers e)
    obtain ⟨sM, hsMLt, hsMAct, hRankM, _⟩ := ex.fifo_matching_send hrMAct
    -- (A) `edgeSends e preActs = clProjectWire (edgeSends e (ex.acts.take sM.1))`!
    have hSendsEq : edgeSends e preActs = clProjectWire (edgeSends e (ex.acts.take sM.1)) := by
      -- Express both sides as `filterMap` over `List.finRange ex.acts.length`? Even simpler:
      -- `edgeSends e preActs` is the messages of `.send e (.base m)` at `orig ∈ baseIndices` with `C = true`,
      -- and for `.send e (.base m)` at `orig`, `snapped = false ↔ orig < sM`!
      have hSendPreIff : ∀ (i : Fin exB.acts.length) (m : M),
          exB.acts[i.1] = .send e m →
          (C i = true ↔ ((baseIndices ex)[i.1]'(hLen.symm ▸ i.2)).1 < sM.1) := by
        intro i m hSendB
        let oi := (baseIndices ex)[i.1]'(hLen.symm ▸ i.2)
        have hSendCL : ex.acts[oi.1] = .send e (.base m) := by
          have hP := baseIndices_proj_at ex exB hActsB hLen i; rw [hSendB] at hP
          cases hA : ex.acts[oi.1] with
          | send e' cm =>
            rw [hA] at hP; cases cm with
            | base m' => simp [clProjectAct] at hP; rcases hP with ⟨rfl, rfl⟩; rfl
            | marker => simp [clProjectAct] at hP
          | receive _ cm => rw [hA] at hP; cases cm <;> simp [clProjectAct] at hP
          | invoke _ _ => rw [hA] at hP; simp [clProjectAct] at hP
          | respond _ _ => rw [hA] at hP; simp [clProjectAct] at hP
          | stop _ => rw [hA] at hP; simp [clProjectAct] at hP
          | internal _ cl => rw [hA] at hP; cases cl <;> simp [clProjectAct] at hP
        have hOiNe : oi.1 ≠ sM.1 := by
          intro hEq; have hA : ex.acts[oi.1] = ex.acts[sM.1] := by congr 1
          rw [hA, hsMAct] at hSendCL; simp at hSendCL
        have hOwnS : owner G ex.acts[oi.1] = G.source e := by rw [hSendCL]; rfl
        have hCeq : (C i = true) ↔ (ex.nodeAt ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ (G.source e)).snapped = false := by
          simp only [C, clPreSnapCut, Bool.not_eq_true']; rw [hOwnS]
        rw [hCeq]
        constructor
        · intro hNotSnap
          by_contra hGe
          have hsMLtOi : sM.1 < oi.1 := by omega
          have hStepSM := ex.node_step_at sM (G.source e)
          rw [hsMAct] at hStepSM
          simp only [owner, ↓reduceIte, clEndpoints, clProcess] at hStepSM
          have hSnapSM : (ex.nodeAt ⟨sM.1, Nat.lt_succ_of_lt sM.2⟩ (G.source e)).snapped = true := hStepSM.2.1
          have hSnapOi := (cl_snapped_mono ex (G.source e) (t2 := ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩) (Nat.le_of_lt hsMLtOi) hSnapSM).1
          exact absurd hSnapOi (by rw [hNotSnap]; decide)
        · intro hOiLt
          by_contra hSnap
          have hSnapT := Bool.eq_true_of_not_eq_false hSnap
          have hStepOi := ex.node_step_at oi (G.source e)
          rw [hSendCL] at hStepOi
          simp only [owner, ↓reduceIte, clEndpoints, clProcess] at hStepOi
          have hMSent := hStepOi.2.1 hSnapT
          obtain ⟨sM', hsM'Lt, hsM'Act⟩ := cl_markerSent_has_send ex e ⟨oi.1, Nat.lt_succ_of_lt oi.2⟩ hMSent
          have hLt' : sM'.1 < oi.1 := hsM'Lt
          have hSame := cl_marker_send_unique ex e hsM'Act hsMAct
          subst hSame; omega
      -- Rewrite `edgeSends e preActs` and `clProjectWire (edgeSends e (ex.acts.take sM.1))` as maps over `List.finRange ex.acts.length`!
      let fSend (i : Fin ex.acts.length) : Option M :=
        match ex.acts[i.1] with | .send e' (.base m) => if e' = e then some m else none | _ => none
      have hRHS : clProjectWire (edgeSends e (ex.acts.take sM.1)) =
          ((List.finRange ex.acts.length).take sM.1).filterMap fSend := by
        have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun x => ex.acts[x.1]) := by
          apply List.ext_getElem <;> simp
        have hTake : ex.acts.take sM.1 = ((List.finRange ex.acts.length).take sM.1).map (fun x => ex.acts[x.1]) := by
          rw [List.map_take, ← hActsFin]
        rw [hTake]
        have hAux : ∀ l : List (Fin ex.acts.length),
            clProjectWire (edgeSends e (l.map (fun x => ex.acts[x.1]))) = l.filterMap fSend := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            rw [List.map_cons, List.filterMap_cons]
            have hE : edgeSends e (ex.acts[a.1] :: tl.map (fun x => ex.acts[x.1])) =
                edgeSends e [ex.acts[a.1]] ++ edgeSends e (tl.map (fun x => ex.acts[x.1])) :=
              by unfold edgeSends; rw [← List.filterMap_append]; rfl
            rw [hE, clProjectWire, List.filterMap_append]
            change clProjectWire (edgeSends e [ex.acts[a.1]]) ++
                clProjectWire (edgeSends e (tl.map (fun x => ex.acts[x.1]))) = _
            rw [ih]
            dsimp only [fSend]
            cases ex.acts[a.1] with
            | send e' cm =>
              cases cm with
              | base m => by_cases he : e' = e <;> simp [he, edgeSends, clProjectWire]
              | marker => by_cases he : e' = e <;> simp [he, edgeSends, clProjectWire]
            | receive _ _ => simp [edgeSends, clProjectWire]
            | invoke _ _ => simp [edgeSends, clProjectWire]
            | respond _ _ => simp [edgeSends, clProjectWire]
            | stop _ => simp [edgeSends, clProjectWire]
            | internal _ _ => simp [edgeSends, clProjectWire]
        exact hAux _
      have hLHS : edgeSends e preActs =
          ((List.finRange ex.acts.length).filter (fun i => i.1 < sM.1)).filterMap fSend := by
        -- Show `preIdx.map (fun k => (baseIndices ex)[k.1])` filtered to `fSend` equals `((finRange).filter (< sM)).filterMap fSend`!
        let idxPre := preIdx.map (fun k => (baseIndices ex)[k.1]'(hLen.symm ▸ k.2))
        have hPreMap : edgeSends e preActs = idxPre.filterMap fSend := by
          dsimp only [edgeSends, preActs, idxPre]
          rw [List.filterMap_map, List.filterMap_map]
          apply List.filterMap_congr
          intro k _
          have hP := baseIndices_proj_at ex exB hActsB hLen k
          dsimp only [Function.comp_apply, fSend]
          cases hA : ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] with
          | send e' cm =>
            rw [hA] at hP; cases cm with
            | base m => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | marker => simp [clProjectAct] at hP
          | receive _ cm =>
            rw [hA] at hP; cases cm with
            | base _ => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | marker => simp [clProjectAct] at hP
          | invoke _ _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | respond _ _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | stop _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | internal _ cl =>
            rw [hA] at hP; cases cl with
            | base _ => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | snapInit => simp [clProjectAct] at hP
        rw [hPreMap]
        -- Filter both index lists by `(fSend ·).isSome` and show equality via `List.Perm.eq_of_pairwise`!
        have hFilterMap_eq : ∀ (l1 l2 : List (Fin ex.acts.length)),
            l1.filter (fun i => (fSend i).isSome) = l2.filter (fun i => (fSend i).isSome) →
            l1.filterMap fSend = l2.filterMap fSend := by
          intro l1 l2 hEq
          have h1 : ∀ l : List (Fin ex.acts.length),
              l.filterMap fSend = (l.filter (fun i => (fSend i).isSome)).filterMap fSend := by
            intro l; induction l with
            | nil => rfl
            | cons a tl ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hF : fSend a <;> simp [hF, ih]
          rw [h1 l1, h1 l2, hEq]
        apply hFilterMap_eq
        let A := idxPre.filter (fun i => (fSend i).isSome)
        let B := ((List.finRange ex.acts.length).filter (fun i => i.1 < sM.1)).filter (fun i => (fSend i).isSome)
        have hPwPre : idxPre.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
          dsimp only [idxPre, preIdx]
          rw [List.pairwise_map]
          have hFinB : (List.finRange exB.acts.length).Pairwise (fun a b : Fin exB.acts.length => a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
          refine (hFinB.filter _).imp ?_
          intro a b hab
          exact (List.pairwise_iff_getElem.mp hIdxPw) a.1 b.1 (hLen.symm ▸ a.2) (hLen.symm ▸ b.2) hab
        have hPwA : A.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hPwPre.filter _
        have hPwB : B.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := (hFinPw.filter _).filter _
        have hPerm : A.Perm B := by
          rw [List.perm_ext_iff_of_nodup (hPwA.imp fun h => Fin.ne_of_lt h)
                (hPwB.imp fun h => Fin.ne_of_lt h)]
          intro q
          simp only [A, B, idxPre, preIdx, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
            decide_eq_true_eq]
          constructor
          · rintro ⟨⟨k, hCk, rfl⟩, hSome⟩
            refine ⟨?_, hSome⟩
            cases hA : ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] with
            | send e' cm =>
              cases cm with
              | base m =>
                simp only [fSend, hA] at hSome
                by_cases he : e' = e
                · subst he
                  have hSendB : exB.acts[k.1] = .send e' m := by
                    have hP := baseIndices_proj_at ex exB hActsB hLen k
                    rw [hA] at hP; simp [clProjectAct] at hP; exact hP.symm
                  exact (hSendPreIff k m hSendB).mp hCk
                · simp [he] at hSome
              | marker => simp [fSend, hA] at hSome
            | _ => simp [fSend, hA] at hSome
          · rintro ⟨hqLt, hSome⟩
            have hSendQ : ∃ m, ex.acts[q.1] = .send e (.base m) := by
              cases hA : ex.acts[q.1] with
              | send e' cm =>
                cases cm with
                | base m =>
                  simp only [fSend, hA] at hSome
                  by_cases he : e' = e
                  · subst he; exact ⟨m, rfl⟩
                  · simp [he] at hSome
                | marker => simp [fSend, hA] at hSome
              | _ => simp [fSend, hA] at hSome
            obtain ⟨m, hmQ⟩ := hSendQ
            have hqMem : q ∈ baseIndices ex := by simp [baseIndices, hmQ, clProjectAct]
            obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hqMem
            have hkB : k < exB.acts.length := hLen ▸ hk
            have hSendB : exB.acts[k]'hkB = .send e m := by
              have hP := baseIndices_proj_at ex exB hActsB hLen ⟨k, hkB⟩
              simp only [hkEq, hmQ, clProjectAct] at hP; injection hP with h; exact h.symm
            have hCk : C ⟨k, hkB⟩ = true := (hSendPreIff ⟨k, hkB⟩ m hSendB).mpr (by simpa [hkEq] using hqLt)
            exact ⟨⟨⟨k, hkB⟩, hCk, hkEq⟩, hSome⟩
        exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwA hPwB
      -- And `(finRange.take sM).filterMap fSend = (finRange.filter (< sM)).filterMap fSend`!
      have hTakeEqFilter : (List.finRange ex.acts.length).take sM.1 =
          (List.finRange ex.acts.length).filter (fun i => decide (i.1 < sM.1)) := by
        have hPw1 := hFinPw.sublist (List.take_sublist sM.1 _)
        have hPw2 := hFinPw.filter (fun i : Fin ex.acts.length => decide (i.1 < sM.1))
        have hPerm : ((List.finRange ex.acts.length).take sM.1).Perm
            ((List.finRange ex.acts.length).filter (fun i => decide (i.1 < sM.1))) := by
          rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
                (hPw2.imp fun h => Fin.ne_of_lt h)]
          intro q
          simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          exact mem_take_finRange
        exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPw2
      rw [hLHS, hRHS, hTakeEqFilter]
    -- (B) `clProjectWire (edgeRecvs e (ex.acts.take rM.1)) = edgeRecvs e preActs ++ (ex.nodeAt final (G.target e)).chanLog e`!
    have hRecvsEq : clProjectWire (edgeRecvs e (ex.acts.take rM.1)) =
        edgeRecvs e preActs ++ (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e := by
      -- Prove by induction on `t ≤ ex.acts.length`:
      -- `(ex.nodeAt t (G.target e)).chanLog e = ((finRange.take t).filter (fun i => i.1 < rM.1 ∧ snapped_at_i)).filterMap fRecv`!
      let fRecv (i : Fin ex.acts.length) : Option M :=
        match ex.acts[i.1] with | .receive e' (.base m) => if e' = e then some m else none | _ => none
      have hChanLogAt := cl_chanLog_eq_filterMap ex e rM hrMAct
      -- Now express `edgeRecvs e preActs` as `((finRange.take rM).filter (!snapped)).filterMap fRecv`!
      have hRecvsPre : edgeRecvs e preActs =
          (((List.finRange ex.acts.length).take rM.1).filter
            (fun i => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filterMap fRecv := by
        let idxPre := preIdx.map (fun k => (baseIndices ex)[k.1]'(hLen.symm ▸ k.2))
        have hPreMap : edgeRecvs e preActs = idxPre.filterMap fRecv := by
          dsimp only [edgeRecvs, preActs, idxPre]
          rw [List.filterMap_map, List.filterMap_map]
          apply List.filterMap_congr
          intro k _
          have hP := baseIndices_proj_at ex exB hActsB hLen k
          dsimp only [Function.comp_apply, fRecv]
          cases hA : ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] with
          | send _ cm =>
            rw [hA] at hP; cases cm with
            | base _ => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | marker => simp [clProjectAct] at hP
          | receive e' cm =>
            rw [hA] at hP; cases cm with
            | base m => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | marker => simp [clProjectAct] at hP
          | invoke _ _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | respond _ _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | stop _ => rw [hA] at hP; simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
          | internal _ cl =>
            rw [hA] at hP; cases cl with
            | base _ => simp only [clProjectAct, Option.some.injEq] at hP; rw [← hP]
            | snapInit => simp [clProjectAct] at hP
        rw [hPreMap]
        have hFilterMap_eq : ∀ (l1 l2 : List (Fin ex.acts.length)),
            l1.filter (fun i => (fRecv i).isSome) = l2.filter (fun i => (fRecv i).isSome) →
            l1.filterMap fRecv = l2.filterMap fRecv := by
          intro l1 l2 hEq
          have h1 : ∀ l : List (Fin ex.acts.length),
              l.filterMap fRecv = (l.filter (fun i => (fRecv i).isSome)).filterMap fRecv := by
            intro l; induction l with
            | nil => rfl
            | cons a tl ih =>
              simp only [List.filterMap_cons, List.filter_cons]
              cases hF : fRecv a <;> simp [hF, ih]
          rw [h1 l1, h1 l2, hEq]
        apply hFilterMap_eq
        let A := idxPre.filter (fun i => (fRecv i).isSome)
        let B := (((List.finRange ex.acts.length).take rM.1).filter
          (fun i => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filter
          (fun i => (fRecv i).isSome)
        have hPwPre : idxPre.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
          dsimp only [idxPre, preIdx]
          rw [List.pairwise_map]
          have hFinB : (List.finRange exB.acts.length).Pairwise (fun a b : Fin exB.acts.length => a.1 < b.1) := by
            rw [List.pairwise_iff_getElem]; intro a b _ _ hab; simp [hab]
          refine (hFinB.filter _).imp ?_
          intro a b hab
          exact (List.pairwise_iff_getElem.mp hIdxPw) a.1 b.1 (hLen.symm ▸ a.2) (hLen.symm ▸ b.2) hab
        have hPwA : A.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := hPwPre.filter _
        have hPwB : B.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
          ((hFinPw.sublist (List.take_sublist _ _)).filter _).filter _
        have hMemTake : ∀ (p : Fin ex.acts.length),
            p ∈ (List.finRange ex.acts.length).take rM.1 ↔ p.1 < rM.1 := fun _ => mem_take_finRange
        have hPerm : A.Perm B := by
          rw [List.perm_ext_iff_of_nodup (hPwA.imp fun h => Fin.ne_of_lt h)
                (hPwB.imp fun h => Fin.ne_of_lt h)]
          intro q
          simp only [A, B, idxPre, preIdx, List.mem_filter, List.mem_map, List.mem_finRange, true_and,
            hMemTake, Bool.not_eq_true']
          constructor
          · rintro ⟨⟨k, hCk, rfl⟩, hSome⟩
            have hRecvQ : ∃ m, ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] = .receive e (.base m) := by
              cases hA : ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] with
              | receive e' cm =>
                cases cm with
                | base m =>
                  simp only [fRecv, hA] at hSome
                  by_cases he : e' = e
                  · subst he; exact ⟨m, rfl⟩
                  · simp [he] at hSome
                | marker => simp [fRecv, hA] at hSome
              | _ => simp [fRecv, hA] at hSome
            obtain ⟨m, hmQ⟩ := hRecvQ
            have hSnF : (ex.nodeAt ⟨((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1, Nat.lt_succ_of_lt ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).2⟩ (G.target e)).snapped = false := by
              have h1 : (ex.nodeAt ⟨((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1, Nat.lt_succ_of_lt ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).2⟩
                  (owner G ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1])).snapped = false := by
                simpa [C, clPreSnapCut] using hCk
              have hOwnT : owner G ex.acts[((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1] = G.target e := by rw [hmQ]; rfl
              rwa [hOwnT] at h1
            have hLt : ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1 < rM.1 := by
              by_contra hGe
              have hNe : ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1 ≠ rM.1 := by
                intro hEq; simp [hEq, hrMAct] at hmQ
              have hrMLt : rM.1 < ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1 := by omega
              have hSn := (cl_snapped_mono ex (G.target e) (t2 := ⟨((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).1, Nat.lt_succ_of_lt ((baseIndices ex)[k.1]'(hLen.symm ▸ k.2)).2⟩) (Nat.succ_le_of_lt hrMLt)
                (cl_receive_marker_sets_snapped ex e hrMAct).1).1
              exact absurd hSn (by simp [hSnF])
            exact ⟨⟨hLt, hSnF⟩, hSome⟩
          · rintro ⟨⟨_, hSnF⟩, hSome⟩
            have hRecvQ : ∃ m, ex.acts[q.1] = .receive e (.base m) := by
              cases hA : ex.acts[q.1] with
              | receive e' cm =>
                cases cm with
                | base m =>
                  simp only [fRecv, hA] at hSome
                  by_cases he : e' = e
                  · subst he; exact ⟨m, rfl⟩
                  · simp [he] at hSome
                | marker => simp [fRecv, hA] at hSome
              | _ => simp [fRecv, hA] at hSome
            obtain ⟨m, hmQ⟩ := hRecvQ
            have hqMem : q ∈ baseIndices ex := by simp [baseIndices, hmQ, clProjectAct]
            obtain ⟨k, hk, hkEq⟩ := List.mem_iff_getElem.mp hqMem
            have hkB : k < exB.acts.length := hLen ▸ hk
            have hCk : C ⟨k, hkB⟩ = true := by
              simp only [C, clPreSnapCut, Bool.not_eq_true']
              have hActEq : ex.acts[((baseIndices ex)[k]'hk).1] = ex.acts[q.1] :=
                congrArg (fun x : Fin ex.acts.length => ex.acts[x.1]) hkEq
              have hOwnT : owner G ex.acts[((baseIndices ex)[k]'hk).1] = G.target e := by rw [hActEq, hmQ]; rfl
              rw [hOwnT]
              simpa [hkEq] using hSnF
            exact ⟨⟨⟨k, hkB⟩, hCk, hkEq⟩, hSome⟩
        exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwA hPwB
      -- Also `clProjectWire (edgeRecvs e (ex.acts.take rM.1)) = ((finRange.take rM).filterMap fRecv)`!
      have hLHS : clProjectWire (edgeRecvs e (ex.acts.take rM.1)) =
          ((List.finRange ex.acts.length).take rM.1).filterMap fRecv := by
        have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun x => ex.acts[x.1]) := by
          apply List.ext_getElem <;> simp
        have hTake : ex.acts.take rM.1 = ((List.finRange ex.acts.length).take rM.1).map (fun x => ex.acts[x.1]) := by
          rw [List.map_take, ← hActsFin]
        rw [hTake]
        have hAux : ∀ l : List (Fin ex.acts.length),
            clProjectWire (edgeRecvs e (l.map (fun x => ex.acts[x.1]))) = l.filterMap fRecv := by
          intro l; induction l with
          | nil => rfl
          | cons a tl ih =>
            rw [List.map_cons, List.filterMap_cons]
            have hE : edgeRecvs e (ex.acts[a.1] :: tl.map (fun x => ex.acts[x.1])) =
                edgeRecvs e [ex.acts[a.1]] ++ edgeRecvs e (tl.map (fun x => ex.acts[x.1])) :=
              by unfold edgeRecvs; rw [← List.filterMap_append]; rfl
            rw [hE, clProjectWire, List.filterMap_append]
            change clProjectWire (edgeRecvs e [ex.acts[a.1]]) ++
                clProjectWire (edgeRecvs e (tl.map (fun x => ex.acts[x.1]))) = _
            rw [ih]
            dsimp only [fRecv]
            cases ex.acts[a.1] with
            | receive e' cm =>
              cases cm with
              | base m => by_cases he : e' = e <;> simp [he, edgeRecvs, clProjectWire]
              | marker => by_cases he : e' = e <;> simp [he, edgeRecvs, clProjectWire]
            | send _ _ => simp [edgeRecvs, clProjectWire]
            | invoke _ _ => simp [edgeRecvs, clProjectWire]
            | respond _ _ => simp [edgeRecvs, clProjectWire]
            | stop _ => simp [edgeRecvs, clProjectWire]
            | internal _ _ => simp [edgeRecvs, clProjectWire]
        exact hAux _
      -- And `chanLog` at `ex.acts.length` equals `((finRange.take rM).filter snapped).filterMap fRecv`!
      have hChanFinal : (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e =
          (((List.finRange ex.acts.length).take rM.1).filter
            (fun i => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).filterMap fRecv := by
        have hTL : (List.finRange ex.acts.length).take ex.acts.length = List.finRange ex.acts.length :=
          List.take_of_length_le (by simp)
        rw [hChanLogAt ex.acts.length le_rfl, hTL]
        congr 1
        have hPw1 := hFinPw.filter (fun i : Fin ex.acts.length =>
          decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)
        have hPw2 := (hFinPw.sublist (List.take_sublist rM.1 _)).filter
          (fun i : Fin ex.acts.length => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)
        have hMemTake : ∀ (p : Fin ex.acts.length),
            p ∈ (List.finRange ex.acts.length).take rM.1 ↔ p.1 < rM.1 := fun _ => mem_take_finRange
        have hPerm : ((List.finRange ex.acts.length).filter
            (fun i => decide (i.1 < rM.1) && (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).Perm
            (((List.finRange ex.acts.length).take rM.1).filter
              (fun i => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)) := by
          rw [List.perm_ext_iff_of_nodup (hPw1.imp fun h => Fin.ne_of_lt h)
                (hPw2.imp fun h => Fin.ne_of_lt h)]
          intro q
          simp [List.mem_filter, hMemTake]
        exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPw1 hPw2
      -- Finally, since `snapped` is monotone (`false` then `true`), `finRange.take rM` splits cleanly into
      -- `(filter (!snapped)) ++ (filter snapped)`!
      have hSplitSnap : (List.finRange ex.acts.length).take rM.1 =
          ((List.finRange ex.acts.length).take rM.1).filter
            (fun i => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped) ++
          ((List.finRange ex.acts.length).take rM.1).filter
            (fun i => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped) := by
        have hPwL := hFinPw.sublist (List.take_sublist rM.1 _)
        have hPw1 := hPwL.filter (fun i : Fin ex.acts.length => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)
        have hPw2 := hPwL.filter (fun i : Fin ex.acts.length => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)
        have hPwR : (((List.finRange ex.acts.length).take rM.1).filter
            (fun i => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped) ++
          ((List.finRange ex.acts.length).take rM.1).filter
            (fun i => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)).Pairwise
            (fun a b : Fin ex.acts.length => a.1 < b.1) := by
          rw [List.pairwise_append]
          refine ⟨hPw1, hPw2, ?_⟩
          intro a ha b hb
          simp only [List.mem_filter, Bool.not_eq_true'] at ha hb
          by_contra hGe
          have hbLe : b.1 ≤ a.1 := Nat.le_of_not_lt hGe
          have hSnA := (cl_snapped_mono ex (G.target e) (t2 := ⟨a.1, Nat.lt_succ_of_lt a.2⟩) hbLe hb.2).1
          exact absurd hSnA (by simp [ha.2])
        have hPerm : ((List.finRange ex.acts.length).take rM.1).Perm
            (((List.finRange ex.acts.length).take rM.1).filter
              (fun i => !(ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped) ++
            ((List.finRange ex.acts.length).take rM.1).filter
              (fun i => (ex.nodeAt ⟨i.1, Nat.lt_succ_of_lt i.2⟩ (G.target e)).snapped)) := by
          rw [List.perm_ext_iff_of_nodup (hPwL.imp fun h => Fin.ne_of_lt h)
                (hPwR.imp fun h => Fin.ne_of_lt h)]
          intro q
          simp only [List.mem_append, List.mem_filter, Bool.not_eq_true']
          constructor
          · intro hq
            cases hS : (ex.nodeAt ⟨q.1, Nat.lt_succ_of_lt q.2⟩ (G.target e)).snapped
            · left; exact ⟨hq, rfl⟩
            · right; exact ⟨hq, rfl⟩
          · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
        exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwL hPwR
      rw [hLHS, hRecvsPre, hChanFinal, ← List.filterMap_append, ← hSplitSnap]
    -- (C) Combine (A), (B), and `fifo_matching_prefix_eq` via `List.append_cancel_left`!
    have hPrefixEq := fifo_matching_prefix_eq ex hsMLt hRankM
    have hWireEq1 : edgeRecvs e preActs ++ (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e =
        edgeSends e preActs := by
      rw [← hRecvsEq, hPrefixEq, ← hSendsEq]
    have hWireEq2 := hWireCut e
    have hBoth : edgeRecvs e preActs ++ exB'.wireAt kCut e =
        edgeRecvs e preActs ++ (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e := by
      rw [← hWireEq2, hWireEq1]
    exact List.append_cancel_left hBoth
  -- Step 3: Assemble all conclusions!
  have hWireCutRec : ∀ e : Edge,
      edgeSends e preActs = edgeRecvs e preActs ++ (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).chanLog e := by
    intro e
    have h1 := hWireCut e
    have h2 := hWireSnap e
    exact h1.trans (congrArg (edgeRecvs e preActs ++ ·) h2)
  refine ⟨exB, exB', hLen, kCut, hActsB, hStepProj, hNodeFront, hWireCutRec,
    hInitB'.trans hInitB, hFinB'.trans hFinB, fun u => by rw [hNodeB' u, hActsB], ?_, hNodeSnap⟩
  funext c
  cases c with
  | inl u =>
    simp only [clRecordedConfig]
    rw [hNodeSnap u]; rfl
  | inr e =>
    exact hWireSnap e

theorem chandyLamport_recorded_eq_cut_config {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (clEndpoints P))
    (hAllSnapped : ∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapped = true)
    (hAllMarkers : ∀ e : Edge, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ (G.target e)).markerRecvd e = true) :
    ∃ (exB' : FinExec P) (kCut : Fin (exB'.acts.length + 1)),
      exB'.states 0 = clProjectConfig (ex.states 0) ∧
      exB'.states ⟨exB'.acts.length, Nat.lt_succ_self _⟩ =
        clProjectConfig (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩) ∧
      (∀ u : Node, nodeActs G u exB'.acts = nodeActs G u (ex.acts.filterMap clProjectAct)) ∧
      exB'.states kCut = clRecordedConfig ex ∧
      (∀ u : Node, (ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u).snapState =
        some (exB'.nodeAt kCut u)) := by
  obtain ⟨_, exB', _, kCut, _, _, _, _, hInit, hFin, hNode, hRec, hSnap⟩ :=
    chandyLamport_recorded_cut_spec ex hAllSnapped hAllMarkers
  exact ⟨exB', kCut, hInit, hFin, hNode, hRec, hSnap⟩

/-! ## §3. Weak-Fairness Snapshot Termination -/

/-- Directed reachability in topology `G`: `u` can reach `v` via a directed path of edges. -/
def DirectedReachable (G : Topology Node Edge) : Node → Node → Prop :=
  Relation.ReflTransGen (fun u v => ∃ e : Edge, G.source e = u ∧ G.target e = v)

/-- A topology `G` is **strongly connected** if every node is directed-reachable from every other node. -/
def StronglyConnected (G : Topology Node Edge) : Prop :=
  ∀ u v : Node, DirectedReachable G u v

/-- An infinite execution of `clNetwork P` with per-edge marker-send fairness and FIFO delivery fairness. -/
structure CLFairRun {G : Topology Node Edge} {State : Node → Type}
    (P : Endpoints G State M Input Output Local) where
  state : Nat → (c : Component Node Edge) → LocalState (fun v => CLState Edge M (State v)) (CLMsg M) c
  act : Nat → Action Node Edge (CLMsg M) Input Output (CLLocal Local)
  init : (clNetwork P).initial (state 0)
  step : ∀ k : Nat, (clNetwork P).step (state k) (act k) (state (k + 1))
  /-- Per-edge marker-send weak fairness: if `G.source e` is snapped and has not yet sent `.marker`
  on `e` from step `k0` onward, it eventually sends `.marker` on `e`. -/
  fair_marker_send : ∀ (e : Edge) (k0 : Nat),
    (∀ k ≥ k0, (state k (.inl (G.source e))).snapped = true ∧
      (state k (.inl (G.source e))).markerSent e = false) →
    ∃ k ≥ k0, act k = .send e .marker
  /-- Per-edge FIFO delivery weak fairness: if channel `e` stays nonempty from step `k0` onward,
  a `.receive e _` step eventually occurs on `e`. -/
  fair_fifo_recv : ∀ (e : Edge) (k0 : Nat),
    (∀ k ≥ k0, state k (.inr e) ≠ []) →
    ∃ k ≥ k0, ∃ cm : CLMsg M, act k = .receive e cm

private lemma clFairRun_snapped_mono {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (r : CLFairRun P) (u : Node) {a b : Nat} (hab : a ≤ b)
    (hS : (r.state a (.inl u)).snapped = true) :
    (r.state b (.inl u)).snapped = true := by
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hab; subst this; exact hS
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hLt
    · exact hS
    · have hPrev := ih (Nat.lt_succ_iff.mp hLt)
      have hComp := (r.step k).2 (.inl u)
      have hPartIff := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) u (r.act k)
      by_cases hOwn : owner G (r.act k) = u
      · have hR := hPartIff.mpr hOwn
        simp only [Participates, hR, ↓reduceIte] at hComp
        exact (clProcess_snapped_step hComp hPrev).1
      · have hNP : (family (clEndpoints P) (.inl u)).role (r.act k) = .absent :=
          Classical.byContradiction fun h => hOwn (hPartIff.mp h)
        simp only [Participates, hNP, ↓reduceIte] at hComp
        exact (congrArg CLState.snapped hComp).trans hPrev

private lemma clFairRun_markerRecvd_mono {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (r : CLFairRun P) (e : Edge) {a b : Nat} (hab : a ≤ b)
    (hR : (r.state a (.inl (G.target e))).markerRecvd e = true) :
    (r.state b (.inl (G.target e))).markerRecvd e = true := by
  induction b with
  | zero => have : a = 0 := Nat.le_zero.mp hab; subst this; exact hR
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hLt
    · exact hR
    · have hPrev := ih (Nat.lt_succ_iff.mp hLt)
      have hComp := (r.step k).2 (.inl (G.target e))
      have hPartIff := FinExec.owner_eq_iff_role_ne_absent (clEndpoints P) (G.target e) (r.act k)
      by_cases hOwn : owner G (r.act k) = G.target e
      · have hR1 := hPartIff.mpr hOwn
        simp only [Participates, hR1, ↓reduceIte] at hComp
        exact (clProcess_markerRecvd_step e hComp).1 hPrev
      · have hNP : (family (clEndpoints P) (.inl (G.target e))).role (r.act k) = .absent :=
          Classical.byContradiction fun h => hOwn (hPartIff.mp h)
        simp only [Participates, hNP, ↓reduceIte] at hComp
        exact (congrArg (fun st => st.markerRecvd e) hComp).trans hPrev

/-- Once `.marker` is in channel `e` (or `markerRecvd e = true`), by FIFO delivery fairness
`markerRecvd e` eventually becomes `true` (and `G.target e` snaps). -/
def CLFairRun.wireAt {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (r : CLFairRun P) (k : Nat) (e : Edge) : List (CLMsg M) :=
  r.state k (.inr e)

private lemma clFairRun_marker_delivered {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (r : CLFairRun P) (e : Edge) :
    ∀ (d : Nat) (k : Nat),
      (∃ (hd : d < (r.wireAt k e).length), (r.wireAt k e)[d]'hd = .marker) →
      ∃ k' ≥ k, (r.state k' (.inl (G.target e))).snapped = true ∧
        (r.state k' (.inl (G.target e))).markerRecvd e = true := by
  intro d
  induction d with
  | zero =>
    intro k ⟨hd, hHead⟩
    -- Either a `.receive e _` happens at some `k1 ≥ k`, or the wire stays nonempty forever (impossible by `fair_fifo_recv`)!
    have hExRecv : ∃ k1 ≥ k, ∃ cm : CLMsg M, r.act k1 = .receive e cm := by
      by_contra hNo
      have hNE : ∀ j ≥ k, r.wireAt j e ≠ [] := by
        intro j hj
        induction j with
        | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact List.ne_nil_of_length_pos (by omega)
        | succ m ih =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact List.ne_nil_of_length_pos (by omega)
          · have hPrev := ih (Nat.lt_succ_iff.mp hLt)
            have hW := (r.step m).2 (.inr e)
            cases hA : r.act m with
            | send e' cm =>
              by_cases he : e' = e
              · subst he
                have hP : (family (clEndpoints P) (.inr e')).role (.send e' cm) ≠ .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener]
                rw [hA] at hW
                have hWEq : r.wireAt (m + 1) e' = r.wireAt m e' ++ [cm] := by
                  simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hW
                rw [hWEq]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              · have hNP : (family (clEndpoints P) (.inr e)).role (.send e' cm)  = .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener, he]
                rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
            | receive e' cm =>
              by_cases he : e' = e
              · subst he; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, cm, hA⟩ hNo
              · have hNP : (family (clEndpoints P) (.inr e)).role (.receive e' cm)  = .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener, he]
                rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
            | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
              have hNP : (family (clEndpoints P) (.inr e)).role (r.act m)  = .absent := by
                rw [hA, family_role]; simp [role, PointToPoint.control, listener]
              simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
      exact hNo (r.fair_fifo_recv e k hNE)
    classical
    let k1 := Nat.find hExRecv
    have hk1Spec := Nat.find_spec hExRecv
    obtain ⟨hk1Ge, cm, hActK1⟩ := hk1Spec
    -- Until `k1`, the head of `r.wireAt j e` remains `.marker`!
    have hHeadStill : ∀ j, k ≤ j → j ≤ k1 →
        ∃ (hj : 0 < (r.wireAt j e).length), (r.wireAt j e)[0]'hj = .marker := by
      intro j hj1 hj2
      induction j with
      | zero =>
        have : k = 0 := Nat.le_zero.mp hj1; subst this; exact ⟨hd, hHead⟩
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hLt
        · exact ⟨hd, hHead⟩
        · obtain ⟨hmLen, hmHead⟩ := ih (Nat.lt_succ_iff.mp hLt) (Nat.le_of_lt hj2)
          have hNoM : ¬ ∃ cm', r.act m = .receive e cm' := by
            intro ⟨cm', hR⟩
            exact Nat.find_min hExRecv (show m < k1 by omega) ⟨Nat.lt_succ_iff.mp hLt, cm', hR⟩
          have hW := (r.step m).2 (.inr e)
          cases hA : r.act m with
          | send e' cm' =>
            by_cases he : e' = e
            · subst he
              have hP : (family (clEndpoints P) (.inr e')).role (.send e' cm') ≠ .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener]
              rw [hA] at hW
              have hWEq : r.wireAt (m + 1) e' = r.wireAt m e' ++ [cm'] := by
                simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hW
              refine ⟨by rw [hWEq, List.length_append]; omega, ?_⟩
              simp only [hWEq, List.getElem_append_left hmLen, hmHead]
            · have hNP : (family (clEndpoints P) (.inr e)).role (.send e' cm')  = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW
              have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
              exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmHead⟩
          | receive e' cm' =>
            by_cases he : e' = e
            · subst he; exact absurd ⟨cm', hA⟩ hNoM
            · have hNP : (family (clEndpoints P) (.inr e)).role (.receive e' cm')  = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW
              have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
              exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmHead⟩
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            have hNP : (family (clEndpoints P) (.inr e)).role (r.act m)  = .absent := by
              rw [hA, family_role]; simp [role, PointToPoint.control, listener]
            simp only [Participates, hNP, ↓reduceIte] at hW
            have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
            exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmHead⟩
    obtain ⟨hk1Len, hk1Head⟩ := hHeadStill k1 hk1Ge le_rfl
    have hWK1 := (r.step k1).2 (.inr e)
    have hPW : (family (clEndpoints P) (.inr e)).role (.receive e cm) ≠ .absent := by
      rw [family_role]; simp [role, PointToPoint.control]
    rw [hActK1] at hWK1
    have hWK1Eq : r.wireAt k1 e = cm :: r.wireAt (k1 + 1) e := by
      simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hWK1
    clear hWK1; rename' hWK1Eq => hWK1
    have hCmEq : cm = .marker := by
      simp only [hWK1, List.getElem_cons_zero] at hk1Head; exact hk1Head
    subst hCmEq
    have hNK1 := (r.step k1).2 (.inl (G.target e))
    have hPN : (family (clEndpoints P) (.inl (G.target e))).role (.receive e .marker) ≠ .absent := by
      rw [family_role]; simp [role, PointToPoint.control, listener]
    rw [hActK1] at hNK1; simp only [Participates, hPN, ↓reduceIte] at hNK1
    simp only [family, clEndpoints, clProcess] at hNK1
    refine ⟨k1 + 1, by omega, ?_⟩
    rw [hNK1.2]
    split_ifs with hF
    · simp [Function.update]
    · simp [Function.update, Bool.eq_true_of_not_eq_false hF]
  | succ d ih =>
    intro k ⟨hd, hAtD⟩
    -- Wait for the first `.receive e _` at `k1 ≥ k`; at `k1 + 1`, `.marker` moves to index `d`!
    have hExRecv : ∃ k1 ≥ k, ∃ cm : CLMsg M, r.act k1 = .receive e cm := by
      by_contra hNo
      have hNE : ∀ j ≥ k, r.wireAt j e ≠ [] := by
        intro j hj
        induction j with
        | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact List.ne_nil_of_length_pos (by omega)
        | succ m ihj =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact List.ne_nil_of_length_pos (by omega)
          · have hPrev := ihj (Nat.lt_succ_iff.mp hLt)
            have hW := (r.step m).2 (.inr e)
            cases hA : r.act m with
            | send e' cm =>
              by_cases he : e' = e
              · subst he
                have hP : (family (clEndpoints P) (.inr e')).role (.send e' cm) ≠ .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener]
                rw [hA] at hW
                have hWEq : r.wireAt (m + 1) e' = r.wireAt m e' ++ [cm] := by
                  simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hW
                rw [hWEq]; exact List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
              · have hNP : (family (clEndpoints P) (.inr e)).role (.send e' cm)  = .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener, he]
                rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
            | receive e' cm =>
              by_cases he : e' = e
              · subst he; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, cm, hA⟩ hNo
              · have hNP : (family (clEndpoints P) (.inr e)).role (.receive e' cm)  = .absent := by
                  rw [family_role]; simp [role, PointToPoint.control, listener, he]
                rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
            | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
              have hNP : (family (clEndpoints P) (.inr e)).role (r.act m)  = .absent := by
                rw [hA, family_role]; simp [role, PointToPoint.control, listener]
              simp only [Participates, hNP, ↓reduceIte] at hW; have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW; rwa [hWEq]
      exact hNo (r.fair_fifo_recv e k hNE)
    classical
    let k1 := Nat.find hExRecv
    obtain ⟨hk1Ge, cm, hActK1⟩ := Nat.find_spec hExRecv
    have hStillD : ∀ j, k ≤ j → j ≤ k1 →
        ∃ (hj : d + 1 < (r.wireAt j e).length), (r.wireAt j e)[d + 1]'hj = .marker := by
      intro j hj1 hj2
      induction j with
      | zero => have : k = 0 := Nat.le_zero.mp hj1; subst this; exact ⟨hd, hAtD⟩
      | succ m ihm =>
        rcases Nat.eq_or_lt_of_le hj1 with rfl | hLt
        · exact ⟨hd, hAtD⟩
        · obtain ⟨hmLen, hmAtD⟩ := ihm (Nat.lt_succ_iff.mp hLt) (Nat.le_of_lt hj2)
          have hNoM : ¬ ∃ cm', r.act m = .receive e cm' := by
            intro ⟨cm', hR⟩
            exact Nat.find_min hExRecv (show m < k1 by omega) ⟨Nat.lt_succ_iff.mp hLt, cm', hR⟩
          have hW := (r.step m).2 (.inr e)
          cases hA : r.act m with
          | send e' cm' =>
            by_cases he : e' = e
            · subst he
              have hP : (family (clEndpoints P) (.inr e')).role (.send e' cm') ≠ .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener]
              rw [hA] at hW
              have hWEq : r.wireAt (m + 1) e' = r.wireAt m e' ++ [cm'] := by
                simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hW
              refine ⟨by rw [hWEq, List.length_append]; omega, ?_⟩
              simp only [hWEq, List.getElem_append_left hmLen, hmAtD]
            · have hNP : (family (clEndpoints P) (.inr e)).role (.send e' cm')  = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW
              have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
              exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmAtD⟩
          | receive e' cm' =>
            by_cases he : e' = e
            · subst he; exact absurd ⟨cm', hA⟩ hNoM
            · have hNP : (family (clEndpoints P) (.inr e)).role (.receive e' cm')  = .absent := by
                rw [family_role]; simp [role, PointToPoint.control, listener, he]
              rw [hA] at hW; simp only [Participates, hNP, ↓reduceIte] at hW
              have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
              exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmAtD⟩
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            have hNP : (family (clEndpoints P) (.inr e)).role (r.act m)  = .absent := by
              rw [hA, family_role]; simp [role, PointToPoint.control, listener]
            simp only [Participates, hNP, ↓reduceIte] at hW
            have hWEq : r.wireAt (m + 1) e = r.wireAt m e := hW
            exact ⟨by rw [hWEq]; exact hmLen, by simpa [hWEq] using hmAtD⟩
    obtain ⟨hk1Len, hk1AtD⟩ := hStillD k1 hk1Ge le_rfl
    have hWK1 := (r.step k1).2 (.inr e)
    have hPW : (family (clEndpoints P) (.inr e)).role (.receive e cm) ≠ .absent := by
      rw [family_role]; simp [role, PointToPoint.control]
    rw [hActK1] at hWK1
    have hWK1Eq : r.wireAt k1 e = cm :: r.wireAt (k1 + 1) e := by
      simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hWK1
    clear hWK1; rename' hWK1Eq => hWK1
    have hNextLen : d < (r.wireAt (k1 + 1) e).length := by
      rw [hWK1, List.length_cons] at hk1Len; omega
    have hNextAtD : (r.wireAt (k1 + 1) e)[d]'hNextLen = .marker := by
      simpa [hWK1] using hk1AtD
    obtain ⟨k', hk'Ge, hSn, hMR⟩ := ih (k1 + 1) ⟨hNextLen, hNextAtD⟩
    exact ⟨k', by omega, hSn, hMR⟩

/-- Helper: once `G.source e` has snapped at `k0`, eventually `G.target e` snaps AND `markerRecvd e = true`. -/
private lemma clFairRun_edge_propagates {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (r : CLFairRun P) (e : Edge) (k0 : Nat)
    (hSrcSnap : (r.state k0 (.inl (G.source e))).snapped = true) :
    ∃ k' ≥ k0, (r.state k' (.inl (G.target e))).snapped = true ∧
      (r.state k' (.inl (G.target e))).markerRecvd e = true := by
  -- Either `markerSent e = true` at some `j` (already sent before `k0` or sent at `j ≥ k0`),
  -- wait: if `markerSent e = true` at `k0`, we find the exact step `s < k0` where `.send e .marker` fired!
  -- In ALL cases, we can show `∃ s, r.act s = .send e .marker`!
  have hExSend : ∃ s : Nat, r.act s = .send e .marker := by
    by_cases hSent0 : (r.state k0 (.inl (G.source e))).markerSent e = true
    · -- Walk backward from `k0` via finite prefix `FinExec`!
      let exPre : FinExec (clEndpoints P) :=
        ⟨List.ofFn (fun i : Fin k0 => r.act i.1),
         fun t => r.state t.1,
         r.init,
         fun i => by
           simp only [List.getElem_ofFn]
           exact r.step i.1⟩
      have hLen0 : exPre.acts.length = k0 := List.length_ofFn
      have hS0 : (exPre.nodeAt ⟨exPre.acts.length, Nat.lt_succ_self _⟩ (G.source e)).markerSent e = true := by
        change (r.state exPre.acts.length (.inl (G.source e))).markerSent e = true
        rwa [hLen0]
      obtain ⟨s, _, hsAct⟩ := cl_markerSent_has_send exPre e ⟨exPre.acts.length, Nat.lt_succ_self _⟩ hS0
      simp only [exPre, List.getElem_ofFn] at hsAct
      exact ⟨s.1, hsAct⟩
    · by_contra hNoSend
      have hNeverSent : ∀ k ≥ k0, (r.state k (.inl (G.source e))).snapped = true ∧
          (r.state k (.inl (G.source e))).markerSent e = false := by
        intro k hk
        refine ⟨clFairRun_snapped_mono r (G.source e) hk hSrcSnap, ?_⟩
        by_contra hT
        have hTrue := Bool.eq_true_of_not_eq_false hT
        let exPre : FinExec (clEndpoints P) :=
          ⟨List.ofFn (fun i : Fin k => r.act i.1),
           fun t => r.state t.1,
           r.init,
           fun i => by simp only [List.getElem_ofFn]; exact r.step i.1⟩
        have hLenK : exPre.acts.length = k := List.length_ofFn
        have hSk : (exPre.nodeAt ⟨exPre.acts.length, Nat.lt_succ_self _⟩ (G.source e)).markerSent e = true := by
          change (r.state exPre.acts.length (.inl (G.source e))).markerSent e = true
          rwa [hLenK]
        obtain ⟨s, _, hsAct⟩ := cl_markerSent_has_send exPre e ⟨exPre.acts.length, Nat.lt_succ_self _⟩ hSk
        simp only [exPre, List.getElem_ofFn] at hsAct
        exact hNoSend ⟨s.1, hsAct⟩
      obtain ⟨k, _, hAct⟩ := r.fair_marker_send e k0 hNeverSent
      exact hNoSend ⟨k, hAct⟩
  obtain ⟨s, hsAct⟩ := hExSend
  -- At step `s + 1`, `.marker` is at the tail of `r.wireAt (s + 1) e`!
  have hWS := (r.step s).2 (.inr e)
  have hPW : (family (clEndpoints P) (.inr e)).role (.send e .marker) ≠ .absent := by
    rw [family_role]; simp [role, PointToPoint.control, listener]
  rw [hsAct] at hWS
  have hWSEq : r.wireAt (s + 1) e = r.wireAt s e ++ [.marker] := by
    simpa [CLFairRun.wireAt, Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.single, SerialFIFO.channel] using hWS
  clear hWS; rename' hWSEq => hWS
  let d := (r.wireAt s e).length
  have hdLen : d < (r.wireAt (s + 1) e).length := by
    rw [hWS, List.length_append]; simp [d]
  have hdAt : (r.wireAt (s + 1) e)[d]'hdLen = .marker := by
    simp [hWS, d]
  obtain ⟨k', hk'Ge, hSn, hMR⟩ := clFairRun_marker_delivered r e d (s + 1) ⟨hdLen, hdAt⟩
  refine ⟨max k0 k', le_max_left _ _, ?_, ?_⟩
  · exact clFairRun_snapped_mono r (G.target e) (le_max_right _ _) hSn
  · exact clFairRun_markerRecvd_mono r e (le_max_right _ _) hMR

/-- **Chandy–Lamport Weak-Fairness Snapshot Termination Theorem (Lynch §19.2)**:
On any finite strongly connected directed graph `G` (`[Fintype Node] [Fintype Edge]`), in any
fair run `r : CLFairRun P`, once any node `u0` has snapped at step `k0`, there exists a later
step `K ≥ k0` at which EVERY node has snapped and EVERY edge has received `.marker`. -/
theorem chandyLamport_eventually_completes [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (hSC : StronglyConnected G)
    (r : CLFairRun P) (u0 : Node) (k0 : Nat)
    (hInitSnap : (r.state k0 (.inl u0)).snapped = true) :
    ∃ K ≥ k0,
      (∀ u : Node, (r.state K (.inl u)).snapped = true) ∧
      (∀ e : Edge, (r.state K (.inl (G.target e))).markerRecvd e = true) := by
  -- Step 1: Every node `v` eventually snaps (by induction on `DirectedReachable G u0 v`).
  have hNodeSnap : ∀ v : Node, ∃ kv ≥ k0, (r.state kv (.inl v)).snapped = true := by
    intro v
    have hReach : DirectedReachable G u0 v := hSC u0 v
    induction hReach with
    | refl => exact ⟨k0, le_rfl, hInitSnap⟩
    | tail _ hEdge ih =>
      obtain ⟨kw, hkwGe, hSnW⟩ := ih
      obtain ⟨e, hSrc, hTgt⟩ := hEdge
      subst hSrc; subst hTgt
      obtain ⟨k', hk'Ge, hSnT, _⟩ := clFairRun_edge_propagates r e kw hSnW
      exact ⟨k', le_trans hkwGe hk'Ge, hSnT⟩
  -- Step 2: Every edge `e` eventually has `markerRecvd e = true`.
  have hEdgeRecv : ∀ e : Edge, ∃ ke ≥ k0, (r.state ke (.inl (G.target e))).markerRecvd e = true := by
    intro e
    obtain ⟨ks, hksGe, hSnS⟩ := hNodeSnap (G.source e)
    obtain ⟨k', hk'Ge, _, hMR⟩ := clFairRun_edge_propagates r e ks hSnS
    exact ⟨k', le_trans hksGe hk'Ge, hMR⟩
  -- Step 3: Take the finite supremum over all nodes and edges!
  classical
  let kNode : Node → Nat := fun u => Classical.choose (hNodeSnap u)
  let kEdge : Edge → Nat := fun e => Classical.choose (hEdgeRecv e)
  let K : Nat := max k0 (max (Finset.univ.sup kNode) (Finset.univ.sup kEdge))
  refine ⟨K, le_max_left _ _, ?_, ?_⟩
  · intro u
    have hSpec := Classical.choose_spec (hNodeSnap u)
    have hLe : kNode u ≤ K :=
      le_trans (Finset.le_sup (f := kNode) (Finset.mem_univ u))
        (le_trans (le_max_left _ _) (le_max_right _ _))
    exact clFairRun_snapped_mono r u hLe hSpec.2
  · intro e
    have hSpec := Classical.choose_spec (hEdgeRecv e)
    have hLe : kEdge e ≤ K :=
      le_trans (Finset.le_sup (f := kEdge) (Finset.mem_univ e))
        (le_trans (le_max_right _ _) (le_max_right _ _))
    exact clFairRun_markerRecvd_mono r e hLe hSpec.2

end ChandyLamportTransformer

end DistributedAlgorithms.GlobalSnapshots.ChandyLamport
