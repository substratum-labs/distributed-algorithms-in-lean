import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic
import DistributedAlgorithms.IOA.AsyncLamportClocks

/-!
# Chapter 18 — §18.4 Logical-Time Simulation of Real-Time Networks (Lynch §18.4)

Formalizes the Welch (1987) / Neiger–Toueg (1993) / Lynch (1996, §18.4) logical-time
simulation theorem for asynchronous point-to-point FIFO networks:

1. **Admissible & Clock-Aligned Real-Time Assignments (`AdmissibleRealTime`, `ClockAlignedRealTime`)**:
   - `AdmissibleRealTime ex rt`: non-negative real timestamps that strictly increase along the
     execution order (hence respecting `HB` and giving strictly positive FIFO message transit delay).
   - `ClockAlignedRealTime ex rt`: an admissible real-time assignment whose integer floor at every
     event `k` equals that event's Lamport logical timestamp in `ex`:
     `(eventTS ex k : ℝ) ≤ rt k ∧ rt k < (eventTS ex k : ℝ) + 1`.
2. **Logical-Time to Real-Time Simulation (`lamport_logical_time_real_time_simulation`)**:
   Every finite execution `ex : FinExec (lamportEndpoints P)` admits a causally equivalent
   reordered execution `ex' : FinExec (lamportEndpoints P)` and a `ClockAlignedRealTime ex' rt`
   such that:
   - `ex'` has the exact same length, initial state, and final state as `ex`,
   - every process `u` observes the exact same local action sequence (`nodeActs G u ex'.acts = nodeActs G u ex.acts`),
   - every event `k` in `ex'` preserves its exact Lamport timestamp (`eventTS ex' k = eventTS ex (σ k)`),
     and satisfies `(eventTS ex' k : ℝ) ≤ rt k ∧ rt k < (eventTS ex' k : ℝ) + 1`.
3. **Local Indistinguishability & Internal Specification Transfer**:
   - `real_time_local_indistinguishability`: every per-process local trace property holds in `ex`
     iff it holds in the clock-aligned real-time simulated execution `ex'`.
   - `logical_time_internal_property_transfer`: any specification `Spec` of initial/final states
     and per-node local histories that holds for all **clock-aligned real-time executions**
     (`ClockAlignedRealTime ex' rt`) holds for **all** asynchronous executions of `lamportNetwork P`.
-/

namespace DistributedAlgorithms.LogicalTime.LogicalTimeSim

open DistributedAlgorithms.IOA
open DistributedAlgorithms.IOA.PointToPoint
open DistributedAlgorithms.LogicalTime.LamportClocks

variable {Node Edge M Input Output Local : Type}
variable [DecidableEq Node] [DecidableEq Edge]
variable {G : Topology Node Edge} {State : Node → Type}

/-- An admissible real-time assignment on a finite execution `ex : FinExec P`:
non-negative real timestamps that strictly increase along the execution order (and therefore
respect `HB`, per-process local order, and strictly positive FIFO message transit delay). -/
def AdmissibleRealTime {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (rt : Fin ex.acts.length → ℝ) : Prop :=
  (∀ k : Fin ex.acts.length, 0 ≤ rt k) ∧
  (∀ i j : Fin ex.acts.length, i.1 < j.1 → rt i < rt j)

/-- A real-time assignment `rt` on a Lamport-clocked execution `ex` is **clock-aligned** when it
is admissible AND every event's real time lies in `[eventTS ex k, eventTS ex k + 1)`, so the
Lamport logical clock is the exact integer floor of real time. -/
def ClockAlignedRealTime {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) (rt : Fin ex.acts.length → ℝ) : Prop :=
  AdmissibleRealTime ex rt ∧
  ∀ k : Fin ex.acts.length, (eventTS ex k : ℝ) ≤ rt k ∧ rt k < (eventTS ex k : ℝ) + 1

/-- Every admissible real-time assignment strictly respects happened-before `HB`. -/
lemma admissibleRealTime_respects_hb {P : Endpoints G State M Input Output Local}
    {ex : FinExec P} {rt : Fin ex.acts.length → ℝ}
    (hRT : AdmissibleRealTime ex rt) {i j : Fin ex.acts.length}
    (hHB : HB G ex.acts i j) :
    rt i < rt j :=
  hRT.2 i j (hb_lt hHB)

/-- Every admissible real-time assignment gives strictly positive transit delay (`rt s < rt r`)
on every FIFO-matched send–receive pair. -/
lemma admissibleRealTime_positive_transit_delay {P : Endpoints G State M Input Output Local}
    {ex : FinExec P} {rt : Fin ex.acts.length → ℝ}
    (hRT : AdmissibleRealTime ex rt) {j : Fin ex.acts.length} {e : Edge} {m : M}
    (hRecv : ex.acts[j.1] = .receive e m) :
    ∃ s : Fin ex.acts.length, ex.acts[s.1] = .send e m ∧ rt s < rt j := by
  obtain ⟨s, hsLt, hSend, _, _⟩ := ex.fifo_matching_send hRecv
  exact ⟨s, hSend, hRT.2 s j hsLt⟩

/-! ### Deterministic Local Clock Replay -/

/-- Deterministic Lamport clock fold over a process's local action list. -/
private def replayClock (c0 : Nat) :
    List (Action Node Edge (Nat × M) Input Output Local) → Nat
  | [] => c0
  | .receive _ (ts, _) :: rest => replayClock (max c0 ts + 1) rest
  | _ :: rest => replayClock (c0 + 1) rest

omit [DecidableEq Node] [DecidableEq Edge] in
private lemma replayClock_append (c0 : Nat)
    (l1 l2 : List (Action Node Edge (Nat × M) Input Output Local)) :
    replayClock c0 (l1 ++ l2) = replayClock (replayClock c0 l1) l2 := by
  induction l1 generalizing c0 with
  | nil => rfl
  | cons a tl ih => cases a <;> simp [replayClock, ih]

/-- In any execution of `lamportEndpoints P`, node `u`'s clock at step `t` equals `replayClock`
applied to its initial clock and its local prefix `nodeActs G u (ex.acts.take t)`. -/
private lemma lamport_clock_eq_replay {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) (u : Node) (t : Fin (ex.acts.length + 1)) :
    (ex.nodeAt t u).clock =
      replayClock (ex.nodeAt 0 u).clock (nodeActs G u (ex.acts.take t.1)) := by
  rcases t with ⟨k, hk⟩
  induction k with
  | zero => simp [nodeActs, replayClock]
  | succ m ih =>
    have hm : m < ex.acts.length := Nat.lt_of_succ_lt_succ hk
    have hTake : ex.acts.take (m + 1) = ex.acts.take m ++ [ex.acts[m]] :=
      List.take_succ_eq_append_getElem hm
    have hStep := ex.node_step_at ⟨m, hm⟩ u
    have hFiltApp : nodeActs G u (ex.acts.take m ++ [ex.acts[m]]) =
        nodeActs G u (ex.acts.take m) ++ nodeActs G u [ex.acts[m]] :=
      List.filter_append ..
    rw [hTake, hFiltApp, replayClock_append, ← ih (Nat.lt_succ_of_lt hm)]
    by_cases hOwn : owner G ex.acts[m] = u
    · simp only [hOwn, ↓reduceIte] at hStep
      have hFilt : nodeActs G u [ex.acts[m]] = [ex.acts[m]] := by
        simp [nodeActs, hOwn]
      rw [hFilt]
      cases hA : ex.acts[m] with
      | receive e tm =>
        rcases tm with ⟨ts, msg⟩
        rw [hA] at hStep
        simp only [lamportEndpoints, lamportProcess] at hStep
        exact hStep.2.2
      | send e tm =>
        rcases tm with ⟨ts, msg⟩
        rw [hA] at hStep
        simp only [lamportEndpoints, lamportProcess] at hStep
        exact hStep.2.2.2
      | invoke _ _ => rw [hA] at hStep; simp only [lamportEndpoints, lamportProcess] at hStep; exact hStep.2.2
      | respond _ _ => rw [hA] at hStep; simp only [lamportEndpoints, lamportProcess] at hStep; exact hStep.2.2
      | stop _ => rw [hA] at hStep; simp only [lamportEndpoints, lamportProcess] at hStep; exact hStep.2.2
      | internal _ _ => rw [hA] at hStep; simp only [lamportEndpoints, lamportProcess] at hStep; exact hStep.2.2
    · simp only [hOwn, ↓reduceIte] at hStep
      have hFilt : nodeActs G u [ex.acts[m]] = [] := by
        simp [nodeActs, hOwn]
      rw [hFilt, replayClock, hStep]

/-- For any HB-respecting permutation `σ`, if `ex'.acts = reorderActs ex.acts σ.symm`, then for any
index `k` with `u = owner (ex.acts[σ k])`, the local `u`-prefix of `ex'.acts.take (k + 1)` equals
the local `u`-prefix of `ex.acts.take ((σ k) + 1)`. -/
private lemma nodeActs_take_reorder {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P))
    (σ : Equiv.Perm (Fin ex.acts.length))
    (hResp : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → (σ.symm i).1 < (σ.symm j).1)
    (k : Fin ex.acts.length) :
    let u := owner G ex.acts[(σ k).1]
    nodeActs G u ((reorderActs ex.acts σ.symm).take (k.1 + 1)) =
      nodeActs G u (ex.acts.take ((σ k).1 + 1)) := by
  intro u
  let idxL : List (Fin ex.acts.length) :=
    ((List.finRange ex.acts.length).take (k.1 + 1)).filter
      (fun p => decide (owner G ex.acts[(σ p).1] = u))
  let idxR : List (Fin ex.acts.length) :=
    ((List.finRange ex.acts.length).take ((σ k).1 + 1)).filter
      (fun q => decide (owner G ex.acts[q.1] = u))
  have hReord : reorderActs ex.acts σ.symm =
      (List.finRange ex.acts.length).map (fun p => ex.acts[(σ p).1]) := by
    unfold reorderActs
    rw [List.ofFn_eq_map]
    simp [Equiv.symm_symm]
  have hL : nodeActs G u ((reorderActs ex.acts σ.symm).take (k.1 + 1)) =
      (idxL.map σ).map (fun q => ex.acts[q.1]) := by
    unfold nodeActs
    rw [hReord, ← List.map_take, List.filter_map, List.map_map]
    rfl
  have hActsFin : ex.acts = (List.finRange ex.acts.length).map (fun q => ex.acts[q.1]) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  have hTakeFin : ex.acts.take ((σ k).1 + 1) =
      ((List.finRange ex.acts.length).take ((σ k).1 + 1)).map (fun q => ex.acts[q.1]) := by
    rw [List.map_take, ← hActsFin]
  have hR : nodeActs G u (ex.acts.take ((σ k).1 + 1)) =
      idxR.map (fun q => ex.acts[q.1]) := by
    unfold nodeActs
    rw [hTakeFin, List.filter_map]
    rfl
  rw [hL, hR]
  congr 1
  have hFinPw : (List.finRange ex.acts.length).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp [hij]
  have hMemTake : ∀ (m : Nat) (p : Fin ex.acts.length),
      p ∈ (List.finRange ex.acts.length).take m ↔ p.1 < m := by
    intro m p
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
  have hPwL : (idxL.map σ).Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) := by
    rw [List.pairwise_map]
    refine ((hFinPw.sublist (List.take_sublist _ _)).filter _).imp_of_mem ?_
    intro a b ha hb hab
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    by_contra hGe
    have hLe : (σ b).1 ≤ (σ a).1 := Nat.le_of_not_lt hGe
    have hNe : σ b ≠ σ a := fun h => Nat.ne_of_gt hab (congrArg Fin.val (σ.injective h))
    have hLt : (σ b).1 < (σ a).1 := lt_of_le_of_ne hLe (fun h => hNe (Fin.ext h))
    have hHB : HB G ex.acts (σ b) (σ a) :=
      Relation.TransGen.single (Or.inl ⟨hLt, by rw [hb.2, ha.2]⟩)
    have hOrd := hResp (σ b) (σ a) hHB
    simp only [Equiv.symm_apply_apply] at hOrd
    omega
  have hPwR : idxR.Pairwise (fun a b : Fin ex.acts.length => a.1 < b.1) :=
    (hFinPw.sublist (List.take_sublist _ _)).filter _
  have hNodupL : (idxL.map σ).Nodup := hPwL.imp (fun h => Fin.ne_of_lt h)
  have hNodupR : idxR.Nodup := hPwR.imp (fun h => Fin.ne_of_lt h)
  have hPerm : (idxL.map σ).Perm idxR := by
    rw [List.perm_ext_iff_of_nodup hNodupL hNodupR]
    intro q
    simp only [idxL, idxR, List.mem_map, List.mem_filter, decide_eq_true_eq, hMemTake]
    constructor
    · rintro ⟨p, ⟨hpLt, hpOwn⟩, rfl⟩
      refine ⟨?_, hpOwn⟩
      by_contra hGe
      have hGt : (σ k).1 < (σ p).1 := by omega
      have hHB : HB G ex.acts (σ k) (σ p) :=
        Relation.TransGen.single (Or.inl ⟨hGt, hpOwn.symm⟩)
      have hOrd := hResp (σ k) (σ p) hHB
      simp only [Equiv.symm_apply_apply] at hOrd
      omega
    · rintro ⟨hqLt, hqOwn⟩
      refine ⟨σ.symm q, ⟨?_, by simpa using hqOwn⟩, σ.apply_symm_apply q⟩
      by_contra hGe
      have hGt : k.1 < (σ.symm q).1 := by omega
      have hNe : q ≠ σ k := fun h => by subst h; simp at hGt
      have hLt : q.1 < (σ k).1 := lt_of_le_of_ne (Nat.lt_succ_iff.mp hqLt) (fun h => hNe (Fin.ext h))
      have hHB : HB G ex.acts q (σ k) :=
        Relation.TransGen.single (Or.inl ⟨hLt, hqOwn⟩)
      have hOrd := hResp q (σ k) hHB
      simp only [Equiv.symm_apply_apply] at hOrd
      omega
  exact hPerm.eq_of_pairwise (fun a b _ _ h1 h2 => absurd (lt_trans h1 h2) (lt_irrefl _)) hPwL hPwR

/-- **Lamport Logical-Time Real-Time Simulation Theorem (Lynch §18.4; Welch 1987; Neiger–Toueg 1993)**:
Given any asynchronous execution `ex : FinExec (lamportEndpoints P)` (with `[LinearOrder Node]`),
there exist a causally equivalent execution `ex' : FinExec (lamportEndpoints P)` and a
`ClockAlignedRealTime ex' rt` such that:
1. `ex'` has the same length, initial state, and final state as `ex`;
2. every node `u` has the exact same local action history `nodeActs G u ex'.acts = nodeActs G u ex.acts`;
3. every event `k` preserves its exact Lamport timestamp `eventTS ex' k = eventTS ex (σ k)` and
   satisfies `(eventTS ex' k : ℝ) ≤ rt k ∧ rt k < (eventTS ex' k : ℝ) + 1`. -/
theorem lamport_logical_time_real_time_simulation [LinearOrder Node]
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) :
    ∃ (ex' : FinExec (lamportEndpoints P)) (rt : Fin ex'.acts.length → ℝ),
      ∃ (hLen : ex'.acts.length = ex.acts.length),
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ =
        ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      (∀ k : Fin ex'.acts.length,
        let σ := Tuple.sort (fun idx : Fin ex.acts.length => toLex (eventTS ex idx, owner G ex.acts[idx.1]))
        eventTS ex' k = eventTS ex (σ ⟨k.1, hLen ▸ k.2⟩)) ∧
      ClockAlignedRealTime ex' rt := by
  obtain ⟨hInj, hRespects, ex', hActs, hInit, hFinal, hNodeActs, hSorted⟩ := lamport_total_order_reordering ex
  let key : Fin ex.acts.length → Lex (Nat × Node) :=
    fun idx => toLex (eventTS ex idx, owner G ex.acts[idx.1])
  let σ : Equiv.Perm (Fin ex.acts.length) := Tuple.sort key
  have hLen : ex'.acts.length = ex.acts.length := by
    rw [hActs]; simp [reorderActs]
  have hRespSymm : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → (σ.symm i).1 < (σ.symm j).1 := by
    intro i j hHB
    have hKlt : key i < key j := hRespects i j hHB
    by_contra hGe
    have hLe : σ.symm j ≤ σ.symm i := Nat.le_of_not_lt hGe
    rcases lt_or_eq_of_le hLe with hlt | hEq
    · have hSimp : key (σ (σ.symm j)) < key (σ (σ.symm i)) := hSorted hlt
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hSimp
      exact lt_asymm hKlt hSimp
    · have : j = i := σ.symm.injective hEq
      subst this; exact lt_irrefl _ hKlt
  have hTSeq : ∀ k : Fin ex'.acts.length, eventTS ex' k = eventTS ex (σ ⟨k.1, hLen ▸ k.2⟩) := by
    intro k
    let k0 : Fin ex.acts.length := ⟨k.1, hLen ▸ k.2⟩
    have hActK : ex'.acts[k.1] = ex.acts[(σ k0).1] := by
      simp only [hActs, reorderActs, Equiv.symm_symm, List.getElem_ofFn]
      rfl
    have hOwnEq : owner G ex'.acts[k.1] = owner G ex.acts[(σ k0).1] := congrArg (owner G) hActK
    unfold eventTS
    rw [lamport_clock_eq_replay ex' _ ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩,
        lamport_clock_eq_replay ex _ ⟨(σ k0).1 + 1, Nat.succ_lt_succ (σ k0).2⟩]
    have hInitU : (ex'.nodeAt 0 (owner G ex'.acts[k.1])).clock =
        (ex.nodeAt 0 (owner G ex.acts[(σ k0).1])).clock := by
      rw [hOwnEq]; exact congrArg (fun cfg => (cfg (.inl (owner G ex.acts[(σ k0).1]))).clock) hInit
    have hTakeEq : ex'.acts.take (k.1 + 1) = (reorderActs ex.acts σ.symm).take (k0.1 + 1) :=
      congrArg (List.take (k.1 + 1)) hActs
    rw [hInitU, hOwnEq]
    change replayClock _ (nodeActs G _ (ex'.acts.take (k.1 + 1))) =
           replayClock _ (nodeActs G _ (ex.acts.take ((σ k0).1 + 1)))
    rw [hTakeEq]
    exact congrArg (replayClock _) (nodeActs_take_reorder ex σ hRespSymm k0)
  let N : ℝ := (ex'.acts.length + 1 : Nat)
  have hNpos : (0 : ℝ) < N := by
    dsimp only [N]
    exact_mod_cast Nat.succ_pos ex'.acts.length
  let rt : Fin ex'.acts.length → ℝ := fun k => (eventTS ex' k : ℝ) + (k.1 : ℝ) / N
  refine ⟨ex', rt, hLen, hInit, hFinal, hNodeActs, hTSeq, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · intro k
    dsimp only [rt]
    have h1 : (0 : ℝ) ≤ (eventTS ex' k : ℝ) := Nat.cast_nonneg _
    have h2 : (0 : ℝ) ≤ (k.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    linarith
  · intro i j hij
    dsimp only [rt]
    rw [hTSeq i, hTSeq j]
    have hLex : key (σ ⟨i.1, hLen ▸ i.2⟩) < key (σ ⟨j.1, hLen ▸ j.2⟩) :=
      hSorted (show (⟨i.1, hLen ▸ i.2⟩ : Fin ex.acts.length) < ⟨j.1, hLen ▸ j.2⟩ from hij)
    have hTSle : eventTS ex (σ ⟨i.1, hLen ▸ i.2⟩) ≤ eventTS ex (σ ⟨j.1, hLen ▸ j.2⟩) := by
      rcases Prod.Lex.lt_iff.mp hLex with hlt | ⟨hEq, _⟩
      · exact Nat.le_of_lt hlt
      · exact le_of_eq hEq
    have hFracI_lt : (i.1 : ℝ) / N < 1 := by
      rw [div_lt_one hNpos]
      dsimp only [N]
      exact_mod_cast Nat.lt_succ_of_lt i.2
    have hFracJ_nn : (0 : ℝ) ≤ (j.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    rcases Nat.lt_or_eq_of_le hTSle with hTSlt | hTSeq'
    · have hCast : (eventTS ex (σ ⟨i.1, hLen ▸ i.2⟩) : ℝ) + 1 ≤ (eventTS ex (σ ⟨j.1, hLen ▸ j.2⟩) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hTSlt
      linarith
    · rw [hTSeq']
      have hDivLt : (i.1 : ℝ) / N < (j.1 : ℝ) / N := by
        apply div_lt_div_of_pos_right _ hNpos
        exact_mod_cast hij
      linarith
  · intro k
    dsimp only [rt]
    have hFrac_nn : (0 : ℝ) ≤ (k.1 : ℝ) / N := div_nonneg (Nat.cast_nonneg _) (le_of_lt hNpos)
    have hFrac_lt : (k.1 : ℝ) / N < 1 := by
      rw [div_lt_one hNpos]
      dsimp only [N]
      exact_mod_cast Nat.lt_succ_of_lt k.2
    constructor <;> linarith

/-- **Local Indistinguishability Corollary**:
For any per-node local history predicate `LocalProp`, an asynchronous Lamport-clocked execution
`ex` satisfies `LocalProp` at node `u` iff its clock-aligned real-time simulated execution `ex'` does. -/
theorem real_time_local_indistinguishability [LinearOrder Node]
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P))
    (LocalProp : Node → List (Action Node Edge (Nat × M) Input Output Local) → Prop) :
    ∃ (ex' : FinExec (lamportEndpoints P)) (rt : Fin ex'.acts.length → ℝ),
      ClockAlignedRealTime ex' rt ∧
      (∀ u : Node, LocalProp u (nodeActs G u ex.acts) ↔ LocalProp u (nodeActs G u ex'.acts)) := by
  obtain ⟨ex', rt, _, _, _, hNodeActs, _, hCRT⟩ := lamport_logical_time_real_time_simulation ex
  exact ⟨ex', rt, hCRT, fun u => by rw [hNodeActs u]⟩

/-- **Internal Specification Transfer Theorem (Lynch §18.4; Welch 1987; Neiger–Toueg 1993)**:
Any specification `Spec` depending only on the initial configuration, final configuration, and
per-node local action histories that holds for every **clock-aligned real-time execution**
(`ClockAlignedRealTime ex' rt`) holds for **every** asynchronous execution of `lamportNetwork P`. -/
theorem logical_time_internal_property_transfer [LinearOrder Node]
    {P : Endpoints G State M Input Output Local}
    (Spec : ((c : Component Node Edge) → LocalState (fun v => ClockState (State v)) (Nat × M) c) →
            ((c : Component Node Edge) → LocalState (fun v => ClockState (State v)) (Nat × M) c) →
            (Node → List (Action Node Edge (Nat × M) Input Output Local)) → Prop)
    (hRTValid : ∀ (ex' : FinExec (lamportEndpoints P)) (rt : Fin ex'.acts.length → ℝ),
      ClockAlignedRealTime ex' rt →
      Spec (ex'.states 0) (ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩)
        (fun u => nodeActs G u ex'.acts))
    (ex : FinExec (lamportEndpoints P)) :
    Spec (ex.states 0) (ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩)
      (fun u => nodeActs G u ex.acts) := by
  obtain ⟨ex', rt, _, hInit, hFinal, hNodeActs, _, hCRT⟩ := lamport_logical_time_real_time_simulation ex
  have hSpec := hRTValid ex' rt hCRT
  rw [hInit, hFinal] at hSpec
  have hFun : (fun u => nodeActs G u ex'.acts) = (fun u => nodeActs G u ex.acts) :=
    funext hNodeActs
  rw [hFun] at hSpec
  exact hSpec

end DistributedAlgorithms.LogicalTime.LogicalTimeSim
