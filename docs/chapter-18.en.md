# Chapter 18 · Ordering events

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Happened-before partial order and causal reordering (Lynch Theorem 18.1), Lamport logical clock IOA transformer and total-order tie-breaking, Lamport replicated state machine (total-order prefix agreement, deterministic state consistency, weak-fairness eventual application), Lamport distributed mutual exclusion (safety, ≤ 3(n − 1) messages per entry, weak-fairness lockout-freedom), vector clocks with the exact Mattern–Fidge causality equivalence and Charron-Bost dimension n lower bound, and Welch / Neiger–Toueg clock-aligned real-time simulation and internal specification transfer.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/18"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 21 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[18.1 · Happened-before and causal reordering](#section-18-1) · [18.2 · Lamport clocks, replicated state machines, and mutual exclusion](#section-18-2) · [18.3 · Vector clocks and the Charron-Bost lower bound](#section-18-3) · [18.4 · Simulating synchronized real-time clocks](#section-18-4) · [18.5 · Bibliographic notes and scope boundaries](#section-18-5)

<a id="section-18-1"></a>

## 18.1 · Happened-before and causal reordering

In an asynchronous point-to-point FIFO network, the happened-before relation HB is the transitive closure of per-process program order and FIFO-matched send-before-receive edges. Every HB-respecting permutation of a finite execution produces another valid execution with the exact same initial and final configurations and identical per-node local histories (Lynch Theorem 18.1). Consequently, sorting events by any strict logical-time function into a linear order yields a causally equivalent valid execution. [Respect execution order](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L101) [Match FIFO sends](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L347) [Prove causal reordering](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L593) [Sort by logical time](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1083)

<a id="section-18-2"></a>

## 18.2 · Lamport clocks, replicated state machines, and mutual exclusion

Instrumenting any asynchronous FIFO network with Lamport scalar clocks preserves the base protocol's exact behavior by projection while guaranteeing strict clock monotonicity along happened-before edges; breaking ties by process identifier yields a total-order causal reordering. [Project to base network](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1211) [Prove clock condition](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1415) [Reorder by total timestamps](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1428)

Building on FIFO timestamp monotonicity, Lamport’s Replicated State Machine (RSM) broadcasts timestamped commands and applies entries once acknowledged past all replicas, guaranteeing prefix agreement, deterministic state consistency, and weak-fairness eventual application. [Prove RSM prefix agreement](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1203) [Prove state consistency](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1227) [Prove eventual application](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1563)

The same logical-clock queue discipline gives Lamport’s distributed mutual exclusion algorithm: at most one process occupies the critical section at any time, each entry incurs at most 3(n − 1) wire-level messages, and under weak fairness every trying process eventually enters. [Prove mutual exclusion](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1250) [Bound 3(n − 1) messages](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1634) [Prove lockout-freedom](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L2670)

<a id="section-18-3"></a>

## 18.3 · Vector clocks and the Charron-Bost lower bound

Replacing scalar timestamps with n-coordinate vector clocks (Fidge 1988; Mattern 1989) yields an exact order isomorphism between happened-before and strict coordinatewise vector comparison: e₁ → e₂ if and only if V(e₁) < V(e₂), so concurrent events are characterized precisely by incomparable vector timestamps. [Project vector clocks](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L221) [Prove Mattern–Fidge equivalence](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L634) [Characterize concurrency](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L645)

Moreover, n coordinates are strictly necessary (Charron-Bost 1991): any poset containing an n-crown has order dimension at least n, and a concrete 4-phase n-process FIFO execution embeds the n-crown into HB, ruling out any k < n vector-clock characterization. [Bound crown dimension](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L668) [Prove Charron-Bost bound](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L1071)

<a id="section-18-4"></a>

## 18.4 · Simulating synchronized real-time clocks

Following Welch (1987) and Neiger–Toueg (1993), every finite execution of a Lamport-clocked asynchronous FIFO network is locally indistinguishable from a causally reordered execution equipped with a clock-aligned real-time assignment rt satisfying (eventTS ex' k : ℝ) ≤ rt k < (eventTS ex' k : ℝ) + 1 and exact timestamp preservation eventTS ex' k = eventTS ex (σ k). Consequently, any internal specification depending only on initial/final states and per-node local histories that holds for all clock-aligned real-time executions holds for all asynchronous executions. [Prove real-time simulation](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L251) [Prove local indistinguishability](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L347) [Transfer internal specs](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L361)

<a id="section-18-5"></a>

## 18.5 · Bibliographic notes and scope boundaries

Happened-before, scalar logical clocks, total-order tie-breaking, replicated state machines, and 3(n − 1) distributed mutual exclusion originate with Lamport (1978); Ricart and Agrawala (1981) later reduced the mutual-exclusion message complexity to 2(n − 1) via deferred replies. Vector clocks and their exact causality characterization were introduced independently by Fidge (1988) and Mattern (1989), and the tight dimension n lower bound is due to Charron-Bost (1991). Logical-time simulation of synchronized clocks for internal specifications follows Welch (1987) and Neiger–Toueg (1993), organized as in Lynch (1996), Chapter 18.

Explicit modeling boundaries: all modules assume reliable crash-free asynchronous point-to-point FIFO networks with unbounded Nat timestamps; causal reordering and real-time simulation are proved for finite executions (FinExec); Ricart–Agrawala 2(n − 1) mutual exclusion, non-FIFO channels, dynamic membership, and standalone exercises (§18.7) are deferred.

## Supporting definitions and lemmas

#### fifo_matching_send

Matches every receive action on a reliable FIFO channel e to its unique earlier send with equal per-edge rank.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L345)

```lean
/-- Every `.receive e m` at index `j` in `FinExec P` has a matching `.send e m` at some `i < j`
with `sendRank e acts i = recvRank e acts j` (hence `HBStep G acts i j`). -/
theorem fifo_matching_send (ex : FinExec P) {j : Fin ex.acts.length} {e : Edge} {m : M}
    (hRecv : ex.acts[j.1] = .receive e m) :
    ∃ i : Fin ex.acts.length, i.1 < j.1 ∧
      ex.acts[i.1] = .send e m ∧
      sendRank e ex.acts i.1 = recvRank e ex.acts j.1 ∧
      HBStep G ex.acts i j := by
  have hBal := ex.fifo_balance e ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
  have hTake : ex.acts.take (j.1 + 1) = ex.acts.take j.1 ++ [ex.acts[j.1]] :=
    List.take_succ_eq_append_getElem j.2
  have hRec : edgeRecvs e (ex.acts.take (j.1 + 1)) = edgeRecvs e (ex.acts.take j.1) ++ [m] := by
    rw [hTake, edgeRecvs, List.filterMap_append, hRecv]; simp [edgeRecvs]
  have hSnd : edgeSends e (ex.acts.take (j.1 + 1)) = edgeSends e (ex.acts.take j.1) := by
    rw [hTake, edgeSends, List.filterMap_append, hRecv]; simp [edgeSends]
  rw [hRec, hSnd] at hBal
  let r := recvRank e ex.acts j.1
  have hrEq : r = (edgeRecvs e (ex.acts.take j.1)).length := (edgeRecvs_length_eq_recvRank e ex.acts j.1).symm
  have hrLt : r < (edgeSends e (ex.acts.take j.1)).length := by
    rw [← hBal, List.length_append, List.length_append, List.length_singleton]; omega
  obtain ⟨i, hiLt, hiA, hiR⟩ := exists_send_of_rank e ex.acts j.1 (Nat.le_of_lt j.2) r hrLt
  have hMsgEq : (edgeSends e (ex.acts.take j.1))[r]'hrLt = m := by
    have hElem : (edgeRecvs e (ex.acts.take j.1) ++ [m] ++ ex.wireAt ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ e)[r]'(by rw [hBal]; exact hrLt) = m := by
      have h1 : r < (edgeRecvs e (ex.acts.take j.1) ++ [m]).length := by
        rw [List.length_append, List.length_singleton]; omega
      rw [List.getElem_append_left h1, List.getElem_append_right (Nat.le_of_eq hrEq.symm)]
      simp [hrEq]
    simpa [hBal] using hElem
  rw [hMsgEq] at hiA
  exact ⟨i, hiLt, hiA, hiR, Or.inr ⟨hiLt, e, m, m, hiA, hRecv, hiR⟩⟩
```

#### causal_reordering_valid_execution

Proves that any HB-respecting permutation of a finite FIFO network execution yields a valid execution with identical initial/final states and identical per-node local histories.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L585)

```lean
/-- **Causal Reordering Theorem (Lynch Theorem 18.1)**:
For ANY finite execution `ex : FinExec P` of `PointToPoint.network P` and ANY permutation
`σ : Equiv.Perm (Fin ex.acts.length)` respecting `HB G ex.acts`, there exists a valid finite
execution `ex' : FinExec P` with:
1. `ex'.acts = reorderActs ex.acts σ` (the reordered event sequence),
2. `ex'.states 0 = ex.states 0` (same initial configuration),
3. `ex'.states ⟨ex'.acts.length, _⟩ = ex.states ⟨ex.acts.length, _⟩` (same final configuration),
4. Every node `u` has the exact same local action sequence `nodeActs G u ex'.acts = nodeActs G u ex.acts`. -/
theorem causal_reordering_valid_execution [DecidableEq Node] [DecidableEq Edge]
    {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (σ : Equiv.Perm (Fin ex.acts.length))
    (hResp : RespectsHB G ex.acts σ) :
    ∃ ex' : FinExec P,
      ex'.acts = reorderActs ex.acts σ ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) := by
  classical
  let acts' := reorderActs ex.acts σ
  have hLen : acts'.length = ex.acts.length := reorderActs_length ex.acts σ
  let nodeCount : Node → Nat → Nat := fun u k =>
    ((acts'.take k).filter (fun a => decide (owner G a = u))).length
  let origNodeIdxs : Node → List (Fin ex.acts.length) := fun u =>
    (List.finRange ex.acts.length).filter (fun i => decide (owner G ex.acts[i.1] = u))
  let origNodeState : (u : Node) → Nat → State u := fun u r =>
    match r with
    | 0 => ex.nodeAt 0 u
    | r' + 1 =>
      if h : r' < (origNodeIdxs u).length then
        ex.nodeAt ⟨((origNodeIdxs u)[r']'h).1 + 1, Nat.succ_lt_succ ((origNodeIdxs u)[r']'h).2⟩ u
      else
        ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u
  have hIdleStay : ∀ (u : Node) (a b : Nat) (ha : a ≤ b) (hb : b ≤ ex.acts.length),
      (∀ m, a ≤ m → (hm : m < b) → owner G (ex.acts[m]'(Nat.lt_of_lt_of_le hm hb)) ≠ u) →
      ex.nodeAt ⟨b, Nat.lt_succ_of_le hb⟩ u = ex.nodeAt ⟨a, Nat.lt_succ_of_le (le_trans ha hb)⟩ u := by
    intro u a b ha hb hNo
    induction b, ha using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      have hmLt : m < ex.acts.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hb
      have hStep := ex.node_step_at ⟨m, hmLt⟩ u
      have hNe : owner G ex.acts[m] ≠ u := hNo m hm (Nat.lt_succ_self m)
      simp only [hNe, ↓reduceIte] at hStep
      rw [hStep]
      exact ih (Nat.le_of_succ_le hb) (fun t ht1 ht2 => hNo t ht1 (Nat.lt_succ_of_lt ht2))
  have hOrigStep : ∀ (u : Node) (r : Nat) (hr : r < (origNodeIdxs u).length),
      (P.process u).step (origNodeState u r) ex.acts[((origNodeIdxs u)[r]'hr).1] (origNodeState u (r + 1)) := by
    intro u r hr
    let idx := (origNodeIdxs u)[r]'hr
    have hIdxMem : idx ∈ origNodeIdxs u := List.getElem_mem hr
    have hIdxOw : owner G ex.acts[idx.1] = u := of_decide_eq_true (List.mem_filter.mp hIdxMem).2
    have hStep := ex.node_step_at idx u
    simp only [hIdxOw, ↓reduceIte] at hStep
    have hRhs : origNodeState u (r + 1) = ex.nodeAt ⟨idx.1 + 1, Nat.succ_lt_succ idx.2⟩ u := by
      simp [origNodeState, hr, idx]
    rw [hRhs]
    suffices hLhs : origNodeState u r = ex.nodeAt ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩ u by
      rw [hLhs]; exact hStep
    cases r with
    | zero =>
      symm
      apply hIdleStay u 0 idx.1 (Nat.zero_le _) (Nat.le_of_lt idx.2)
      intro m _ hm hOw
      have hmMem : (⟨m, Nat.lt_trans hm idx.2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      rcases Nat.eq_zero_or_pos p with rfl | hpPos
      · have hEq : idx.1 = m := by simpa [idx] using congrArg Fin.val hpEq
        omega
      · have hLt : ((origNodeIdxs u)[0]'hr).1 < ((origNodeIdxs u)[p]'hpLt).1 :=
          List.pairwise_iff_getElem.mp hSorted 0 p hr hpLt hpPos
        rw [hpEq] at hLt; change idx.1 < m at hLt; omega
    | succ r' =>
      have hr'Lt : r' < (origNodeIdxs u).length := Nat.lt_of_succ_lt hr
      let prev := (origNodeIdxs u)[r']'hr'Lt
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hPrevLt : prev.1 < idx.1 :=
        List.pairwise_iff_getElem.mp hSorted r' (r' + 1) hr'Lt hr (Nat.lt_succ_self r')
      have hLhsDef : origNodeState u (r' + 1) = ex.nodeAt ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩ u := by
        simp [origNodeState, hr'Lt, prev]
      rw [hLhsDef]; symm
      apply hIdleStay u (prev.1 + 1) idx.1 (Nat.succ_le_of_lt hPrevLt) (Nat.le_of_lt idx.2)
      intro m hm1 hm2 hOw
      have hmMem : (⟨m, Nat.lt_trans hm2 idx.2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      rcases lt_trichotomy p r' with hp1 | rfl | hp2
      · have hLt := List.pairwise_iff_getElem.mp hSorted p r' hpLt hr'Lt hp1
        rw [hpEq] at hLt; change m < prev.1 at hLt; omega
      · have hEq : m = prev.1 := congrArg Fin.val hpEq.symm
        omega
      · rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt hp2) with hp3 | rfl
        · have hLt := List.pairwise_iff_getElem.mp hSorted (r' + 1) p hr hpLt hp3
          rw [hpEq] at hLt; change idx.1 < m at hLt; omega
        · have hEq : m = idx.1 := congrArg Fin.val hpEq.symm
          omega
  have hOrigFinal : ∀ u : Node,
      origNodeState u (origNodeIdxs u).length = ex.nodeAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ u := by
    intro u
    cases hL : (origNodeIdxs u).length with
    | zero =>
      symm
      apply hIdleStay u 0 ex.acts.length (Nat.zero_le _) le_rfl
      intro m _ hm hOw
      have hmMem : (⟨m, hm⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      have hPos : 0 < (origNodeIdxs u).length := List.length_pos_of_mem hmMem
      omega
    | succ r' =>
      have hr'Lt : r' < (origNodeIdxs u).length := by omega
      let prev := (origNodeIdxs u)[r']'hr'Lt
      have hDef : origNodeState u (r' + 1) = ex.nodeAt ⟨prev.1 + 1, Nat.succ_lt_succ prev.2⟩ u := by
        simp [origNodeState, hr'Lt, prev]
      rw [hDef]; symm
      apply hIdleStay u (prev.1 + 1) ex.acts.length (Nat.succ_le_of_lt prev.2) le_rfl
      intro m hm1 hm2 hOw
      have hmMem : (⟨m, hm2⟩ : Fin ex.acts.length) ∈ origNodeIdxs u := by
        simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOw]
      obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hmMem
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (by omega : p < r' + 1)) with hp1 | rfl
      · have hLt := List.pairwise_iff_getElem.mp hSorted p r' hpLt hr'Lt hp1
        rw [hpEq] at hLt; change m < prev.1 at hLt; omega
      · have hEq : m = prev.1 := congrArg Fin.val hpEq.symm
        omega
  have hNodeMatch : ∀ (k : Fin acts'.length) (u : Node),
      owner G acts'[k.1] = u →
      ∃ hlt : nodeCount u k.1 < (origNodeIdxs u).length,
        (origNodeIdxs u)[nodeCount u k.1]'hlt = σ.symm ⟨k.1, hLen ▸ k.2⟩ := by
    intro k u hOw
    let origI : Fin ex.acts.length := σ.symm ⟨k.1, hLen ▸ k.2⟩
    have hActK : acts'[k.1] = ex.acts[origI.1] := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
    have hOwOrig : owner G ex.acts[origI.1] = u := by rwa [← hActK]
    have hMem : origI ∈ origNodeIdxs u := by
      simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hOwOrig]
    obtain ⟨r, hrLt, hrEq⟩ := List.mem_iff_getElem.mp hMem
    have hCountEq : nodeCount u k.1 = r := by
      have hC1 : nodeCount u k.1 =
          (Finset.univ.filter fun j : Fin acts'.length => j.1 < k.1 ∧ decide (owner G acts'[j.1] = u) = true).card :=
        filter_take_length_eq_card acts' (fun a => decide (owner G a = u)) k.1 (Nat.le_of_lt k.2)
      have hSorted : (origNodeIdxs u).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
      have hRCard : r = (Finset.univ.filter fun i : Fin ex.acts.length => i.1 < origI.1 ∧ decide (owner G ex.acts[i.1] = u) = true).card := by
        have hF : (List.finRange ex.acts.length).filter (fun i => decide (i.1 < origI.1)) =
            (List.finRange ex.acts.length).take origI.1 := by
          apply list_eq_of_perm_le _ (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).filter _)
            (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).take)
          rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).take)]
          intro x; simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
          constructor
          · intro hx; rw [List.mem_iff_getElem]; refine ⟨x.1, by simp [Nat.le_of_lt origI.2, hx], by simp⟩
          · intro hx; obtain ⟨p, hp, hpe⟩ := List.mem_iff_getElem.mp hx
            simp only [List.getElem_take, List.getElem_finRange] at hpe
            simp only [List.length_take, List.length_finRange, min_eq_left (Nat.le_of_lt origI.2)] at hp
            rw [← hpe]; exact hp
        have hTakeFin : ex.acts.take origI.1 =
            ((List.finRange ex.acts.length).filter (fun i => decide (i.1 < origI.1))).map (fun i => ex.acts[i.1]) := by
          rw [hF]
          apply List.ext_getElem
          · simp [Nat.le_of_lt origI.2]
          · intro p hp1 hp2; simp
        have hEqTake : ((ex.acts.take origI.1).filter (fun a => decide (owner G a = u))).length = r := by
          have hFilt : (ex.acts.take origI.1).filter (fun a => decide (owner G a = u)) =
              ((origNodeIdxs u).take r).map (fun i => ex.acts[i.1]) := by
            rw [hTakeFin, List.filter_map, List.filter_filter]
            congr 1
            have hComm : (List.finRange ex.acts.length).filter (fun x => decide (owner G ex.acts[x.1] = u) && decide (x.1 < origI.1)) =
                (origNodeIdxs u).take r := by
              apply list_eq_of_perm_le _ (((List.pairwise_lt_finRange _).imp (fun h => le_of_lt h)).filter _)
                ((hSorted.imp (fun h => le_of_lt h)).take)
              rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) (((List.nodup_finRange _).filter _).take)]
              intro x
              simp only [List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true, decide_eq_true_eq]
              constructor
              · rintro ⟨hxOw, hxLt⟩
                have hxMem : x ∈ origNodeIdxs u := by simp [origNodeIdxs, List.mem_filter, List.mem_finRange, hxOw]
                obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hxMem
                have hpLtR : p < r := by
                  by_contra hGe
                  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hGe) with rfl | hGt
                  · rw [hrEq] at hpEq; rw [← hpEq] at hxLt; exact Nat.lt_irrefl _ hxLt
                  · have hGt2 := List.pairwise_iff_getElem.mp hSorted r p hrLt hpLt hGt
                    rw [hrEq, hpEq] at hGt2; exact Nat.lt_asymm hxLt hGt2
                rw [List.mem_iff_getElem]
                refine ⟨p, ?_, ?_⟩
                · rw [List.length_take]; change p < min r (origNodeIdxs u).length; omega
                · rw [List.getElem_take]; exact hpEq
              · intro hx
                obtain ⟨p, hpLt, hpEq⟩ := List.mem_iff_getElem.mp hx
                rw [List.length_take] at hpLt
                change p < min r (origNodeIdxs u).length at hpLt
                have hpLtR : p < r := (lt_min_iff.mp hpLt).1
                simp only [List.getElem_take] at hpEq
                have hPmem : (origNodeIdxs u)[p]'(Nat.lt_trans hpLtR hrLt) ∈ origNodeIdxs u :=
                  List.getElem_mem (Nat.lt_trans hpLtR hrLt)
                have hPlt : ((origNodeIdxs u)[p]'(Nat.lt_trans hpLtR hrLt)).1 < origI.1 := by
                  rw [← hrEq]; exact List.pairwise_iff_getElem.mp hSorted p r (Nat.lt_trans hpLtR hrLt) hrLt hpLtR
                rw [← hpEq]
                exact ⟨of_decide_eq_true (List.mem_filter.mp hPmem).2, hPlt⟩
            exact hComm
          rw [hFilt, List.length_map, List.length_take, min_eq_left (Nat.le_of_lt hrLt)]
        exact hEqTake.symm.trans (filter_take_length_eq_card ex.acts (fun a => decide (owner G a = u)) origI.1 (Nat.le_of_lt origI.2))
      have hBijCard : (Finset.univ.filter fun j : Fin acts'.length => j.1 < k.1 ∧ decide (owner G acts'[j.1] = u) = true).card =
          (Finset.univ.filter fun i : Fin ex.acts.length => i.1 < origI.1 ∧ decide (owner G ex.acts[i.1] = u) = true).card := by
        refine Finset.card_bij (fun j _ => σ.symm ⟨j.1, hLen ▸ j.2⟩) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj ⊢
          have hAj : acts'[j.1] = ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
          have hOwJ : owner G ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] = u := by rw [← hAj]; exact hj.2
          refine ⟨?_, hOwJ⟩
          by_contra hNotLt
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hNotLt) with hEq | hGt
          · have hFinEq : origI = σ.symm ⟨j.1, hLen ▸ j.2⟩ := Fin.ext hEq
            have hApp := congrArg σ hFinEq
            simp only [origI, Equiv.apply_symm_apply] at hApp
            have hKJ : k.1 = j.1 := by simpa using congrArg Fin.val hApp
            omega
          · have hSig := hResp origI (σ.symm ⟨j.1, hLen ▸ j.2⟩)
              (Relation.TransGen.single (Or.inl ⟨hGt, hOwOrig.trans hOwJ.symm⟩))
            simp only [origI, Equiv.apply_symm_apply] at hSig
            exact Nat.lt_asymm hj.1 hSig
        · intro j1 _ j2 _ hEq
          have hApp := congrArg σ hEq
          simp only [Equiv.apply_symm_apply] at hApp
          exact Fin.ext (by simpa using congrArg Fin.val hApp)
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hi
          let j : Fin acts'.length := ⟨(σ i).1, hLen.symm ▸ (σ i).2⟩
          refine ⟨j, ?_, by simp [j]⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
          have hSig := hResp i origI (Relation.TransGen.single (Or.inl ⟨hi.1, hi.2.trans hOwOrig.symm⟩))
          simp only [origI, Equiv.apply_symm_apply] at hSig
          refine ⟨hSig, ?_⟩
          have hAj : acts'[j.1] = ex.acts[(σ.symm ⟨j.1, hLen ▸ j.2⟩).1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
          have hSym : σ.symm ⟨j.1, hLen ▸ j.2⟩ = i := by simp [j]
          rw [hAj]; simp only [hSym]; exact hi.2
      exact hC1.trans (hBijCard.trans hRCard.symm)
    exact ⟨hCountEq ▸ hrLt, by simp only [hCountEq]; exact hrEq⟩
  have hPrefixEdge : ∀ (e : Edge) (k : Nat) (hk : k ≤ acts'.length),
      ∃ q : List M, edgeRecvs e (acts'.take k) ++ q = edgeSends e (acts'.take k) := by
    intro e k hk
    have hLenLe : (edgeRecvs e (acts'.take k)).length ≤ (edgeSends e (acts'.take k)).length := by
      rw [FinExec.edgeRecvs_length_eq_recvRank, FinExec.edgeSends_length_eq_sendRank]
      unfold recvRank sendRank
      rw [filter_take_length_eq_card acts' _ k hk, filter_take_length_eq_card acts' _ k hk]
      let recSet := Finset.univ.filter fun j : Fin acts'.length =>
        j.1 < k ∧ (match acts'[j.1] with | .receive e' _ => decide (e' = e) | _ => false) = true
      let sndSet := Finset.univ.filter fun j : Fin acts'.length =>
        j.1 < k ∧ (match acts'[j.1] with | .send e' _ => decide (e' = e) | _ => false) = true
      have hMap : ∀ j ∈ recSet, ∃ jS ∈ sndSet,
          sendRank e ex.acts (σ.symm ⟨jS.1, hLen ▸ jS.2⟩).1 = recvRank e ex.acts (σ.symm ⟨j.1, hLen ▸ j.2⟩).1 := by
        intro j hj
        simp only [recSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj
        let origJ : Fin ex.acts.length := σ.symm ⟨j.1, hLen ▸ j.2⟩
        have hAj : acts'[j.1] = ex.acts[origJ.1] := reorderActs_getElem ex.acts σ j.1 (hLen ▸ j.2)
        cases hRec : ex.acts[origJ.1] with
        | receive e' m =>
          rw [hAj, hRec] at hj
          have he : e' = e := of_decide_eq_true hj.2
          subst he
          obtain ⟨origI, _, hSendI, hRankEq, hHB⟩ := ex.fifo_matching_send hRec
          have hSig := hResp origI origJ (Relation.TransGen.single hHB)
          simp only [origJ, Equiv.apply_symm_apply] at hSig
          let jS : Fin acts'.length := ⟨(σ origI).1, hLen.symm ▸ (σ origI).2⟩
          refine ⟨jS, ?_, ?_⟩
          · simp only [sndSet, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨Nat.lt_trans hSig hj.1, ?_⟩
            have hAjS : acts'[jS.1] = ex.acts[(σ.symm ⟨jS.1, hLen ▸ jS.2⟩).1] := reorderActs_getElem ex.acts σ jS.1 (hLen ▸ jS.2)
            have hSym : σ.symm ⟨jS.1, hLen ▸ jS.2⟩ = origI := by simp [jS]
            rw [hAjS]; simp only [hSym]; rw [hSendI]; simp
          · have hSym : σ.symm ⟨jS.1, hLen ▸ jS.2⟩ = origI := by simp [jS]
            rw [hSym]; exact hRankEq
        | _ => rw [hAj, hRec] at hj; simp at hj
      have hRecvRankInj : ∀ (a b : Fin ex.acts.length) (ma mb : M),
          ex.acts[a.1] = .receive e ma → ex.acts[b.1] = .receive e mb →
          recvRank e ex.acts a.1 = recvRank e ex.acts b.1 → a = b := by
        intro a b ma mb ha hb hEq
        by_contra hNe
        have hStrict : ∀ (x y : Fin ex.acts.length) (mx : M), x.1 < y.1 →
            ex.acts[x.1] = .receive e mx → recvRank e ex.acts x.1 < recvRank e ex.acts y.1 := by
          intro x y mx hxy hx
          unfold recvRank
          rw [filter_take_length_eq_card ex.acts _ x.1 (Nat.le_of_lt x.2),
              filter_take_length_eq_card ex.acts _ y.1 (Nat.le_of_lt y.2)]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
            exact ⟨Nat.lt_trans hz.1 hxy, hz.2⟩, ?_⟩
          intro hEqS
          have hMem := (Finset.ext_iff.mp hEqS x).mpr (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hx]; exact ⟨hxy, rfl⟩)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hMem
          exact Nat.lt_irrefl _ hMem.1
        rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with h1 | h2
        · exact Nat.ne_of_lt (hStrict a b ma h1 ha) hEq
        · exact Nat.ne_of_gt (hStrict b a mb h2 hb) hEq
      let f : Fin acts'.length → Fin acts'.length := fun j =>
        if h : j ∈ recSet then Classical.choose (hMap j h) else j
      apply Finset.card_le_card_of_injOn f
      · intro j hj
        have hj' : j ∈ recSet := Finset.mem_coe.mp hj
        simp only [Finset.mem_coe, f, hj', ↓reduceDIte]
        exact (Classical.choose_spec (hMap j hj')).1
      · intro j1 hj1 j2 hj2 hEq
        have hj1' : j1 ∈ recSet := Finset.mem_coe.mp hj1
        have hj2' : j2 ∈ recSet := Finset.mem_coe.mp hj2
        simp only [f, hj1', hj2', ↓reduceDIte] at hEq
        have h1 := (Classical.choose_spec (hMap j1 hj1')).2
        have h2 := (Classical.choose_spec (hMap j2 hj2')).2
        simp only [hEq] at h1
        have hReq : recvRank e ex.acts (σ.symm ⟨j1.1, hLen ▸ j1.2⟩).1 =
            recvRank e ex.acts (σ.symm ⟨j2.1, hLen ▸ j2.2⟩).1 := h1.symm.trans h2
        simp only [recSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj1' hj2'
        have hAj1 := reorderActs_getElem ex.acts σ j1.1 (hLen ▸ j1.2)
        have hAj2 := reorderActs_getElem ex.acts σ j2.1 (hLen ▸ j2.2)
        cases hR1 : ex.acts[(σ.symm ⟨j1.1, hLen ▸ j1.2⟩).1] <;> rw [hAj1, hR1] at hj1' <;> try simp at hj1'
        cases hR2 : ex.acts[(σ.symm ⟨j2.1, hLen ▸ j2.2⟩).1] <;> rw [hAj2, hR2] at hj2' <;> try simp at hj2'
        rename_i e1 m1 e2 m2
        have he1 : e1 = e := hj1'.2; subst e1
        have he2 : e2 = e := hj2'.2; subst e2
        have hSymEq := hRecvRankInj _ _ m1 m2 hR1 hR2 hReq
        have hApp := congrArg σ hSymEq
        simp only [Equiv.apply_symm_apply] at hApp
        exact Fin.ext (by simpa using congrArg Fin.val hApp)
    have hFullBal := ex.fifo_balance e ⟨ex.acts.length, Nat.lt_succ_self _⟩
    simp only [List.take_length] at hFullBal
    rw [← causal_reordering_preserves_edgeRecvs hResp e,
        ← causal_reordering_preserves_edgeSends hResp e] at hFullBal
    have hSplitR : edgeRecvs e acts' = edgeRecvs e (acts'.take k) ++ edgeRecvs e (acts'.drop k) := by
      unfold edgeRecvs; rw [← List.filterMap_append, List.take_append_drop]
    have hSplitS : edgeSends e acts' = edgeSends e (acts'.take k) ++ edgeSends e (acts'.drop k) := by
      unfold edgeSends; rw [← List.filterMap_append, List.take_append_drop]
    rw [hSplitR, hSplitS] at hFullBal
    refine ⟨(edgeSends e (acts'.take k)).drop (edgeRecvs e (acts'.take k)).length, ?_⟩
    apply List.ext_getElem
    · rw [List.length_append, List.length_drop]; omega
    · intro p hp1 hp2
      by_cases hpr : p < (edgeRecvs e (acts'.take k)).length
      · rw [List.getElem_append_left hpr]
        have hL := congrArg (fun l => l[p]?) hFullBal
        have hpA : p < (edgeRecvs e (acts'.take k) ++ edgeRecvs e (acts'.drop k) ++
            ex.wireAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ e).length := by
          rw [List.length_append, List.length_append]; omega
        have hpB : p < (edgeSends e (acts'.take k) ++ edgeSends e (acts'.drop k)).length := by
          rw [List.length_append]; omega
        simp only [List.getElem?_eq_getElem hpA, List.getElem?_eq_getElem hpB, Option.some.injEq] at hL
        rw [List.getElem_append_left (by rw [List.length_append]; omega),
            List.getElem_append_left hpr,
            List.getElem_append_left hp2] at hL
        exact hL
      · rw [List.getElem_append_right (Nat.le_of_not_lt hpr), List.getElem_drop]
        congr 1; omega
  let states' : Fin (acts'.length + 1) → (c : Component Node Edge) → LocalState State M c := fun k c =>
    match c with
    | .inl u => origNodeState u (nodeCount u k.1)
    | .inr e => (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
  have hWireBal' : ∀ (k : Fin (acts'.length + 1)) (e : Edge),
      edgeRecvs e (acts'.take k.1) ++ ((edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length) =
      edgeSends e (acts'.take k.1) := by
    intro k e
    obtain ⟨q, hq⟩ := hPrefixEdge e k.1 (Nat.le_of_lt_succ k.2)
    have hqEq : q = (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length := by
      rw [← hq, List.drop_left]
    rw [← hqEq]; exact hq
  have hInitEq : states' 0 = ex.states 0 := by
    funext c
    cases c with
    | inl u => simp [states', nodeCount, origNodeState, FinExec.nodeAt]
    | inr e =>
      have h0 : ex.states 0 (.inr e) = [] := ex.init (.inr e)
      simp only [states', Fin.val_zero, List.take_zero, edgeSends, edgeRecvs, List.filterMap_nil,
        List.length_nil, List.drop_zero]
      exact h0.symm
  have hFinalEq : states' ⟨acts'.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ := by
    funext c
    cases c with
    | inl u =>
      simp only [states']
      have hCnt : nodeCount u acts'.length = (origNodeIdxs u).length := by
        simp only [nodeCount, List.take_length]
        have hNA := causal_reordering_preserves_nodeActs hResp u
        unfold nodeActs at hNA
        rw [hNA]
        have hL : (ex.acts.filter (fun a => decide (owner G a = u))).length = (origNodeIdxs u).length := by
          have hE : ex.acts = (List.finRange ex.acts.length).map (fun i => ex.acts[i.1]) := by
            apply List.ext_getElem <;> simp
          conv_lhs => rw [hE]
          rw [List.filter_map, List.length_map]; rfl
        exact hL
      rw [hCnt, hOrigFinal u]; rfl
    | inr e =>
      have hWB := hWireBal' ⟨acts'.length, Nat.lt_succ_self _⟩ e
      rw [List.take_length] at hWB
      rw [causal_reordering_preserves_edgeRecvs hResp e,
          causal_reordering_preserves_edgeSends hResp e] at hWB
      have hOrigB := ex.fifo_balance e ⟨ex.acts.length, Nat.lt_succ_self _⟩
      simp only [List.take_length] at hOrigB
      change (edgeSends e (acts'.take acts'.length)).drop (edgeRecvs e (acts'.take acts'.length)).length =
        ex.wireAt ⟨ex.acts.length, Nat.lt_succ_self _⟩ e
      rw [List.take_length, causal_reordering_preserves_edgeRecvs hResp e,
          causal_reordering_preserves_edgeSends hResp e]
      exact List.append_cancel_left (hWB.trans hOrigB.symm)
  have hStep' : ∀ k : Fin acts'.length,
      (network P).step (states' ⟨k.1, Nat.lt_succ_of_lt k.2⟩) acts'[k.1] (states' ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
    intro k
    have hOrigStepNe : familyRole (family P) acts'[k.1] ≠ .absent := by
      have hAj := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
      rw [hAj]; exact (ex.step (σ.symm ⟨k.1, hLen ▸ k.2⟩)).1
    refine ⟨hOrigStepNe, ?_⟩
    intro c
    have hTake : acts'.take (k.1 + 1) = acts'.take k.1 ++ [acts'[k.1]] := List.take_succ_eq_append_getElem k.2
    cases c with
    | inl u =>
      have hPart := FinExec.owner_eq_iff_role_ne_absent P u acts'[k.1]
      by_cases hOw : owner G acts'[k.1] = u
      · have hR : (family P (.inl u)).role acts'[k.1] ≠ .absent := hPart.mpr hOw
        simp only [Participates, hR, ↓reduceIte]
        simp only [family, states']
        have hCntSucc : nodeCount u (k.1 + 1) = nodeCount u k.1 + 1 := by
          dsimp only [nodeCount]; rw [hTake, List.filter_append]; simp [hOw]
        rw [hCntSucc]
        obtain ⟨hlt, hMatch⟩ := hNodeMatch k u hOw
        have hStepU := hOrigStep u (nodeCount u k.1) hlt
        simp only [hMatch] at hStepU
        have hAj := reorderActs_getElem ex.acts σ k.1 (hLen ▸ k.2)
        rwa [← hAj] at hStepU
      · have hR : (family P (.inl u)).role acts'[k.1] = .absent :=
          Classical.byContradiction fun h => hOw (hPart.mp h)
        simp only [Participates, hR, ↓reduceIte, states']
        have hCntSame : nodeCount u (k.1 + 1) = nodeCount u k.1 := by
          dsimp only [nodeCount]; rw [hTake, List.filter_append]; simp [hOw]
        rw [hCntSame]
    | inr e =>
      have hB0 := hWireBal' ⟨k.1, Nat.lt_succ_of_lt k.2⟩ e
      have hB1 := hWireBal' ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩ e
      cases hA : acts'[k.1] with
      | send e' m =>
        by_cases he : e' = e
        · subst he
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
            ↓reduceIte, reduceCtorEq, states']
          refine ⟨(.send, m), rfl, ?_⟩
          have hR1 : edgeRecvs e' (acts'.take (k.1 + 1)) = edgeRecvs e' (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e' (acts'.take (k.1 + 1)) = edgeSends e' (acts'.take k.1) ++ [m] := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          dsimp only at hB0 ⊢
          rw [hR1, hS1, ← hB0, List.append_assoc, List.drop_left, List.drop_left]
          simp only [↓reduceIte]
        · simp only [Participates, family, fifo, LabeledFIFO.channel, port, he, ↓reduceIte, states']
          have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends, he]
          change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
            (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
          rw [hR1, hS1]
      | receive e' m =>
        by_cases he : e' = e
        · subst he
          simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel,
            ↓reduceIte, reduceCtorEq, states']
          refine ⟨(.receive, m), rfl, rfl, ?_⟩
          have hR1 : edgeRecvs e' (acts'.take (k.1 + 1)) = edgeRecvs e' (acts'.take k.1) ++ [m] := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
          have hS1 : edgeSends e' (acts'.take (k.1 + 1)) = edgeSends e' (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          dsimp only at hB0 hB1 ⊢
          set q1 := (edgeSends e' (acts'.take (k.1 + 1))).drop (edgeRecvs e' (acts'.take (k.1 + 1))).length
          rw [hR1, hS1, List.append_assoc, List.singleton_append, ← hB0] at hB1
          exact (List.append_cancel_left hB1).symm
        · simp only [Participates, family, fifo, LabeledFIFO.channel, port, he, ↓reduceIte, states']
          have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
            rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs, he]
          have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
            rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
          change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
            (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
          rw [hR1, hS1]
      | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
        simp only [Participates, family, fifo, LabeledFIFO.channel, port, ↓reduceIte, states']
        have hR1 : edgeRecvs e (acts'.take (k.1 + 1)) = edgeRecvs e (acts'.take k.1) := by
          rw [hTake, edgeRecvs, List.filterMap_append, hA]; simp [edgeRecvs]
        have hS1 : edgeSends e (acts'.take (k.1 + 1)) = edgeSends e (acts'.take k.1) := by
          rw [hTake, edgeSends, List.filterMap_append, hA]; simp [edgeSends]
        change (edgeSends e (acts'.take (k.1 + 1))).drop (edgeRecvs e (acts'.take (k.1 + 1))).length =
          (edgeSends e (acts'.take k.1)).drop (edgeRecvs e (acts'.take k.1)).length
        rw [hR1, hS1]
  exact ⟨⟨acts', states', hInitEq.symm ▸ ex.init, hStep'⟩, rfl, hInitEq, hFinalEq,
    causal_reordering_preserves_nodeActs hResp⟩
```

#### hb_lt

Proves that every happened-before pair HB G acts i j satisfies i.1 < j.1, establishing irreflexivity and acyclicity of causality.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L100)

```lean
/-- Happened-before strictly respects execution index order. -/
theorem hb_lt [DecidableEq Edge] {G : Topology Node Edge}
    {acts : List (Action Node Edge M Input Output Local)}
    {i j : Fin acts.length} (h : HB G acts i j) : i.1 < j.1 := by
  induction h with
  | single h1 => exact hbStep_lt h1
  | tail _ h2 ih => exact Nat.lt_trans ih (hbStep_lt h2)
```

#### lamport_clock_projects_to_base

Proves that erasing scalar timestamps from any execution of lamportEndpoints P yields a valid execution of the base network P.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1210)

```lean
/-- Projection erasing Lamport clocks and message timestamps recovers an exact execution of `P`. -/
theorem lamport_clock_projects_to_base {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) :
    ∃ exB : FinExec P, ∃ hActs : exB.acts = ex.acts.map stripAction,
      ∀ k : Fin (ex.acts.length + 1),
        (∀ u : Node, exB.nodeAt ⟨k.1, by rw [hActs, List.length_map]; exact k.2⟩ u = (ex.nodeAt k u).base) ∧
        (∀ e : Edge, exB.wireAt ⟨k.1, by rw [hActs, List.length_map]; exact k.2⟩ e = (ex.wireAt k e).map Prod.snd) := by
  let actsB := ex.acts.map stripAction
  let statesB : Fin (actsB.length + 1) → (c : Component Node Edge) → LocalState State M c := fun k c =>
    let k' : Fin (ex.acts.length + 1) := ⟨k.1, by simpa [actsB] using k.2⟩
    match c with
    | .inl u => (ex.nodeAt k' u).base
    | .inr e => (ex.wireAt k' e).map Prod.snd
  have hInitB : (network P).initial (statesB 0) := by
    intro c
    cases c with
    | inl u =>
      have h0 := ex.init (.inl u)
      exact h0.1
    | inr e =>
      have h0 : ex.wireAt 0 e = [] := ex.init (.inr e)
      simp [statesB, h0, family, fifo, LabeledFIFO.channel, SerialFIFO.channel]
  have hStepB : ∀ k : Fin actsB.length,
      (network P).step (statesB ⟨k.1, Nat.lt_succ_of_lt k.2⟩) actsB[k.1] (statesB ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := by
    intro k
    have hkLt : k.1 < ex.acts.length := by simpa [actsB] using k.2
    have hActK : actsB[k.1] = stripAction ex.acts[k.1] := List.getElem_map _
    have hRoleNe : familyRole (family P) actsB[k.1] ≠ .absent := by
      intro hAbs
      have hAll := (familyRole_absent_iff (A := family P) actsB[k.1]).mp hAbs
      have hOw := hAll (.inl (owner G ex.acts[k.1]))
      rw [family_role, hActK] at hOw
      cases hA : ex.acts[k.1] <;> rw [hA] at hOw <;> simp [stripAction, owner, role, PointToPoint.control, listener] at hOw
    refine ⟨hRoleNe, ?_⟩
    intro c
    cases c with
    | inl u =>
      have hStepU := ex.node_step_at ⟨k.1, hkLt⟩ u
      have hPart := FinExec.owner_eq_iff_role_ne_absent P u actsB[k.1]
      have hOwB : owner G actsB[k.1] = owner G ex.acts[k.1] := by rw [hActK, stripAction_owner]
      by_cases hOw : owner G ex.acts[k.1] = u
      · have hR : (family P (.inl u)).role actsB[k.1] ≠ .absent := hPart.mpr (hOwB.trans hOw)
        simp only [Participates, hR, ↓reduceIte]
        simp only [family, statesB, hActK]
        simp only [hOw, ↓reduceIte] at hStepU
        dsimp only [lamportEndpoints, lamportProcess] at hStepU
        cases hA : ex.acts[k.1] <;> simp only [hA] at hStepU ⊢
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.1
        · exact hStepU.2.2.1
        · exact hStepU.2.1
      · have hR : (family P (.inl u)).role actsB[k.1] = .absent :=
          Classical.byContradiction fun h => hOw (hOwB.symm.trans (hPart.mp h))
        simp only [Participates, hR, ↓reduceIte, statesB]
        simp only [hOw, ↓reduceIte] at hStepU
        exact congrArg ClockState.base hStepU
    | inr e =>
      have hW := ex.wire_step_at ⟨k.1, hkLt⟩ e
      cases hA : ex.acts[k.1] with
      | send e' p =>
        rcases p with ⟨ts, m⟩
        rw [hA] at hW
        by_cases he : e' = e
        · subst he
          simp only [↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            SerialFIFO.channel, ↓reduceIte, reduceCtorEq, statesB]
          refine ⟨(.send, m), rfl, ?_⟩
          rw [hW, List.map_append]; rfl
        · simp only [he, ↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            he, ↓reduceIte, statesB]
          rw [hW]
      | receive e' p =>
        rcases p with ⟨ts, m⟩
        rw [hA] at hW
        by_cases he : e' = e
        · subst he
          simp only [↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            SerialFIFO.channel, ↓reduceIte, reduceCtorEq, statesB]
          refine ⟨(.receive, m), rfl, rfl, ?_⟩
          rw [hW, List.map_cons]
        · simp only [he, ↓reduceIte] at hW
          simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
            he, ↓reduceIte, statesB]
          rw [hW]
      | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
        rw [hA] at hW
        simp only [hActK, hA, stripAction, Participates, family, fifo, LabeledFIFO.channel, port,
          ↓reduceIte, statesB]
        rw [hW]
  exact ⟨⟨actsB, statesB, hInitB, hStepB⟩, rfl, fun k => ⟨fun _ => rfl, fun _ => rfl⟩⟩
```

#### lamport_clock_respects_hb

Proves that HB G ex.acts i j implies eventTS ex i < eventTS ex j in every execution of lamportEndpoints P.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1412)

```lean
/-- **Lamport Clock Condition (Lamport 1978, Theorem 18.2)**:
For any two events `i, j` in an execution of `lamportNetwork P`,
`HB G ex.acts i j → eventTS ex i < eventTS ex j`. -/
theorem lamport_clock_respects_hb {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) {i j : Fin ex.acts.length}
    (hHB : HB G ex.acts i j) :
    eventTS ex i < eventTS ex j := by
  induction hHB with
  | single hStep => exact lamport_clock_respects_hbStep ex hStep
  | tail _ hStep ih => exact Nat.lt_trans ih (lamport_clock_respects_hbStep ex hStep)
```

#### lamport_total_order_reordering

Sorts any Lamport-clocked execution by lexicographic (eventTS, owner) keys to obtain a causally equivalent execution with strictly increasing keys.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1424)

```lean
/-- **Lamport Total-Order Causal Reordering**:
For any `[LinearOrder Node]`, pairing `(eventTS ex k, owner G ex.acts[k])` into `Prod.Lex` yields
a strict total order on all events of `ex` that extends `HB`, and sorting `ex` by this total order
produces a valid causally equivalent execution of `lamportNetwork P`! -/
theorem lamport_total_order_reordering {G : Topology Node Edge} {State : Node → Type}
    [LinearOrder Node]
    {P : Endpoints G State M Input Output Local}
    (ex : FinExec (lamportEndpoints P)) :
    let key : Fin ex.acts.length → Nat ×ₗ Node := fun k => toLex (eventTS ex k, owner G ex.acts[k.1])
    Function.Injective key ∧
    (∀ i j : Fin ex.acts.length, HB G ex.acts i j → key i < key j) ∧
    (∃ ex' : FinExec (lamportEndpoints P),
      ex'.acts = reorderActs ex.acts (Tuple.sort key).symm ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      StrictMono (fun k : Fin ex.acts.length => key ((Tuple.sort key) k))) := by
  intro key
  have hInj : Function.Injective key := by
    intro i j hEq
    have hTs : eventTS ex i = eventTS ex j := congrArg (fun p => (ofLex p).1) hEq
    have hOw : owner G ex.acts[i.1] = owner G ex.acts[j.1] := congrArg (fun p => (ofLex p).2) hEq
    by_contra hNe
    rcases Nat.lt_or_gt_of_ne (fun h => hNe (Fin.ext h)) with h1 | h2
    · exact Nat.ne_of_lt (lamport_clock_respects_hb ex (Relation.TransGen.single (Or.inl ⟨h1, hOw⟩))) hTs
    · exact Nat.ne_of_gt (lamport_clock_respects_hb ex (Relation.TransGen.single (Or.inl ⟨h2, hOw.symm⟩))) hTs
  have hExt : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → key i < key j := by
    intro i j hHB
    exact Prod.Lex.left _ _ (lamport_clock_respects_hb ex hHB)
  obtain ⟨ex', hActs, hInit, hFin, hNode, hMono⟩ := logical_time_sorting_valid_execution ex key hExt
  refine ⟨hInj, hExt, ex', hActs, hInit, hFin, hNode, ?_⟩
  intro a b hab
  exact lt_of_le_of_ne (hMono (le_of_lt hab)) (fun hEq => ne_of_lt hab ((Tuple.sort key).injective (hInj hEq)))
```

#### logical_time_sorting_valid_execution

Specializes causal reordering to any strict HB-monotone timestamp function into a linear order.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportClocks.lean#L1078)

```lean
/-- **Logical-Time Sorting Corollary**:
Given ANY strict logical-time assignment `ltime : Fin ex.acts.length → α` into any `LinearOrder α`
such that `HB G ex.acts i j → ltime i < ltime j`, sorting `ex` by `ltime` (via `Tuple.sort`)
yields a valid causally equivalent execution of `PointToPoint.network P` with identical per-node
traces and identical final global configuration! -/
theorem logical_time_sorting_valid_execution [DecidableEq Node] [DecidableEq Edge]
    {G : Topology Node Edge} {State : Node → Type}
    {P : Endpoints G State M Input Output Local}
    {α : Type} [LinearOrder α]
    (ex : FinExec P) (ltime : Fin ex.acts.length → α)
    (hLT : ∀ i j : Fin ex.acts.length, HB G ex.acts i j → ltime i < ltime j) :
    ∃ ex' : FinExec P,
      ex'.acts = reorderActs ex.acts (Tuple.sort ltime).symm ∧
      ex'.states 0 = ex.states 0 ∧
      ex'.states ⟨ex'.acts.length, Nat.lt_succ_self _⟩ = ex.states ⟨ex.acts.length, Nat.lt_succ_self _⟩ ∧
      (∀ u : Node, nodeActs G u ex'.acts = nodeActs G u ex.acts) ∧
      Monotone (fun k : Fin ex.acts.length => ltime ((Tuple.sort ltime) k)) := by
  have hResp : RespectsHB G ex.acts (Tuple.sort ltime).symm := by
    intro i j hHB
    have hLt := hLT i j hHB
    by_contra hNotLt
    have hLe : ((Tuple.sort ltime).symm j).1 ≤ ((Tuple.sort ltime).symm i).1 := Nat.le_of_not_lt hNotLt
    have hMono := Tuple.monotone_sort ltime hLe
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at hMono
    exact not_le.mpr hLt hMono
  obtain ⟨ex', hActs, hInit, hFin, hNode⟩ := causal_reordering_valid_execution ex (Tuple.sort ltime).symm hResp
  exact ⟨ex', hActs, hInit, hFin, hNode, Tuple.monotone_sort ltime⟩
```

#### lamport_mutex_eventually_enters

Proves under weak fairness that every process entering the trying region eventually enters the critical section.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L2667)

```lean
/-- **Lamport Mutual Exclusion Lockout-Freedom (Liveness, Lamport 1978; Lynch §18.2)**:
In any weakly fair execution `fair : r.IsFairExecution (tasks n)`, whenever process `i` is in
`.trying` at step `k0`, there exists `k ≥ k0` at which process `i` is in `.critical`. -/
theorem lamport_mutex_eventually_enters {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (fair : r.IsFairExecution (tasks n)) {k0 : Nat} {i : Fin n}
    (hTry0 : (node (r.stateAt k0) i).phase = .trying) :
    ∃ k ≥ k0, (node (r.stateAt k) i).phase = .critical := by
  classical
  have hMy0Ex : ∃ ri, (node (r.stateAt k0) i).myReq = some ri := by
    cases h : (node (r.stateAt k0) i).myReq with
    | none => have := ((lamport_mutex_active_invariant fair.1 k0).1 i).1.mpr h; rw [hTry0] at this; cases this
    | some ri => exact ⟨ri, rfl⟩
  obtain ⟨ri, hMy0⟩ := hMy0Ex
  have hOrgI : ri.origin = i := ((lamport_mutex_active_invariant fair.1 k0).1 i).2 ri hMy0 |>.1
  -- Step 1: Wait until `i` either enters `.critical` or receives `lastSeen_i p > ri.ts` from every `p ≠ i`!
  obtain ⟨kStab, hkStab, hRes⟩ := fair_eventually_acked fair hTry0 hMy0
  rcases hRes with hCrit | ⟨hTryS, hMyS, hAckS⟩
  · exact ⟨kStab, hkStab, hCrit⟩
  -- For all `m ≥ kStab`, every `p ≠ i` has `clock_p ≥ lastSeen_i p > ri.ts`!
  have hClkGt : ∀ m ≥ kStab, ∀ p : Fin n, p ≠ i → ri.ts < (node (r.stateAt m) p).clock := by
    intro m hm p hpi
    have h1 := hAckS p hpi
    have h2 := (lamport_mutex_fifo_monotone fair.1 kStab p i hpi).1
    have h3 := mutex_clock_le_of_le fair.1 p hm
    omega
  -- Finite universe of all `ReqId n` with `ts ≤ ri.ts` and `reqLt r' ri`:
  let univReqs : Finset (ReqId n) :=
    ((Finset.range (ri.ts + 1)).product Finset.univ).image (fun p => ⟨p.1, p.2⟩)
  let remReqs : Nat → Finset (ReqId n) := fun m =>
    univReqs.filter (fun req => reqLt req ri ∧ ReqPresent (r.stateAt m) req)
  have hMemUniv : ∀ req : ReqId n, reqLt req ri → req ∈ univReqs := by
    intro req hlt
    exact Finset.mem_image.mpr ⟨(req.ts, req.origin),
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (reqLt_ts_le hlt)), Finset.mem_univ _⟩,
      by cases req; rfl⟩
  -- Key monotonicity: while `i` has not entered `.critical` (so `phase_i = .trying`, `myReq_i = some ri`),
  -- NO new request with `reqLt req ri` can EVER become present (`remReqs (m + 1) ⊆ remReqs m`)!
  have hRemMono : ∀ m ≥ kStab,
      (node (r.stateAt m) i).phase = .trying → (node (r.stateAt m) i).myReq = some ri →
      remReqs (m + 1) ⊆ remReqs m := by
    intro m hm hTryM hMyM req hIn
    simp only [remReqs, Finset.mem_filter] at hIn ⊢
    refine ⟨hIn.1, hIn.2.1, ?_⟩
    have hPres1 := hIn.2.2
    have hMB := lamport_mutex_msg_bound fair.1 m
    cases hEv : r.events.get? m with
    | none => simpa [ReqPresent, Path.stateAt, hEv] using hPres1
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [ReqPresent, Path.stateAt, hEv] at hPres1
      cases a with
      | invoke u x =>
        cases x
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          by_cases hId : (node (r.stateAt m) u).phase = .idle
          · simp only [hId, ↓reduceIte] at hU
            have hui : u ≠ i := by intro h; subst h; rw [hTryM] at hId; cases hId
            have hNewNe : req ≠ ⟨(node (r.stateAt m) u).clock + 1, u⟩ := by
              intro hEq; have := hClkGt m hm u hui; have := reqLt_ts_le hIn.2.1; rw [hEq] at this; dsimp only at this; omega
            rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
            · left
              by_cases ho : req.origin = u
              · rw [ho, hU] at hMy; injection hMy with hEq; exact absurd hEq.symm hNewNe
              · rw [hOther _ ho] at hMy; exact hMy
            · right; left; refine ⟨q, ?_⟩
              by_cases hq : q = u
              · subst hq; rw [hU] at hP; dsimp only at hP
                rcases List.mem_append.mp hP with hOld | hNew
                · exact hOld
                · exact absurd (List.mem_singleton.mp hNew) hNewNe
              · rw [hOther _ hq] at hP; exact hP
            · right; right; refine ⟨q, ?_⟩
              rw [hW] at hQ
              by_cases ho : req.origin = u
              · rw [ho, hU] at hQ; dsimp only at hQ
                by_cases hq : q = u
                · simp only [hq, ↓reduceIte] at hQ; rw [ho, hq]; exact hQ
                · simp only [hq, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ
                  rcases hQ with hOld | hNew
                  · rw [ho]; exact List.mem_append.mpr hOld
                  · injection hNew with hEq; exact absurd hEq hNewNe
              · rw [hOther _ ho] at hQ; exact hQ
          · simp only [hId, ↓reduceIte] at hU
            have hAll : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
              by_cases hv : v = u
              · subst hv; exact hU
              · exact hOther v hv
            simpa [ReqPresent, hAll, hW] using hPres1
      | respond u y =>
        cases y
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt m) v).myReq ∧
            (node cfg' v).pending = (node (r.stateAt m) v).pending ∧
            (node cfg' v).outbox = (node (r.stateAt m) v).outbox := fun v => by
          rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
          · rw [hEq]; exact ⟨rfl, rfl, rfl⟩
          · rw [hU]; exact ⟨rfl, rfl, rfl⟩
        rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
        · exact Or.inl (by rw [(hPres _).1] at hMy; exact hMy)
        · exact Or.inr (Or.inl ⟨q, by rw [(hPres q).2.1] at hP; exact hP⟩)
        · exact Or.inr (Or.inr ⟨q, by rw [hW, (hPres _).2.2] at hQ; exact hQ⟩)
      | stop _ =>
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        have hN : ∀ v, node cfg' v = node (r.stateAt m) v := fun v => by
          rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
        simpa [ReqPresent, hN, hW] using hPres1
      | internal u d =>
        cases d
        have hW := fun e => wire_unchanged_of_exec fair.1 hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
        rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
        · simp [role, PointToPoint.control] at hAbs
        · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
            · exact hEq
            · exact absurd hV.symm hv
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · left
            by_cases ho : req.origin = u
            · rw [ho, hU] at hMy; cases hMy
            · rw [hOther _ ho] at hMy; exact hMy
          · right; left; refine ⟨q, ?_⟩
            by_cases hq : q = u
            · subst hq; rw [hU] at hP; exact (List.mem_filter.mp hP).1
            · rw [hOther _ hq] at hP; exact hP
          · right; right; refine ⟨q, ?_⟩
            rw [hW] at hQ
            by_cases ho : req.origin = u
            · rw [ho, hU] at hQ; dsimp only at hQ
              by_cases hq : q = u
              · simp only [hq, ↓reduceIte] at hQ; rw [ho, hq]; exact hQ
              · simp only [hq, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton] at hQ
                rcases hQ with hOld | hNew
                · rw [ho]; exact List.mem_append.mpr hOld
                · cases hNew
            · rw [hOther _ ho] at hQ; exact hQ
      | send e ms =>
        have hW := wire_send_of_exec fair.1 hEv
        rcases node_step_of_exec fair.1 hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
        · simp [role, PointToPoint.control, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
            · exact hEq
            · exact absurd hS.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
            wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
          have hQEq : ∀ s d, wire cfg' (s, d) ++ (node cfg' s).outbox d =
              wire (r.stateAt m) (s, d) ++ (node (r.stateAt m) s).outbox d := by
            intro s d
            by_cases hsd : (s, d) = e
            · rcases e with ⟨es, ed⟩; injection hsd with h1 h2; subst h1; subst h2
              rw [hW, hU]; dsimp only; rw [Function.update_self, hOB, List.append_assoc]; rfl
            · rw [hOtherW _ hsd]
              by_cases hs : s = e.1
              · subst hs; have hd : d ≠ e.2 := fun h => hsd (Prod.ext rfl h)
                rw [hU]; dsimp only; rw [Function.update_of_ne hd]
              · rw [hOtherN _ hs]
          have hPres : ∀ v, (node cfg' v).myReq = (node (r.stateAt m) v).myReq ∧
              (node cfg' v).pending = (node (r.stateAt m) v).pending := fun v => by
            by_cases hv : v = e.1
            · subst hv; rw [hU]; exact ⟨rfl, rfl⟩
            · rw [hOtherN _ hv]; exact ⟨rfl, rfl⟩
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · exact Or.inl (by rw [(hPres _).1] at hMy; exact hMy)
          · exact Or.inr (Or.inl ⟨q, by rw [(hPres q).2] at hP; exact hP⟩)
          · exact Or.inr (Or.inr ⟨q, by rw [hQEq] at hQ; exact hQ⟩)
      | receive e ms =>
        have hW := wire_recv_of_exec fair.1 hEv
        rcases node_step_of_exec fair.1 hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
        · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
        · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt m) v := fun v hv => by
            rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
            · exact hEq
            · exact absurd hD.symm hv
          have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m) d := fun d hd =>
            wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
          have hInE : ms ∈ wire (r.stateAt m) e ++ (node (r.stateAt m) e.1).outbox e.2 := by
            rw [hW]; exact List.mem_cons_self
          have hEM := hMB.1 e.1 e.2 ms hInE
          rcases hPres1 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · left
            by_cases ho : req.origin = e.2
            · rw [ho] at hMy; cases ms <;> (rw [hU] at hMy; exact ho ▸ hMy)
            · rw [hOtherN _ ho] at hMy; exact hMy
          · by_cases hq : q = e.2
            · subst hq
              cases ms with
              | req req0 =>
                rw [hU] at hP; dsimp only at hP
                rcases List.mem_append.mp hP with hOld | hNew
                · exact Or.inr (Or.inl ⟨e.2, hOld⟩)
                · rw [List.mem_singleton.mp hNew]
                  exact Or.inr (Or.inr ⟨e.2, by rw [hEM.2.1, show (e.1, e.2) = e from Prod.eta e, hW, List.cons_append]; exact List.mem_cons_self⟩)
              | ack _ => rw [hU] at hP; exact Or.inr (Or.inl ⟨e.2, hP⟩)
              | rel _ _ => rw [hU] at hP; exact Or.inr (Or.inl ⟨e.2, (List.mem_filter.mp hP).1⟩)
            · rw [hOtherN _ hq] at hP; exact Or.inr (Or.inl ⟨q, hP⟩)
          · right; right; refine ⟨q, ?_⟩
            rcases List.mem_append.mp hQ with hWr | hOB
            · apply List.mem_append_left
              by_cases heq : (req.origin, q) = e
              · rw [heq, hW]; exact List.mem_cons_of_mem _ (heq ▸ hWr)
              · rw [hOtherW _ heq] at hWr; exact hWr
            · apply List.mem_append_right
              by_cases ho : req.origin = e.2
              · rw [ho] at hOB
                cases ms with
                | req _ =>
                  rw [hU] at hOB; dsimp only at hOB
                  by_cases hq1 : q = e.1
                  · subst hq1; rw [Function.update_self, List.mem_append, List.mem_singleton] at hOB
                    rcases hOB with hOld | hEqM
                    · exact ho ▸ hOld
                    · cases hEqM
                  · rw [Function.update_of_ne hq1] at hOB; exact ho ▸ hOB
                | ack _ => rw [hU] at hOB; exact ho ▸ hOB
                | rel _ _ => rw [hU] at hOB; exact ho ▸ hOB
              · rw [hOtherN _ ho] at hOB; exact hOB
  -- Step 2: Strong induction on `(remReqs k).card`!
  have hDesc : ∀ d : Nat, ∀ k ≥ kStab, (remReqs k).card ≤ d →
      (node (r.stateAt k) i).phase = .trying → (node (r.stateAt k) i).myReq = some ri →
      ∃ k' ≥ k, (node (r.stateAt k') i).phase = .critical := by
    intro d
    induction d with
    | zero =>
      intro k hk hCard hTryK hMyK
      -- `remReqs k = ∅`, so while `i` stays in `.trying`, `remReqs m = ∅` and `respond i ()` is enabled!
      have hAdv := fair_stage_advance fair ⟨.inl i, .inr ()⟩
        (fun m => k ≤ m ∧ (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some ri ∧ (remReqs m).card = 0)
        (fun m => (node (r.stateAt m) i).phase = .critical)
        ⟨le_rfl, hTryK, hMyK, Nat.eq_zero_of_le_zero hCard⟩
        (by
          intro m _ ⟨hkm, hTryM, hMyM, hC0⟩
          have hSub := hRemMono m (le_trans hk hkm) hTryM hMyM
          have hC1 : (remReqs (m + 1)).card = 0 := Nat.eq_zero_of_le_zero (by have := Finset.card_le_card hSub; omega)
          cases hEv : r.events.get? m with
          | none => left; refine ⟨Nat.le_succ_of_le hkm, ?_, ?_, hC1⟩ <;> simpa [Path.stateAt, hEv]
          | some pair =>
            rcases pair with ⟨a, cfg'⟩
            simp only [Path.stateAt, hEv]
            rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
            · left; exact ⟨Nat.le_succ_of_le hkm, by rw [hEq]; exact hTryM, by rw [hEq]; exact hMyM, hC1⟩
            · cases a with
              | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m) i).phase ≠ .idle := (by rw [hTryM]; decide); simp only [hNeIdle, ↓reduceIte] at hU; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; right; rw [hU]
              | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [hTryM] at hC; cases hC
              | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩
              | receive _ ms => obtain ⟨_, hU⟩ := hSt; left; cases ms <;> exact ⟨Nat.le_succ_of_le hkm, by rw [hU]; exact hTryM, by rw [hU]; exact hMyM, hC1⟩)
        (by
          intro m _ ⟨hkm, hTryM, hMyM, hC0⟩
          have hAckM : IsAcked i (node (r.stateAt m) i) ri := fun p hpi =>
            Nat.lt_of_lt_of_le (hAckS p hpi) (mutex_lastSeen_monotone fair.1 i p (le_trans hk hkm))
          have hMinM : IsMinPending (node (r.stateAt m) i) ri := by
            intro r' hr' hne
            rcases reqLt_trichotomy ri r' with hlt | rfl | hgt
            · exact hlt
            · exact absurd rfl hne
            · exfalso
              have hMem : r' ∈ remReqs m := by
                simp only [remReqs, Finset.mem_filter]
                exact ⟨hMemUniv r' hgt, hgt, Or.inr (Or.inl ⟨i, hr'⟩)⟩
              have hPos := Finset.card_pos.mpr ⟨r', hMem⟩
              omega
          exact enter_enabled (r.stateAt m) i ri hTryM hMyM hOrgI hAckM hMinM)
        (by
          intro m _ a cfg' _ hEv hMem
          cases a with
          | respond u y =>
            cases y; have hu : u = i := hMem; rcases hu.symm with rfl
            rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
            · simp [role, PointToPoint.control] at hAbs
            · simp only [Path.stateAt, hEv]; rw [hU]
          | _ => cases hMem)
      exact hAdv
    | succ d ih =>
      intro k hk hCard hTryK hMyK
      by_cases hEmpty : (remReqs k).card = 0
      · -- Already 0, recurse via `ih` with `0 ≤ d`!
        exact ih k hk (by omega) hTryK hMyK
      · -- `remReqs k` is nonempty! Pick its `reqLt`-minimum element `rStar`!
        have hNonempty : (remReqs k).Nonempty := Finset.card_pos.mp (Nat.pos_of_ne_zero hEmpty)
        let score : ReqId n → Nat := fun x => x.ts * n + x.origin.1
        obtain ⟨rStar, hStarMem, hStarMin⟩ := Finset.exists_min_image (remReqs k) score hNonempty
        have hStarLtI : reqLt rStar ri := (Finset.mem_filter.mp hStarMem).2.1
        let pStar := rStar.origin
        -- Helper: if `i` enters `.critical` at any step `m ≥ k`, we are done!
        by_cases hCritAny : ∃ kc ≥ k, (node (r.stateAt kc) i).phase = .critical
        · exact hCritAny
        -- Otherwise, `i` stays in `.trying` with `myReq = some ri` for all `m ≥ k`, so `remReqs` is monotone non-increasing!
        have hStayI : ∀ m ≥ k, (node (r.stateAt m) i).phase = .trying ∧ (node (r.stateAt m) i).myReq = some ri := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact ⟨hTryK, hMyK⟩
          | succ m' hm' ihS =>
            cases hEv : r.events.get? m' with
            | none => simpa [Path.stateAt, hEv] using ihS
            | some pair =>
              rcases pair with ⟨a, cfg'⟩
              simp only [Path.stateAt, hEv]
              rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
              · rw [hEq]; exact ihS
              · cases a with
                | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m') i).phase ≠ .idle := (by rw [ihS.1]; decide); simp only [hNeIdle, ↓reduceIte] at hU; rw [hU]; exact ihS
                | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; exfalso; exact hCritAny ⟨m' + 1, Nat.le_succ_of_le hm', by simp only [Path.stateAt, hEv]; rw [hU]⟩
                | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ihS
                | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [ihS.1] at hC; cases hC
                | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ihS
                | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ihS)
        have hRemSub : ∀ m ≥ k, remReqs m ⊆ remReqs k := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact Finset.Subset.rfl
          | succ m' hm' ihSub =>
            exact Finset.Subset.trans (hRemMono m' (le_trans hk hm') (hStayI m' hm').1 (hStayI m' hm').2) ihSub
        -- Minimality of `rStar`: at ANY `m ≥ k`, NO `r' ∈ pending_{pStar}` can satisfy `reqLt r' rStar`!
        have hStarIsMinPending : ∀ m ≥ k, IsMinPending (node (r.stateAt m) pStar) rStar := by
          intro m hm r' hr' hne
          rcases reqLt_trichotomy rStar r' with hlt | rfl | hgt
          · exact hlt
          · exact absurd rfl hne
          · exfalso
            have hltI : reqLt r' ri := reqLt_trans hgt hStarLtI
            have hInM : r' ∈ remReqs m := by
              simp only [remReqs, Finset.mem_filter]
              exact ⟨hMemUniv r' hltI, hltI, Or.inr (Or.inl ⟨pStar, hr'⟩)⟩
            have hSc := hStarMin r' (hRemSub m hm hInM)
            rcases hgt with hltTs | ⟨hEqTs, hLtOrg⟩
            · have h1 : r'.ts * n + r'.origin.1 < (r'.ts + 1) * n := by
                rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left r'.origin.2 _
              have h2 : (r'.ts + 1) * n ≤ rStar.ts * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hltTs)
              dsimp only [score] at hSc; omega
            · dsimp only [score] at hSc; rw [hEqTs] at hSc; omega
        -- Step A: Show there exists `kRel ≥ k` at which `(node (r.stateAt kRel) pStar).myReq ≠ some rStar`!
        have hEventuallyNotMy : ∃ kRel ≥ k, (node (r.stateAt kRel) pStar).myReq ≠ some rStar := by
          by_cases hMyS : (node (r.stateAt k) pStar).myReq = some rStar
          · -- `pStar` is currently holding `rStar` (either `.trying` or `.critical`)!
            have hPhaseNotIdle : (node (r.stateAt k) pStar).phase ≠ .idle := by
              intro hId; have := ((lamport_mutex_active_invariant fair.1 k).1 pStar).1.mp hId; rw [hMyS] at this; cases this
            cases hPh : (node (r.stateAt k) pStar).phase with
            | idle => exact absurd hPh hPhaseNotIdle
            | critical => exact fair_critical_eventually_exits fair hPh hMyS
            | trying =>
              obtain ⟨kAck, hkAck, hResP⟩ := fair_eventually_acked fair hPh hMyS
              rcases hResP with hCritP | ⟨hTryP, hMyP, hAckP⟩
              · -- `pStar` entered `.critical` at `kAck`! Check if `myReq` is still `some rStar`:
                by_cases hStill : (node (r.stateAt kAck) pStar).myReq = some rStar
                · obtain ⟨kRel, hkRel, hNe⟩ := fair_critical_eventually_exits fair hCritP hStill
                  exact ⟨kRel, le_trans hkAck hkRel, hNe⟩
                · exact ⟨kAck, hkAck, hStill⟩
              · -- `pStar` is acked AND `rStar` is `IsMinPending` for all `m ≥ kAck`, so `respond pStar ()` fires!
                have hEnterP := fair_stage_advance fair ⟨.inl pStar, .inr ()⟩
                  (fun m => kAck ≤ m ∧ (node (r.stateAt m) pStar).phase = .trying ∧ (node (r.stateAt m) pStar).myReq = some rStar)
                  (fun m => (node (r.stateAt m) pStar).phase = .critical ∨ (node (r.stateAt m) pStar).myReq ≠ some rStar)
                  ⟨le_rfl, hTryP, hMyP⟩
                  (by
                    intro m _ ⟨hmA, hT, hM⟩
                    cases hEv : r.events.get? m with
                    | none => left; refine ⟨Nat.le_succ_of_le hmA, ?_, ?_⟩ <;> simpa [Path.stateAt, hEv]
                    | some pair =>
                      rcases pair with ⟨a, cfg'⟩
                      simp only [Path.stateAt, hEv]
                      rcases node_step_of_exec fair.1 hEv pStar with ⟨_, hEq⟩ | ⟨_, hSt⟩
                      · left; exact ⟨Nat.le_succ_of_le hmA, by rw [hEq]; exact hT, by rw [hEq]; exact hM⟩
                      · cases a with
                        | invoke _ u => cases u; obtain ⟨_, hU⟩ := hSt; have hNeIdle : (node (r.stateAt m) pStar).phase ≠ .idle := (by rw [hT]; decide); simp only [hNeIdle, ↓reduceIte] at hU; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; right; left; rw [hU]
                        | stop _ => obtain ⟨_, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | internal _ u => cases u; obtain ⟨_, hC, _⟩ := hSt; rw [hT] at hC; cases hC
                        | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; left; exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩
                        | receive _ ms => obtain ⟨_, hU⟩ := hSt; left; cases ms <;> exact ⟨Nat.le_succ_of_le hmA, by rw [hU]; exact hT, by rw [hU]; exact hM⟩)
                  (fun m _ ⟨hmA, hT, hM⟩ =>
                    enter_enabled (r.stateAt m) pStar rStar hT hM rfl
                      (fun q hqp => Nat.lt_of_lt_of_le (hAckP q hqp) (mutex_lastSeen_monotone fair.1 pStar q hmA))
                      (hStarIsMinPending m (le_trans hkAck hmA)))
                  (by
                    intro m _ a cfg' _ hEv hMem
                    cases a with
                    | respond u y =>
                      cases y; have hu : u = pStar := hMem; rcases hu.symm with rfl
                      rcases node_step_of_exec fair.1 hEv pStar with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
                      · simp [role, PointToPoint.control] at hAbs
                      · left; simp only [Path.stateAt, hEv]; rw [hU]
                    | _ => cases hMem)
                obtain ⟨kC, hkC, hCritP | hNeP⟩ := hEnterP
                · by_cases hStill : (node (r.stateAt kC) pStar).myReq = some rStar
                  · obtain ⟨kRel, hkRel, hNe⟩ := fair_critical_eventually_exits fair hCritP hStill
                    exact ⟨kRel, le_trans hkAck (le_trans hkC hkRel), hNe⟩
                  · exact ⟨kC, le_trans hkAck hkC, hStill⟩
                · exact ⟨kC, le_trans hkAck hkC, hNeP⟩
          · exact ⟨k, le_rfl, hMyS⟩
        -- Step B: Once `(node (r.stateAt kRel) pStar).myReq ≠ some rStar`, `rStar` can NEVER become `myReq` again
        -- (since `clock_{pStar} ≥ rStar.ts`), AND by `RelCleanInv`, for every `q ≠ pStar`, if `.req rStar` or `rStar ∈ pending_q`
        -- is still present, there is a `.rel t rStar` in `wire (pStar, q) ++ outbox_{pStar} q` which weak fairness delivers,
        -- completely erasing `rStar` from `q`!
        obtain ⟨kRel, hkRel, hNotMy⟩ := hEventuallyNotMy
        have hNotMyForever : ∀ m ≥ kRel, (node (r.stateAt m) pStar).myReq ≠ some rStar := by
          intro m hm
          induction m, hm using Nat.le_induction with
          | base => exact hNotMy
          | succ m' hm' ihN =>
            cases hEv : r.events.get? m' with
            | none => simpa [Path.stateAt, hEv] using ihN
            | some pair =>
              rcases pair with ⟨a, cfg'⟩
              simp only [Path.stateAt, hEv]
              rcases node_step_of_exec fair.1 hEv pStar with ⟨_, hEq⟩ | ⟨_, hSt⟩
              · rw [hEq]; exact ihN
              · cases a with
                | invoke _ u =>
                  cases u; obtain ⟨_, hU⟩ := hSt
                  split_ifs at hU with hId
                  · rw [hU]; dsimp only; intro hEq; injection hEq with hEqR
                    have hMBk := lamport_mutex_msg_bound fair.1 k
                    have hClkLe : rStar.ts ≤ (node (r.stateAt k) pStar).clock := by
                      rcases (Finset.mem_filter.mp hStarMem).2.2 with hM | ⟨q, hP⟩ | ⟨q, hQ⟩
                      · exact (hMBk.2.2 pStar rStar hM).2
                      · exact hMBk.2.1 q rStar hP
                      · exact (hMBk.1 pStar q (.req rStar) hQ).2.2
                    have hMono := mutex_clock_le_of_le fair.1 pStar (le_trans hkRel hm')
                    have hTs : (node (r.stateAt m') pStar).clock + 1 = rStar.ts := congrArg ReqId.ts hEqR
                    omega
                  · rw [hU]; exact ihN
                | respond _ u => cases u; obtain ⟨_, _, _, _, _, _, _, hU⟩ := hSt; rw [hU]; exact ihN
                | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact ihN
                | internal _ u => cases u; obtain ⟨_, _, _, _, _, hU⟩ := hSt; rw [hU]; simp
                | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact ihN
                | receive _ ms => obtain ⟨_, hU⟩ := hSt; cases ms <;> (rw [hU]; exact ihN)
        -- For every `q ≠ pStar`, eventually `rStar ∉ pending_q ∧ .req rStar ∉ wire (pStar, q) ++ outbox_{pStar} q` (and stays gone forever!):
        have hCleanPeer : ∀ q : Fin n, q ≠ pStar → ∃ kq ≥ kRel,
            ∀ m ≥ kq, rStar ∉ (node (r.stateAt m) q).pending ∧
              .req rStar ∉ wire (r.stateAt m) (pStar, q) ++ (node (r.stateAt m) pStar).outbox q := by
          intro q hqp
          -- First show: once BOTH are false at some `m0 ≥ kRel`, they stay false forever!
          have hStayGone : ∀ m0 ≥ kRel,
              (rStar ∉ (node (r.stateAt m0) q).pending ∧
               .req rStar ∉ wire (r.stateAt m0) (pStar, q) ++ (node (r.stateAt m0) pStar).outbox q) →
              ∀ m ≥ m0, rStar ∉ (node (r.stateAt m) q).pending ∧
                .req rStar ∉ wire (r.stateAt m) (pStar, q) ++ (node (r.stateAt m) pStar).outbox q := by
            intro m0 hm0 hGone0 m hm
            induction m, hm using Nat.le_induction with
            | base => exact hGone0
            | succ m' hm' ihG =>
              have hMBm := lamport_mutex_msg_bound fair.1 m'
              have hNotMyM' := hNotMyForever (m' + 1) (le_trans hm0 (Nat.le_succ_of_le hm'))
              cases hEv : r.events.get? m' with
              | none => simpa [Path.stateAt, hEv] using ihG
              | some pair =>
                rcases pair with ⟨a, cfg'⟩
                simp only [Path.stateAt, hEv] at hNotMyM' ⊢
                cases a with
                | invoke u x =>
                  cases x
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
                  · simp [role, PointToPoint.control, listener] at hAbs
                  · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                      · exact hEq
                      · exact absurd hV.symm hv
                    by_cases hId : (node (r.stateAt m') u).phase = .idle
                    · simp only [hId, ↓reduceIte] at hU
                      constructor
                      · by_cases hqu : q = u
                        · subst hqu; rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                          rintro (hOld | hEq)
                          · exact ihG.1 hOld
                          · exact hqp (congrArg ReqId.origin hEq).symm
                        · rw [hOther _ hqu]; exact ihG.1
                      · rw [hW]
                        by_cases hpu : pStar = u
                        · rw [hpu, hU]; dsimp only
                          simp only [hpu ▸ hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton]
                          rintro (hOld | hEqM)
                          · exact ihG.2 (by rw [hpu]; exact List.mem_append.mpr hOld)
                          · injection hEqM with hEqR; exact hNotMyM' (by rw [hpu, hU, hEqR])
                        · rw [hOther _ hpu]; exact ihG.2
                    · simp only [hId, ↓reduceIte] at hU
                      have hAll : ∀ v, node cfg' v = node (r.stateAt m') v := fun v => by
                        by_cases hv : v = u
                        · subst hv; exact hU
                        · exact hOther v hv
                      simpa [hAll, hW] using ihG
                | respond u y =>
                  cases y
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  have hPres : ∀ v, (node cfg' v).pending = (node (r.stateAt m') v).pending ∧
                      (node cfg' v).outbox = (node (r.stateAt m') v).outbox := fun v => by
                    rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, _, _, _, _, _, _, hU⟩
                    · rw [hEq]; exact ⟨rfl, rfl⟩
                    · rw [hU]; exact ⟨rfl, rfl⟩
                  rw [(hPres q).1, (hPres pStar).2, hW]; exact ihG
                | stop _ =>
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  have hN : ∀ v, node cfg' v = node (r.stateAt m') v := fun v => by
                    rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, _, hU⟩ <;> assumption
                  simpa [hN, hW] using ihG
                | internal u d =>
                  cases d
                  have hW := wire_unchanged_of_exec fair.1 hEv (e := (pStar, q)) (fun _ h => by cases h) (fun _ h => by cases h)
                  rcases node_step_of_exec fair.1 hEv u with ⟨hAbs, _⟩ | ⟨_, _, _, _, _, _, hU⟩
                  · simp [role, PointToPoint.control] at hAbs
                  · have hOther : ∀ v, v ≠ u → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hV, _⟩
                      · exact hEq
                      · exact absurd hV.symm hv
                    constructor
                    · by_cases hqu : q = u
                      · subst hqu; rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact ihG.1 h.1
                      · rw [hOther _ hqu]; exact ihG.1
                    · rw [hW]
                      by_cases hpu : pStar = u
                      · rw [hpu, hU]; dsimp only
                        simp only [hpu ▸ hqp, ↓reduceIte, ← List.append_assoc, List.mem_append, List.mem_singleton]
                        rintro (hOld | hEqM)
                        · exact ihG.2 (by rw [hpu]; exact List.mem_append.mpr hOld)
                        · cases hEqM
                      · rw [hOther _ hpu]; exact ihG.2
                | send e ms =>
                  have hW := wire_send_of_exec fair.1 hEv
                  rcases node_step_of_exec fair.1 hEv e.1 with ⟨hAbs, _⟩ | ⟨_, _, rest, hOB, hU⟩
                  · simp [role, PointToPoint.control, completeTopo] at hAbs
                  · have hOtherN : ∀ v, v ≠ e.1 → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hS, _⟩
                      · exact hEq
                      · exact absurd hS.symm hv
                    have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m') d := fun d hd =>
                      wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => hd (by injection h with h1; exact h1.symm)) (fun _ h => by cases h)
                    constructor
                    · by_cases hq1 : q = e.1
                      · subst hq1; rw [hU]; exact ihG.1
                      · rw [hOtherN _ hq1]; exact ihG.1
                    · by_cases heq : (pStar, q) = e
                      · rcases e with ⟨es, ed⟩; injection heq with h1 h2; subst h2
                        rw [h1, hW, hU]; dsimp only; rw [Function.update_self]
                        rw [h1, hOB] at ihG
                        rw [List.append_assoc]; exact ihG.2
                      · rw [hOtherW _ heq]
                        by_cases hp1 : pStar = e.1
                        · have hq2 : q ≠ e.2 := fun h => heq (Prod.ext hp1 h)
                          rw [hp1, hU]; dsimp only; rw [Function.update_of_ne hq2]; rw [← hp1]; exact ihG.2
                        · rw [hOtherN _ hp1]; exact ihG.2
                | receive e ms =>
                  have hW := wire_recv_of_exec fair.1 hEv
                  rcases node_step_of_exec fair.1 hEv e.2 with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
                  · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
                  · have hOtherN : ∀ v, v ≠ e.2 → node cfg' v = node (r.stateAt m') v := fun v hv => by
                      rcases node_step_of_exec fair.1 hEv v with ⟨_, hEq⟩ | ⟨_, hD, _⟩
                      · exact hEq
                      · exact absurd hD.symm hv
                    have hOtherW : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt m') d := fun d hd =>
                      wire_unchanged_of_exec fair.1 hEv (e := d) (fun _ h => by cases h) (fun _ h => hd (by injection h with h1; exact h1.symm))
                    have hEM := hMBm.1 e.1 e.2 ms (by rw [hW]; exact List.mem_cons_self)
                    constructor
                    · by_cases hq2 : q = e.2
                      · subst hq2
                        cases ms with
                        | req req0 =>
                          rw [hU]; dsimp only; rw [List.mem_append, List.mem_singleton]
                          rintro (hOld | rfl)
                          · exact ihG.1 hOld
                          · have heq : (pStar, e.2) = e := Prod.ext hEM.2.1 rfl
                            exact ihG.2 (List.mem_append_left _ (by rw [heq, hW]; exact List.mem_cons_self))
                        | ack _ => rw [hU]; exact ihG.1
                        | rel _ _ => rw [hU]; dsimp only; rw [List.mem_filter]; intro h; exact ihG.1 h.1
                      · rw [hOtherN _ hq2]; exact ihG.1
                    · intro hIn
                      rcases List.mem_append.mp hIn with hWr | hOB
                      · apply ihG.2; apply List.mem_append_left
                        by_cases heq : (pStar, q) = e
                        · rw [heq, hW]; exact List.mem_cons_of_mem _ (heq ▸ hWr)
                        · rw [hOtherW _ heq] at hWr; exact hWr
                      · apply ihG.2; apply List.mem_append_right
                        by_cases hp2 : pStar = e.2
                        · rw [hp2] at hOB ⊢; cases ms with
                          | req _ =>
                            rw [hU] at hOB; dsimp only at hOB
                            by_cases hq1 : q = e.1
                            · subst hq1; rw [Function.update_self, List.mem_append, List.mem_singleton] at hOB
                              rcases hOB with hOld | hEqM
                              · exact hOld
                              · cases hEqM
                            · rw [Function.update_of_ne hq1] at hOB; exact hOB
                          | ack _ => rw [hU] at hOB; exact hOB
                          | rel _ _ => rw [hU] at hOB; exact hOB
                        · rw [hOtherN _ hp2] at hOB; exact hOB
          -- Now check at `kRel`: either already gone, or by `RelCleanInv` there is `.rel t rStar` in `wire (pStar, q) ++ outbox_{pStar} q`!
          by_cases hGone : rStar ∉ (node (r.stateAt kRel) q).pending ∧
              .req rStar ∉ wire (r.stateAt kRel) (pStar, q) ++ (node (r.stateAt kRel) pStar).outbox q
          · exact ⟨kRel, le_rfl, hStayGone kRel le_rfl hGone⟩
          · have hSome : .req rStar ∈ wire (r.stateAt kRel) (pStar, q) ++ (node (r.stateAt kRel) pStar).outbox q ∨
                rStar ∈ (node (r.stateAt kRel) q).pending := by tauto
            obtain ⟨t, ht⟩ := (lamport_mutex_rel_clean_invariant fair.1 kRel pStar rStar rfl hNotMy).2 q hqp hSome
            have hDeliv : ∃ kD ≥ kRel, ∃ cfgD, r.events.get? kD = some (.receive (pStar, q) (.rel t rStar), cfgD) := by
              rcases List.mem_append.mp ht with hWr | hOB
              · exact fair_wire_delivers_mem fair hWr
              · exact fair_outbox_delivers_mem fair hOB
            obtain ⟨kD, hkD, cfgD, hEvD⟩ := hDeliv
            -- Immediately after `kD`, `rStar ∉ pending_q` AND `.req rStar ∉ wire (pStar, q) ++ outbox_{pStar} q`!
            have hGoneD : rStar ∉ (node (r.stateAt (kD + 1)) q).pending ∧
                .req rStar ∉ wire (r.stateAt (kD + 1)) (pStar, q) ++ (node (r.stateAt (kD + 1)) pStar).outbox q := by
              simp only [Path.stateAt, hEvD]
              have hW := wire_recv_of_exec fair.1 hEvD
              rcases node_step_of_exec fair.1 hEvD q with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
              · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
              · have hEqP : node cfgD pStar = node (r.stateAt kD) pStar := by
                  rcases node_step_of_exec fair.1 hEvD pStar with ⟨_, hEq⟩ | ⟨_, hD, _⟩
                  · exact hEq
                  · exact absurd hD hqp
                constructor
                · rw [hU]; dsimp only; rw [List.mem_filter]; simp
                · rw [hEqP]; intro hIn
                  have hPW := (lamport_mutex_fifo_monotone fair.1 kD pStar q hqp.symm).2.2
                  rw [hW, List.cons_append, List.pairwise_cons] at hPW
                  have hGt : t < rStar.ts := hPW.1 (.req rStar) hIn
                  have hLt : rStar.ts < t := (lamport_mutex_msg_bound fair.1 kD).1 pStar q (.rel t rStar) (by rw [hW]; exact List.mem_cons_self) |>.2.2.1
                  omega
            exact ⟨kD + 1, Nat.le_succ_of_le hkD, hStayGone (kD + 1) (Nat.le_succ_of_le hkD) hGoneD⟩
        -- Take max `kDone` over all `q ≠ pStar`!
        let f : Fin n → Nat := fun q => if h : q ≠ pStar then (hCleanPeer q h).choose else kRel
        let kDone := Finset.univ.sup f ⊔ kRel
        have hkDoneGe : kRel ≤ kDone := le_sup_right
        have hStarGone : rStar ∉ remReqs kDone := by
          simp only [remReqs, Finset.mem_filter]; intro h
          rcases h.2.2 with hMy | ⟨q, hP⟩ | ⟨q, hQ⟩
          · exact hNotMyForever kDone hkDoneGe hMy
          · by_cases hqp : q = pStar
            · subst hqp; exact (lamport_mutex_rel_clean_invariant fair.1 kDone pStar rStar rfl (hNotMyForever kDone hkDoneGe)).1 hP
            · have hLe : f q ≤ kDone := le_trans (Finset.le_sup (Finset.mem_univ q)) le_sup_left
              have hfq : f q = (hCleanPeer q hqp).choose := by simp [f, hqp]
              rw [hfq] at hLe
              exact ((hCleanPeer q hqp).choose_spec.2 kDone hLe).1 hP
          · by_cases hqp : q = pStar
            · subst hqp
              have hMBd := lamport_mutex_msg_bound fair.1 kDone
              exact (hMBd.1 pStar pStar (.req rStar) hQ).1 rfl
            · have hLe : f q ≤ kDone := le_trans (Finset.le_sup (Finset.mem_univ q)) le_sup_left
              have hfq : f q = (hCleanPeer q hqp).choose := by simp [f, hqp]
              rw [hfq] at hLe
              exact ((hCleanPeer q hqp).choose_spec.2 kDone hLe).2 hQ
        have hSubDone : remReqs kDone ⊂ remReqs k :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hRemSub kDone (le_trans hkRel hkDoneGe), fun hEq => hStarGone (hEq ▸ hStarMem)⟩
        have hCardLt : (remReqs kDone).card < (remReqs k).card := Finset.card_lt_card hSubDone
        obtain ⟨k', hk'Ge, hC'⟩ := ih kDone (le_trans hk (le_trans hkRel hkDoneGe)) (by omega)
          (hStayI kDone (le_trans hkRel hkDoneGe)).1 (hStayI kDone (le_trans hkRel hkDoneGe)).2
        exact ⟨k', le_trans (le_trans hkRel hkDoneGe) hk'Ge, hC'⟩
  obtain ⟨k', hk'Ge, hC'⟩ := hDesc (remReqs kStab).card kStab le_rfl le_rfl hTryS hMyS
  exact ⟨k', le_trans hkStab hk'Ge, hC'⟩
```

#### lamport_mutex_messages_bound

Proves an exact wire-level message conservation invariant bounding total messages sent by 3(n − 1) per critical-section entry.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1631)

```lean
/-- **Lamport Mutual Exclusion Message Complexity Bound (Lamport 1978; Lynch §18.2)**:
Across any `k`-step prefix of any execution of `LamportMutex.network n`, the total number of
sent messages is at most `3 * (n - 1) * numEntries r k`. -/
theorem lamport_mutex_messages_bound {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    sentMsgs r k ≤ 3 * (n - 1) * numEntries r k := by
  obtain ⟨h1, h2, h3⟩ := mutex_message_conservation hExec k
  have hExLe : numExits r k ≤ numEntries r k := by omega
  have hRecLe : numRecvReqs r k ≤ (n - 1) * numEntries r k := by omega
  have hMulLe : (n - 1) * numExits r k ≤ (n - 1) * numEntries r k := Nat.mul_le_mul_left (n - 1) hExLe
  have hSum : 3 * (n - 1) * numEntries r k =
      (n - 1) * numEntries r k + (n - 1) * numEntries r k + (n - 1) * numEntries r k := by ring
  omega
```

#### lamport_mutex_safety

Proves that no two distinct processes can simultaneously hold the critical section in any reachable state.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1248)

```lean
/-- **Lamport Mutual Exclusion Safety Theorem (Lamport 1978; Lynch §18.2)**:
At every step `k` of any execution of `LamportMutex.network n`, at most one process is in `.critical`. -/
theorem lamport_mutex_safety {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) {i j : Fin n}
    (hi : (node (r.stateAt k) i).phase = .critical)
    (hj : (node (r.stateAt k) j).phase = .critical) :
    i = j := by
  by_contra hne
  obtain ⟨h1, h2⟩ := lamport_mutex_active_invariant hExec k
  have hMyI : ∃ ri, (node (r.stateAt k) i).myReq = some ri := by
    cases h : (node (r.stateAt k) i).myReq with
    | none => have := (h1 i).1.mpr h; rw [hi] at this; cases this
    | some ri => exact ⟨ri, rfl⟩
  have hMyJ : ∃ rj, (node (r.stateAt k) j).myReq = some rj := by
    cases h : (node (r.stateAt k) j).myReq with
    | none => have := (h1 j).1.mpr h; rw [hj] at this; cases this
    | some rj => exact ⟨rj, rfl⟩
  obtain ⟨ri, hRi⟩ := hMyI
  obtain ⟨rj, hRj⟩ := hMyJ
  exact reqLt_asymm ((h2 i ri hi hRi).2 j (Ne.symm hne) rj hRj)
    ((h2 j rj hj hRj).2 i hne ri hRi)
```

#### lamport_rsm_eventually_applies

Proves that under weak task fairness, every submitted command eventually appears in every replica’s applied log.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1560)

```lean
/-- **Lamport RSM Weak-Fairness Liveness (`lamport_rsm_eventually_applies`)**:
Under `IsFairExecution (tasks s0 apply)`, every entry `e` minted at any step `k0` is eventually
applied by EVERY replica `i : Fin n`! -/
theorem lamport_rsm_eventually_applies {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (fair : r.IsFairExecution (tasks s0 apply))
    {k0 : Nat} {e : Entry n Cmd} (hMint : MintedAt r k0 e) (i : Fin n) :
    ∃ k ≥ k0, e ∈ (node (r.stateAt k) i).applied := by
  classical
  -- Step 1: For EVERY peer `p : Fin n`, there exists `k_p ≥ k0 + 1` where `e.ts < lastSeen_i p`
  -- AND (when `p = i`) `e ∈ received_i`!
  have hEachPeer : ∀ p : Fin n, ∃ k ≥ k0 + 1,
      e.ts < (node (r.stateAt k) i).lastSeen p ∧ e ∈ (node (r.stateAt k) p).received := by
    intro p
    -- At `k0 + 1`, `.req e` is in `e.origin`'s outbox to `p` (or wire/received)
    have hAt1 : .req e ∈ (node (r.stateAt (k0 + 1)) e.origin).outbox p ∨
        .req e ∈ wire (r.stateAt (k0 + 1)) (e.origin, p) ∨
        e ∈ (node (r.stateAt (k0 + 1)) p).received :=
      (rsm_broadcast_invariant fair.1 (k0 + 1)).1 k0 (Nat.lt_succ_self k0) e hMint p
    -- First show `e` is received by `p` at some `kRec ≥ k0 + 1`, putting `.ack t` (`t > e.ts`) into `p.outbox i`!
    -- Wait: `e` is minted at `k0`, so at `k0 + 1` it is directly in `e.origin.outbox p`!
    have hInOB0 : .req e ∈ (node (r.stateAt (k0 + 1)) e.origin).outbox p := by
      rcases hMint with ⟨cfg0, hEv0, hEts⟩
      rcases node_step_of_exec fair.1 hEv0 e.origin with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener] at hAbs
      · simp only [Path.stateAt, hEv0]; rw [hU]; dsimp only
        have hEqE : (⟨(node (r.stateAt k0) e.origin).clock + 1, e.origin, e.cmd⟩ : Entry n Cmd) = e := by
          cases e; simp_all
        rw [hEqE]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kS1, hgeS1, cfgS1, hEvS1⟩ := fair_outbox_sends fair hInOB0
    have hInW1 : .req e ∈ wire (r.stateAt (kS1 + 1)) (e.origin, p) := by
      simp only [Path.stateAt, hEvS1]; rw [wire_send_of_exec fair.1 hEvS1]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kR1, hgeR1, cfgR1, hEvR1⟩ := fair_wire_delivers fair hInW1
    -- At `kR1 + 1`: `e ∈ received_p` AND `.ack t` (`e.ts < t`) is in `p.outbox i`!
    have hRecP : e ∈ (node (r.stateAt (kR1 + 1)) p).received ∧
        ∃ t, e.ts < t ∧ .ack t ∈ (node (r.stateAt (kR1 + 1)) p).outbox i := by
      rcases node_step_of_exec fair.1 hEvR1 p with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
      · refine ⟨?_, max (node (r.stateAt kR1) p).clock e.ts + 1, Nat.lt_succ_of_le (le_max_right _ _), ?_⟩
        · simp only [Path.stateAt, hEvR1]; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
        · simp only [Path.stateAt, hEvR1]; rw [hU]; exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨hRecP1, t, htGt, hAckOB⟩ := hRecP
    obtain ⟨kS2, hgeS2, cfgS2, hEvS2⟩ := fair_outbox_sends fair hAckOB
    have hAckW : .ack t ∈ wire (r.stateAt (kS2 + 1)) (p, i) := by
      simp only [Path.stateAt, hEvS2]; rw [wire_send_of_exec fair.1 hEvS2]
      exact List.mem_append_right _ List.mem_cons_self
    obtain ⟨kR2, hgeR2, cfgR2, hEvR2⟩ := fair_wire_delivers fair hAckW
    have hLSAt : e.ts < (node (r.stateAt (kR2 + 1)) i).lastSeen p := by
      rcases node_step_of_exec fair.1 hEvR2 i with ⟨hAbs, _⟩ | ⟨_, _, hU⟩
      · simp [role, PointToPoint.control, listener, completeTopo] at hAbs
      · simp only [Path.stateAt, hEvR2]; rw [hU]; dsimp only; rw [Function.update_self]
        exact Nat.lt_of_lt_of_le htGt (le_max_right _ _)
    refine ⟨kR2 + 1, by omega, hLSAt, ?_⟩
    exact rsm_received_monotone fair.1 p (by omega) hRecP1
  -- Step 2: Take `kStab := Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ kOf`
  let kOf : Fin n → Nat := fun p => Classical.choose (hEachPeer p)
  have hUnivNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
  let kStab := Finset.univ.sup' hUnivNe kOf
  have hkStabGe : k0 + 1 ≤ kStab := by
    have hle : kOf i ≤ kStab := Finset.le_sup' kOf (Finset.mem_univ i)
    exact le_trans (Classical.choose_spec (hEachPeer i)).1 hle
  have hStabAt : ∀ k ≥ kStab, IsStable (node (r.stateAt k) i) e := by
    intro k hk p
    have hSpec := Classical.choose_spec (hEachPeer p)
    have hle : kOf p ≤ k := le_trans (Finset.le_sup' kOf (Finset.mem_univ p)) hk
    exact Nat.lt_of_lt_of_le hSpec.2.1 (rsm_lastSeen_monotone fair.1 i p hle)
  have hRecAt : ∀ k ≥ kStab, e ∈ (node (r.stateAt k) i).received := by
    intro k hk
    have hSpec := Classical.choose_spec (hEachPeer i)
    have hle : kOf i ≤ k := le_trans (Finset.le_sup' kOf (Finset.mem_univ i)) hk
    exact rsm_received_monotone fair.1 i hle hSpec.2.2
  -- Step 3: For any `k ≥ kStab`, define the finite set of unapplied entries at `i` with `ts ≤ e.ts`:
  -- By `rsm_stable_contains_all_earlier`, NO new entry with `ts ≤ e.ts` can ever enter `received_i`
  -- after `kStab`, so this finite set is bounded by `((node (r.stateAt kStab) i).received.toFinset.filter (fun x => x.ts ≤ e.ts))`!
  let remSet : Nat → Finset (Entry n Cmd) := fun k =>
    (node (r.stateAt k) i).received.toFinset.filter (fun x => x ∉ (node (r.stateAt k) i).applied ∧ x.ts ≤ e.ts)
  -- Show by induction on `d` that if `k ≥ kStab` and `(remSet k).card ≤ d`, then `∃ k' ≥ k, e ∈ applied_i`!
  have hDesc : ∀ d k, kStab ≤ k → (remSet k).card ≤ d → ∃ k' ≥ k, e ∈ (node (r.stateAt k') i).applied := by
    intro d
    induction d with
    | zero =>
      intro k hk hCard
      by_cases hIn : e ∈ (node (r.stateAt k) i).applied
      · exact ⟨k, le_rfl, hIn⟩
      · exfalso
        have hMem : e ∈ remSet k := by
          simp only [remSet, Finset.mem_filter, List.mem_toFinset]
          exact ⟨hRecAt k hk, hIn, le_rfl⟩
        have hPos := Finset.card_pos.mpr ⟨e, hMem⟩
        omega
    | succ d ih =>
      intro k hk hCard
      by_cases hIn : e ∈ (node (r.stateAt k) i).applied
      · exact ⟨k, le_rfl, hIn⟩
      · -- While `e ∉ applied_i`, `remSet m` is nonempty, so it has a unique `entryLt`-minimum `mMin`,
        -- which is BOTH `IsStable` (since `mMin.ts ≤ e.ts`) AND `IsMinUnapplied`!
        -- Therefore `.internal i ()` is enabled!
        have hAdv := fair_stage_advance fair ⟨.inl i, .inl none⟩
          (fun m => kStab ≤ m ∧ e ∉ (node (r.stateAt m) i).applied ∧ (remSet m).card = (remSet k).card)
          (fun m => kStab ≤ m ∧ (e ∈ (node (r.stateAt m) i).applied ∨ (remSet m).card < (remSet k).card))
          ⟨hk, hIn, rfl⟩
          (by
            intro m hm ⟨hmSt, hNotIn, hCardEq⟩
            have hRemSub : remSet (m + 1) ⊆ remSet m := by
              intro x hx
              simp only [remSet, Finset.mem_filter, List.mem_toFinset] at hx ⊢
              obtain ⟨kX, _, hMX⟩ := (rsm_broadcast_invariant fair.1 (m + 1)).2.2 i x hx.1
              have hInM : x ∈ (node (r.stateAt m) i).received :=
                rsm_stable_contains_all_earlier fair.1 (hStabAt m hmSt) hMX hx.2.2
              have hNotAppM : x ∉ (node (r.stateAt m) i).applied := by
                intro hAppM
                apply hx.2.1
                cases hEv : r.events.get? m with
                | none => simpa [Path.stateAt, hEv] using hAppM
                | some pair =>
                  rcases pair with ⟨a, cfg'⟩
                  simp only [Path.stateAt, hEv]
                  rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
                  · rw [hEq]; exact hAppM
                  · cases a with
                    | invoke _ _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hAppM
                    | respond _ _ => cases hSt
                    | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU]; exact hAppM
                    | send _ _ => obtain ⟨_, _, _, hU⟩ := hSt; rw [hU]; exact hAppM
                    | receive _ mr => obtain ⟨_, hU⟩ := hSt; cases mr <;> (rw [hU]; exact hAppM)
                    | internal _ u => cases u; obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU]; exact List.mem_append_left _ hAppM
              exact ⟨hInM, hNotAppM, hx.2.2⟩
            have hLeCard : (remSet (m + 1)).card ≤ (remSet m).card := Finset.card_le_card hRemSub
            by_cases hIn1 : e ∈ (node (r.stateAt (m + 1)) i).applied
            · right; exact ⟨Nat.le_succ_of_le hmSt, Or.inl hIn1⟩
            · by_cases hLt1 : (remSet (m + 1)).card < (remSet k).card
              · right; exact ⟨Nat.le_succ_of_le hmSt, Or.inr hLt1⟩
              · left; exact ⟨Nat.le_succ_of_le hmSt, hIn1, by omega⟩)
          (by
            intro m _ ⟨hmSt, hNotIn, _⟩
            -- Pick the `entryLt`-minimum element of `remSet m` (using `Finset.exists_min_image` on `fun x => x.ts * n + x.origin.1`)!
            have hNonempty : (remSet m).Nonempty := by
              refine ⟨e, ?_⟩
              simp only [remSet, Finset.mem_filter, List.mem_toFinset]
              exact ⟨hRecAt m hmSt, hNotIn, le_rfl⟩
            let score : Entry n Cmd → Nat := fun x => x.ts * n + x.origin.1
            obtain ⟨eMin, hMinMem, hMinLe⟩ := Finset.exists_min_image (remSet m) score hNonempty
            simp only [remSet, Finset.mem_filter, List.mem_toFinset] at hMinMem
            have hStabMin : IsStable (node (r.stateAt m) i) eMin := fun p =>
              Nat.lt_of_le_of_lt hMinMem.2.2 (hStabAt m hmSt p)
            have hMinUnapp : IsMinUnapplied (node (r.stateAt m) i) eMin := by
              refine ⟨hMinMem.1, hMinMem.2.1, ?_⟩
              intro e' hRec' hNotApp' hNe'
              by_cases hTs' : e'.ts ≤ e.ts
              · have hMem' : e' ∈ remSet m := by
                  simp only [remSet, Finset.mem_filter, List.mem_toFinset]
                  exact ⟨hRec', hNotApp', hTs'⟩
                have hScLe := hMinLe e' hMem'
                rcases entryLt_trichotomy eMin e' with hlt | ⟨hTsEq, hOrgEq⟩ | hgt
                · exact hlt
                · exfalso
                  obtain ⟨k1, _, hM1⟩ := (rsm_broadcast_invariant fair.1 m).2.2 i eMin hMinMem.1
                  obtain ⟨k2, _, hM2⟩ := (rsm_broadcast_invariant fair.1 m).2.2 i e' hRec'
                  exact hNe' (rsm_entry_unique fair.1 hM1 hM2 hTsEq hOrgEq).2.symm
                · exfalso
                  rcases hgt with hlt | ⟨hEq, hOlt⟩
                  · have h1 : e'.ts * n + e'.origin.1 < (e'.ts + 1) * n := by
                      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_lt_add_left e'.origin.2 _
                    have h2 : (e'.ts + 1) * n ≤ eMin.ts * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hlt)
                    dsimp only [score] at hScLe; omega
                  · dsimp only [score] at hScLe; rw [hEq] at hScLe; omega
              · exact Or.inl (Nat.lt_of_le_of_lt hMinMem.2.2 (Nat.lt_of_not_ge hTs'))
            exact apply_enabled_of_stable_min (r.stateAt m) i eMin hStabMin hMinUnapp)
          (by
            intro m _ a cfg' ⟨hmSt, hNotIn, hCardEq⟩ hEv hMem
            cases a with
            | internal j u =>
              cases u
              have hj : j = i := hMem; rcases hj.symm with rfl
              rcases node_step_of_exec fair.1 hEv i with ⟨hAbs, _⟩ | ⟨_, _, eApp, hStabA, ⟨hRecA, hNotAppA, hMinA⟩, hU⟩
              · simp [role, PointToPoint.control] at hAbs
              · refine ⟨Nat.le_succ_of_le hmSt, ?_⟩
                by_cases hEqE : eApp = e
                · left; simp only [Path.stateAt, hEv]; rw [hU, hEqE]; exact List.mem_append_right _ List.mem_cons_self
                · right
                  -- `eApp` was in `remSet m` (since `eApp ≤ e` by `IsMinUnapplied`!) and is NOT in `remSet (m + 1)`!
                  have hAppTs : eApp.ts ≤ e.ts := entryLt_ts_le (hMinA e (hRecAt m hmSt) hNotIn (Ne.symm hEqE))
                  have hAppInM : eApp ∈ remSet m := by
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset]
                    exact ⟨hRecA, hNotAppA, hAppTs⟩
                  have hAppNotM1 : eApp ∉ remSet (m + 1) := by
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset, Path.stateAt, hEv]
                    rw [hU]; intro h; exact h.2.1 (List.mem_append_right _ List.mem_cons_self)
                  have hSub : remSet (m + 1) ⊂ remSet m := by
                    rw [Finset.ssubset_iff_subset_ne]
                    refine ⟨fun x hx => ?_, fun hEq => hAppNotM1 (hEq ▸ hAppInM)⟩
                    simp only [remSet, Finset.mem_filter, List.mem_toFinset, Path.stateAt, hEv] at hx ⊢
                    rw [hU] at hx
                    exact ⟨hx.1, fun h => hx.2.1 (List.mem_append_left _ h), hx.2.2⟩
                  have hLt := Finset.card_lt_card hSub
                  omega
            | _ => cases hMem)
        obtain ⟨m, hmGe, hmSt, hRes⟩ := hAdv
        rcases hRes with hInM | hLtM
        · exact ⟨m, hmGe, hInM⟩
        · obtain ⟨k', hk'Ge, hIn'⟩ := ih m hmSt (by omega)
          exact ⟨k', le_trans hmGe hk'Ge, hIn'⟩
  obtain ⟨k', hk'Ge, hIn'⟩ := hDesc (remSet kStab).card kStab le_rfl le_rfl
  exact ⟨k', by omega, hIn'⟩
```

#### lamport_rsm_prefix_agreement

Proves that at any two steps and any two replicas, one replica’s applied command log is a prefix of the other’s.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1199)

```lean
/-- **Lamport RSM Total-Order Prefix Agreement (Safety)**:
At ANY two steps `k1, k2` and ANY two replicas `i, j : Fin n` of `LamportRSM.network s0 apply`:
one replica's applied log is an exact prefix of the other's, and both logs are strictly sorted
by lexicographic `(ts, origin)`. -/
theorem lamport_rsm_prefix_agreement {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply))
    (k1 k2 : Nat) (i j : Fin n) :
    ((node (r.stateAt k1) i).applied <+: (node (r.stateAt k2) j).applied ∨
     (node (r.stateAt k2) j).applied <+: (node (r.stateAt k1) i).applied) ∧
    (node (r.stateAt k1) i).applied.Pairwise entryLt ∧
    (node (r.stateAt k2) j).applied.Pairwise entryLt := by
  obtain ⟨hPW1, hM1, hD1, _⟩ := rsm_applied_invariant hExec k1 i
  obtain ⟨hPW2, hM2, hD2, _⟩ := rsm_applied_invariant hExec k2 j
  refine ⟨?_, hPW1, hPW2⟩
  apply sorted_downward_closed_prefix (Minted := fun e => ∃ k, MintedAt r k e)
  · rintro a b ⟨ka, hMa⟩ ⟨kb, hMb⟩ hTs hOrg
    exact (rsm_entry_unique hExec hMa hMb hTs hOrg).2
  · exact hPW1
  · exact hPW2
  · intro e he; obtain ⟨k0, _, hM⟩ := hM1 e he; exact ⟨k0, hM⟩
  · intro e he; obtain ⟨k0, _, hM⟩ := hM2 e he; exact ⟨k0, hM⟩
  · rintro e he e' ⟨k', hM'⟩ hlt; exact hD1 e he k' e' hM' hlt
  · rintro e he e' ⟨k', hM'⟩ hlt; exact hD2 e he k' e' hM' hlt
```

#### lamport_rsm_state_consistent

Derives that any two replicas with equal applied-log lengths hold identical deterministic state-machine states.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportRSM.lean#L1225)

```lean
/-- **Lamport RSM State-Machine Consistency**:
Every replica's local `smState` equals `applyLog s0 apply applied`. -/
theorem lamport_rsm_state_consistent {n : Nat} {SMState Cmd : Type} [DecidableEq Cmd]
    {s0 : SMState} {apply : SMState → Cmd → SMState}
    {r : Path (RSMConfig n SMState Cmd) (RSMAct n Cmd)}
    (hExec : r.IsExecution (network s0 apply)) (k : Nat) (i : Fin n) :
    (node (r.stateAt k) i).smState = applyLog s0 apply (node (r.stateAt k) i).applied :=
  (rsm_applied_invariant hExec k i).2.2.2
```

#### lamport_logical_time_real_time_simulation

Reorders any Lamport-clocked execution into a locally indistinguishable execution ex' with eventTS ex' k = eventTS ex (σ k) and a clock-aligned real-time assignment rt.

[Lean source](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L243)

```lean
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
```

#### logical_time_internal_property_transfer

Transfers any specification of initial/final configurations and per-node local histories from all clock-aligned real-time executions to all asynchronous executions.

[Lean source](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L357)

```lean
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
```

#### real_time_local_indistinguishability

Shows every per-node local history predicate holds in ex iff it holds in the clock-aligned real-time simulated execution ex'.

[Lean source](../DistributedAlgorithms/IOA/AsyncLogicalTimeSim.lean#L344)

```lean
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
```

#### crown_dimension_lower_bound

Proves that no k < n coordinatewise vector assignment can represent a strict partial order containing an n-crown.

[Lean source](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L661)

```lean
/-- **Abstract Crown Dimension Lower Bound (Charron-Bost 1991)**:
Given `n ≥ 2` pairs `(e_i, f_i)` (`i : Fin n`) in any relation `R` satisfying:
1. `∀ i j, i ≠ j → R (e i) (f j)`,
2. `∀ i, ¬ R (e i) (f i)`,
3. `∀ i j, i ≠ j → ¬ R (e i) (e j)`,
no `k`-dimensional vector clock `C : α → (Fin k → Nat)` with `k < n` can satisfy
`∀ x y, R x y ↔ vcLt (C x) (C y)`. -/
theorem crown_dimension_lower_bound {α : Type} {n k : Nat} (hn : 2 ≤ n) (hk : k < n)
    (R : α → α → Prop) (e f : Fin n → α)
    (hCross : ∀ i j : Fin n, i ≠ j → R (e i) (f j))
    (hDiag : ∀ i : Fin n, ¬ R (e i) (f i))
    (hAntichain : ∀ i j : Fin n, i ≠ j → ¬ R (e i) (e j))
    (C : α → (Fin k → Nat))
    (hChar : ∀ x y : α, R x y ↔ vcLt (C x) (C y)) :
    False := by
  have hCoord : ∀ i : Fin n, ∃ c : Fin k, C (f i) c < C (e i) c := by
    intro i
    have hNotLt : ¬ vcLt (C (e i)) (C (f i)) := fun h => hDiag i ((hChar _ _).mpr h)
    have hNe : C (e i) ≠ C (f i) := by
      intro hEq
      let j : Fin n := ⟨(i.1 + 1) % n, Nat.mod_lt _ (by omega)⟩
      have hji : j ≠ i := by
        intro h
        have hVal : (i.1 + 1) % n = i.1 := congrArg Fin.val h
        by_cases hLast : i.1 + 1 < n
        · rw [Nat.mod_eq_of_lt hLast] at hVal; omega
        · have : i.1 + 1 = n := by omega
          rw [this, Nat.mod_self] at hVal; omega
      have hLt : vcLt (C (e j)) (C (f i)) := (hChar _ _).mp (hCross j i hji)
      rw [← hEq] at hLt
      exact hAntichain j i hji ((hChar _ _).mpr hLt)
    by_contra hAll
    push Not at hAll
    apply hNotLt
    refine ⟨hAll, ?_⟩
    by_contra hEqAll
    push Not at hEqAll
    exact hNe (vcLe_antisymm hAll hEqAll)
  choose coord hCoordLt using hCoord
  have hCard : Fintype.card (Fin k) < Fintype.card (Fin n) := by simp [hk]
  obtain ⟨i, j, hij, hEqC⟩ := Fintype.exists_ne_map_eq_of_card_lt coord hCard
  have h1 : C (e i) (coord i) ≤ C (f j) (coord i) := ((hChar _ _).mp (hCross i j hij)).1 (coord i)
  have h2 : C (e j) (coord i) ≤ C (f i) (coord i) := ((hChar _ _).mp (hCross j i hij.symm)).1 (coord i)
  have h3 : C (f i) (coord i) < C (e i) (coord i) := hCoordLt i
  have h4 : C (f j) (coord i) < C (e j) (coord i) := hEqC ▸ hCoordLt j
  omega
```

#### vector_clock_concurrent_iff_incomparable

Corollarizes Mattern–Fidge to show two distinct events are concurrent iff their vector timestamps are incomparable.

[Lean source](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L643)

```lean
/-- **Concurrency Characterization**: two distinct events are concurrent (`¬ HB i j ∧ ¬ HB j i`)
if and only if their vector clocks are incomparable (`¬ vcLe (eventVC i) (eventVC j) ∧ ¬ vcLe (eventVC j) (eventVC i)`). -/
theorem vector_clock_concurrent_iff_incomparable {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) {i j : Fin ex.acts.length} (hne : i ≠ j) :
    (¬ HB G ex.acts i j ∧ ¬ HB G ex.acts j i) ↔
    (¬ vcLe (eventVC ex i) (eventVC ex j) ∧ ¬ vcLe (eventVC ex j) (eventVC ex i)) := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun hLe => h1 (vc_coord_le_imp_hb ex hne (hLe _)),
           fun hLe => h2 (vc_coord_le_imp_hb ex hne.symm (hLe _))⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hHB => h1 ((vector_clock_lt_iff_hb ex i j).mp hHB).1,
           fun hHB => h2 ((vector_clock_lt_iff_hb ex j i).mp hHB).1⟩
```

#### vector_clock_dimension_lower_bound

Constructs an explicit 4-phase n-process FIFO execution (n ≥ 2) whose HB poset embeds an n-crown, proving n vector coordinates are necessary.

[Lean source](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L1067)

```lean
/-- **Charron-Bost (1991) Vector Clock Dimension Lower Bound (Lynch §18.3)**:
For any `n ≥ 2` and any `k < n`, there exists a valid finite execution `ex` on `n` processes
(`cbEndpoints n` over `cbTopo n`) such that NO `k`-dimensional vector clock assignment
`C : Fin ex.acts.length → (Fin k → Nat)` characterizes the happened-before partial order `HB`. -/
theorem vector_clock_dimension_lower_bound {n k : Nat} (hn : 2 ≤ n) (hk : k < n) :
    ∃ ex : FinExec (cbEndpoints n),
      ¬ ∃ C : Fin ex.acts.length → (Fin k → Nat),
        ∀ i j : Fin ex.acts.length, HB (cbTopo n) ex.acts i j ↔ vcLt (C i) (C j) := by
  refine ⟨cbExec hn, ?_⟩
  rintro ⟨C, hChar⟩
  apply crown_dimension_lower_bound hn hk (HB (cbTopo n) (cbExec hn).acts)
    (cbEIdx hn) (cbFIdx hn) ?_ ?_ ?_ C hChar
  · -- Cross edges: `i ≠ j → HB (e_i) (f_j)`
    intro i j hij
    by_cases hEq : nextProc hn j = i
    · apply Relation.TransGen.single
      left
      refine ⟨by show i.1 < n + 2 * (cbEdges hn).length + j.1; omega, ?_⟩
      rw [cbActs_get_e, cbActs_get_f, hEq]
    · have hMem : (i, nextProc hn j) ∈ cbEdges hn := by
        rw [cbEdges_mem]
        exact ⟨hEq, fun h => hij (nextProc_inj hn h.symm)⟩
      obtain ⟨idx, hIdxLt, hIdxEq⟩ := List.mem_iff_getElem.mp hMem
      let sIdx : Fin (cbExec hn).acts.length := ⟨n + idx, by
        show n + idx < (cbActs hn).length; rw [cbActs_length]; omega⟩
      let rIdx : Fin (cbExec hn).acts.length := ⟨n + (cbEdges hn).length + idx, by
        show n + (cbEdges hn).length + idx < (cbActs hn).length; rw [cbActs_length]; omega⟩
      have hGetS : (cbExec hn).acts[sIdx.1] = Action.send (i, nextProc hn j) () := by
        show (cbActs hn)[n + idx]'_ = _
        simp only [cbActs, List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        rw [List.getElem_append_left (by simp [hIdxLt])]
        simp [hIdxEq]
      have hGetR : (cbExec hn).acts[rIdx.1] = Action.receive (i, nextProc hn j) () := by
        show (cbActs hn)[n + (cbEdges hn).length + idx]'_ = _
        simp only [cbActs, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_right (by simp; omega)]
        rw [List.getElem_append_left (by simp; omega)]
        have hSub : n + (cbEdges hn).length + idx - n - (cbEdges hn).length = idx := by omega
        simp [hSub, hIdxEq]
      have h1 : HBStep (cbTopo n) (cbExec hn).acts (cbEIdx hn i) sIdx := by
        left; refine ⟨by show i.1 < n + idx; omega, ?_⟩
        rw [cbActs_get_e, hGetS]; rfl
      have h2 : HBStep (cbTopo n) (cbExec hn).acts sIdx rIdx := by
        right
        refine ⟨by show n + idx < n + (cbEdges hn).length + idx; omega,
          (i, nextProc hn j), (), (), hGetS, hGetR, ?_⟩
        have hS0 : sendRank (i, nextProc hn j) (cbExec hn).acts sIdx.1 = 0 := by
          unfold sendRank
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨q, hq, hqEq⟩ := List.mem_iff_getElem.mp ha
          have hqLt : q < n + idx := by rw [List.length_take] at hq; exact Nat.lt_of_lt_of_le hq (Nat.min_le_left _ _)
          have hqGet : (cbActs hn)[q]'(by rw [cbActs_length]; omega) = a := by
            rw [List.getElem_take] at hqEq; exact hqEq
          by_cases hqN : q < n
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_left (by simp [hqN])] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_right (by simp; omega)] at hqGet
            rw [List.getElem_append_left (by simp; omega)] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]
            have hNeE : (cbEdges hn)[q - n]'(by omega) ≠ (i, nextProc hn j) := by
              intro hEqE
              have hEqIdx := (List.Nodup.getElem_inj_iff (cbEdges_nodup hn)).mp (hEqE.trans hIdxEq.symm)
              omega
            simp [hNeE]
        have hR0 : recvRank (i, nextProc hn j) (cbExec hn).acts rIdx.1 = 0 := by
          unfold recvRank
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro a ha
          obtain ⟨q, hq, hqEq⟩ := List.mem_iff_getElem.mp ha
          have hqLt : q < n + (cbEdges hn).length + idx := by
            rw [List.length_take] at hq; exact Nat.lt_of_lt_of_le hq (Nat.min_le_left _ _)
          have hqGet : (cbActs hn)[q]'(by rw [cbActs_length]; omega) = a := by
            rw [List.getElem_take] at hqEq; exact hqEq
          by_cases hqN : q < n
          · simp only [cbActs, List.append_assoc] at hqGet
            rw [List.getElem_append_left (by simp [hqN])] at hqGet
            simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
          · by_cases hqM : q < n + (cbEdges hn).length
            · simp only [cbActs, List.append_assoc] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_left (by simp; omega)] at hqGet
              simp only [List.getElem_map] at hqGet; rw [← hqGet]; simp
            · simp only [cbActs, List.append_assoc] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_right (by simp; omega)] at hqGet
              rw [List.getElem_append_left (by simp; omega)] at hqGet
              simp only [List.getElem_map] at hqGet; rw [← hqGet]
              have hNeE : (cbEdges hn)[q - n - (cbEdges hn).length]'(by omega) ≠ (i, nextProc hn j) := by
                intro hEqE
                have hEqIdx := (List.Nodup.getElem_inj_iff (cbEdges_nodup hn)).mp (hEqE.trans hIdxEq.symm)
                omega
              simp [hNeE]
        rw [hS0, hR0]
      have h3 : HBStep (cbTopo n) (cbExec hn).acts rIdx (cbFIdx hn j) := by
        left; refine ⟨by show n + (cbEdges hn).length + idx < n + 2 * (cbEdges hn).length + j.1; omega, ?_⟩
        rw [hGetR, cbActs_get_f]; rfl
      exact Relation.TransGen.tail (Relation.TransGen.tail (Relation.TransGen.single h1) h2) h3
  · -- Diagonal non-reachability: `¬ HB (e_i) (f_i)` via `ReachFrom` invariant!
    intro i hHB
    let ReachFrom : Fin (cbExec hn).acts.length → Prop := fun x =>
      owner (cbTopo n) (cbExec hn).acts[x.1] = i ∨
      (n + (cbEdges hn).length ≤ x.1 ∧ owner (cbTopo n) (cbExec hn).acts[x.1] ≠ nextProc hn i)
    have hStepInv : ∀ x y, HBStep (cbTopo n) (cbExec hn).acts x y → ReachFrom x → ReachFrom y := by
      intro x y hStep hx
      rcases hStep with ⟨hlt, hOwn⟩ | ⟨_, e, _, _, hSend, hRecv, _⟩
      · rcases hx with hI | ⟨hGe, hNe⟩
        · left; rw [← hOwn]; exact hI
        · right; exact ⟨le_trans hGe (Nat.le_of_lt hlt), by rw [← hOwn]; exact hNe⟩
      · have hxB := cbActs_send_lt hn x.2 hSend
        have hyB := cbActs_recv_bounds hn y.2 hRecv
        have hOwnX : owner (cbTopo n) (cbExec hn).acts[x.1] = i := by
          rcases hx with hI | ⟨hGe, _⟩
          · exact hI
          · omega
        have hE1 : e.1 = i := by rw [hSend] at hOwnX; exact hOwnX
        have hEMem : e ∈ cbEdges hn := by
          change (cbActs hn)[x.1]'x.2 = Action.send e () at hSend
          simp only [cbActs, List.append_assoc] at hSend
          rw [List.getElem_append_right (by simp; omega)] at hSend
          rw [List.getElem_append_left (by simp; omega)] at hSend
          simp only [List.getElem_map] at hSend
          injection hSend with hEqE
          exact hEqE ▸ List.getElem_mem (by simp only [List.length_map, List.length_finRange]; have := hxB.1; have := hxB.2; omega)
        have hE2Ne : e.2 ≠ nextProc hn i := hE1 ▸ ((cbEdges_mem hn e).mp hEMem).2
        right
        refine ⟨hyB.1, ?_⟩
        rw [hRecv]; exact hE2Ne
    have hInv : ∀ x y, HB (cbTopo n) (cbExec hn).acts x y → ReachFrom x → ReachFrom y := by
      intro x y hXY
      induction hXY with
      | single hStep => exact hStepInv _ _ hStep
      | tail _ hStep ih => intro hx; exact hStepInv _ _ hStep (ih hx)
    have hStart : ReachFrom (cbEIdx hn i) := Or.inl (by rw [cbActs_get_e]; rfl)
    have hEnd := hInv _ _ hHB hStart
    rcases hEnd with hEq | ⟨_, hNe⟩
    · rw [cbActs_get_f] at hEq; exact nextProc_ne hn i hEq
    · rw [cbActs_get_f] at hNe; exact hNe rfl
  · -- Phase-1 antichain: `i ≠ j → ¬ HB (e_i) (e_j)`
    intro i j hij hHB
    have hSameOwn : ∀ x y, HB (cbTopo n) (cbExec hn).acts x y → y.1 < n →
        owner (cbTopo n) (cbExec hn).acts[x.1] = owner (cbTopo n) (cbExec hn).acts[y.1] := by
      intro x y hXY
      induction hXY with
      | single hStep =>
        intro hyLt
        rcases hStep with ⟨_, hOwn⟩ | ⟨_, e, _, u, _, hRecv, _⟩
        · exact hOwn
        · cases u; have hyB := cbActs_recv_bounds hn _ hRecv; omega
      | tail _ hStep ih =>
        intro hyLt
        rcases hStep with ⟨hlt, hOwn⟩ | ⟨_, e, _, u, _, hRecv, _⟩
        · exact (ih (Nat.lt_trans hlt hyLt)).trans hOwn
        · cases u; have hyB := cbActs_recv_bounds hn _ hRecv; omega
    have hEq := hSameOwn _ _ hHB j.2
    rw [cbActs_get_e, cbActs_get_e] at hEq
    exact hij hEq
```

#### vector_clock_lt_iff_hb

Proves the exact biconditional HB G ex.acts i j ↔ vcLt (eventVC ex i) (eventVC ex j) for every finite execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L631)

```lean
/-- **Mattern–Fidge Exact Causality Theorem (Lynch §18.3)**:
In any execution of `vectorNetwork P`, event `i` happened before event `j` IF AND ONLY IF
`eventVC ex i < eventVC ex j` in the coordinatewise vector-clock order. -/
theorem vector_clock_lt_iff_hb {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) (i j : Fin ex.acts.length) :
    HB G ex.acts i j ↔ vcLt (eventVC ex i) (eventVC ex j) := by
  constructor
  · exact hb_imp_vcLt ex
  · intro hLt
    have hne : i ≠ j := fun h => by subst h; exact vcLt_irrefl _ hLt
    exact vc_coord_le_imp_hb ex hne (hLt.1 (owner G ex.acts[i.1]))
```

#### vector_clock_projects_to_base

Proves that stripping vector timestamps from any execution of vectorEndpoints P recovers a valid execution of P.

[Lean source](../DistributedAlgorithms/IOA/AsyncVectorClocks.lean#L219)

```lean
/-- **Projection Theorem**: erasing vector clocks from any `FinExec (vectorEndpoints P)` yields a
valid base `FinExec P` with identical underlying actions and projected configurations. -/
theorem vector_clock_projects_to_base {P : Endpoints G State M Input Output Local}
    (ex : FinExec (vectorEndpoints P)) :
    ∃ base : FinExec P,
      ∃ hActs : base.acts = ex.acts.map stripVCAct,
      (∀ t : Fin (ex.acts.length + 1),
        base.states ⟨t.1, by rw [hActs, List.length_map]; exact t.2⟩ = projectVCState (ex.states t)) := by
  let acts' := ex.acts.map stripVCAct
  have hLen : acts'.length = ex.acts.length := List.length_map _
  refine ⟨{
    acts := acts'
    states := fun t => projectVCState (ex.states ⟨t.1, by omega⟩)
    init := by
      intro c
      cases c with
      | inl v => exact (ex.init (.inl v)).1
      | inr e =>
        have h0 : ex.states 0 (.inr e) = [] := ex.init (.inr e)
        show (ex.states 0 (.inr e)).map Prod.fst = []
        rw [h0]; rfl
    step := by
      intro i
      have hi : i.1 < ex.acts.length := by omega
      have hStep := ex.step ⟨i.1, hi⟩
      have hActEq : acts'[i.1]'i.2 = stripVCAct ex.acts[i.1] := List.getElem_map _
      refine ⟨?_, ?_⟩
      · rw [hActEq]
        intro hAbs
        have hAll := (familyRole_absent_iff (A := family P) (stripVCAct ex.acts[i.1])).mp hAbs
        apply hStep.1
        rw [familyRole_absent_iff]
        intro c
        have hc := hAll c
        cases c with
        | inl v =>
          rw [family_role] at hc ⊢
          simpa [vectorEndpoints, vectorProcess, stripVCAct_role] using hc
        | inr e =>
          rw [family_role] at hc ⊢
          cases hA : ex.acts[i.1] <;> simp [hA, stripVCAct] at hc ⊢ <;> exact hc
      · intro c
        rw [hActEq]
        have hc := hStep.2 c
        cases c with
        | inl v =>
          by_cases hAbs : (family P (.inl v)).role (stripVCAct ex.acts[i.1]) = .absent
          · have hAbsV : (family (vectorEndpoints P) (.inl v)).role ex.acts[i.1] = .absent := by
              simpa [family, vectorEndpoints, vectorProcess, P.interface v, stripVCAct_role] using hAbs
            simp only [Participates, hAbs, ↓reduceIte]
            simp only [Participates, hAbsV, ↓reduceIte] at hc
            exact congrArg Prod.fst hc
          · have hPartV : (family (vectorEndpoints P) (.inl v)).role ex.acts[i.1] ≠ .absent := by
              intro h; apply hAbs
              simpa [family, vectorEndpoints, vectorProcess, P.interface v, stripVCAct_role] using h
            simp only [Participates, hAbs, ↓reduceIte]
            simp only [Participates, hPartV, ↓reduceIte] at hc
            cases hA : ex.acts[i.1] with
            | send e mt => rcases mt with ⟨m, tag⟩; rw [hA] at hc; exact hc.2.1
            | receive e mt => rcases mt with ⟨m, tag⟩; rw [hA] at hc; exact hc.2.1
            | invoke u x => rw [hA] at hc; exact hc.2.1
            | respond u y => rw [hA] at hc; exact hc.2.1
            | stop u => rw [hA] at hc; exact hc.2.1
            | internal u d => rw [hA] at hc; exact hc.2.1
        | inr e =>
          have hW := ex.wire_step_at ⟨i.1, hi⟩ e
          cases hA : ex.acts[i.1] with
          | send d mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hW
            by_cases hde : d = e
            · subst hde
              simp only [↓reduceIte] at hW
              simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, stripVCAct, ↓reduceIte, reduceCtorEq]
              refine ⟨(.send, m), rfl, ?_⟩
              show (ex.wireAt ⟨i.1 + 1, _⟩ d).map Prod.fst = (ex.wireAt ⟨i.1, _⟩ d).map Prod.fst ++ [m]
              rw [hW]; simp
            · simp only [hde, ↓reduceIte] at hW
              have hAbs : (family P (.inr e)).role (stripVCAct (.send d (m, tag))) = .absent := by
                simp [family, fifo, LabeledFIFO.channel, port, stripVCAct, hde]
              simp only [Participates, hAbs, ↓reduceIte]
              exact congrArg (List.map Prod.fst) hW
          | receive d mt =>
            rcases mt with ⟨m, tag⟩
            rw [hA] at hW
            by_cases hde : d = e
            · subst hde
              simp only [↓reduceIte] at hW
              simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, stripVCAct, ↓reduceIte, reduceCtorEq]
              refine ⟨(.receive, m), rfl, rfl, ?_⟩
              show (ex.wireAt ⟨i.1, _⟩ d).map Prod.fst = m :: (ex.wireAt ⟨i.1 + 1, _⟩ d).map Prod.fst
              rw [hW]; rfl
            · simp only [hde, ↓reduceIte] at hW
              have hAbs : (family P (.inr e)).role (stripVCAct (.receive d (m, tag))) = .absent := by
                simp [family, fifo, LabeledFIFO.channel, port, stripVCAct, hde]
              simp only [Participates, hAbs, ↓reduceIte]
              exact congrArg (List.map Prod.fst) hW
          | invoke _ _ | respond _ _ | stop _ | internal _ _ =>
            rw [hA] at hW
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, stripVCAct, ↓reduceIte]
            exact congrArg (List.map Prod.fst) hW
  }, rfl, fun _ => rfl⟩
```
