# Chapter 19 · Observing a global state

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Consistent cuts and non-deterministic cut-prefix causal reordering, the Chandy–Lamport global snapshot IOA transformer (base projection, pre-snap cut consistency, Lynch Theorem 19.1 recorded snapshot equality, and weak-fairness completion on strongly connected graphs), stable-property detection safety and completeness from any pre-snapshot initiation state instantiated for global quiescence and wait-for cycle deadlocks, Dijkstra–Scholten diffusing-computation termination detection (credit conservation, acyclic parent tree, safety, ackSends ≤ basicSends, weak-fairness liveness), and Safra (EWD998) ring-token termination detection (integer count conservation, P0 ∨ P1 ∨ P2 invariant, safety, and two-pass liveness).

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/19"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 21 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[19.1 · Consistent cuts and causal reordering](#section-19-1) · [19.2 · The Chandy–Lamport global snapshot algorithm](#section-19-2) · [19.3 · Stable properties, quiescence, and wait-for deadlocks](#section-19-3) · [19.4 · Dedicated termination detection: Dijkstra–Scholten and Safra (EWD998)](#section-19-4) · [19.5 · Bibliographic notes and scope boundaries](#section-19-5)

<a id="section-19-1"></a>

## 19.1 · Consistent cuts and causal reordering

A cut C of an asynchronous execution is consistent when it is downward-closed under happened-before HB. For any finite execution of an arbitrary (possibly non-deterministic) point-to-point FIFO network, sorting events by the lexicographic key (!C i, i) yields a causally equivalent execution placing all cut events before all post-cut events while preserving initial and final configurations, every node’s local action trace, per-node cut frontiers, and the FIFO wire balance edgeSends e pre = edgeRecvs e pre ++ wireAt cut e. [Check FIFO cut equation](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L67) [Prove consistent-cut reordering](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L296)

<a id="section-19-2"></a>

## 19.2 · The Chandy–Lamport global snapshot algorithm

The Chandy–Lamport IOA transformer wraps any point-to-point FIFO protocol with snapshot-initiation actions and FIFO marker messages, blocking post-snapshot basic sends on each outgoing edge until its marker has been emitted and logging basic messages received between local snapshot and incoming marker arrival. Erasing markers projects every execution to a valid base execution on every prefix, the pre-snapshot base events form a consistent cut, and once all nodes have snapped and all markers have arrived the recorded snapshot (snapState, chanLog) equals the reachable cut configuration of a causally equivalent base execution (Lynch Theorem 19.1). On any finite strongly connected directed graph, weak fairness of marker sends and FIFO delivery guarantees that every initiated snapshot completes. [Project to base execution](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L1196) [Verify pre-snap consistent cut](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L2138) [Prove Theorem 19.1](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L3141) [Prove snapshot completion](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L3525)

<a id="section-19-3"></a>

## 19.3 · Stable properties, quiescence, and wait-for deadlocks

A global predicate Q is stable if every valid network transition preserves it. Because the recorded Chandy–Lamport snapshot lies on a valid base transition chain between any pre-snapshot initiation state tInit and the final projected configuration (proved directly without assuming process determinism), Q at the recorded cut implies Q at completion (safety), and Q at tInit implies Q at the recorded cut (completeness). [Lift stability along executions](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L75) [Prove stable-property detection](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L852)

Two canonical applications follow immediately: global quiescence (all nodes passive and all FIFO channels empty under a diffusing-computation specification) and wait-for cycle deadlocks (a nonempty directed cycle of blocked processes with empty return channels along the cycle) are both stable properties detected by Chandy–Lamport snapshots. [Prove quiescence stability](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1033) [Detect quiescence](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1091) [Prove wait-for cycle stability](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1164) [Detect wait-for deadlock](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1273)

<a id="section-19-4"></a>

## 19.4 · Dedicated termination detection: Dijkstra–Scholten and Safra (EWD998)

For diffusing computations rooted at a single initiator, the Dijkstra–Scholten (1980) algorithm maintains an acyclic spanning tree of parent pointers and exact per-edge credit conservation outDeficit = |basicWire| + inDeficit + |ackWire|, deferring a non-root node’s final parent acknowledgement until it is passive with zero outgoing and other incoming deficits. When the root is passive with zero outgoing deficit, the entire system is globally quiescent; total acknowledgements never exceed basic sends (ackSends ≤ basicSends); and once basic-quiescent, weak fairness drives the potential Φ = ∑ (2·inDeficit + |ackWire|) to zero so the root eventually detects termination. [Check credit conservation](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L646) [Verify acyclic parent tree](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L657) [Prove DS safety](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L672) [Bound ack messages](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L681) [Prove DS liveness](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L781)

For arbitrary asynchronous (even non-FIFO) networks on an n-node ring, Safra’s (EWD998) extension of Dijkstra–Feijen–van Gasteren (1983) tracks integer send/receive balances summing to the total in-flight basic messages and preserves the three-way probe invariant P0 ∨ P1 ∨ P2. A white token returning to white passive node 0 with tokenCount + msgCount 0 = 0 guarantees global quiescence, and once quiescent, termination is detected after completing any tainted pass plus one whitening pass and one clean detection pass. [Check integer balance](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1347) [Verify EWD998 invariant](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1355) [Prove Safra safety](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1363) [Prove Safra liveness](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1407)

<a id="section-19-5"></a>

## 19.5 · Bibliographic notes and scope boundaries

Marker-based FIFO global snapshots originate with Chandy and Lamport (1985); non-FIFO snapshot algorithms using message coloring and deficit counters were introduced by Lai and Yang (1987) and Mattern (1993). Stable-property detection and its applications to termination and wait-for deadlock cycles follow Lynch (1996), Chapter 19, alongside Chandy, Misra, and Haas (1983) for distributed deadlock models. Dedicated diffusing-computation termination detection is due to Dijkstra and Scholten (1980), and ring-token termination detection with integer message counters follows Dijkstra, Feijen, and van Gasteren (1983) and Safra’s EWD998 (1987).

Explicit modeling boundaries: Chandy–Lamport snapshots record local states and incoming channel logs in place without formalizing a separate convergecast to one observer; non-FIFO snapshot variants (Lai–Yang, Mattern), OR-model knot deadlocks, and standalone exercises (§19.7) are deferred.

## Supporting definitions and lemmas

#### chandyLamport_eventually_completes

On any finite strongly connected directed graph, once any node initiates a snapshot, weak fairness of marker sends and FIFO delivery guarantees all nodes snap and all markers arrive.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L3521)

```lean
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
```

#### chandyLamport_preSnap_is_consistentCut

Proves that the base events executed before their owner snaps are downward-closed under happened-before HB.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L2135)

```lean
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
```

#### chandyLamport_projects_to_base

Erasing marker messages and snapshot-init actions yields a valid execution of the underlying protocol with exact per-prefix configuration projection.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L1192)

```lean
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
```

#### chandyLamport_recorded_eq_cut_config

When all nodes have snapped and all channels have delivered their markers, the recorded snapshot (snapState, chanLog) equals the reachable cut configuration of a causally equivalent base execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L3141)

```lean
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
```

#### consistentCut_reordering_reachable

Reorders any finite execution of a non-deterministic point-to-point FIFO network so all events in a consistent cut C precede all events outside C, preserving initial/final states, per-node traces, local frontiers, and FIFO wire contents.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L287)

```lean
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
```

#### fifo_cut_equation

Shows that at any prefix step k, messages sent on edge e equal messages received on e concatenated with the current wire contents.

[Lean source](../DistributedAlgorithms/IOA/AsyncChandyLamport.lean#L64)

```lean
/-- FIFO channel invariant at any prefix step `k`: the messages sent on edge `e` in `ex.acts.take k`
equal the messages received on `e` in `ex.acts.take k` concatenated with the current wire contents
`ex.wireAt k e`. -/
theorem fifo_cut_equation {P : Endpoints G State M Input Output Local}
    (ex : FinExec P) (e : Edge) (k : Fin (ex.acts.length + 1)) :
    edgeSends e (ex.acts.take k.1) =
      edgeRecvs e (ex.acts.take k.1) ++ ex.wireAt k e :=
  (ex.fifo_balance e k).symm
```

#### chandyLamport_detects_quiescence

Specializes two-sided stable-property detection (from any pre-snapshot initiation state tInit) to global quiescence.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1088)

```lean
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
```

#### chandyLamport_detects_waitForDeadlock

Specializes two-sided stable-property detection (from any pre-snapshot initiation state tInit) to wait-for cycle deadlocks.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1270)

```lean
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
```

#### chandyLamport_stable_property_detection

Proves both safety (Q at recorded snapshot implies Q at completion) and completeness from any pre-snapshot initiation state tInit (Q at tInit implies Q at recorded snapshot) without assuming process determinism.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L840)

```lean
/-- **Lynch §19.3 — Chandy–Lamport Stable Property Detection**:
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
```

#### quiescentConfig_is_stable

Shows that all nodes passive and all FIFO channels empty is a stable property under DiffusingProcessSpec.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1031)

```lean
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
```

#### stableProperty_preserved_finExec

Lifts one-step transition preservation of a stable property Q along any suffix i ≤ j of a finite execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L72)

```lean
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
```

#### waitForCycleDeadlock_is_stable

Shows that a nonempty directed cycle of blocked processes with empty return channels along the cycle is a stable property under WaitForSpec.

[Lean source](../DistributedAlgorithms/IOA/AsyncStableProperties.lean#L1162)

```lean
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
```

#### ds_credit_conservation

Maintains outDeficit (source e) e = |basicWire e| + inDeficit (target e) e + |ackWire e| in every reachable configuration.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L643)

```lean
/-- **Dijkstra–Scholten Credit Conservation**:
    In every reachable configuration, every edge `e` satisfies
    `outDeficit (G.source e) e = (basicWire e).length + inDeficit (G.target e) e + (ackWire e).length`. -/
theorem ds_credit_conservation [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) (e : Edge) :
    s.outDeficit (G.source e) e =
      (s.basicWire e).length + s.inDeficit (G.target e) e + (s.ackWire e).length :=
  (dsInv_reach hReach).edge_balance e
```

#### ds_message_complexity

Proves ackSends ≤ basicSends in every reachable configuration.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L678)

```lean
/-- **Dijkstra–Scholten Message Complexity**:
    In every reachable configuration, the number of acknowledgement messages sent
    never exceeds the number of basic messages sent (`ackSends ≤ basicSends`). -/
theorem ds_message_complexity [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) :
    s.ackSends ≤ s.basicSends := by
  have hBal := (dsInv_reach hReach).msg_balance
  omega
```

#### ds_parent_tree_invariant

Proves that root has no parent, every active or non-zero-deficit non-root node has a valid parent edge, and parent pointers remain strictly acyclic.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L653)

```lean
/-- **Dijkstra–Scholten Spanning-Tree Invariant**:
    In every reachable configuration, `root` has no parent, every active or
    non-zero-deficit non-root node has a valid parent edge with positive incoming
    deficit, and the parent pointers are strictly acyclic. -/
theorem ds_parent_tree_invariant [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) :
    s.parent root = none ∧
    (∀ u, u ≠ root →
      (s.active u = true ∨ (∃ e, s.outDeficit u e > 0) ∨ (∃ e, s.inDeficit u e > 0)) →
      (s.parent u).isSome) ∧
    (∀ u : Node, ¬ Relation.TransGen (DSParentRel G s) u u) := by
  have hInv := dsInv_reach hReach
  exact ⟨hInv.root_no_parent, hInv.tree_cover, hInv.parent_acyclic⟩
```

#### ds_termination_liveness

Once basic-quiescent, weak fairness of ack-sends, ack-receives, and root-detect drives the potential Φ = ∑ (2·inDeficit + |ackWire|) to zero and guarantees eventual detection.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L777)

```lean
/-- **Dijkstra–Scholten Termination Liveness (Lynch §19.4b)**:
    In any weakly fair run `r`, once the underlying diffusing computation is
    basic-quiescent at step `k0` (all nodes passive and all basic wires empty),
    `root` eventually sets `detected = true`. -/
theorem ds_termination_liveness [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node}
    (r : DSFairRun G M root) (k0 : Nat)
    (hPass0 : ∀ u, (r.state k0).active u = false)
    (hEmpty0 : ∀ e, (r.state k0).basicWire e = []) :
    ∃ K ≥ k0, (r.state K).detected = true := by
  classical
  -- Basic quiescence persists for all `j ≥ k0`.
  have hQAll : ∀ j ≥ k0, (∀ u, (r.state j).active u = false) ∧ (∀ e, (r.state j).basicWire e = []) := by
    intro j hj
    induction j with
    | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hPass0, hEmpty0⟩
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hLt
      · exact ⟨hPass0, hEmpty0⟩
      · obtain ⟨hP, hE⟩ := ih (Nat.lt_succ_iff.mp hLt)
        exact ds_basic_quiescent_stable (r.step m) hP hE
  -- Potential is non-increasing after `k0`.
  have hPotMono : ∀ k1 k2, k0 ≤ k1 → k1 ≤ k2 → dsPotential G (r.state k2) ≤ dsPotential G (r.state k1) := by
    intro k1 k2 hk1 hk12
    induction k2 with
    | zero => have : k1 = 0 := Nat.le_zero.mp hk12; subst this; exact le_rfl
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hk12 with rfl | hLt
      · exact le_rfl
      · have h1 := ih (Nat.lt_succ_iff.mp hLt)
        obtain ⟨hP, hE⟩ := hQAll m (le_trans hk1 (Nat.lt_succ_iff.mp hLt))
        have h2 := (dsPotential_step_quiescent (r.step m) hP hE).1
        exact le_trans h2 h1
  -- Strong induction on `p = dsPotential G (r.state k)` shows `∃ k1 ≥ k0, dsPotential G (r.state k1) = 0`.
  have hReachZero : ∀ p, ∀ k ≥ k0, dsPotential G (r.state k) = p →
      ∃ k1 ≥ k, dsPotential G (r.state k1) = 0 := by
    intro p
    induction p using Nat.strongRecOn with
    | ind p ih =>
      intro k hk hp
      by_cases hp0 : p = 0
      · exact ⟨k, le_rfl, by omega⟩
      · -- Since `dsPotential (r.state k) > 0`, show some `.sendAck` or `.recvAck` occurs at `j ≥ k`.
        have hExAckStep : ∃ j ≥ k, ∃ e, r.act j = .sendAck e ∨ r.act j = .recvAck e := by
          by_contra hNo
          -- If no `sendAck` or `recvAck` occurs after `k`, then `inDeficit`, `outDeficit`,
          -- `parent`, and `ackWire` are completely frozen for all `j ≥ k`!
          have hFrozen : ∀ j ≥ k,
              (r.state j).inDeficit = (r.state k).inDeficit ∧
              (r.state j).outDeficit = (r.state k).outDeficit ∧
              (r.state j).parent = (r.state k).parent ∧
              (r.state j).ackWire = (r.state k).ackWire := by
            intro j hj
            induction j with
            | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact ⟨rfl, rfl, rfl, rfl⟩
            | succ m ihm =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact ⟨rfl, rfl, rfl, rfl⟩
              · obtain ⟨hI, hO, hP, hW⟩ := ihm (Nat.lt_succ_iff.mp hLt)
                obtain ⟨hPm, hEm⟩ := hQAll m (le_trans hk (Nat.lt_succ_iff.mp hLt))
                have hSm := r.step m
                generalize hActM : r.act m = aM at hSm
                generalize hS1 : r.state (m + 1) = s1 at hSm
                cases hSm with
                | sendBasic e _ hAct => exact absurd hAct (by simp [hPm (G.source e)])
                | recvBasic e _ _ hWire => rw [hEm e] at hWire; cases hWire
                | goPassive u hAct => exact absurd hAct (by simp [hPm u])
                | sendAck e _ => exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, e, Or.inl hActM⟩ hNo
                | recvAck e _ _ => exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, e, Or.inr hActM⟩ hNo
                | detect _ _ => exact ⟨hI, hO, hP, hW⟩
          -- Case 1: some edge `e` has `ackWire e ≠ []` at `k`.
          by_cases hExWire : ∃ e : Edge, (r.state k).ackWire e ≠ []
          · obtain ⟨e, hNE⟩ := hExWire
            have hAlwaysNE : ∀ j ≥ k, (r.state j).ackWire e ≠ [] := fun j hj => by
              rw [(hFrozen j hj).2.2.2]; exact hNE
            obtain ⟨j, hj, hActJ⟩ := r.fair_recvAck e k hAlwaysNE
            exact hNo ⟨j, hj, e, Or.inr hActJ⟩
          · -- Case 2: all `ackWire e = []` at `k`, so some edge has `inDeficit (G.target e) e > 0`.
            push Not at hExWire
            have hExIn : ∃ e : Edge, (r.state k).inDeficit (G.target e) e > 0 := by
              by_contra hAll0
              push Not at hAll0
              have hPot0 : dsPotential G (r.state k) = 0 := by
                unfold dsPotential
                apply Finset.sum_eq_zero; intro e _
                have h1 : (r.state k).inDeficit (G.target e) e = 0 := Nat.le_zero.mp (hAll0 e)
                rw [h1, hExWire e]; rfl
              omega
            -- Case 2a: some edge `e0` has `inDeficit (G.target e0) e0 > 0` and is NOT a last-parent ack!
            by_cases hNonLast : ∃ e0 : Edge, (r.state k).inDeficit (G.target e0) e0 > 0 ∧
                ¬ ((r.state k).parent (G.target e0) = some e0 ∧ (r.state k).inDeficit (G.target e0) e0 = 1)
            · obtain ⟨e0, hPos0, hNotLast⟩ := hNonLast
              have hAlwaysCan : ∀ j ≥ k, dsCanSendAck (r.state j) e0 := by
                intro j hj
                obtain ⟨hI, _, hP, _⟩ := hFrozen j hj
                exact ⟨by rw [hI]; exact hPos0, fun hLast => by rw [hP, hI] at hLast; exact absurd hLast hNotLast⟩
              obtain ⟨j, hj, hActJ⟩ := r.fair_sendAck e0 k hAlwaysCan
              exact hNo ⟨j, hj, e0, Or.inl hActJ⟩
            · -- Case 2b: every `e0` with `inDeficit (G.target e0) e0 > 0` has `parent (G.target e0) = some e0 ∧ inDeficit = 1`!
              push Not at hNonLast
              have hInvK := dsInv_reach (dsFairRun_reach r k)
              let Rrev : Node → Node → Prop := fun x y => DSParentRel G (r.state k) y x
              have hRevAcyc : ∀ u, ¬ Relation.TransGen Rrev u u := by
                have hFlip : ∀ a b, Relation.TransGen Rrev a b → Relation.TransGen (DSParentRel G (r.state k)) b a := by
                  intro a b h
                  induction h with
                  | single h1 => exact Relation.TransGen.single h1
                  | tail _ h1 ih => exact Relation.TransGen.head h1 ih
                exact fun u h => hInvK.parent_acyclic u (hFlip u u h)
              let S : Finset Node := Finset.univ.filter (fun u => ∃ e : Edge, (r.state k).inDeficit u e > 0)
              have hSNE : S.Nonempty := by
                obtain ⟨e, he⟩ := hExIn
                exact ⟨G.target e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he⟩⟩
              obtain ⟨u, huS, hLeaf⟩ := exists_parent_max hRevAcyc S hSNE
              obtain ⟨e0, hInU0⟩ := (Finset.mem_filter.mp huS).2
              have hTgtE0 : G.target e0 = u := by
                by_contra hNe
                have hZ := hInvK.in_local u e0 hNe; omega
              have hParE0 : (r.state k).parent u = some e0 ∧ (r.state k).inDeficit u e0 = 1 := by
                rw [← hTgtE0] at hInU0 ⊢; exact hNonLast e0 hInU0
              have hZeroOutU : ∀ e' : Edge, (r.state k).outDeficit u e' = 0 := by
                intro e'
                by_cases hSrc : G.source e' = u
                · have hBal := hInvK.edge_balance e'
                  rw [hSrc, (hQAll k hk).2 e', hExWire e'] at hBal
                  simp only [List.length_nil] at hBal
                  by_contra hPos
                  have hInTgtPos : (r.state k).inDeficit (G.target e') e' > 0 := by omega
                  have hParTgt := (hNonLast e' hInTgtPos).1
                  have hTgtInS : G.target e' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, e', hInTgtPos⟩
                  exact hLeaf (G.target e') hTgtInS ⟨e', hParTgt, hSrc⟩
                · exact hInvK.out_local u e' hSrc
              have hZeroOtherInU : ∀ e' : Edge, e' ≠ e0 → (r.state k).inDeficit u e' = 0 := by
                intro e' hNe
                by_contra hPos
                have hTgtE' : G.target e' = u := by
                  by_contra hNt; have hZ := hInvK.in_local u e' hNt; omega
                have hParE' := (hNonLast e' (by rw [hTgtE']; exact Nat.pos_of_ne_zero hPos)).1
                rw [hTgtE', hParE0.1] at hParE'
                cases hParE'; exact hNe rfl
              have hAlwaysCan : ∀ j ≥ k, dsCanSendAck (r.state j) e0 := by
                intro j hj
                obtain ⟨hI, hO, hP, _⟩ := hFrozen j hj
                obtain ⟨hPj, _⟩ := hQAll j (le_trans hk hj)
                refine ⟨by rw [hI, hTgtE0]; exact hInU0, fun _ => ?_⟩
                rw [hTgtE0, hO, hI]
                exact ⟨hPj u, hZeroOutU, hZeroOtherInU⟩
              obtain ⟨j, hj, hActJ⟩ := r.fair_sendAck e0 k hAlwaysCan
              exact hNo ⟨j, hj, e0, Or.inl hActJ⟩
        obtain ⟨j, hjGe, e, hActJ⟩ := hExAckStep
        obtain ⟨hPj, hEj⟩ := hQAll j (le_trans hk hjGe)
        have hStepJ := dsPotential_step_quiescent (r.step j) hPj hEj
        have hLt : dsPotential G (r.state (j + 1)) < p := by
          have hLe := hPotMono k j hk hjGe
          have hStrict := hStepJ.2 ⟨e, hActJ⟩
          omega
        obtain ⟨k1, hk1Ge, hZero⟩ := ih (dsPotential G (r.state (j + 1))) hLt (j + 1) (by omega) rfl
        exact ⟨k1, by omega, hZero⟩
  obtain ⟨k1, hk1Ge, hPot0⟩ := hReachZero (dsPotential G (r.state k0)) k0 le_rfl rfl
  -- From `k1` onwards, `dsPotential = 0`, hence `∀ e, outDeficit root e = 0` and `active root = false`!
  have hDetectEnabled : ∀ j ≥ k1, (r.state j).active root = false ∧ ∀ e, (r.state j).outDeficit root e = 0 := by
    intro j hj
    have hPotJ0 : dsPotential G (r.state j) = 0 :=
      Nat.le_zero.mp (hPot0 ▸ hPotMono k1 j hk1Ge hj)
    obtain ⟨hPj, hEj⟩ := hQAll j (le_trans hk1Ge hj)
    have hInvJ := dsInv_reach (dsFairRun_reach r j)
    refine ⟨hPj root, fun e => ?_⟩
    by_cases hSrc : G.source e = root
    · have hBal := hInvJ.edge_balance e
      have hTerm0 : 2 * (r.state j).inDeficit (G.target e) e + ((r.state j).ackWire e).length = 0 := by
        have hLe : 2 * (r.state j).inDeficit (G.target e) e + ((r.state j).ackWire e).length ≤ dsPotential G (r.state j) :=
          Finset.single_le_sum (f := fun x => 2 * (r.state j).inDeficit (G.target x) x + ((r.state j).ackWire x).length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)
        omega
      have hOutEq : (r.state j).outDeficit root e = (r.state j).outDeficit (G.source e) e := by rw [hSrc]
      rw [hOutEq, hBal, hEj e]; simp only [List.length_nil]; omega
    · exact hInvJ.out_local root e hSrc
  obtain ⟨K, hKGe, hActK⟩ := r.fair_detect k1 hDetectEnabled
  have hStepK := r.step K
  generalize hS1 : r.state (K + 1) = s1 at hStepK
  rw [hActK] at hStepK
  cases hStepK with
  | detect _ _ => exact ⟨K + 1, by omega, by rw [hS1]⟩
```

#### ds_termination_safety

Whenever root detects termination (passive with zero outgoing deficit), every node is passive and every basic-message channel is empty.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L668)

```lean
/-- **Dijkstra–Scholten Termination Safety (Lynch §19.4b)**:
    Whenever `root` sets `detected = true` in a reachable configuration, the
    diffusing computation is globally quiescent: every node is passive and every
    basic-message channel is empty. -/
theorem ds_termination_safety [Fintype Node] [Fintype Edge]
    {G : Topology Node Edge} {root : Node} {s : DSConfig G M}
    (hReach : DSReach G root s) (hDet : s.detected = true) :
    (∀ u : Node, s.active u = false) ∧ (∀ e : Edge, s.basicWire e = []) :=
  (dsInv_reach hReach).detect_sound hDet
```

#### safra_count_conservation

Maintains ∑ msgCount i = ∑ wires i over arbitrary asynchronous (including non-FIFO) basic-message delivery.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1344)

```lean
/-- **Safra (EWD998) Count Conservation**:
    In every reachable configuration, the sum of all per-node message counters
    equals the total number of basic messages currently in flight. -/
theorem safra_count_conservation {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) :
    ∑ i : Fin n, s.msgCount i = ∑ i : Fin n, (s.wires i : Int) :=
  (safraInv_reach hReach).count_balance
```

#### safra_ewd998_invariant

Preserves the Dijkstra–Feijen–van Gasteren / Safra disjunction P0 ∨ P1 ∨ P2 across basic sends, receives, passivizations, and token hops.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1352)

```lean
/-- **Safra (EWD998) Ring-Token Invariant**:
    In every reachable configuration with an active probe, the three-way
    Dijkstra–Feijen–van Gasteren / Safra disjunction `P0 ∨ P1 ∨ P2` holds. -/
theorem safra_ewd998_invariant {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) :
    SafraEWD998 s :=
  (safraInv_reach hReach).ewd998
```

#### safra_termination_liveness

Once quiescent, any in-progress probe finishes, Pass 1 whitens all nodes, and Pass 2 detects termination.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1402)

```lean
/-- **Safra (EWD998) Termination Liveness (Lynch §19.5)**:
    In any weakly fair run `r`, once the underlying computation becomes globally
    quiescent at step `k0`, node `0` eventually sets `detected = true`
    (completing any in-progress tainted probe, whitening all nodes on Pass 1,
    and detecting termination on Pass 2). -/
theorem safra_termination_liveness {n : Nat} [NeZero n] {initActive : Fin n → Bool}
    (r : SafraFairRun n initActive) (k0 : Nat)
    (hPass0 : ∀ i, (r.state k0).active i = false)
    (hEmpty0 : ∀ i, (r.state k0).wires i = 0) :
    ∃ K ≥ k0, (r.state K).detected = true := by
  have hQAll : ∀ j ≥ k0, (∀ i, (r.state j).active i = false) ∧ (∀ i, (r.state j).wires i = 0) := by
    intro j hj
    induction j with
    | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hPass0, hEmpty0⟩
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hj with rfl | hLt
      · exact ⟨hPass0, hEmpty0⟩
      · obtain ⟨hP, hE⟩ := ih (Nat.lt_succ_iff.mp hLt)
        exact safra_quiescent_stable (r.step m) hP hE
  -- In a quiescent state, `probeActive = false` forces `launchProbe` at the very next step.
  have hStepIdle : ∀ k ≥ k0, (r.state k).probeActive = false →
      (r.state (k + 1)).probeActive = true ∧
      (r.state (k + 1)).tokenPos.1 = n - 1 ∧
      (r.state (k + 1)).tokenBlack = false ∧
      (r.state (k + 1)).tokenCount = 0 ∧
      (∀ u : Fin n, (r.state k).black u = false → (r.state (k + 1)).black u = false) := by
    intro k hk hIdle
    obtain ⟨hPk, hEk⟩ := hQAll k hk
    have hSk := r.step k
    generalize hActK : r.act k = aK at hSk
    generalize hS1 : r.state (k + 1) = s1 at hSk
    cases hSk with
    | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
    | recvBasic dst hW => have := hEk dst; omega
    | goPassive i hAct => exact absurd hAct (by simp [hPk i])
    | launchProbe _ =>
      refine ⟨rfl, rfl, rfl, rfl, fun u hu => ?_⟩
      dsimp only
      by_cases hu0 : u = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      · subst hu0; simp [Function.update]
      · rw [Function.update_of_ne hu0]; exact hu
    | forwardToken _ hPr _ _ _ => simp [hIdle] at hPr
    | finishProbe hPr _ _ => simp [hIdle] at hPr
  -- In a quiescent state, `probeActive = true` with `tokenPos.1 = t` finishes in `t + 1` steps,
  -- whitening all nodes `≤ t`, and if all nodes start white with `tokenBlack = false` and
  -- `tokenCount = ∑_{u > t} msgCount u`, sets `detected = true`!
  have hSweep : ∀ t : Nat, ∀ k ≥ k0,
      (r.state k).probeActive = true → (r.state k).tokenPos.1 = t →
      (∀ u : Fin n, t < u.1 → (r.state k).black u = false) →
      (r.state k).tokenCount = ∑ u ∈ Finset.univ.filter (fun u : Fin n => t < u.1), (r.state k).msgCount u →
      (r.state (k + t + 1)).probeActive = false ∧
      (∀ u : Fin n, (r.state (k + t + 1)).black u = false) ∧
      ((r.state k).tokenBlack = false → (∀ u : Fin n, (r.state k).black u = false) →
        (r.state (k + t + 1)).detected = true) := by
    intro t
    induction t with
    | zero =>
      intro k hk hPr hPos0 hWhiteGt hTC
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | forwardToken _ _ hPos hGt _ => rw [hPos] at hPos0; omega
      | finishProbe _ _ _ =>
        refine ⟨rfl, ?_, ?_⟩
        · intro u; dsimp only
          by_cases hu0 : u = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
          · subst hu0; simp [Function.update]
          · rw [Function.update_of_ne hu0]
            have hGt : 0 < u.1 := by
              have : u.1 ≠ 0 := fun hEq => hu0 (Fin.ext hEq); omega
            exact hWhiteGt u hGt
        · intro hTB hAllW
          have hInvK := safraInv_reach (safraFairRun_reach r k)
          have hSum0 : ∑ u : Fin n, (r.state k).msgCount u = 0 := by
            rw [hInvK.count_balance]
            apply Finset.sum_eq_zero; intro u _
            simp [hEk u]
          have hSplit := safra_sum_split 0 (r.state k).msgCount
          have hF0 : Finset.univ.filter (fun u : Fin n => u.1 ≤ 0) =
              {⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩} := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
            constructor
            · intro hu; exact Fin.ext (Nat.le_zero.mp hu)
            · rintro rfl; exact le_rfl
          rw [hF0, Finset.sum_singleton, ← hTC, hSum0] at hSplit
          have hZero : (r.state k).tokenCount + (r.state k).msgCount ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 0 := by omega
          dsimp only; simp [hTB, hAllW _]; right; exact decide_eq_true hZero
    | succ t' ih =>
      intro k hk hPr hPosS hWhiteGt hTC
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | finishProbe _ hP0 _ => omega
      | forwardToken i _ hPos hGt _ =>
        have hiVal : i.1 = t' + 1 := by rw [← hPos]; exact hPosS
        have hPr1 : (r.state (k + 1)).probeActive = true := by rw [hS1]; exact hPr
        have hPos1 : (r.state (k + 1)).tokenPos.1 = t' := by rw [hS1]; dsimp; omega
        have hWhite1 : ∀ u : Fin n, t' < u.1 → (r.state (k + 1)).black u = false := by
          intro u hu; rw [hS1]; dsimp only
          by_cases hui : u = i
          · subst hui; simp [Function.update]
          · rw [Function.update_of_ne hui]
            have : u.1 ≠ i.1 := fun hEq => hui (Fin.ext hEq)
            exact hWhiteGt u (by omega)
        have hTC1 : (r.state (k + 1)).tokenCount =
            ∑ u ∈ Finset.univ.filter (fun u : Fin n => t' < u.1), (r.state (k + 1)).msgCount u := by
          rw [hS1]; dsimp only
          have hSetEq : Finset.univ.filter (fun u : Fin n => t' < u.1) =
              insert i (Finset.univ.filter (fun u : Fin n => t' + 1 < u.1)) := by
            ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hu
              by_cases hEq : u.1 = i.1
              · left; exact Fin.ext hEq
              · right; omega
            · rintro (rfl | hu) <;> omega
          have hNotMem : i ∉ Finset.univ.filter (fun u : Fin n => t' + 1 < u.1) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hSetEq, Finset.sum_insert hNotMem, hTC]; ring
        have hIdxEq : k + (t' + 1) + 1 = (k + 1) + t' + 1 := by omega
        rw [hIdxEq]
        obtain ⟨hId, hAllW, hDet⟩ := ih (k + 1) (by omega) hPr1 hPos1 hWhite1 hTC1
        refine ⟨hId, hAllW, fun hTB hW0 => ?_⟩
        apply hDet
        · rw [hS1]; dsimp only; simp [hTB, hW0 i]
        · intro u; rw [hS1]; dsimp only
          by_cases hui : u = i
          · subst hui; simp [Function.update]
          · rw [Function.update_of_ne hui]; exact hW0 u
  -- Also finish any arbitrary active probe at `k0` (without needing `hWhiteGt`/`hTC`):
  have hFinishAny : ∀ t : Nat, ∀ k ≥ k0,
      (r.state k).probeActive = true → (r.state k).tokenPos.1 = t →
      (r.state (k + t + 1)).probeActive = false := by
    intro t
    induction t with
    | zero =>
      intro k hk hPr hPos0
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | forwardToken _ _ hPos hGt _ => rw [hPos] at hPos0; omega
      | finishProbe _ _ _ => rfl
    | succ t' ih =>
      intro k hk hPr hPosS
      obtain ⟨hPk, hEk⟩ := hQAll k hk
      have hSk := r.step k
      generalize hActK : r.act k = aK at hSk
      generalize hS1 : r.state (k + 1) = s1 at hSk
      cases hSk with
      | sendBasic src _ hAct => exact absurd hAct (by simp [hPk src])
      | recvBasic dst hW => have := hEk dst; omega
      | goPassive i hAct => exact absurd hAct (by simp [hPk i])
      | launchProbe hIdle => simp [hPr] at hIdle
      | finishProbe _ hP0 _ => omega
      | forwardToken i _ hPos hGt _ =>
        have hiVal : i.1 = t' + 1 := by rw [← hPos]; exact hPosS
        rw [show k + (t' + 1) + 1 = (k + 1) + t' + 1 by omega]
        exact ih (k + 1) (by omega) (by rw [hS1]; exact hPr) (by rw [hS1]; dsimp; omega)
  -- Step 1: Reach `kIdle ≥ k0` with `probeActive = false`.
  have hReachIdle : ∃ kIdle ≥ k0, (r.state kIdle).probeActive = false := by
    cases hPr0 : (r.state k0).probeActive with
    | false => exact ⟨k0, le_rfl, hPr0⟩
    | true => exact ⟨k0 + (r.state k0).tokenPos.1 + 1, by omega, hFinishAny _ k0 le_rfl hPr0 rfl⟩
  obtain ⟨kIdle, hkIdleGe, hIdle⟩ := hReachIdle
  -- Pass 1: Launch and sweep to whiten EVERY node!
  obtain ⟨hPr1, hPos1, _, hTC1, _⟩ := hStepIdle kIdle hkIdleGe hIdle
  have hEmptyGt : Finset.univ.filter (fun u : Fin n => n - 1 < u.1) = ∅ := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
  obtain ⟨hIdleW, hAllWhiteW, _⟩ :=
    hSweep (n - 1) (kIdle + 1) (by omega) hPr1 hPos1 (fun u hu => by omega)
      (by rw [hEmptyGt, Finset.sum_empty]; exact hTC1)
  -- Pass 2: Launch a fresh probe with ALL nodes white → guaranteed detection!
  let kW := kIdle + 1 + (n - 1) + 1
  obtain ⟨hPr2, hPos2, hTB2, hTC2, hWhitePres2⟩ := hStepIdle kW (by omega) hIdleW
  have hAllWhiteL2 : ∀ u : Fin n, (r.state (kW + 1)).black u = false :=
    fun u => hWhitePres2 u (hAllWhiteW u)
  obtain ⟨_, _, hDet2⟩ :=
    hSweep (n - 1) (kW + 1) (by omega) hPr2 hPos2 (fun u hu => by omega)
      (by rw [hEmptyGt, Finset.sum_empty]; exact hTC2)
  exact ⟨kW + 1 + (n - 1) + 1, by omega, hDet2 hTB2 hAllWhiteL2⟩
```

#### safra_termination_safety

When a white token returns to white passive node 0 with tokenCount + msgCount 0 = 0, every process is passive and zero basic messages are in flight.

[Lean source](../DistributedAlgorithms/IOA/AsyncTerminationDetection.lean#L1360)

```lean
/-- **Safra (EWD998) Termination Safety (Lynch §19.5)**:
    Whenever node `0` sets `detected = true` in a reachable configuration,
    every node is passive and zero basic messages are in flight. -/
theorem safra_termination_safety {n : Nat} [NeZero n] {initActive : Fin n → Bool} {s : SafraConfig n}
    (hReach : SafraReach n initActive s) (hDet : s.detected = true) :
    (∀ i : Fin n, s.active i = false) ∧ (∀ i : Fin n, s.wires i = 0) :=
  (safraInv_reach hReach).detect_sound hDet
```
