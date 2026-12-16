# Chapter 17 · Relating memory and message passing

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Reliable home-node registers and majority-quorum SWMR and MWMR registers with linearizability, progress and message bounds. Timing uses explicit outbox and wire caps. A half-population partition rules out atomic register emulation. The reverse simulation uses SWSR channel logs for point-to-point FIFO networks and transfers the consensus impossibility.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/17"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 26 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§17.1.2 · Reliable home-node register](#section-17-2) · [§17.1.3 · Fault-tolerant SWMR atomic register](#section-17-4) · [§17.1.3 · Multiwriter ABD extension](#section-17-5) · [§17.1.4 · Majority partition impossibility (n ≤ 2f)](#section-17-3) · [§17.2.1 · Point-to-point networks over shared registers](#section-17-1) · [§17.2.2 · Broadcast simulation](#section-17-8) · [§17.2.3 · Transferring consensus impossibility](#section-17-6) · [§17.3–17.4 · Sources and exercises](#section-17-7)

<a id="section-17-2"></a>

## §17.1.2 · Reliable home-node register

In a reliable network, a single designated home node can serialize all read and write requests for an atomic register. Every client keeps at most one request in flight, so every directed FIFO channel holds at most one packet, each operation sends at most two messages, and every completed well-formed execution is unconditionally linearizable. [Bound channel occupancy](../DistributedAlgorithms/IOA/AsyncHomeNodeRegister.lean#L954) [Bound message count](../DistributedAlgorithms/IOA/AsyncHomeNodeRegister.lean#L1090) [Prove linearizability](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L1505)

Under weak fairness, every active operation eventually responds, and because channel depth is at most one, every round trip completes within 3ℓ + 2d elapsed time with zero head-of-line queuing delay. [Prove wait-free liveness](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L2324) [Prove 3ℓ + 2d latency](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L2366)

<a id="section-17-4"></a>

## §17.1.3 · Fault-tolerant SWMR atomic register

When a strict majority survives (f < n / 2), the Attiya–Bar-Noy–Dolev (ABD) SWMR algorithm implements a wait-free atomic register using one write phase (≤ 2n messages) and a two-phase query-plus-write-back read (≤ 4n messages). Replica tags are monotonically non-decreasing, a single execution-wide tag-to-value map governs all replicas, phases, outboxes, and wires, and every completed well-formed execution prefix is unconditionally linearizable via operational certificate extraction. [Prove global tag-value map](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L269) [Prove SWMR linearizability](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L1622) [Bound SWMR messages](../DistributedAlgorithms/IOA/AsyncABDSWMR.lean#L1172)

Under weak fairness and any surviving strict majority Alive (n < 2 · |Alive|), every active operation at a surviving process eventually responds, and parallel quorum completion yields n-independent elapsed-time bounds of 2ℓ + 2d_wire + d_outbox for writes and 3ℓ + 4d_wire + 2d_outbox for reads. [Prove SWMR wait-freedom](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L3724) [Bound SWMR write time](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L4312) [Bound SWMR read time](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L4340)

<a id="section-17-5"></a>

## §17.1.3 · Multiwriter ABD extension

Extending ABD to multiple writers replaces integer tags with lexicographically ordered (seq, pid) pairs and adds a query phase before each write (≤ 4n messages per operation). Every write mints a globally unique lexicographic tag, a single execution-wide tag-to-value map holds everywhere, every ready value propagates to all later majorities, and every completed well-formed execution prefix is unconditionally linearizable. [Prove unique minted tags](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L951) [Prove value uniqueness & propagation](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L1377) [Prove MWMR linearizability](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L1623) [Bound MWMR messages](../DistributedAlgorithms/IOA/AsyncABDMWMR.lean#L936)

Under weak fairness and n < 2 · |Alive|, every active MWMR read or write at a surviving process eventually responds, and completes within the n-independent parallel elapsed-time bound 3ℓ + 4d_wire + 2d_outbox. [Prove MWMR wait-freedom](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L3589) [Bound MWMR op time](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L4200)

<a id="section-17-3"></a>

## §17.1.4 · Majority partition impossibility (n ≤ 2f)

Once processes can suffer unannounced stopping failures, no asynchronous network protocol can implement an atomic read/write register unless a strict majority of processes survive (n > 2f). Whenever n ≤ 2f, partitioning the network into two groups of size at most f lets us strip silent stop events and glue independent solo executions into a single admissible execution that violates register atomicity, for both SWSR and MWMR specifications. [Strip silent stops](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L378) [Glue split-brain runs](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L620) [Prove SWSR impossibility](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L897) [Prove MWMR impossibility](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L988)

<a id="section-17-1"></a>

## §17.2.1 · Point-to-point networks over shared registers

Any asynchronous point-to-point FIFO network can be simulated in read/write shared memory by assigning each directed channel (src, dst) an append-only log stored in a single-writer single-reader (SWSR) register together with a local delivery cursor at dst. The simulation obeys strict SWSR access discipline and yields an exact Word-level trace equivalence preserving invocations, responses, and stopping failures. [Check SWSR discipline](../DistributedAlgorithms/IOA/AsyncNetToSharedMem.lean#L134) [Prove trace equivalence](../DistributedAlgorithms/IOA/AsyncNetToSharedMem.lean#L576)

<a id="section-17-8"></a>

## §17.2.2 · Broadcast simulation

The implemented compiler in §17.2.1 handles point-to-point FIFO channels. The separate broadcast-system simulation is deferred.

<a id="section-17-6"></a>

## §17.2.3 · Transferring consensus impossibility

Compiling any deterministic asynchronous FIFO network consensus protocol via the §17.2.1 SWSR channel-log simulation yields a read/write shared-memory protocol that preserves configurations and decisions in lockstep. Composing this compiler with Chapter 12’s single-failure read/write impossibility immediately establishes asynchronous network FLP impossibility, while sequential register safety predicates transfer axiom-free across any linearizable register implementation. [Prove lockstep simulation](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L373) [Prove network FLP impossibility](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L461) [Lift sequential safety](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L508)

<a id="section-17-7"></a>

## §17.3–17.4 · Sources and exercises

The threshold n > 2f and the SWMR/MWMR majority-quorum algorithms originate with Attiya, Bar-Noy, and Dolev (1995; PODC 1990), later extended to dynamic reconfigurable quorums by Lynch and Shvartsman (1997). Asynchronous network consensus impossibility is due to Fischer, Lynch, and Paterson (1985), here derived through Loui and Abu-Amara’s (1987) shared-memory impossibility (Chapter 12) and Herlihy–Wing (1990) linearizability (Chapter 13), following Lynch (1996), Chapter 17.

Explicit modeling boundaries: §§17.2.1 and 17.2.3 use unbounded append-only channel logs. §17.1.2 requires a reliable home node. ABD timing uses WireDeliveryCap and OutboxDrainCap as per-message queue latency hypotheses. Standalone exercises (§17.4) are deferred.

## Supporting definitions and lemmas

#### abd_mwmr_eventually_responds

Proves that under weak fairness and any surviving strict majority Alive (n < 2 · |Alive|), every active MWMR ABD read or write at i ∈ Alive eventually responds.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L3589)

```lean
/-- **MWMR ABD Wait-Free Fault-Tolerant Liveness (`f < n / 2` crash-stop failures)**:
Under weak fairness (`IsFairExecution (tasks hn v0)`) and any surviving strict majority
`Alive` (`n < 2 * Alive.card`), every active (non-idle) read or write at any surviving process
`i ∈ Alive` eventually responds! -/
theorem abd_mwmr_eventually_responds {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (fair : r.IsFairExecution (tasks hn v0))
    {Alive : Finset (Fin n)}
    (hMaj : n < 2 * Alive.card)
    (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n}
    (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, ∃ out cfg', r.events.get? k = some (.respond i out, cfg') := by
  have hFromReady : ∀ k1 out t Q, k0 ≤ k1 → (node (r.stateAt k1) i).phase = .ready out t Q →
      ∃ k ≥ k1, ∃ out' cfg', r.events.get? k = some (.respond i out', cfg') := by
    intro k1 out t Q _ hPh1
    have hAdv := fair_stage_advance fair ⟨.inl i, .inr (.inr ())⟩
      (fun k => (node (r.stateAt k) i).phase = .ready out t Q)
      (fun k => ∃ k' < k, k1 ≤ k' ∧ ∃ out' cfg', r.events.get? k' = some (.respond i out', cfg'))
      hPh1
      (by
        intro k hk1 hPh
        cases hEv : r.events.get? k with
        | none => left; simpa [Path.stateAt, hEv] using hPh
        | some pair =>
          rcases pair with ⟨a, cfg'⟩
          rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · left; simp only [Path.stateAt, hEv]; rw [hEq]; exact hPh
          · cases a with
            | invoke u inp =>
              obtain ⟨rfl, hU⟩ := hSt; simp only [hAlive u hi k, hPh] at hU
              left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | respond u out' =>
              obtain ⟨rfl, _, _, _, _, _⟩ := hSt
              right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
            | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | internal _ e => exact Empty.elim e
            | send _ m =>
              obtain ⟨_, _, hM⟩ := hSt
              cases m with
              | query _ => rcases hM with ⟨_, _, _, _, hPh', _, _, _⟩ | ⟨_, _, _, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | writeAck _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | receive _ m =>
              obtain ⟨_, hU⟩ := hSt; simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | queryResp _ _ _ | writeAck _ _ => simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
      (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t Q (hAlive i hi k) hPh)
      (by
        intro k hk1 a cfg' _ hEv hMem
        cases a with
        | respond u out' => have hu : u = i := hMem; subst hu; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
        | _ => cases hMem)
    obtain ⟨_, _, k', _, hk1, out', cfg', hEv⟩ := hAdv
    exact ⟨k', hk1, out', cfg', hEv⟩
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t Q => exact hFromReady k0 out t Q le_rfl hPh0
  | writeBroadcast wv t toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, t', Q', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 .ack t' Q' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inr rfl)))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', Q', hR1⟩
    · cases hC
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 (.value bv') bt' Q' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
  | writeQuery wv toS rep ms =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inl rfl)
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, wv1, t1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨_, t2, Q2, hR2⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 .ack t2 Q2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
      · cases hC
      · cases hC
    · cases hC
    · cases hC
    · cases hC
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inl rfl)))
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr (Or.inr rfl)))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, Q2, hR2⟩
      · cases hC
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 (.value bv2) bt2 Q2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
    · cases hC
```

#### abd_mwmr_linearizable

Extracts an MWMRTagCertificate directly from any completed well-formed prefix of ABDMWMR.network and yields an unconditional atomic register linearization.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L1623)

```lean
/-- **End-to-End Unconditional MWMR ABD Atomicity / Linearizability**:
Every completed well-formed execution prefix `prefixHistory r N` of `ABDMWMR.network hn v0`
extracts an `MWMRTagCertificate` directly from `abd_mwmr_quorum_invariant`, `abd_mwmr_op_invariant`,
`mintsMWMRTag_unique`, and `abd_mwmr_global_valMap`, yielding an unconditional
`AtomicHistory.Linearization registerStep v0 (prefixHistory r N) ops`! -/
theorem abd_mwmr_linearizable {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    (hWF : MWMRWellFormedClient r)
    (N : Nat)
    (hSel : ∃ ops : List (Chosen (prefixHistory r N)),
      Selection (prefixHistory r N) ops ∧ AllCompleted (prefixHistory r N)) :
    ∃ ops : List (Chosen (prefixHistory r N)),
      Linearization registerStep v0 (prefixHistory r N) ops := by
  classical
  obtain ⟨ops, hSelection, hComp⟩ := hSel
  have hRespStep : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (opTag : Tag n) (Q : Finset (Fin n)) (cfgR : MWConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output opTag Q := by
    intro idx
    have hValid := hSelection.2.1 (ops.get idx) (List.get_mem _ _)
    have hInvEv := hValid.1
    obtain ⟨rIdx, hObs⟩ := hComp (ops.get idx).invocation (by rw [hInvEv]; rfl)
    cases hResp : (ops.get idx).response with
    | none =>
      have hNone := hValid.2; rw [hResp] at hNone; rw [hInvEv] at hObs
      exact absurd hObs (hNone rIdx)
    | some rIdx' =>
      have hValidR := hValid.2; rw [hResp] at hValidR
      obtain ⟨pi, cfgR, hPi, hSeqR, hEvR⟩ := (histEvent_at_stepOfIdx r N rIdx').2 _ _ hValidR.2
      rcases node_step_of_exec hExec hEvR pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control] at hAbs
      · obtain ⟨_, _, opTag, Q, hPh, _⟩ := hSt
        exact ⟨rIdx', pi, opTag, Q, cfgR, rfl, hPi, hSeqR, hEvR, hPh⟩
  let opTagFn : Fin ops.length → Tag n := fun idx =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
  have hOpTagSpec : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (Q : Finset (Fin n)) (cfgR : MWConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output (opTagFn idx) Q := by
    intro idx
    let rIdx := Classical.choose (hRespStep idx)
    let pi := Classical.choose (Classical.choose_spec (hRespStep idx))
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
    obtain ⟨Q, cfgR, h1, h2, h3, h4, h5⟩ := hSpec
    exact ⟨rIdx, pi, Q, cfgR, h1, h2, h3, h4, h5⟩
  -- Helper: any write op `w` returns `.ack` and has a minting step `kM < respK` for `opTagFn w` with its input value `v`!
  have hWriteInfo : ∀ (w : Fin ops.length) (v : Val), (ops.get w).input = .write v →
      (ops.get w).output = .ack ∧ 0 < (opTagFn w).1 ∧
      ∃ (pi : Fin n) (kM : Nat), MintsMWMRTag r kM pi v (opTagFn w) ∧
        (node (r.stateAt kM) pi).opSeq = (ops.get w).key.id ∧ pi.val = (ops.get w).key.process := by
    intro w v hW
    obtain ⟨rIdx, pi, Q, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
    have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
    obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hW ▸ hValid.1)
    have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm); subst hPiEq
    have hOp := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hOp
    cases hOut : (ops.get w).output with
    | ack =>
      obtain ⟨_, hPos, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, kM, _, hMint, hSeqKM⟩, _⟩ := hOp.1 hOut
      have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
      subst hEqK; rw [hEvM] at hEvI
      have hEqV : wv = v := by
        have hA := congrArg Prod.fst (Option.some.inj hEvI)
        have hI : Input.write wv = Input.write v := by injection hA
        injection hI
      subst hEqV
      exact ⟨rfl, hPos, pi, kM, hMint, hSeqKM.trans hSeqR, hPi⟩
    | value val =>
      obtain ⟨⟨invKR, _, ⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hOp.2 val hOut
      have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
      subst hEqK; rw [hEvRead] at hEvI; cases hEvI
  have hCert : MWMRTagCertificate (n := n) v0 (prefixHistory r N) ops := {
    selection := hSelection
    allCompleted := hComp
    opTag := opTagFn
    writePos := fun w v hW => (hWriteInfo w v hW).2.1
    writeAck := fun w v hW => (hWriteInfo w v hW).1
    writeDistinct := by
      intro w1 w2 v1 v2 hW1 hW2 hTagEq
      obtain ⟨_, _, pi1, kM1, hM1, hSeq1, hPi1⟩ := hWriteInfo w1 v1 hW1
      obtain ⟨_, _, pi2, kM2, hM2, hSeq2, hPi2⟩ := hWriteInfo w2 v2 hW2
      obtain ⟨rfl, rfl, _⟩ := mintsMWMRTag_unique hExec hM1 (hTagEq ▸ hM2)
      have hKeyEq : (ops.get w1).key = (ops.get w2).key := by
        cases hK1 : (ops.get w1).key; cases hK2 : (ops.get w2).key
        simp only [hK1, hK2] at hPi1 hPi2 hSeq1 hSeq2
        congr 1
        · exact hPi1.symm.trans hPi2
        · exact hSeq1.symm.trans hSeq2
      have hV1 := hSelection.2.1 (ops.get w1) (List.get_mem _ _)
      have hV2 := hSelection.2.1 (ops.get w2) (List.get_mem _ _)
      have hInvEq : (ops.get w1).invocation = (ops.get w2).invocation := by
        apply hSelection.1.1 (ops.get w1).invocation (ops.get w2).invocation
        · rw [hV1.1, hV2.1]; exact hKeyEq
        · rw [hV1.1, hV2.1]; rfl
      have hNodup := List.nodup_iff_injective_get.mp hSelection.2.2.1
      have hGetMap : ∀ i : Fin ops.length,
          (ops.map Chosen.invocation).get (i.cast (by simp)) = (ops.get i).invocation := fun i => by simp
      have hCastEq : w1.cast (by simp : ops.length = (ops.map Chosen.invocation).length) =
          w2.cast (by simp) := hNodup (by rw [hGetMap, hGetMap]; exact hInvEq)
      exact Fin.ext (congrArg (fun x : Fin (ops.map Chosen.invocation).length => x.val) hCastEq)
    readMatchesTag := by
      intro rd hRInp
      obtain ⟨rIdx, pi, Q, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec rd
      have hValid := hSelection.2.1 (ops.get rd) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get rd).invocation).1 _ _ (hRInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm); subst hPiEq
      have hOp := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hOp
      have hValMap := (abd_mwmr_global_valMap hExec (stepOfIdx r N rIdx)).phaseOk pi; rw [hPh] at hValMap
      cases hOut : (ops.get rd).output with
      | ack =>
        obtain ⟨_, _, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, _⟩, _⟩ := hOp.1 hOut
        have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvM] at hEvI; cases hEvI
      | value val =>
        obtain ⟨hValEq, hMintOfPos⟩ := hValMap val hOut
        by_cases hZero : (opTagFn rd).1 = 0
        · left; refine ⟨hZero, ?_⟩
          rw [hValEq, execMWValOfTag_zero v0 r hZero]
        · right
          have hPos : 0 < (opTagFn rd).1 := Nat.pos_of_ne_zero hZero
          obtain ⟨kM, hkMlt, piW, hMint⟩ := hMintOfPos hPos
          have hMint0 := hMint
          -- From `hMint`, `piW` is in `.writeQuery val ...` at `kM < stepOfIdx r N rIdx < N`, so `abd_mwmr_op_invariant` gives `invKW < kM < N`!
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPhM, _, _, _⟩ := hMint
          have hOpKM := (abd_mwmr_op_invariant hExec kM).phaseOk piW
          rw [hPhM] at hOpKM
          obtain ⟨invKW, hInvKlt, ⟨cfgW, hEvW⟩, hSeqInvW⟩ := hOpKM.1
          have hInvKN : invKW < N := lt_trans (lt_trans hInvKlt hkMlt) (stepOfIdx_lt r N rIdx)
          obtain ⟨invIdxW, _, hGetW⟩ := exists_idx_of_invoke r hInvKN hEvW
          obtain ⟨rIdxW, hObsW⟩ := hComp invIdxW (by rw [hGetW]; rfl)
          have hInOps := hSelection.2.2.2 rIdxW hObsW.2
          obtain ⟨aW, haWmem, haWresp⟩ := List.mem_map.mp hInOps
          obtain ⟨wIdx, rfl⟩ := List.mem_iff_get.mp haWmem
          have hValidW := hSelection.2.1 (ops.get wIdx) (List.get_mem _ _)
          have hKeyW : (ops.get wIdx).key = ⟨piW.val, (node (r.stateAt invKW) piW).opSeq⟩ := by
            have hRW := hValidW.2; rw [haWresp] at hRW
            have hEqR : (prefixHistory r N).get rIdxW = .respond (ops.get wIdx).key (ops.get wIdx).output := hRW.2
            have hKeyObs := hObsW.1
            rw [hGetW, hEqR] at hKeyObs
            exact hKeyObs
          have hInvEqW : (ops.get wIdx).invocation = invIdxW := by
            apply hSelection.1.1 (ops.get wIdx).invocation invIdxW
            · rw [hValidW.1, hGetW]; exact hKeyW
            · rw [hValidW.1, hGetW]; rfl
          have hInpW : (ops.get wIdx).input = .write val := by
            have h1 := hValidW.1; rw [hInvEqW, hGetW] at h1
            injection h1 with _ hIEq; exact hIEq.symm
          obtain ⟨_, _, piW', kM', hMint', hSeqKM', hPiW'⟩ := hWriteInfo wIdx val hInpW
          have hPiWEq : piW' = piW := Fin.ext (by rw [hPiW', hKeyW])
          subst piW'
          -- Show `kM' = kM` because both mint in the same operation (`opSeq = (node (r.stateAt kM) piW).opSeq`)!
          have hSameOp : (node (r.stateAt kM') piW).opSeq = (node (r.stateAt kM) piW).opSeq := by
            rw [hSeqKM', hKeyW]; exact hSeqInvW
          have hkMEq : kM' = kM := by
            by_contra hne
            have hNoOrder : ∀ {a b : Nat} {ta tb : Tag n},
                MintsMWMRTag r a piW val ta → MintsMWMRTag r b piW val tb →
                (node (r.stateAt a) piW).opSeq = (node (r.stateAt b) piW).opSeq → a < b → False := by
              intro a b ta tb hMA hMB hSeqAB hlt
              obtain ⟨eA, opIdA, qvA, qtA, cfgA, toSA, repA, msA, hEvA, hDstA, hStopA, hPhA, hEqIdA, hMajA, hTA⟩ := hMA
              obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPhB, _, _, _⟩ := hMB
              have hWB : (node (r.stateAt (a + 1)) piW).phase = .writeBroadcast val ta Finset.univ ∅ := by
                simp only [Path.stateAt, hEvA]
                rcases node_step_of_exec hExec hEvA piW with ⟨hAbs, _⟩ | ⟨_, hSt⟩
                · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstA] at hAbs
                · obtain ⟨_, hU⟩ := hSt
                  simp only [hStopA, Bool.false_eq_true, ↓reduceIte, hPhA, hEqIdA, hMajA] at hU
                  rw [hU, hTA]
              rcases wb_until_ready_respond hExec hWB b (Nat.succ_le_of_lt hlt) with
                ⟨_, ⟨_, _, hW⟩ | ⟨_, hR⟩⟩ | ⟨kR, hkRlt, hkRge, Q1, _, hInc⟩
              · rw [hPhB] at hW; cases hW
              · rw [hPhB] at hR; cases hR
              · have hM1 := opSeq_mono hExec (Nat.le_trans (Nat.le_of_lt (Nat.lt_succ_self a)) hkRge) piW
                have hM2 := opSeq_mono hExec (Nat.succ_le_of_lt hkRlt) piW
                rw [Nat.succ_eq_add_one] at hM2
                have hSeqA1 : (node (r.stateAt (a + 1)) piW).opSeq = (node (r.stateAt a) piW).opSeq := by
                  rcases opSeq_step hExec a piW with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
                  · exact hEq
                  · rw [hEvA] at hEvR; cases hEvR
                omega
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · exact hNoOrder hMint' hMint0 hSameOp hlt
            · exact hNoOrder hMint0 hMint' hSameOp.symm hgt
          subst hkMEq
          obtain ⟨e1, op1, qv1, qt1, c1, tS1, rp1, ms1, hEv1, _, _, hPh1, _, _, hTag1⟩ := hMint'
          obtain ⟨e2, op2, qv2, qt2, c2, tS2, rp2, ms2, hEv2, _, _, hPh2, _, _, hTag2⟩ := hMint0
          rw [hEv1] at hEv2; injection hEv2 with hP2
          have hAct := congrArg Prod.fst hP2
          have hMsg : MWMRMsg.queryResp op1 qv1 qt1 = MWMRMsg.queryResp op2 qv2 qt2 := by injection hAct
          have hQt : qt1 = qt2 := by injection hMsg
          rw [hPh1] at hPh2; injection hPh2 with _ _ _ hMs
          have hTagEq : opTagFn wIdx = opTagFn rd := by rw [hTag1, hTag2, hMs, hQt]
          exact ⟨wIdx, val, hInpW, hTagEq, rfl⟩
    realTimeMonotone := by
      intro a b hRT
      obtain ⟨rIdxB, hObsB, hLtBA⟩ := hRT
      obtain ⟨rIdxB', piB, Qb, cfgRB, hRespB, hPiB, hSeqRB, hEvRB, hPhB⟩ := hOpTagSpec b
      have hValidB := hSelection.2.1 (ops.get b) (List.get_mem _ _)
      have hRB_eq : rIdxB' = rIdxB := by
        have hV := hValidB.2; rw [hRespB] at hV
        apply hSelection.1.1 rIdxB' rIdxB
        · rw [hV.2]; exact hObsB.1.symm
        · rw [hV.2, hObsB.2]; rfl
      subst hRB_eq
      have hStepLt : stepOfIdx r N rIdxB' < stepOfIdx r N (ops.get a).invocation :=
        stepOfIdx_strictMono r N hLtBA
      obtain ⟨rIdxA, piA, Qa, cfgRA, hRespA, hPiA, hSeqRA, hEvRA, hPhA⟩ := hOpTagSpec a
      have hValidA := hSelection.2.1 (ops.get a) (List.get_mem _ _)
      have hQIB := (abd_mwmr_quorum_invariant hExec (stepOfIdx r N rIdxB')).phaseAck piB
      rw [hPhB] at hQIB
      have hOpA := (abd_mwmr_op_invariant hExec (stepOfIdx r N rIdxA)).phaseOk piA
      rw [hPhA] at hOpA
      have hInter : ∀ (Q2 : Finset (Fin n)), n < 2 * Q2.card → ∃ j : Fin n, j ∈ Qb ∧ j ∈ Q2 := by
        intro Q2 hMaj2
        by_contra hDisj; push Not at hDisj
        have hCard := Finset.card_union_of_disjoint (Finset.disjoint_left.mpr hDisj)
        have hLe : (Qb ∪ Q2).card ≤ n := by have := Finset.card_le_univ (Qb ∪ Q2); simpa using this
        have := hQIB.1; omega
      cases hInpA : (ops.get a).input with
      | write vA =>
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm); subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨_, _, _, Q2, hMaj2, hQ2⟩ := hOpA.1 hOutA
          obtain ⟨j, hj1, hj2⟩ := hInter Q2 hMaj2
          obtain ⟨invKA, sA, hInvLeS, _, ⟨inpA, ⟨cfg0, hEv0⟩, hSeq0⟩, hTagLtA⟩ := hQ2 j hj2
          have hEqKA := invoke_opSeq_unique hExec hWF hEv0 hEvAI (hSeq0.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoJ := abd_mwmr_tag_monotone hExec (le_trans (Nat.le_of_lt hStepLt) hInvLeS) j
          have hLeB : TagLe (opTagFn b) (node (r.stateAt sA) j).tag := tagLe_trans (hQIB.2 j hj1) hMonoJ
          have hSeqLe : (opTagFn b).1 ≤ (node (r.stateAt sA) j).tag.1 := by
            rcases hLeB with (hlt' | ⟨heq', _⟩) | hEqT
            · omega
            · omega
            · rw [hEqT]
          have hLtAB : TagLt (opTagFn b) (opTagFn a) := tagLt_of_seq_lt (by omega)
          exact ⟨Or.inl hLtAB, fun _ _ => hLtAB⟩
        | value valA =>
          obtain ⟨⟨invKR, _, ⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hOpA.2 valA hOutA
          have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqK; rw [hEvRead] at hEvAI; cases hEvAI
      | read =>
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm); subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨_, _, ⟨wv, invK, _, ⟨⟨cfgM, hEvM⟩, hSeqM⟩, _⟩, _⟩ := hOpA.1 hOutA
          have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvAI (hSeqM.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqK; rw [hEvM] at hEvAI; cases hEvAI
        | value valA =>
          obtain ⟨_, Q2, hMaj2, hQ2⟩ := hOpA.2 valA hOutA
          obtain ⟨j, hj1, hj2⟩ := hInter Q2 hMaj2
          obtain ⟨invKA, sA, hInvLeS, _, ⟨inpA, ⟨cfg0, hEv0⟩, hSeq0⟩, hTagLeA⟩ := hQ2 j hj2
          have hEqKA := invoke_opSeq_unique hExec hWF hEv0 hEvAI (hSeq0.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoJ := abd_mwmr_tag_monotone hExec (le_trans (Nat.le_of_lt hStepLt) hInvLeS) j
          have hLeAB : TagLe (opTagFn b) (opTagFn a) := tagLe_trans (tagLe_trans (hQIB.2 j hj1) hMonoJ) hTagLeA
          exact ⟨hLeAB, fun _ hW => by cases hW⟩
  }
  obtain ⟨linearized, _, hLin⟩ := abd_mwmr_tagCertificate_linearizable hCert
  exact ⟨linearized, hLin⟩
```

#### abd_mwmr_op_time_bound

Proves every active MWMR ABD read or write completes in parallel within 3ℓ + 4d_wire + 2d_outbox elapsed time, independent of n.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L4200)

```lean
/-- **MWMR ABD Elapsed Time Bound (`3ℓ + 4d_wire + 2d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every active MWMR read or write
operation at any surviving process `i ∈ Alive` completes within `3 * ell + 4 * d_wire + 2 * d_outbox`
elapsed time. -/
theorem abd_mwmr_op_time_bound {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    {bound : (tasks hn v0).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network hn v0))
    (clock : r.Admissible (tasks hn v0) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (3 * ell + 4 * d_wire + 2 * d_outbox) := by
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t Q =>
    obtain ⟨k1, hge1, hResp, hT1⟩ := timed_ready_responds hExec clock respCap hAlive hi hPh0
    exact ⟨k1, hge1, hResp, by linarith [hT1]⟩
  | writeBroadcast wv t toS ack =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inl rfl)) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, t', Q', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
      exact ⟨k2, le_trans hge1 hge2, hResp, by linarith [hT1, hT2]⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr (Or.inr rfl))) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', Q', hR1⟩
    · cases hC
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
      exact ⟨k2, le_trans hge1 hge2, hResp, by linarith [hT1, hT2]⟩
  | writeQuery wv toS rep ms =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inl rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, wv1, t1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
        (Or.inr (Or.inl rfl)) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨_, t2, Q2, hR2⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
      · cases hC
      · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, by linarith [hT1, hT2, hT3]⟩
      · cases hC
      · cases hC
    · cases hC
    · cases hC
    · cases hC
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr (Or.inl rfl))) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
        (Or.inr (Or.inr (Or.inr rfl))) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, Q2, hR2⟩
      · cases hC
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, by linarith [hT1, hT2, hT3]⟩
    · cases hC
```

#### abd_mwmr_ready_value_unique_and_propagates

Proves every ready MWMR value matches the canonical tag-to-value map and propagates to a witness in every subsequent strict majority.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L1377)

```lean
/-- **MWMR Value-Uniqueness & Quorum-Witness Export**:
Whenever a read reaches `.ready (.value v) opTag Q1` at step `k`:
1. `v` equals the unique canonical value `execMWValOfTag v0 r opTag` of `opTag`;
2. At every later step `k' ≥ k` and for every strict majority `Q2`, there exists a witnessing
   replica `j ∈ Q2` with `TagLe opTag (node (r.stateAt k') j).tag` AND whenever
   `(node (r.stateAt k') j).tag = opTag`, `(node (r.stateAt k') j).val = v`! -/
theorem abd_mwmr_ready_value_unique_and_propagates {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k k' : Nat} (hle : k ≤ k') {i : Fin n} {v : Val} {opTag : Tag n} {Q1 Q2 : Finset (Fin n)}
    (hReady : (node (r.stateAt k) i).phase = .ready (.value v) opTag Q1)
    (hMaj2 : n < 2 * Q2.card) :
    v = execMWValOfTag v0 r opTag ∧
    ∃ j ∈ Q2, TagLe opTag (node (r.stateAt k') j).tag ∧
      ((node (r.stateAt k') j).tag = opTag → (node (r.stateAt k') j).val = v) := by
  have hMapK := (abd_mwmr_global_valMap hExec k).phaseOk i
  rw [hReady] at hMapK
  have hvEq : v = execMWValOfTag v0 r opTag := (hMapK v rfl).1
  obtain ⟨j, hjQ2, hLeTag⟩ := abd_mwmr_quorum_propagation hExec hle hReady hMaj2
  have hMapK' := (abd_mwmr_global_valMap hExec k').replicaOk j
  refine ⟨hvEq, j, hjQ2, hLeTag, fun hTagEq => ?_⟩
  rw [hMapK'.1, hTagEq, ← hvEq]
```

#### abd_mwmr_sends_bound

Proves every MWMR ABD read or write sends at most 4n messages across its query and write/write-back phases.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMR.lean#L936)

```lean
/-- **§17.1.3 MWMR Message Complexity (`≤ 4n` messages per operation)**:
Unconditionally, `sendCount r N ≤ 4 * n * invokeCount r N`. -/
theorem abd_mwmr_sends_bound {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0)) (N : Nat) :
    sendCount r N ≤ 4 * n * invokeCount r N := by
  have hPot : ∀ k, sendCount r k + totalCredit (r.stateAt k) ≤ 4 * n * invokeCount r k := by
    intro k
    induction k with
    | zero =>
      have hInit := hExec.1
      have hNode0 : ∀ i, node (r.stateAt 0) i = initState hn v0 := fun i => hInit (.inl i)
      have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
      simp [sendCount, invokeCount, totalCredit, phaseCredit, wireCredit, hNode0, hWire0, initState]
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none => simpa [sendCount, invokeCount, Path.stateAt, hEv] using ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, invokeCount, Path.stateAt, hEv]
        have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
            node cfg' j = node (r.stateAt k) j := fun j hAbs => by
          have hJ := hStep.2 (.inl j)
          simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
          exact hJ
        have hWireSame : ∀ e, (family (endpoints hn v0) (.inr e)).role a = .absent →
            wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
          have hE := hStep.2 (.inr e)
          simp only [Participates, hAbs, ↓reduceIte] at hE
          exact hE
        cases a with
        | invoke j inp =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hOutAll : ∀ i dst, (node cfg' i).outbox dst = (node (r.stateAt k) i).outbox dst := fun i dst => by
            by_cases hij : i = j
            · subst hij
              cases hSt : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;>
                (simp only [hSt, hPh] at hU; rw [hU])
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) j
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne])])
          have hWireEq : ∑ e : Fin n × Fin n, wireCredit (wire cfg' e) =
              ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
            Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
          have hOutEq : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
              ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun dst _ => by rw [hOutAll i dst]))
          have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 4 * n := by
            cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;> cases inp <;>
              (simp only [hSt, hPh] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit]; try omega)
          simp only [totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
        | respond j out =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, _, _, hPh, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU, hPh]; rfl
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | stop j =>
          have hJStep : (nodeAutomaton hn v0 j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | internal _ e => exact Empty.elim e
        | send e m =>
          have hSrcStep : (nodeAutomaton hn v0 e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, hM⟩ := hSrcStep
          have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire cfg' e) = wireCredit (wire (r.stateAt k) e) + wireMsgCredit m := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases m with
          | query _ =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨_, toSend, _, _, hPh, _, hMem, hU⟩ | ⟨toSend, _, _, _, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeMsg _ _ _ =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨toSend, _, hPh, _, hMem, hU⟩ | ⟨toSend, _, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | queryResp _ _ _ | writeAck _ _ =>
            obtain ⟨rest, hOutE2, hU⟩ := hM
            have hPhD : phaseCredit (node cfg' e.1).phase = phaseCredit (node (r.stateAt k) e.1).phase := by rw [hU]
            have hInner := sum_update_single
              (fun dst => ((node (r.stateAt k) e.1).outbox dst).length)
              (fun dst => ((node cfg' e.1).outbox dst).length) e.2
              (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
            have hE2D : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
              rw [hU]; simp [Function.update_self, hOutE2]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
        | receive e m =>
          have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
            simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hDstStep : (nodeAutomaton hn v0 e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
            have hJ := hStep.2 (.inl e.2)
            have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : MWAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hDstStep
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire (r.stateAt k) e) = wireMsgCredit m + wireCredit (wire cfg' e) := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases hSt : (node (r.stateAt k) e.2).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ =>
              have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
              have hInner := sum_update_single
                (fun dst => ((node (r.stateAt k) e.2).outbox dst).length)
                (fun dst => ((node cfg' e.2).outbox dst).length) e.1
                (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
              have hE1D : ((node cfg' e.2).outbox e.1).length = ((node (r.stateAt k) e.2).outbox e.1).length + 1 := by
                rw [hU]; simp [Function.update_self]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | queryResp opId _ _ =>
              have hBoth : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase ∧
                  (node cfg' e.2).outbox = (node (r.stateAt k) e.2).outbox := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i wv toSend replied maxSeq
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i toSend replied bestVal bestTag
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq
                  · simp only [hEq, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
              have hPhD := hBoth.1
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hBoth.2]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | writeAck opId wt =>
              have hBoth : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase ∧
                  (node cfg' e.2).outbox = (node (r.stateAt k) e.2).outbox := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i wv wt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = wt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rename_i bv bt_ph toSend acked
                  by_cases hEq : opId = (node (r.stateAt k) e.2).opSeq ∧ wt = bt_ph
                  · simp only [hEq] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                    · simp only [hMaj, ↓reduceIte] at hU; rw [hU]; exact ⟨by simp [phaseCredit], rfl⟩
                  · simp only [hEq] at hU; rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
                · rw [hU, hPh]; exact ⟨le_rfl, rfl⟩
              have hPhD := hBoth.1
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hBoth.2]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          · simp only [hSt, ↓reduceIte] at hU
            have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
            have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hU]
            simp only [totalCredit, Nat.add_zero] at ih ⊢; omega
  exact Nat.le_trans (Nat.le_add_right _ _) (hPot N)
```

#### mintsMWMRTag_unique

Proves every lexicographic (seq, pid) tag minted by an MWMR ABD write is globally unique across the entire execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDMWMREndToEnd.lean#L951)

```lean
/-- **Global MWMR Write-Tag Uniqueness**: every lexicographic tag `t : Tag n` is minted by at most
one step in an execution of `ABDMWMR.network hn v0` (distinct writers have distinct `pid = t.2`;
two writes by the same writer `i` are separated by `.ready .ack t Q1`, so `abd_mwmr_quorum_propagation`
forces the later write's sequence number to be strictly greater than `t.1`). -/
theorem mintsMWMRTag_unique {n : Nat} {Val : Type} {hn : 0 < n} {v0 : Val}
    {r : Path (MWConfig n Val) (MWAct n Val)}
    (hExec : r.IsExecution (network hn v0))
    {k1 k2 : Nat} {i1 i2 : Fin n} {v1 v2 : Val} {t : Tag n}
    (h1 : MintsMWMRTag r k1 i1 v1 t) (h2 : MintsMWMRTag r k2 i2 v2 t) :
    k1 = k2 ∧ i1 = i2 ∧ v1 = v2 := by
  have hPid1 : t.2 = i1 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := h1; rw [hT]
  have hPid2 : t.2 = i2 := by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hT⟩ := h2; rw [hT]
  have hiEq : i1 = i2 := hPid1.symm.trans hPid2
  subst hiEq
  have hNoLt : ∀ {a b : Nat} {va vb : Val},
      MintsMWMRTag r a i1 va t → MintsMWMRTag r b i1 vb t → a < b → False := by
    intro a b va vb hA hB hlt
    obtain ⟨eA, opIdA, qvA, qtA, cfgA, toSA, repA, msA, hEvA, hDstA, hStopA, hPhA, hEqIdA, hMajA, hTA⟩ := hA
    obtain ⟨eB, opIdB, qvB, qtB, cfgB, toSB, repB, msB, hEvB, hDstB, hStopB, hPhB, hEqIdB, hMajB, hTB⟩ := hB
    -- At `a + 1`, `i1` is in `.writeBroadcast va t Finset.univ ∅`
    have hWB : (node (r.stateAt (a + 1)) i1).phase = .writeBroadcast va t Finset.univ ∅ := by
      simp only [Path.stateAt, hEvA]
      rcases node_step_of_exec hExec hEvA i1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstA] at hAbs
      · obtain ⟨_, hU⟩ := hSt
        simp only [hStopA, Bool.false_eq_true, ↓reduceIte, hPhA, hEqIdA, hMajA] at hU
        rw [hU, hTA]
    have hBetween := wb_until_ready_respond hExec hWB b (Nat.succ_le_of_lt hlt)
    rcases hBetween with ⟨_, ⟨_, _, hW⟩ | ⟨_, hR⟩⟩ | ⟨kR, hkRlt, hkRge, Q1, hReady, hInc⟩
    · rw [hPhB] at hW; cases hW
    · rw [hPhB] at hR; cases hR
    · -- At `b + 1`, `i1` is in `.writeBroadcast vb t`, so `abd_mwmr_op_invariant` gives fresh majority `Q2` with `tag.1 < t.1`
      have hWBB : (node (r.stateAt (b + 1)) i1).phase = .writeBroadcast vb t Finset.univ ∅ := by
        simp only [Path.stateAt, hEvB]
        rcases node_step_of_exec hExec hEvB i1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
        · simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDstB] at hAbs
        · obtain ⟨_, hU⟩ := hSt
          simp only [hStopB, Bool.false_eq_true, ↓reduceIte, hPhB, hEqIdB, hMajB] at hU
          rw [hU, hTB]
      have hSeqB1 : (node (r.stateAt (b + 1)) i1).opSeq = (node (r.stateAt b) i1).opSeq := by
        rcases opSeq_step hExec b i1 with hEq | ⟨_, _, _, _, hEvR, _, _, _⟩
        · exact hEq
        · rw [hEvB] at hEvR; cases hEvR
      have hOpB := (abd_mwmr_op_invariant hExec (b + 1)).phaseOk i1
      rw [hWBB] at hOpB
      obtain ⟨_, _, _, _, Q2, hMaj2, hQ2⟩ := hOpB
      -- Every `j ∈ Q2` was sampled at some `s ≥ invK`, where `opSeq invK = opSeq b ≥ opSeq (kR + 1) > opSeq kR`, so `kR < invK ≤ s`!
      have hSeqGt : (node (r.stateAt kR) i1).opSeq < (node (r.stateAt b) i1).opSeq := by
        have hM := opSeq_mono hExec (Nat.succ_le_of_lt hkRlt) i1
        rw [Nat.succ_eq_add_one] at hM; omega
      -- Use `abd_mwmr_quorum_propagation` at `kR` for `Q2`? Wait: each `j ∈ Q2` has its own `s_j > kR`!
      -- Even better: `abd_mwmr_quorum_invariant` at `kR` gives `n < 2 * Q1.card ∧ ∀ j ∈ Q1, TagLe t (node (r.stateAt kR) j).tag`,
      -- so intersect `Q1` and `Q2` via `majority_inter_nonempty`!
      have hQI := (abd_mwmr_quorum_invariant hExec kR).phaseAck i1
      rw [hReady] at hQI
      have hInter : ∃ j : Fin n, j ∈ Q1 ∧ j ∈ Q2 := by
        by_contra hDisj
        push Not at hDisj
        have hDisj' : Disjoint Q1 Q2 := Finset.disjoint_left.mpr hDisj
        have hCard := Finset.card_union_of_disjoint hDisj'
        have hLe : (Q1 ∪ Q2).card ≤ n := by
          have := Finset.card_le_univ (Q1 ∪ Q2); simpa using this
        omega
      obtain ⟨j, hj1, hj2⟩ := hInter
      obtain ⟨invK, s, hInvLeS, _, ⟨inp, _, hSeqInv⟩, hTagLt⟩ := hQ2 j hj2
      have hkRLtInv : kR < invK := by
        by_contra hGe
        have hM := opSeq_mono hExec (Nat.le_of_not_lt hGe) i1
        omega
      have hMonoJ := abd_mwmr_tag_monotone hExec (Nat.le_of_lt (lt_of_lt_of_le hkRLtInv hInvLeS)) j
      have hLeT : TagLe t (node (r.stateAt s) j).tag := tagLe_trans (hQI.2 j hj1) hMonoJ
      have hSeqLe : t.1 ≤ (node (r.stateAt s) j).tag.1 := by
        rcases hLeT with (hlt' | ⟨heq', _⟩) | rfl <;> omega
      omega
  have hkEq : k1 = k2 := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hNoLt h1 h2 hlt
    · exact hNoLt h2 h1 hgt
  subst hkEq
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPh1, _, _, _⟩ := h1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hPh2, _, _, _⟩ := h2
  rw [hPh1] at hPh2
  injection hPh2 with hv _ _ _
  exact ⟨rfl, rfl, hv⟩
```

#### abd_swmr_eventually_responds

Proves that under weak fairness and any surviving strict majority Alive (n < 2 · |Alive|), every active SWMR ABD operation at i ∈ Alive eventually responds.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L3724)

```lean
/-- **SWMR ABD Wait-Free Fault-Tolerant Liveness (`f < n / 2` crash-stop failures)**:
Under weak fairness (`IsFairExecution (tasks v0 writer)`) and any surviving strict majority
`Alive` (`n < 2 * Alive.card`), every active (non-idle) operation at any surviving process
`i ∈ Alive` eventually responds! -/
theorem abd_swmr_eventually_responds {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (fair : r.IsFairExecution (tasks v0 writer))
    {Alive : Finset (Fin n)}
    (hMaj : n < 2 * Alive.card)
    (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n}
    (hi : i ∈ Alive)
    (hActive : (node (r.stateAt k0) i).phase ≠ .idle) :
    ∃ k ≥ k0, ∃ out cfg', r.events.get? k = some (.respond i out, cfg') := by
  have hFromReady : ∀ k1 out t, k0 ≤ k1 → (node (r.stateAt k1) i).phase = .ready out t →
      ∃ k ≥ k1, ∃ out' cfg', r.events.get? k = some (.respond i out', cfg') := by
    intro k1 out t _ hPh1
    have hAdv := fair_stage_advance fair ⟨.inl i, .inr (.inr ())⟩
      (fun k => (node (r.stateAt k) i).phase = .ready out t)
      (fun k => ∃ k' < k, k1 ≤ k' ∧ ∃ out' cfg', r.events.get? k' = some (.respond i out', cfg'))
      hPh1
      (by
        intro k hk1 hPh
        cases hEv : r.events.get? k with
        | none => left; simpa [Path.stateAt, hEv] using hPh
        | some pair =>
          rcases pair with ⟨a, cfg'⟩
          rcases node_step_of_exec fair.1 hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
          · left; simp only [Path.stateAt, hEv]; rw [hEq]; exact hPh
          · cases a with
            | invoke u inp =>
              obtain ⟨rfl, hU⟩ := hSt
              simp only [hAlive u hi k, hPh] at hU
              left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | respond u out' =>
              obtain ⟨rfl, _, _, _, _⟩ := hSt
              right; exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
            | stop _ => obtain ⟨_, hU⟩ := hSt; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | internal _ e => exact Empty.elim e
            | send _ m =>
              obtain ⟨_, _, hM⟩ := hSt
              cases m with
              | query _ => obtain ⟨_, _, _, _, hPh', _, _, _⟩ := hM; rw [hPh] at hPh'; cases hPh'
              | writeMsg _ _ _ => rcases hM with ⟨_, _, hPh', _, _, _⟩ | ⟨_, _, hPh', _, _, _⟩ <;> (rw [hPh] at hPh'; cases hPh')
              | queryResp _ _ _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | writeAck _ => obtain ⟨_, _, hU⟩ := hM; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
            | receive _ m =>
              obtain ⟨_, hU⟩ := hSt
              simp only [hAlive i hi k, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ => left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh
              | queryResp _ _ _ | writeAck _ =>
                simp only [hPh] at hU; left; simp only [Path.stateAt, hEv]; rw [hU]; exact hPh)
      (by intro k _ hPh; exact respond_enabled_of_ready (r.stateAt k) i out t (hAlive i hi k) hPh)
      (by
        intro k hk1 a cfg' _ hEv hMem
        cases a with
        | respond u out' =>
          have hu : u = i := hMem; subst hu
          exact ⟨k, Nat.lt_succ_self k, hk1, out', cfg', hEv⟩
        | _ => cases hMem)
    obtain ⟨_, _, k', _, hk1, out', cfg', hEv⟩ := hAdv
    exact ⟨k', hk1, out', cfg', hEv⟩
  cases hPh0 : (node (r.stateAt k0) i).phase with
  | idle => exact absurd hPh0 hActive
  | ready out t => exact hFromReady k0 out t le_rfl hPh0
  | writing v t toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inl rfl)
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨_, t', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 .ack t' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
    · cases hC
    · cases hC
  | readWriteBack bv bt toS ack =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr rfl))
      (Alive \ ack).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv', bt', hR1⟩
    · cases hC
    · cases hC
    · obtain ⟨k2, hge2, out', cfg', hEv⟩ := hFromReady k1 (.value bv') bt' hge1 hR1
      exact ⟨k2, le_trans hge1 hge2, out', cfg', hEv⟩
  | readQuery toS rep bv bt =>
    obtain ⟨k1, hge1, hEx1⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inl rfl))
      (Alive \ rep).card k0 (by rw [hPh0]; exact le_rfl) (by rw [hPh0]; rfl)
    rcases hEx1 with ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
    · cases hC
    · obtain ⟨k2, hge2, hEx2⟩ := fair_comm_phase_exits fair hMaj hAlive hi (Or.inr (Or.inr rfl))
        (Alive \ ack1).card k1 (by rw [hWB1]; exact le_rfl) (by rw [hWB1]; rfl)
      rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, hR2⟩
      · cases hC
      · cases hC
      · obtain ⟨k3, hge3, out', cfg', hEv⟩ := hFromReady k2 (.value bv2) bt2 (le_trans hge1 hge2) hR2
        exact ⟨k3, le_trans hge1 (le_trans hge2 hge3), out', cfg', hEv⟩
    · cases hC
```

#### abd_swmr_global_tagMap

Constructs a single whole-path execValOfTag function agreeing with every replica, client phase, outbox, and wire message at every step.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L269)

```lean
/-- **Whole-Path SWMR Tag-Value Map Theorem**:
A SINGLE execution-wide function `valOfTag : Nat → Val` (`execValOfTag v0 writer r`) satisfies
`TagMapInv v0 writer (r.stateAt k) valOfTag` at EVERY step `k` of `r` (including all replicas,
client phases, outboxes, and in-transit wire messages). -/
theorem abd_swmr_global_tagMap {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) :
    ∀ k : Nat, TagMapInv v0 writer (r.stateAt k) (execValOfTag v0 writer r) := by
  intro k
  induction k with
  | zero =>
    have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hExec.1 (.inl i)
    have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hExec.1 (.inr e)
    refine ⟨execValOfTag_zero r, ?_, ?_, ?_, ?_⟩
    · intro i; rw [hNode0 i, hNode0 writer]; simp [initState, execValOfTag_zero]
    · intro i; rw [hNode0 i]; simp [initState]
    · intro i j m hm; rw [hNode0 i] at hm; simp [initState] at hm
    · intro e m hm; rw [hWire0 e] at hm; cases hm
  | succ k ih =>
    cases hEv : r.events.get? k with
    | none => simpa [Path.stateAt, hEv] using ih
    | some pair =>
      rcases pair with ⟨a, cfg'⟩
      simp only [Path.stateAt, hEv]
      have hWMono : (node (r.stateAt k) writer).tag ≤ (node cfg' writer).tag := by
        have hm := abd_swmr_tag_monotone hExec (Nat.le_succ k) writer
        simpa [Path.stateAt, hEv] using hm
      refine ⟨execValOfTag_zero r, ?_, ?_, ?_, ?_⟩
      · -- replicaOk
        intro i
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            all_goals try (rw [hU]; exact ⟨le_trans (ih.replicaOk j).1 hWMono, (ih.replicaOk j).2⟩)
            · by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU
                have hM : MintsSWMRTag j r k _ ((node (r.stateAt k) j).tag + 1) :=
                  ⟨cfg', hEv, hStop, hPh, rfl⟩
                rw [hU]; dsimp only
                exact ⟨le_rfl, (execValOfTag_of_mints hExec hM).symm⟩
              · simp only [hw, ↓reduceIte] at hU
                rw [hU]; exact ⟨le_trans (ih.replicaOk j).1 hWMono, (ih.replicaOk j).2⟩
          | respond _ _ =>
            obtain ⟨_, _, _, _, hU⟩ := hSt
            rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | stop _ =>
            obtain ⟨_, hU⟩ := hSt
            rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | internal _ e => exact Empty.elim e
          | send _ m =>
            obtain ⟨_, _, hM⟩ := hSt
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;>
                (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩)
            | queryResp _ _ _ =>
              obtain ⟨_, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
            | writeAck _ =>
              obtain ⟨_, _, hU⟩ := hM
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
          | receive e m =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ =>
                rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
              | writeMsg opId v t =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMem : SWMRMsg.writeMsg opId v t ∈ wire (r.stateAt k) e := by
                  rw [hWire]; exact List.mem_cons_self
                have hMsgOk := ih.wireOk e _ hMem
                rw [hU]; dsimp only
                by_cases hlt : (node (r.stateAt k) i).tag < t
                · simp only [hlt, ↓reduceIte]
                  exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                · simp only [hlt, ↓reduceIte]
                  exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals first
                  | (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩)
                  | (split_ifs at hU <;> (rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩))
            · simp only [hStop, ↓reduceIte] at hU
              rw [hU]; exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
      · -- phaseOk
        intro i
        have hKeep : (node cfg' i).phase = (node (r.stateAt k) i).phase →
            (i = writer → (node cfg' writer).tag = (node (r.stateAt k) writer).tag) →
            match (node cfg' i).phase with
            | .idle => True
            | .writing v t _ _ => i = writer ∧ 0 < t ∧ t = (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .readQuery _ _ bv bt => bt ≤ (node cfg' writer).tag ∧ bv = execValOfTag v0 writer r bt
            | .readWriteBack bv bt _ _ => bt ≤ (node cfg' writer).tag ∧ bv = execValOfTag v0 writer r bt
            | .ready out t =>
              t ≤ (node cfg' writer).tag ∧
              (out = .ack → i = writer ∧ 0 < t) ∧
              (∀ v, out = .value v → v = execValOfTag v0 writer r t) := by
          intro hPEq hWEq
          have hP := ih.phaseOk i
          rw [hPEq]
          cases hPh : (node (r.stateAt k) i).phase <;> rw [hPh] at hP
          · trivial
          · exact ⟨hP.1, hP.2.1, hP.2.2.1.trans (hWEq hP.1).symm, hP.2.2.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2⟩
          · exact ⟨le_trans hP.1 hWMono, hP.2.1, hP.2.2⟩
        have hWNoInc : ∀ (hNotInv : ∀ v, a ≠ .invoke writer (.write v)),
            (node cfg' writer).tag = (node (r.stateAt k) writer).tag := by
          intro hNotInv
          rcases writer_tag_step hExec k with hEq | ⟨v, ⟨cfg2, hEv2, _, _, _⟩, _⟩
          · simpa [Path.stateAt, hEv] using hEq
          · rw [hEv] at hEv2
            have hA := congrArg Prod.fst (Option.some.inj hEv2)
            exact absurd hA (hNotInv v)
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · apply hKeep (by rw [hEq])
          intro hi; subst hi; rw [hEq]
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · -- read from idle
              rw [hU]; dsimp only
              exact ⟨Nat.zero_le _, (execValOfTag_zero r).symm⟩
            · -- write from idle
              by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU
                have hM : MintsSWMRTag j r k _ ((node (r.stateAt k) j).tag + 1) :=
                  ⟨cfg', hEv, hStop, hPh, rfl⟩
                rw [hU]; dsimp only
                exact ⟨rfl, Nat.succ_pos _, rfl, (execValOfTag_of_mints hExec hM).symm⟩
              · simp only [hw, ↓reduceIte] at hU
                apply hKeep (by rw [hU]); intro h; exact absurd h hw
            all_goals (apply hKeep (by rw [hU]); intro hj; subst hj; rw [hU])
          | respond j out =>
            obtain ⟨rfl, _, _, _, hU⟩ := hSt
            rw [hU]; trivial
          | stop j =>
            obtain ⟨rfl, hU⟩ := hSt
            apply hKeep (by rw [hU]); intro hj; subst hj; rw [hU]
          | internal _ e => exact Empty.elim e
          | send e m =>
            obtain ⟨_, _, hM⟩ := hSt
            have hW := hWNoInc (fun _ h => by cases h)
            cases m with
            | query _ =>
              obtain ⟨_, _, _, _, hPh, _, _, hU⟩ := hM
              have hP := ih.phaseOk i; rw [hPh] at hP
              rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, hPh, _, _, hU⟩ | ⟨_, _, hPh, _, _, hU⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                rw [hU]; exact ⟨hP.1, hP.2.1, hP.2.2.1.trans hW.symm, hP.2.2.2⟩
              · have hP := ih.phaseOk i; rw [hPh] at hP
                rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
            | queryResp _ _ _ =>
              obtain ⟨_, _, hU⟩ := hM
              apply hKeep (by rw [hU]); intro _; exact hW
            | writeAck _ =>
              obtain ⟨_, _, hU⟩ := hM
              apply hKeep (by rw [hU]); intro _; exact hW
          | receive e m =>
            obtain ⟨_, hU⟩ := hSt
            have hW := hWNoInc (fun _ h => by cases h)
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases m with
              | query _ | writeMsg _ _ _ =>
                apply hKeep (by rw [hU]); intro _; exact hW
              | queryResp opId v t =>
                have hWire := wire_recv_of_exec hExec hEv
                have hMem : SWMRMsg.queryResp opId v t ∈ wire (r.stateAt k) e := by
                  rw [hWire]; exact List.mem_cons_self
                have hMsgOk := ih.wireOk e _ hMem
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try (apply hKeep (by rw [hU]); intro _; exact hW)
                · rename_i toSend replied bv bt
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 replied).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      by_cases hlt : bt < t
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      by_cases hlt : bt < t
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hMsgOk.1 hWMono, hMsgOk.2⟩
                      · simp only [hlt, ↓reduceIte]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
              | writeAck opId =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals try (apply hKeep (by rw [hU]); intro _; exact hW)
                · rename_i v t toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      refine ⟨hP.2.2.1 ▸ hWMono, fun _ => ⟨hP.1, hP.2.1⟩, fun _ h => by cases h⟩
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; exact ⟨hP.1, hP.2.1, hP.2.2.1.trans hW.symm, hP.2.2.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
                · rename_i bv bt toSend acked
                  have hP := ih.phaseOk i; rw [hPh] at hP
                  by_cases hEqId : opId = (node (r.stateAt k) i).opSeq
                  · simp only [hEqId, ↓reduceIte] at hU
                    by_cases hMaj : n < 2 * (insert e.1 acked).card
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; dsimp only
                      refine ⟨le_trans hP.1 hWMono, ?_, ?_⟩
                      · intro h; cases h
                      · intro v hv; cases hv; exact hP.2
                    · simp only [hMaj, ↓reduceIte] at hU
                      rw [hU]; exact ⟨le_trans hP.1 hWMono, hP.2⟩
                  · simp only [hEqId, ↓reduceIte] at hU
                    apply hKeep (by rw [hU]); intro _; exact hW
            · simp only [hStop, ↓reduceIte] at hU
              apply hKeep (by rw [hU]); intro _; exact hW
      · -- outboxOk
        intro i dst m hm
        have hOld : ∀ m ∈ (node (r.stateAt k) i).outbox dst,
            match m with
            | .queryResp _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .writeMsg _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | _ => True := by
          intro m' hm'
          have hO := ih.outboxOk i dst m' hm'
          cases m' with
          | queryResp _ _ _ => exact ⟨le_trans hO.1 hWMono, hO.2⟩
          | writeMsg _ _ _ => exact ⟨le_trans hO.1 hWMono, hO.2⟩
          | _ => trivial
        rcases node_step_of_exec hExec hEv i with ⟨_, hEq⟩ | ⟨_, hSt⟩
        · rw [hEq] at hm; exact hOld m hm
        · cases a with
          | invoke j inp =>
            obtain ⟨rfl, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) j).stopped <;>
              cases hPh : (node (r.stateAt k) j).phase <;>
              cases inp <;> simp only [hStop, hPh] at hU
            · rw [hU] at hm; exact hOld m hm
            · by_cases hw : j = writer
              · subst hw; simp only [↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
              · simp only [hw, ↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
            all_goals (rw [hU] at hm; exact hOld m hm)
          | respond _ _ => obtain ⟨_, _, _, _, hU⟩ := hSt; rw [hU] at hm; exact hOld m hm
          | stop _ => obtain ⟨_, hU⟩ := hSt; rw [hU] at hm; exact hOld m hm
          | internal _ e => exact Empty.elim e
          | send e ms =>
            obtain ⟨_, _, hM⟩ := hSt
            cases ms with
            | query _ => obtain ⟨_, _, _, _, _, _, _, hU⟩ := hM; rw [hU] at hm; exact hOld m hm
            | writeMsg _ _ _ =>
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> (rw [hU] at hm; exact hOld m hm)
            | queryResp _ _ _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm; dsimp only at hm
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm)
              · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
            | writeAck _ =>
              obtain ⟨rest, hOB, hU⟩ := hM
              rw [hU] at hm; dsimp only at hm
              by_cases hd : dst = e.2
              · subst hd; simp only [Function.update_self] at hm
                exact hOld m (by rw [hOB]; exact List.mem_cons_of_mem _ hm)
              · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
          | receive e mr =>
            obtain ⟨_, hU⟩ := hSt
            cases hStop : (node (r.stateAt k) i).stopped
            · simp only [hStop, Bool.false_eq_true, ↓reduceIte] at hU
              cases mr with
              | query opId =>
                rw [hU] at hm; dsimp only at hm
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hmOld | rfl
                  · exact hOld m hmOld
                  · exact ⟨le_trans (ih.replicaOk i).1 hWMono, (ih.replicaOk i).2⟩
                · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
              | writeMsg opId _ _ =>
                rw [hU] at hm; dsimp only at hm
                by_cases hd : dst = e.1
                · subst hd; simp only [Function.update_self, List.mem_append, List.mem_singleton] at hm
                  rcases hm with hmOld | rfl
                  · exact hOld m hmOld
                  · trivial
                · simp only [Function.update_of_ne hd] at hm; exact hOld m hm
              | queryResp _ _ _ | writeAck _ =>
                cases hPh : (node (r.stateAt k) i).phase <;> simp only [hPh] at hU
                all_goals first
                  | (rw [hU] at hm; exact hOld m hm)
                  | (split_ifs at hU <;> (rw [hU] at hm; exact hOld m hm))
            · simp only [hStop, ↓reduceIte] at hU; rw [hU] at hm; exact hOld m hm
      · -- wireOk
        intro e m hm
        have hOld : ∀ m ∈ wire (r.stateAt k) e,
            match m with
            | .queryResp _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | .writeMsg _ v t => t ≤ (node cfg' writer).tag ∧ v = execValOfTag v0 writer r t
            | _ => True := by
          intro m' hm'
          have hW := ih.wireOk e m' hm'
          cases m' with
          | queryResp _ _ _ => exact ⟨le_trans hW.1 hWMono, hW.2⟩
          | writeMsg _ _ _ => exact ⟨le_trans hW.1 hWMono, hW.2⟩
          | _ => trivial
        cases a with
        | send e' ms =>
          by_cases he : e' = e
          · subst he
            have hW := wire_send_of_exec hExec hEv
            rw [hW, List.mem_append, List.mem_singleton] at hm
            rcases hm with hmOld | rfl
            · exact hOld m hmOld
            · rcases node_step_of_exec hExec hEv e'.1 with ⟨hAbs, _⟩ | ⟨_, hSt⟩
              · simp [PointToPoint.role, PointToPoint.control, completeTopo] at hAbs
              · obtain ⟨_, _, hM⟩ := hSt
                cases m with
                | query _ => trivial
                | writeAck _ => trivial
                | writeMsg _ v t =>
                  rcases hM with ⟨_, _, hPh, _, _, _⟩ | ⟨_, _, hPh, _, _, _⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    exact ⟨hP.2.2.1 ▸ hWMono, hP.2.2.2⟩
                  · have hP := ih.phaseOk e'.1; rw [hPh] at hP
                    exact ⟨le_trans hP.1 hWMono, hP.2⟩
                | queryResp opId v t =>
                  obtain ⟨rest, hOB, _⟩ := hM
                  have hO := ih.outboxOk e'.1 e'.2 (.queryResp opId v t) (by rw [hOB]; exact List.mem_cons_self)
                  exact ⟨le_trans hO.1 hWMono, hO.2⟩
          · have hW := wire_unchanged_of_exec hExec hEv (fun _ h => he (by injection h)) (fun _ h => by cases h)
            rw [hW] at hm; exact hOld m hm
        | receive e' mr =>
          by_cases he : e' = e
          · subst he
            have hW := wire_recv_of_exec hExec hEv
            exact hOld m (by rw [hW]; exact List.mem_cons_of_mem _ hm)
          · have hW := wire_unchanged_of_exec hExec hEv (fun _ h => by cases h) (fun _ h => he (by injection h))
            rw [hW] at hm; exact hOld m hm
        | _ =>
          have hW := wire_unchanged_of_exec hExec hEv (e := e) (fun _ h => by cases h) (fun _ h => by cases h)
          rw [hW] at hm; exact hOld m hm
```

#### abd_swmr_linearizable

Extracts an ABDTagCertificate directly from any completed well-formed prefix of ABDSWMR.network and yields an unconditional atomic register linearization.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L1622)

```lean
/-- Every completed operation in a well-formed prefix `prefixHistory r N` admits an `ABDTagCertificate`,
yielding **End-to-End Unconditional SWMR ABD Atomicity / Linearizability**! -/
theorem abd_swmr_linearizable {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer))
    (hWF : SWMRWellFormedClient writer r)
    (N : Nat)
    (hSel : ∃ ops : List (Chosen (prefixHistory r N)),
      Selection (prefixHistory r N) ops ∧ AllCompleted (prefixHistory r N)) :
    ∃ ops : List (Chosen (prefixHistory r N)),
      Linearization registerStep v0 (prefixHistory r N) ops := by
  classical
  obtain ⟨ops, hSelection, hComp⟩ := hSel
  -- For every operation `a ∈ ops`, extract its unique completed response index `respIdx`,
  -- its step index `respK = stepOfIdx r N respIdx`, and its tag `opTag` from `.ready out opTag`.
  have hRespStep : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (opTag : Nat) (cfgR : ABDConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output opTag := by
    intro idx
    have hValid := hSelection.2.1 (ops.get idx) (List.get_mem _ _)
    have hInvEv := hValid.1
    obtain ⟨rIdx, hObs⟩ := hComp (ops.get idx).invocation (by rw [hInvEv]; rfl)
    -- Match `ops.get idx`'s response with `rIdx`
    cases hResp : (ops.get idx).response with
    | none =>
      have hNone := hValid.2
      rw [hResp] at hNone
      rw [hInvEv] at hObs
      exact absurd hObs (hNone rIdx)
    | some rIdx' =>
      have hValidR := hValid.2
      rw [hResp] at hValidR
      obtain ⟨pi, cfgR, hPi, hSeqR, hEvR⟩ := (histEvent_at_stepOfIdx r N rIdx').2 _ _ hValidR.2
      rcases node_step_of_exec hExec hEvR pi with ⟨hAbs, _⟩ | ⟨_, hSt⟩
      · simp [PointToPoint.role, PointToPoint.control] at hAbs
      · obtain ⟨_, _, opTag, hPh, _⟩ := hSt
        exact ⟨rIdx', pi, opTag, cfgR, rfl, hPi, hSeqR, hEvR, hPh⟩
  let opTagFn : Fin ops.length → Nat := fun idx =>
    Classical.choose (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
  have hOpTagSpec : ∀ idx : Fin ops.length,
      ∃ (rIdx : Fin (prefixHistory r N).length) (pi : Fin n) (cfgR : ABDConfig n Val),
        (ops.get idx).response = some rIdx ∧
        pi.val = (ops.get idx).key.process ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).opSeq = (ops.get idx).key.id ∧
        r.events.get? (stepOfIdx r N rIdx) = some (.respond pi (ops.get idx).output, cfgR) ∧
        (node (r.stateAt (stepOfIdx r N rIdx)) pi).phase = .ready (ops.get idx).output (opTagFn idx) := by
    intro idx
    let rIdx := Classical.choose (hRespStep idx)
    let pi := Classical.choose (Classical.choose_spec (hRespStep idx))
    have hSpec := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hRespStep idx)))
    obtain ⟨cfgR, h1, h2, h3, h4, h5⟩ := hSpec
    exact ⟨rIdx, pi, cfgR, h1, h2, h3, h4, h5⟩
  -- Build `ABDTagCertificate v0 (prefixHistory r N) ops`!
  have hCert : ABDTagCertificate v0 (prefixHistory r N) ops := {
    selection := hSelection
    allCompleted := hComp
    opTag := opTagFn
    writePos := by
      intro w v hWInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
      have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hWInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      -- `pi` invoked `.write v` at `invK`, so at `respK` its phase cannot be `.ready (.value _) _`
      -- because `.read` never invoked with the same `opSeq`!
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hP := hOpInv.phaseOk pi; rw [hPh] at hP
      cases hOut : (ops.get w).output with
      | ack =>
        obtain ⟨_, invK, _, v', hMint, _⟩ := hP.2.1 hOut
        obtain ⟨_, _, _, _, hT⟩ := hMint
        omega
      | value val =>
        obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
        have hQ1Ne : Q1.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          rw [hEmpty] at hMaj1; simp at hMaj1
        obtain ⟨j, hj⟩ := hQ1Ne
        obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
        have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvRead] at hEvI; cases hEvI
    writeAck := by
      intro w v hWInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
      have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hWInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hP := hOpInv.phaseOk pi; rw [hPh] at hP
      cases hOut : (ops.get w).output with
      | ack => rfl
      | value val =>
        obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
        have hQ1Ne : Q1.Nonempty := by
          by_contra hEmpty
          rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
          rw [hEmpty] at hMaj1; simp at hMaj1
        obtain ⟨j, hj⟩ := hQ1Ne
        obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
        have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvRead] at hEvI; cases hEvI
    writeDistinct := by
      intro w1 w2 v1 v2 hW1 hW2 hTagEq
      have hMintOfWrite : ∀ (w : Fin ops.length) (v : Val),
          (ops.get w).input = .write v →
          MintsSWMRTag writer r (stepOfIdx r N (ops.get w).invocation) v (opTagFn w) := by
        intro w v hW
        obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec w
        have hValid := hSelection.2.1 (ops.get w) (List.get_mem _ _)
        obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get w).invocation).1 _ _ (hW ▸ hValid.1)
        have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
        subst hPiEq
        have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
        have hP := hOpInv.phaseOk pi; rw [hPh] at hP
        cases hOut : (ops.get w).output with
        | ack =>
          obtain ⟨rfl, invK, _, v', hMint, hSeqM⟩ := hP.2.1 hOut
          obtain ⟨cfgM, hEvM, hStopM, hPhM, hTagM⟩ := hMint
          have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
          subst hEqK
          rw [hEvM] at hEvI
          have hEqV : v' = v := by
            have hA := congrArg Prod.fst (Option.some.inj hEvI)
            have hI : Input.write v' = Input.write v := by injection hA
            injection hI
          subst hEqV; exact ⟨cfgM, hEvM, hStopM, hPhM, hTagM⟩
        | value val =>
          obtain ⟨Q1, hMaj1, hQ1⟩ := hP.2.2 val hOut
          have hQ1Ne : Q1.Nonempty := by
            by_contra hEmpty
            rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
            rw [hEmpty] at hMaj1; simp at hMaj1
          obtain ⟨j, hj⟩ := hQ1Ne
          obtain ⟨invK, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
          have hEqK := invoke_opSeq_unique hExec hWF hEvRead hEvI (hSeqRead.trans (hSeqR.trans hSeqI.symm))
          subst hEqK; rw [hEvRead] at hEvI; cases hEvI
      have hM1 := hMintOfWrite w1 v1 hW1
      have hM2 := hMintOfWrite w2 v2 hW2
      have hEqStep := (mintsSWMRTag_unique hExec hM1 (hTagEq ▸ hM2)).1
      have hEqInv : (ops.get w1).invocation = (ops.get w2).invocation := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Nat.ne_of_lt (stepOfIdx_strictMono r N hlt) hEqStep
        · exact Nat.ne_of_gt (stepOfIdx_strictMono r N hgt) hEqStep
      have hNodup := List.nodup_iff_injective_get.mp hSelection.2.2.1
      have hGetMap : ∀ i : Fin ops.length,
          (ops.map Chosen.invocation).get (i.cast (by simp)) = (ops.get i).invocation := by
        intro i; simp
      have hCastEq : w1.cast (by simp : ops.length = (ops.map Chosen.invocation).length) =
          w2.cast (by simp) := hNodup (by rw [hGetMap, hGetMap]; exact hEqInv)
      exact Fin.ext (congrArg (fun x : Fin (ops.map Chosen.invocation).length => x.val) hCastEq)
    readMatchesTag := by
      intro rd hRInp
      obtain ⟨rIdx, pi, cfgR, hResp, hPi, hSeqR, hEvR, hPh⟩ := hOpTagSpec rd
      have hValid := hSelection.2.1 (ops.get rd) (List.get_mem _ _)
      obtain ⟨piI, cfgI, hPiI, hSeqI, hEvI⟩ := (histEvent_at_stepOfIdx r N (ops.get rd).invocation).1 _ _ (hRInp ▸ hValid.1)
      have hPiEq : pi = piI := Fin.ext (hPi.trans hPiI.symm)
      subst hPiEq
      have hGMap := abd_swmr_global_tagMap hExec (stepOfIdx r N rIdx)
      have hPMap := hGMap.phaseOk pi; rw [hPh] at hPMap
      have hOpInv := abd_swmr_op_invariant hExec (stepOfIdx r N rIdx)
      have hPOp := hOpInv.phaseOk pi; rw [hPh] at hPOp
      cases hOut : (ops.get rd).output with
      | ack =>
        obtain ⟨rfl, invK, _, v', hMint, hSeqM⟩ := hPOp.2.1 hOut
        obtain ⟨cfgM, hEvM, _, _, _⟩ := hMint
        have hEqK := invoke_opSeq_unique hExec hWF hEvM hEvI (hSeqM.trans (hSeqR.trans hSeqI.symm))
        subst hEqK; rw [hEvM] at hEvI; cases hEvI
      | value val =>
        have hValEq : val = execValOfTag v0 writer r (opTagFn rd) := hPMap.2.2 val hOut
        by_cases hZero : opTagFn rd = 0
        · left
          refine ⟨hZero, ?_⟩
          rw [hValEq, hZero, execValOfTag_zero]
        · right
          have hPos : 0 < opTagFn rd := Nat.pos_of_ne_zero hZero
          obtain ⟨kW, hkWlt, vW, hMint⟩ := mintsSWMRTag_of_pos_le hExec (stepOfIdx r N rIdx) hPos hPMap.1
          have hkWN : kW < N := lt_trans hkWlt (stepOfIdx_lt r N rIdx)
          obtain ⟨cfgW, hEvW, hStopW, hPhW0, hT1⟩ := hMint
          have hMint' : MintsSWMRTag writer r kW vW (opTagFn rd) := ⟨cfgW, hEvW, hStopW, hPhW0, hT1⟩
          obtain ⟨invIdxW, hStepW, hGetW⟩ := exists_idx_of_invoke r hkWN hEvW
          obtain ⟨rIdxW, hObsW⟩ := hComp invIdxW (by rw [hGetW]; rfl)
          have hInOps := hSelection.2.2.2 rIdxW hObsW.2
          obtain ⟨aW, haWmem, haWresp⟩ := List.mem_map.mp hInOps
          obtain ⟨wIdx, rfl⟩ := List.mem_iff_get.mp haWmem
          have hValidW := hSelection.2.1 (ops.get wIdx) (List.get_mem _ _)
          have hKeyW : (ops.get wIdx).key = ⟨writer.val, (node (r.stateAt kW) writer).opSeq⟩ := by
            have hRW := hValidW.2; rw [haWresp] at hRW
            have hEqR : (prefixHistory r N).get rIdxW = .respond (ops.get wIdx).key (ops.get wIdx).output := hRW.2
            have hKeyObs := hObsW.1
            rw [hGetW, hEqR] at hKeyObs
            exact hKeyObs
          have hInvEqW : (ops.get wIdx).invocation = invIdxW := by
            apply hSelection.1.1 (ops.get wIdx).invocation invIdxW
            · rw [hValidW.1, hGetW]; exact hKeyW
            · rw [hValidW.1, hGetW]; rfl
          have hInpW : (ops.get wIdx).input = .write vW := by
            have h1 := hValidW.1
            rw [hInvEqW, hGetW] at h1
            injection h1 with _ hInpEq
            exact hInpEq.symm
          -- Show `opTagFn wIdx = opTagFn rd` via `mintsSWMRTag_unique`
          obtain ⟨rIdxW', piW, cfgRW, hRespW', hPiW, hSeqRW, hEvRW, hPhW⟩ := hOpTagSpec wIdx
          have hPiWEq : piW = writer := Fin.ext (by rw [hPiW, hKeyW])
          subst piW
          have hOpInvW := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxW')
          have hPW := hOpInvW.phaseOk writer; rw [hPhW] at hPW
          cases hOutW : (ops.get wIdx).output with
          | ack =>
            obtain ⟨_, invKW, _, vW', hMintW, hSeqMW⟩ := hPW.2.1 hOutW
            obtain ⟨cfgMW, hEvMW, _, _, hT2⟩ := hMintW
            have hSeqEqW : (node (r.stateAt invKW) writer).opSeq = (node (r.stateAt kW) writer).opSeq := by
              rw [hSeqMW, hSeqRW, hKeyW]
            have hEqKW := invoke_opSeq_unique hExec hWF hEvMW hEvW hSeqEqW
            subst hEqKW
            have hTagMatch : opTagFn wIdx = opTagFn rd := hT2.symm.trans hT1
            have hValMatch : val = vW := by
              rw [hValEq, execValOfTag_of_mints hExec hMint']
            exact ⟨wIdx, vW, hInpW, hTagMatch, hValMatch ▸ rfl⟩
          | value valW =>
            obtain ⟨Q1, hMaj1, hQ1⟩ := hPW.2.2 valW hOutW
            have hQ1Ne : Q1.Nonempty := by
              by_contra hEmpty
              rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
              rw [hEmpty] at hMaj1; simp at hMaj1
            obtain ⟨j, hj⟩ := hQ1Ne
            obtain ⟨invKR, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
            have hSeqEqW : (node (r.stateAt invKR) writer).opSeq = (node (r.stateAt kW) writer).opSeq := by
              rw [hSeqRead, hSeqRW, hKeyW]
            have hEqKR := invoke_opSeq_unique hExec hWF hEvRead hEvW hSeqEqW
            subst hEqKR; rw [hEvRead] at hEvW; cases hEvW
    realTimeMonotone := by
      intro a b hRT
      obtain ⟨rIdxB, hObsB, hLtBA⟩ := hRT
      obtain ⟨rIdxB', piB, cfgRB, hRespB, hPiB, hSeqRB, hEvRB, hPhB⟩ := hOpTagSpec b
      have hValidB := hSelection.2.1 (ops.get b) (List.get_mem _ _)
      have hRB_eq : rIdxB' = rIdxB := by
        have hV := hValidB.2; rw [hRespB] at hV
        apply hSelection.1.1 rIdxB' rIdxB
        · rw [hV.2]; exact hObsB.1.symm
        · rw [hV.2, hObsB.2]; rfl
      subst hRB_eq
      have hStepLt : stepOfIdx r N rIdxB' < stepOfIdx r N (ops.get a).invocation :=
        stepOfIdx_strictMono r N hLtBA
      obtain ⟨rIdxA, piA, cfgRA, hRespA, hPiA, hSeqRA, hEvRA, hPhA⟩ := hOpTagSpec a
      have hValidA := hSelection.2.1 (ops.get a) (List.get_mem _ _)
      have hOpInvB := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxB')
      have hPB := hOpInvB.phaseOk piB; rw [hPhB] at hPB
      have hOpInvA := abd_swmr_op_invariant hExec (stepOfIdx r N rIdxA)
      have hPA := hOpInvA.phaseOk piA; rw [hPhA] at hPA
      cases hInpA : (ops.get a).input with
      | write vA =>
        -- `a` is a write at `writer`: `opTag b ≤ writer.tag at b.resp ≤ writer.tag at a.inv < a.opTag`!
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm)
        subst hPiAEq
        have hGMapB := abd_swmr_global_tagMap hExec (stepOfIdx r N rIdxB')
        have hPMB := hGMapB.phaseOk piB; rw [hPhB] at hPMB
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨rfl, invKA, _, vA', hMintA, hSeqMA⟩ := hPA.2.1 hOutA
          obtain ⟨cfgMA, hEvMA, _, _, hTagA⟩ := hMintA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvMA hEvAI (hSeqMA.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hMonoW := abd_swmr_tag_monotone hExec (Nat.le_of_lt hStepLt) piA
          have hLtTag : opTagFn b < opTagFn a := by omega
          exact ⟨Nat.le_of_lt hLtTag, fun _ _ => hLtTag⟩
        | value valA =>
          obtain ⟨Q1, hMaj1, hQ1⟩ := hPA.2.2 valA hOutA
          have hQ1Ne : Q1.Nonempty := by
            by_contra hEmpty
            rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
            rw [hEmpty] at hMaj1; simp at hMaj1
          obtain ⟨j, hj⟩ := hQ1Ne
          obtain ⟨invKR, _, _, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, _⟩ := hQ1 j hj
          have hEqKR := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKR; rw [hEvRead] at hEvAI; cases hEvAI
      | read =>
        -- `a` is a read: intersect `Q_b` from `b.ready` with `Q_a` from `a.ready`!
        obtain ⟨piAI, cfgAI, hPiAI, hSeqAI, hEvAI⟩ := (histEvent_at_stepOfIdx r N (ops.get a).invocation).1 _ _ (hInpA ▸ hValidA.1)
        have hPiAEq : piA = piAI := Fin.ext (hPiA.trans hPiAI.symm)
        subst hPiAEq
        cases hOutA : (ops.get a).output with
        | ack =>
          obtain ⟨rfl, invKA, _, vA', hMintA, hSeqMA⟩ := hPA.2.1 hOutA
          obtain ⟨cfgMA, hEvMA, _, _, _⟩ := hMintA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvMA hEvAI (hSeqMA.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA; rw [hEvMA] at hEvAI; cases hEvAI
        | value valA =>
          obtain ⟨Qb, hMajB, hQb⟩ := hPB.1
          obtain ⟨Qa, hMajA, hQa⟩ := hPA.2.2 valA hOutA
          obtain ⟨j, hjB, hjA⟩ := majority_inter_nonempty hMajB hMajA
          obtain ⟨invKA, sA, hInvLeS, _, ⟨⟨cfg0, hEvRead⟩, hSeqRead⟩, hTagLeA⟩ := hQa j hjA
          have hEqKA := invoke_opSeq_unique hExec hWF hEvRead hEvAI (hSeqRead.trans (hSeqRA.trans hSeqAI.symm))
          subst hEqKA
          have hBLeS : stepOfIdx r N rIdxB' ≤ sA := le_trans (Nat.le_of_lt hStepLt) hInvLeS
          have hMonoJ := abd_swmr_tag_monotone hExec hBLeS j
          have hLeTag : opTagFn b ≤ opTagFn a := le_trans (le_trans (hQb j hjB) hMonoJ) hTagLeA
          exact ⟨hLeTag, fun _ hW => by cases hW⟩
  }
  obtain ⟨linearized, _, hLin⟩ := abd_tagCertificate_linearizable hCert
  exact ⟨linearized, hLin⟩
```

#### abd_swmr_read_time_bound

Proves every SWMR ABD read completes in parallel within 3ℓ + 4d_wire + 2d_outbox elapsed time, independent of n.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L4340)

```lean
/-- **SWMR ABD Read Elapsed Time Bound (`3ℓ + 4d_wire + 2d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every SWMR read at any `i ∈ Alive`
completes within `3 * ell + 4 * d_wire + 2 * d_outbox` elapsed time. -/
theorem abd_swmr_read_time_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {toS rep : Finset (Fin n)} {bv : Val} {bt : Nat}
    (hRd : (node (r.stateAt k0) i).phase = .readQuery toS rep bv bt) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (3 * ell + 4 * d_wire + 2 * d_outbox) := by
  obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
    (Or.inr (Or.inl rfl)) (by rw [hRd]; rfl)
  rcases hEx1 with ⟨hC, _⟩ | ⟨_, bv1, bt1, toS1, ack1, hWB1⟩ | ⟨hC, _⟩
  · cases hC
  · obtain ⟨k2, hge2, hEx2, hT2⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
      (Or.inr (Or.inr rfl)) (by rw [hWB1]; rfl)
    rcases hEx2 with ⟨hC, _⟩ | ⟨hC, _⟩ | ⟨_, bv2, bt2, hR2⟩
    · cases hC
    · cases hC
    · obtain ⟨k3, hge3, hResp, hT3⟩ := timed_ready_responds hExec clock respCap hAlive hi hR2
      refine ⟨k3, le_trans hge1 (le_trans hge2 hge3), hResp, ?_⟩
      linarith [hT1, hT2, hT3]
  · cases hC
```

#### abd_swmr_sends_bound

Proves every SWMR ABD write sends at most 2n messages and every SWMR ABD read sends at most 4n messages.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMR.lean#L1172)

```lean
/-- **§17.1.3 Message Complexity Bound (`≤ 2n` per write, `≤ 4n` per read)**:
Unconditionally (even with arbitrary stopping failures and no fairness),
`sendCount r N ≤ 2 * n * writeInvokeCount writer r N + 4 * n * readInvokeCount r N`! -/
theorem abd_swmr_sends_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    (hExec : r.IsExecution (network v0 writer)) (N : Nat) :
    sendCount r N ≤ 2 * n * writeInvokeCount writer r N + 4 * n * readInvokeCount r N := by
  have hPot : ∀ k, sendCount r k + totalCredit (r.stateAt k) ≤
      2 * n * writeInvokeCount writer r k + 4 * n * readInvokeCount r k := by
    intro k
    induction k with
    | zero =>
      have hInit := hExec.1
      have hNode0 : ∀ i, node (r.stateAt 0) i = initState v0 := fun i => hInit (.inl i)
      have hWire0 : ∀ e, wire (r.stateAt 0) e = [] := fun e => hInit (.inr e)
      simp [sendCount, writeInvokeCount, readInvokeCount, totalCredit, phaseCredit, wireCredit,
            hNode0, hWire0, initState]
    | succ k ih =>
      cases hEv : r.events.get? k with
      | none =>
        simpa [sendCount, writeInvokeCount, readInvokeCount, Path.stateAt, hEv] using ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, writeInvokeCount, readInvokeCount, Path.stateAt, hEv]
        have hNodeSame : ∀ j, PointToPoint.role (completeTopo n) (.inl j) a = .absent →
            node cfg' j = node (r.stateAt k) j := fun j hAbs => by
          have hJ := hStep.2 (.inl j)
          simp only [Participates, family, endpoints, nodeAutomaton, hAbs, ↓reduceIte] at hJ
          exact hJ
        have hWireSame : ∀ e, (family (endpoints v0 writer) (.inr e)).role a = .absent →
            wire cfg' e = wire (r.stateAt k) e := fun e hAbs => by
          have hE := hStep.2 (.inr e)
          simp only [Participates, hAbs, ↓reduceIte] at hE
          exact hE
        cases a with
        | invoke j inp =>
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hOutAll : ∀ i dst, (node cfg' i).outbox dst = (node (r.stateAt k) i).outbox dst := fun i dst => by
            by_cases hij : i = j
            · subst hij
              cases hSt : (node (r.stateAt k) i).stopped <;> cases hPh : (node (r.stateAt k) i).phase <;> cases inp <;>
                simp [hSt, hPh] at hU
              all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
            · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) j
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hne])])
          have hWireEq : ∑ e : Fin n × Fin n, wireCredit (wire cfg' e) =
              ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
            Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
          have hOutEq : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
              ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length :=
            Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun dst _ => by rw [hOutAll i dst]))
          cases inp with
          | read =>
            have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 4 * n := by
              cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                (simp only [hSt, hPh] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit]; try omega)
            simp only [totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
          | write v =>
            by_cases hw : j = writer
            · subst hw
              have hDelta : phaseCredit (node cfg' j).phase ≤ phaseCredit (node (r.stateAt k) j).phase + 2 * n := by
                cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                  (simp only [hSt, hPh, ↓reduceIte] at hU; rw [hU]; (try dsimp only); (try rw [hPh]); simp [phaseCredit])
              simp only [↓reduceIte, totalCredit, Nat.add_zero, Nat.mul_add, Nat.mul_one] at ih ⊢; omega
            · have hDelta : phaseCredit (node cfg' j).phase = phaseCredit (node (r.stateAt k) j).phase := by
                cases hSt : (node (r.stateAt k) j).stopped <;> cases hPh : (node (r.stateAt k) j).phase <;>
                  (simp only [hSt, hPh, hw, ↓reduceIte] at hU; rw [hU]; try rw [hPh])
              simp only [hw, ↓reduceIte, totalCredit, Nat.add_zero] at ih ⊢; omega
        | respond j out =>
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, _, hPh, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU, hPh]; rfl
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | stop j =>
          have hJStep : (nodeAutomaton v0 writer j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
            have hJ := hStep.2 (.inl j)
            have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hJStep
          have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
            hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
          have hTotEq : totalCredit cfg' = totalCredit (r.stateAt k) := by
            simp only [totalCredit]
            have h1 : (∑ i : Fin n, phaseCredit (node cfg' i).phase) = ∑ i : Fin n, phaseCredit (node (r.stateAt k) i).phase := by
              apply Finset.sum_congr rfl; intro i _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h2 : (∑ i : Fin n, ∑ dst : Fin n, ((node cfg' i).outbox dst).length) =
                ∑ i : Fin n, ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length := by
              apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro dst _
              by_cases hij : i = j
              · subst hij; rw [hU]
              · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hij])]
            have h3 : (∑ e : Fin n × Fin n, wireCredit (wire cfg' e)) =
                ∑ e : Fin n × Fin n, wireCredit (wire (r.stateAt k) e) :=
              Finset.sum_congr rfl (fun e _ => by rw [hWAll e])
            rw [h1, h2, h3]
          rw [hTotEq]; simpa using ih
        | internal _ e => exact Empty.elim e
        | send e m =>
          have hSrcStep : (nodeAutomaton v0 writer e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, _, hM⟩ := hSrcStep
          have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire cfg' e) = wireCredit (wire (r.stateAt k) e) + wireMsgCredit m := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.1
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases m with
          | query opId =>
            obtain ⟨toSend, replied, bv, bt, hPh, _, hMem, hU⟩ := hM
            have hCard : (toSend.erase e.2).card + 1 = toSend.card := Finset.card_erase_add_one hMem
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeMsg opId v t =>
            have hPhD : phaseCredit (node cfg' e.1).phase + 2 = phaseCredit (node (r.stateAt k) e.1).phase := by
              rcases hM with ⟨toSend, acked, hPh, _, hMem, hU⟩ | ⟨toSend, acked, hPh, _, hMem, hU⟩
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
              · have hCard := Finset.card_erase_add_one hMem; rw [hU, hPh]; simp [phaseCredit]; omega
            have hOutD : (∑ dst : Fin n, ((node cfg' e.1).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.1).outbox dst).length := by
              rcases hM with ⟨_, _, _, _, _, hU⟩ | ⟨_, _, _, _, _, hU⟩ <;> rw [hU]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | queryResp opId v t =>
            obtain ⟨rest, hOutE2, hU⟩ := hM
            have hPhD : phaseCredit (node cfg' e.1).phase = phaseCredit (node (r.stateAt k) e.1).phase := by rw [hU]
            have hInner := sum_update_single
              (fun dst => ((node (r.stateAt k) e.1).outbox dst).length)
              (fun dst => ((node cfg' e.1).outbox dst).length) e.2
              (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
            have hE2D : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
              rw [hU]; simp [Function.update_self, hOutE2]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          | writeAck opId =>
            obtain ⟨rest, hOutE2, hU⟩ := hM
            have hPhD : phaseCredit (node cfg' e.1).phase = phaseCredit (node (r.stateAt k) e.1).phase := by rw [hU]
            have hInner := sum_update_single
              (fun dst => ((node (r.stateAt k) e.1).outbox dst).length)
              (fun dst => ((node cfg' e.1).outbox dst).length) e.2
              (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
            have hE2D : ((node cfg' e.1).outbox e.2).length + 1 = ((node (r.stateAt k) e.1).outbox e.2).length := by
              rw [hU]; simp [Function.update_self, hOutE2]
            simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
        | receive e m =>
          have hWireE : wire (r.stateAt k) e = m :: wire cfg' e := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp
            simp only [reduceCtorEq, ↓reduceIte, true_and] at hEqS; exact hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hDstStep : (nodeAutomaton v0 writer e.2).step (node (r.stateAt k) e.2) (.receive e m) (node cfg' e.2) := by
            have hJ := hStep.2 (.inl e.2)
            have hR : PointToPoint.role (completeTopo n) (.inl e.2) (.receive e m : ABDAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, listener, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          obtain ⟨_, hU⟩ := hDstStep
          have hWSum := sum_update_single
            (fun d => wireCredit (wire (r.stateAt k) d))
            (fun d => wireCredit (wire cfg' d)) e
            (fun d hne => by rw [hWireNe d hne])
          have hWDelta : wireCredit (wire (r.stateAt k) e) = wireMsgCredit m + wireCredit (wire cfg' e) := by
            simp [wireCredit, hWireE]
          have hPhSum := sum_update_single
            (fun i => phaseCredit (node (r.stateAt k) i).phase)
            (fun i => phaseCredit (node cfg' i).phase) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          have hOutSum := sum_update_single
            (fun i => ∑ dst : Fin n, ((node (r.stateAt k) i).outbox dst).length)
            (fun i => ∑ dst : Fin n, ((node cfg' i).outbox dst).length) e.2
            (fun i hne => by rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])])
          cases hSt : (node (r.stateAt k) e.2).stopped
          · simp only [hSt, Bool.false_eq_true, ↓reduceIte] at hU
            cases m with
            | query _ | writeMsg _ _ _ =>
              have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
              have hInner := sum_update_single
                (fun dst => ((node (r.stateAt k) e.2).outbox dst).length)
                (fun dst => ((node cfg' e.2).outbox dst).length) e.1
                (fun dst hne => by rw [hU]; simp [Function.update_of_ne hne])
              have hE1D : ((node cfg' e.2).outbox e.1).length = ((node (r.stateAt k) e.2).outbox e.1).length + 1 := by
                rw [hU]; simp [Function.update_self]
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | queryResp opId v t =>
              have hPhD : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
                · rw [hU, hPh]
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
            | writeAck opId =>
              have hPhD : phaseCredit (node cfg' e.2).phase ≤ phaseCredit (node (r.stateAt k) e.2).phase := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
                · split_ifs at hU <;> (rw [hU]; (try dsimp only); (try rw [hPh]); try simp [phaseCredit])
                · rw [hU, hPh]
              have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                  ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by
                cases hPh : (node (r.stateAt k) e.2).phase <;> simp only [hPh] at hU
                all_goals first | (rw [hU]) | (split_ifs at hU <;> rw [hU])
              simp only [wireMsgCredit, totalCredit, Nat.add_zero] at hWDelta ih ⊢; omega
          · simp only [hSt, ↓reduceIte] at hU
            have hPhD : phaseCredit (node cfg' e.2).phase = phaseCredit (node (r.stateAt k) e.2).phase := by rw [hU]
            have hOutD : (∑ dst : Fin n, ((node cfg' e.2).outbox dst).length) =
                ∑ dst : Fin n, ((node (r.stateAt k) e.2).outbox dst).length := by rw [hU]
            simp only [totalCredit, Nat.add_zero] at ih ⊢; omega
  exact Nat.le_trans (Nat.le_add_right _ _) (hPot N)
```

#### abd_swmr_write_time_bound

Proves every SWMR ABD write completes in parallel within 2ℓ + 2d_wire + d_outbox elapsed time, independent of n.

[Lean source](../DistributedAlgorithms/IOA/AsyncABDSWMREndToEnd.lean#L4312)

```lean
/-- **SWMR ABD Write Elapsed Time Bound (`2ℓ + 2d_wire + d_outbox`, independent of `n`)**:
Under `f < n / 2` crash-stop failures (`n < 2 * Alive.card`), every SWMR write at `writer ∈ Alive`
completes within `2 * ell + 2 * d_wire + d_outbox` elapsed time. -/
theorem abd_swmr_write_time_bound {n : Nat} {Val : Type} {v0 : Val} {writer : Fin n}
    {r : Path (ABDConfig n Val) (ABDAct n Val)}
    {bound : (tasks v0 writer).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire d_outbox : ℝ≥0}
    {Alive : Finset (Fin n)}
    (hExec : r.IsExecution (network v0 writer))
    (clock : r.Admissible (tasks v0 writer) bound time)
    (sendCap : ∀ i j : Fin n, ∃ b, bound ⟨.inl i, .inl j⟩ = some b ∧ b.val ≤ ell)
    (respCap : ∀ i : Fin n, ∃ b, bound ⟨.inl i, .inr (.inr ())⟩ = some b ∧ b.val ≤ ell)
    (wireCap : WireDeliveryCap r time d_wire)
    (outboxCap : OutboxDrainCap r Alive time d_outbox)
    (hMaj : n < 2 * Alive.card) (hAlive : AliveSet r Alive)
    {k0 : Nat} {i : Fin n} (hi : i ∈ Alive) {v : Val} {t : Nat} {toS ack : Finset (Fin n)}
    (hWr : (node (r.stateAt k0) i).phase = .writing v t toS ack) :
    ∃ k ≥ k0, (∃ out cfg', r.events.get? k = some (.respond i out, cfg')) ∧
      time (k + 1) ≤ time k0 + (2 * ell + 2 * d_wire + d_outbox) := by
  obtain ⟨k1, hge1, hEx1, hT1⟩ := timed_comm_phase_exits hExec clock sendCap wireCap outboxCap hMaj hAlive hi
    (Or.inl rfl) (by rw [hWr]; rfl)
  rcases hEx1 with ⟨_, t', hR1⟩ | ⟨hC, _⟩ | ⟨hC, _⟩
  · obtain ⟨k2, hge2, hResp, hT2⟩ := timed_ready_responds hExec clock respCap hAlive hi hR1
    refine ⟨k2, le_trans hge1 hge2, hResp, ?_⟩
    linarith [hT1, hT2]
  · cases hC
  · cases hC
```

#### async_network_flp_impossibility

Derives the Fischer–Lynch–Paterson 1-failure asynchronous consensus impossibility directly from Chapter 12’s read/write shared-memory impossibility via channel-log compilation.

[Lean source](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L461)

```lean
/-- **Asynchronous Network FLP Impossibility Theorem (Lynch §17.2.3 / FLP 1985)**:
For `n ≥ 2`, NO deterministic asynchronous point-to-point FIFO network protocol solves binary
consensus tolerating even a single stopping failure (`NetOneStopConsensus`), proved by compiling
the network protocol to SWSR atomic registers via `compileNetToSM` and invoking Chapter 12's
`ReadWriteSingleFailure.core_theorem_12_8`! -/
theorem async_network_flp_impossibility {n : Nat} {M State : Type}
    (hn : 2 ≤ n) (Net : NetConsensusProtocol n M State) :
    ¬ NetOneStopConsensus Net := by
  intro hCons
  have hSpec : OneStopAgreementSpec (compileNetToSM Net) := {
    agreement := fun inputs π b₁ b₂ h1 h2 =>
      hCons.agreement inputs π b₁ b₂
        ((compileNetToSM_prefixDecided_iff Net inputs π b₁).mp h1)
        ((compileNetToSM_prefixDecided_iff Net inputs π b₂).mp h2)
    unanimity := fun inputs v π b hUnif hDec =>
      hCons.unanimity inputs v π b hUnif
        ((compileNetToSM_prefixDecided_iff Net inputs π b).mp hDec)
    termination := fun stopped inputs σ hFair i hCof => by
      obtain ⟨t, b, hNetDec⟩ := hCons.termination stopped inputs σ hFair i hCof
      refine ⟨t, b, ?_⟩
      have hInv := compileNetToSM_simulates_config Net inputs (Schedule.take σ t)
      have hAct : σ t = i := by
        simp only [NetConsensusProtocol.execDecisionAt, NetConsensusProtocol.stepDecision] at hNetDec
        cases hOp : Net.stepOp (σ t) ((Net.runConfig (Net.initConfig inputs) (Schedule.take σ t)).locals (σ t)) with
        | send _ _ _ => rw [hOp] at hNetDec; cases hNetDec
        | recv _ _ => rw [hOp] at hNetDec; cases hNetDec
        | decide _ _ => rw [hOp] at hNetDec; exact (Prod.mk.inj (Option.some.inj hNetDec)).1
        | noop _ => rw [hOp] at hNetDec; cases hNetDec
      have hDecStep : Net.stepDecision (Net.runConfig (Net.initConfig inputs) (Schedule.take σ t)) (σ t) = some (σ t, b) := by
        simpa [NetConsensusProtocol.execDecisionAt, hAct] using hNetDec
      have hEv := (stepEvent_decision_iff Net hInv (σ t) b).mpr hDecStep
      simpa [Program.execEvent, Program.execConfig, hAct] using hEv
  }
  exact core_theorem_12_8 hn (compileNetToSM Net) hSpec
```

#### compileNetToSM_simulates_config

Proves that compiling a deterministic FIFO network consensus protocol into SWSR channel-log registers preserves configurations and decisions in lockstep.

[Lean source](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L373)

```lean
/-- **Simulation Theorem (Configurations)**: for every finite schedule `π`, `compileNetToSM Net`
maintains `SimInv` with `Net`! -/
theorem compileNetToSM_simulates_config {n : Nat} {M State : Type}
    (Net : NetConsensusProtocol n M State) (inputs : Fin n → Bool) (π : List (Fin n)) :
    SimInv ((compileNetToSM Net).runConfig ((compileNetToSM Net).initConfig inputs) π)
           (Net.runConfig (Net.initConfig inputs) π) := by
  suffices h : ∀ cSM cNet, SimInv cSM cNet →
      SimInv ((compileNetToSM Net).runConfig cSM π) (Net.runConfig cNet π) from
    h _ _ (simInv_init Net inputs)
  induction π with
  | nil => intro cSM cNet h; exact h
  | cons i rest ih =>
    intro cSM cNet h
    exact ih _ _ (simInv_step Net h i)
```

#### sm_to_net_safety_transfer

Lifts any sequential register safety predicate across an arbitrary linearizable network register execution with zero axioms.

[Lean source](../DistributedAlgorithms/IOA/AsyncFLPTransfer.lean#L508)

```lean
/-- **Shared-Memory-to-Network Safety Transfer**:
Given any shared-memory safety property `Safe : List (Input Val × Output Val) → Prop`
that holds on all valid sequential executions of an atomic register initialized at `v0` (`ValidRegSeq`),
ANY linearizable network implementation of that register (such as §17.1.2 Home-Node in reliable
networks or §17.1.3 MWMR ABD for `n > 2f`) automatically satisfies `Safe` on the linearized
trace of every network execution! -/
theorem sm_to_net_safety_transfer {Val : Type} {v0 : Val}
    {Safe : List (Input Val × Output Val) → Prop}
    (hSM : ∀ seq, ValidRegSeq v0 seq → Safe seq)
    {h : History (Input Val) (Output Val)}
    {ops : List (Chosen h)}
    (hLin : Linearization registerStep v0 h ops) :
    Safe (ops.map (fun a => (a.input, a.output))) := by
  apply hSM
  have hReplay := hLin.2.1
  suffices ∀ (s : Val) (l : List (Chosen h)), Replay registerStep s l →
      ValidRegSeq s (l.map (fun a => (a.input, a.output))) from
    this v0 ops hReplay
  intro s l hRep
  induction l generalizing s with
  | nil => exact .nil s
  | cons a tl ih =>
    obtain ⟨next, hStep, hTl⟩ := hRep
    exact .cons hStep (ih next hTl)
```

#### homeNode_eventually_responds

Proves that under weak fairness, every active read or write operation in the reliable home-node register eventually responds.

[Lean source](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L2324)

```lean
/-- **§17.1.2 Wait-Free Liveness**:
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
```

#### homeNode_linearizable

Constructs an explicit linearization witness for every completed well-formed prefix of the reliable home-node register automaton.

[Lean source](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L1505)

```lean
/-- **§17.1.2 Flagship Atomicity / Linearizability Theorem**:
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
```

#### homeNode_round_trip_time

Proves every operation in the reliable home-node register completes within 3ℓ + 2d elapsed time with zero queuing delay.

[Lean source](../DistributedAlgorithms/IOA/AsyncHomeNodeRegisterCorrectness.lean#L2366)

```lean
/-- **§17.1.2 Concrete Round-Trip Elapsed-Time Bound (`3ℓ + 2d`)**:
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
```

#### homeNode_sends_le_two_mul_invokes

Proves total network sends in any prefix of the reliable home-node register never exceed twice the number of operation invocations.

[Lean source](../DistributedAlgorithms/IOA/AsyncHomeNodeRegister.lean#L1090)

```lean
/-- **§17.1.2 Exact Message Complexity**:
in every prefix `N` of every execution of `HomeNode.network` (unconditionally, without fairness
or `NoStops`), total network sends are at most `2 * invokeCount r N`. -/
theorem homeNode_sends_le_two_mul_invokes {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) (N : Nat) :
    sendCount r N ≤ 2 * invokeCount r N := by
  -- Potential function: `sendCount r N + ∑ i, nodeCredit home (r.stateAt N) i ≤ 2 * invokeCount r N`!
  have hPot : ∀ k, sendCount r k + ∑ i : Fin n, nodeCredit home (r.stateAt k) i ≤ 2 * invokeCount r k := by
    intro k
    induction k with
    | zero =>
      have h0 : ∀ i : Fin n, nodeCredit home (r.stateAt 0) i = 0 := fun i => by
        have hI := hExec.1 (.inl i)
        change (node (r.stateAt 0) i) = initState v0 at hI
        simp [nodeCredit, hI, initState]
      simp [sendCount, invokeCount, h0]
    | succ k ih =>
      obtain ⟨hClean, hStage⟩ := homeNode_pipeline_invariant hExec k
      cases hEv : r.events.get? k with
      | none =>
        simp only [sendCount, invokeCount, Path.stateAt, hEv, add_zero]
        exact ih
      | some pair =>
        rcases pair with ⟨a, cfg'⟩
        have hStep := hExec.2 k a cfg' hEv
        simp only [sendCount, invokeCount, Path.stateAt, hEv]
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
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i + if i = j then 2 else 0 := by
            intro i
            by_cases hIJ : i = j
            · subst hIJ
              obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 i
              simp only [Path.stateAt, hEv] at hSt'
              rw [nodeCredit_eq_stageCredit hSt']
              cases st' <;> simp [stageCredit]
            · have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
                hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
              have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hJH : j = home
                · subst hJH
                  have hJ := hStep.2 (.inl j)
                  have hR : PointToPoint.role (completeTopo n) (.inl j) (.invoke j inp : HomeAct n Val) ≠ .absent := by
                    simp [PointToPoint.role, PointToPoint.control, listener]
                  have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.invoke j inp) (node cfg' j) := by
                    simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                  obtain ⟨_, hUpd⟩ := hJS
                  cases hS : (node (r.stateAt k) j).stopped <;> cases hP : (node (r.stateAt k) j).phase <;>
                    simp [hS, hP] at hUpd <;> simp [hUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
              simp [nodeCredit, hSameI, hWAll, hOutI, hIJ]
          have hSum : ∑ i : Fin n, nodeCredit home cfg' i ≤ (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + 2 := by
            calc ∑ i : Fin n, nodeCredit home cfg' i
                ≤ ∑ i : Fin n, (nodeCredit home (r.stateAt k) i + if i = j then 2 else 0) :=
                  Finset.sum_le_sum (fun i _ => hDelta i)
              _ = (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + ∑ i : Fin n, (if i = j then 2 else 0) :=
                  Finset.sum_add_distrib
              _ = (∑ i : Fin n, nodeCredit home (r.stateAt k) i) + 2 := by
                  congr 1
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                  have hZero : ∑ i ∈ Finset.univ.erase j, (if i = j then 2 else 0) = 0 :=
                    Finset.sum_eq_zero (fun i hi => by simp [Finset.ne_of_mem_erase hi])
                  simp [hZero]
          dsimp only; omega
        | respond j out =>
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i := by
            intro i
            have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
              hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
            have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
              by_cases hJH : j = home
              · subst hJH
                have hJ := hStep.2 (.inl j)
                have hR : PointToPoint.role (completeTopo n) (.inl j) (.respond j out : HomeAct n Val) ≠ .absent := by
                  simp [PointToPoint.role, PointToPoint.control]
                have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.respond j out) (node cfg' j) := by
                  simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                obtain ⟨_, _, _, hUpd⟩ := hJS
                simp [hUpd]
              · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
            by_cases hIJ : i = j
            · subst hIJ
              have hJ := hStep.2 (.inl i)
              have hR : PointToPoint.role (completeTopo n) (.inl i) (.respond i out : HomeAct n Val) ≠ .absent := by
                simp [PointToPoint.role, PointToPoint.control]
              have hJS : (nodeAutomaton v0 home i).step (node (r.stateAt k) i) (.respond i out) (node cfg' i) := by
                simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
              obtain ⟨_, _, _, hUpd⟩ := hJS
              simp [nodeCredit, hUpd]
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              simp [nodeCredit, hSameI, hWAll, hOutI]
          have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDelta i)
          dsimp only; omega
        | stop j =>
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
            intro i
            have hWAll : ∀ e, wire cfg' e = wire (r.stateAt k) e := fun e =>
              hWireSame e (by simp [family, fifo, LabeledFIFO.channel, port])
            have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
              by_cases hJH : j = home
              · subst hJH
                have hJ := hStep.2 (.inl j)
                have hR : PointToPoint.role (completeTopo n) (.inl j) (.stop j : HomeAct n Val) ≠ .absent := by
                  simp [PointToPoint.role, PointToPoint.control, listener]
                have hJS : (nodeAutomaton v0 j j).step (node (r.stateAt k) j) (.stop j) (node cfg' j) := by
                  simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
                obtain ⟨_, hUpd⟩ := hJS
                simp [hUpd]
              · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, hJH])]
            by_cases hIJ : i = j
            · subst hIJ
              have hJ := hStep.2 (.inl i)
              have hR : PointToPoint.role (completeTopo n) (.inl i) (.stop i : HomeAct n Val) ≠ .absent := by
                simp [PointToPoint.role, PointToPoint.control, listener]
              have hJS : (nodeAutomaton v0 home i).step (node (r.stateAt k) i) (.stop i) (node cfg' i) := by
                simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
              obtain ⟨_, hUpd⟩ := hJS
              simp [nodeCredit, hUpd, hWAll, hOutI]
            · have hSameI : node cfg' i = node (r.stateAt k) i :=
                hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, Ne.symm hIJ])
              simp [nodeCredit, hSameI, hWAll, hOutI]
          have hSum : ∑ i : Fin n, nodeCredit home cfg' i = ∑ i : Fin n, nodeCredit home (r.stateAt k) i :=
            Finset.sum_congr rfl (fun i _ => hDelta i)
          dsimp only; omega
        | internal _ e => exact Empty.elim e
        | send e m =>
          have hWireE : wire cfg' e = wire (r.stateAt k) e ++ [m] := by
            have hE := hStep.2 (.inr e)
            simp only [Participates, family, fifo, LabeledFIFO.channel, port, SerialFIFO.channel, ↓reduceIte, reduceCtorEq] at hE
            rcases hE with ⟨p, hp, hEqS⟩; cases Option.some.inj hp; simpa [wire] using hEqS
          have hWireNe : ∀ d, d ≠ e → wire cfg' d = wire (r.stateAt k) d := fun d hne =>
            hWireSame d (by simp [family, fifo, LabeledFIFO.channel, port, Ne.symm hne])
          have hSrcStep : (nodeAutomaton v0 home e.1).step (node (r.stateAt k) e.1) (.send e m) (node cfg' e.1) := by
            have hJ := hStep.2 (.inl e.1)
            have hR : PointToPoint.role (completeTopo n) (.inl e.1) (.send e m : HomeAct n Val) ≠ .absent := by
              simp [PointToPoint.role, PointToPoint.control, completeTopo]
            simpa [Participates, family, endpoints, nodeAutomaton, node, hR] using hJ
          cases m with
          | req seq inp =>
            obtain ⟨_, _, hE2, hPhaseS, _, hSrcUpd⟩ := hSrcStep
            have hSumDrop : (∑ i : Fin n, nodeCredit home cfg' i) + 1 ≤ ∑ i : Fin n, nodeCredit home (r.stateAt k) i := by
              have hEqOther : ∀ i : Fin n, i ≠ e.1 → nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
                intro i hne
                have hSameI : node cfg' i = node (r.stateAt k) i :=
                  hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hne])
                have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) :=
                  hWireNe _ (fun h => hne (congrArg Prod.fst h))
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  by_cases hSH : e.1 = home
                  · rw [← hSH, hSrcUpd]
                  · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hSH])]
                simp [nodeCredit, hSameI, hW1, hOutI]
              have hDropSrc : nodeCredit home cfg' e.1 + 1 = nodeCredit home (r.stateAt k) e.1 := by
                have hOld : nodeCredit home (r.stateAt k) e.1 = 2 := by simp [nodeCredit, hPhaseS]
                have hEEq : (e.1, home) = e := Prod.ext rfl hE2.symm
                have hNew : nodeCredit home cfg' e.1 = 1 := by
                  simp [nodeCredit, hSrcUpd, hEEq, hWireE]
                omega
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.1),
                  ← Finset.add_sum_erase _ (fun i => nodeCredit home (r.stateAt k) i) (Finset.mem_univ e.1)]
              have hRest : ∑ i ∈ Finset.univ.erase e.1, nodeCredit home cfg' i =
                  ∑ i ∈ Finset.univ.erase e.1, nodeCredit home (r.stateAt k) i :=
                Finset.sum_congr rfl (fun i hi => hEqOther i (Finset.ne_of_mem_erase hi))
              omega
            dsimp only; omega
          | resp seq out =>
            obtain ⟨_, _, hE1Home, rest, hOutboxE2, hSrcUpd⟩ := hSrcStep
            have hSumDrop : (∑ i : Fin n, nodeCredit home cfg' i) + 1 ≤ ∑ i : Fin n, nodeCredit home (r.stateAt k) i := by
              have hEqOther : ∀ i : Fin n, i ≠ e.2 → nodeCredit home cfg' i = nodeCredit home (r.stateAt k) i := by
                intro i hne
                have hPhI : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
                  by_cases hIS : i = e.1
                  · subst hIS; simp [hSrcUpd]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hIS])]
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  rw [← hE1Home, hSrcUpd]; simp [Function.update_of_ne hne]
                have hAnyW : (wire cfg' (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) =
                    (wire (r.stateAt k) (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) := by
                  by_cases hEH : (i, home) = e
                  · rw [hEH, hWireE]; simp
                  · rw [hWireNe _ hEH]
                simp [nodeCredit, hPhI, hOutI, hAnyW]
              have hDropDst : nodeCredit home cfg' e.2 + 1 = nodeCredit home (r.stateAt k) e.2 := by
                obtain ⟨st, hSt⟩ := hStage e.2
                cases st with
                | respQueued out' =>
                  have hOld := nodeCredit_eq_stageCredit hSt
                  obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 e.2
                  simp only [Path.stateAt, hEv] at hSt'
                  have hNew := nodeCredit_eq_stageCredit hSt'
                  have hEmptyOut : (node cfg' home).outbox e.2 = [] := by
                    have hPair : rest = [] := by
                      have h1 := hOutboxE2.symm.trans (hE1Home ▸ hSt.2.2.1)
                      cases h1; rfl
                    rw [← hE1Home, hSrcUpd]; simp [Function.update_self, hPair]
                  have hPhW : (node cfg' e.2).phase = .waiting := by
                    by_cases hD1 : e.2 = e.1
                    · rw [hD1, hSrcUpd]; exact hD1 ▸ hSt.1
                    · rw [hNodeSame e.2 (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hD1])]; exact hSt.1
                  have hNoReq : (wire cfg' (e.2, home)).any (fun m => match m with | .req _ _ => true | _ => false) = false := by
                    rw [Bool.eq_false_iff]; intro hT
                    obtain ⟨m, hm, hmR⟩ := List.any_eq_true.mp hT
                    cases m with
                    | req s inp =>
                      by_cases hEH : (e.2, home) = e
                      · rw [hEH, hWireE] at hm
                        rcases List.mem_append.mp hm with hm1 | hm2
                        · exact hSt.2.1 _ (by rwa [hEH]) s inp rfl
                        · simp at hm2
                      · exact hSt.2.1 _ (by rwa [← hWireNe _ hEH]) s inp rfl
                    | resp _ _ => cases hmR
                  have hNew0 : nodeCredit home cfg' e.2 = 0 := by simp [nodeCredit, hPhW, hNoReq, hEmptyOut]
                  rw [hOld, hNew0]; rfl
                | idle => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | sending _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | reqInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | respInFlight _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | ready _ => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
                | dropped => rw [hE1Home] at hOutboxE2; rw [hSt.2.2.1] at hOutboxE2; cases hOutboxE2
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e.2),
                  ← Finset.add_sum_erase _ (fun i => nodeCredit home (r.stateAt k) i) (Finset.mem_univ e.2)]
              have hRest : ∑ i ∈ Finset.univ.erase e.2, nodeCredit home cfg' i =
                  ∑ i ∈ Finset.univ.erase e.2, nodeCredit home (r.stateAt k) i :=
                Finset.sum_congr rfl (fun i hi => hEqOther i (Finset.ne_of_mem_erase hi))
              omega
            dsimp only; omega
        | receive e m =>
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
          have hDelta : ∀ i : Fin n, nodeCredit home cfg' i ≤ nodeCredit home (r.stateAt k) i := by
            intro i
            cases m with
            | req seq inp =>
              have hE2Home : e.2 = home := hClean.1 e seq inp (by rw [hWireE]; exact List.mem_cons_self)
              obtain ⟨st, hSt⟩ := hStage i
              obtain ⟨st', hSt'⟩ := (homeNode_pipeline_invariant hExec (k + 1)).2 i
              simp only [Path.stateAt, hEv] at hSt'
              rw [nodeCredit_eq_stageCredit hSt, nodeCredit_eq_stageCredit hSt']
              by_cases hIS : i = e.1
              · subst hIS
                have hEEq : (e.1, home) = e := Prod.ext rfl hE2Home.symm
                cases st with
                | reqInFlight _ =>
                  have hPhW : (node cfg' e.1).phase = .waiting := by
                    by_cases h12 : e.1 = e.2
                    · rw [h12]
                      by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                      · simp only [hStp, ↓reduceIte] at hDstUpd; rw [hDstUpd, ← h12]; exact hSt.1
                      · have hStpH : ¬ (node (r.stateAt k) home).stopped = true := by rwa [← hE2Home]
                        simp only [hE2Home, hStpH, ↓reduceIte] at hDstUpd; rw [hE2Home, hDstUpd, ← hE2Home, ← h12]; exact hSt.1
                    · rw [hNodeSame e.1 (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm h12])]; exact hSt.1
                  cases st' with
                  | idle => rw [hSt'.1] at hPhW; cases hPhW
                  | sending _ => rw [hSt'.1] at hPhW; cases hPhW
                  | ready _ => rw [hSt'.1] at hPhW; cases hPhW
                  | reqInFlight _ => exact le_rfl
                  | respQueued _ => exact le_rfl
                  | respInFlight _ => exact Nat.zero_le _
                  | dropped => exact Nat.zero_le _
                | idle => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | sending _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | respQueued _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | respInFlight _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | ready _ => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
                | dropped => exact absurd rfl (hSt.2.1 (.req seq inp) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq inp)
              · -- `i ≠ e.1`: `nodeCredit` unchanged
                rw [← nodeCredit_eq_stageCredit hSt, ← nodeCredit_eq_stageCredit hSt']
                have hPhI : (node cfg' i).phase = (node (r.stateAt k) i).phase := by
                  by_cases hID : i = e.2
                  · subst hID; split_ifs at hDstUpd <;> simp [hDstUpd]
                  · rw [hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])]
                have hW1 : wire cfg' (i, home) = wire (r.stateAt k) (i, home) :=
                  hWireNe _ (fun h => hIS (congrArg Prod.fst h))
                have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                  rw [← hE2Home]
                  split_ifs at hDstUpd
                  · rw [hDstUpd]
                  · rw [hDstUpd]; simp [Function.update_of_ne hIS]
                simp [nodeCredit, hPhI, hW1, hOutI]
            | resp seq out =>
              have hE1Home : e.1 = home := hClean.2 e seq out (by rw [hWireE]; exact List.mem_cons_self)
              have hOutI : (node cfg' home).outbox i = (node (r.stateAt k) home).outbox i := by
                by_cases hDH : e.2 = home
                · rw [← hDH]
                  by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                  · simp [hStp] at hDstUpd; simp [hDstUpd]
                  · cases hPh : (node (r.stateAt k) e.2).phase <;> simp [hStp, hPh] at hDstUpd <;>
                      (try split_ifs at hDstUpd) <;> simp [hDstUpd]
                · rw [hNodeSame home (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, hDH])]
              have hAnyW : (wire cfg' (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) =
                  (wire (r.stateAt k) (i, home)).any (fun m => match m with | .req _ _ => true | _ => false) := by
                by_cases hEH : (i, home) = e
                · rw [hEH]
                  have hF := congrArg (fun l : List (HomeMsg Val) => l.any (fun m => match m with | .req _ _ => true | _ => false)) hWireE
                  simpa using hF.symm
                · rw [hWireNe _ hEH]
              by_cases hID : i = e.2
              · subst hID
                obtain ⟨st, hSt⟩ := hStage e.2
                have hEEq : (home, e.2) = e := Prod.ext hE1Home.symm rfl
                cases st with
                | respInFlight _ =>
                  have hOld := nodeCredit_eq_stageCredit hSt
                  rw [hOld]
                  by_cases hStp : (node (r.stateAt k) e.2).stopped = true
                  · simp [hStp] at hDstUpd
                    simp [nodeCredit, hDstUpd, hAnyW, hOutI, ← hOld]
                  · simp [hStp, hSt.1] at hDstUpd
                    split_ifs at hDstUpd
                    · simp [nodeCredit, hDstUpd, stageCredit]
                    · simp [nodeCredit, hDstUpd, hAnyW, hOutI, ← hOld]
                | idle => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | sending _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | reqInFlight _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | respQueued _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | ready _ => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
                | dropped => exact absurd rfl (hSt.2.2.2 (.resp seq out) (by rw [hEEq, hWireE]; exact List.mem_cons_self) seq out)
              · have hSameI : node cfg' i = node (r.stateAt k) i :=
                  hNodeSame i (by simp [PointToPoint.role, PointToPoint.control, listener, completeTopo, Ne.symm hID])
                simp [nodeCredit, hSameI, hAnyW, hOutI]
          have hSum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hDelta i)
          dsimp only; omega
  have hN := hPot N
  omega
```

#### homeNode_wire_length_le_one

Proves every directed FIFO channel in the reliable home-node register holds at most one in-flight packet at any reachable configuration.

[Lean source](../DistributedAlgorithms/IOA/AsyncHomeNodeRegister.lean#L954)

```lean
/-- Every directed FIFO channel `(u, v)` in `HomeNode.network` holds at most `1` in-flight packet
at every reachable configuration (even on the self-edge `(home, home)`!). -/
theorem homeNode_wire_length_le_one {n : Nat} {Val : Type} {v0 : Val} {home : Fin n}
    {r : Path (HomeConfig n Val) (HomeAct n Val)}
    (hExec : r.IsExecution (network v0 home)) (k : Nat) (e : Fin n × Fin n) :
    (wire (r.stateAt k) e).length ≤ 1 := by
  obtain ⟨hClean, hStage⟩ := homeNode_pipeline_invariant hExec k
  rw [length_eq_filter_req_add_resp]
  have hReqLe : (wire (r.stateAt k) e |>.filter (fun m => match m with | .req _ _ => true | _ => false)).length ≤
      if e.2 = home then 1 else 0 := by
    by_cases h2 : e.2 = home
    · simp only [h2, ↓reduceIte]
      have hEEq : e = (e.1, home) := Prod.ext rfl h2
      rw [hEEq]
      obtain ⟨st, hSt⟩ := hStage e.1
      cases st with
      | reqInFlight _ => rw [hSt.2.1]; simp
      | idle => rw [filter_req_eq_nil hSt.2.1]; simp
      | sending _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | respQueued _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | respInFlight _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | ready _ => rw [filter_req_eq_nil hSt.2.1]; simp
      | dropped => rw [filter_req_eq_nil hSt.2.1]; simp
    · simp only [h2, ↓reduceIte]
      rw [filter_req_eq_nil (fun m hm s inp hEq => h2 (hClean.1 e s inp (hEq ▸ hm)))]
      rfl
  have hRespLe : (wire (r.stateAt k) e |>.filter (fun m => match m with | .resp _ _ => true | _ => false)).length ≤
      if e.1 = home then 1 else 0 := by
    by_cases h1 : e.1 = home
    · simp only [h1, ↓reduceIte]
      have hEEq : e = (home, e.2) := Prod.ext h1 rfl
      rw [hEEq]
      obtain ⟨st, hSt⟩ := hStage e.2
      cases st with
      | respInFlight _ => rw [hSt.2.2.2]; simp
      | idle => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | sending _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | reqInFlight _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | respQueued _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | ready _ => rw [filter_resp_eq_nil hSt.2.2.2]; simp
      | dropped => rw [filter_resp_eq_nil hSt.2.2.2]; simp
    · simp only [h1, ↓reduceIte]
      rw [filter_resp_eq_nil (fun m hm s out hEq => h1 (hClean.2 e s out (hEq ▸ hm)))]
      rfl
  by_cases hBoth : e.1 = home ∧ e.2 = home
  · have hEEq : e = (home, home) := Prod.ext hBoth.1 hBoth.2
    rw [hEEq]
    obtain ⟨st, hSt⟩ := hStage home
    cases st with
    | reqInFlight _ => rw [hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | respInFlight _ => rw [filter_req_eq_nil hSt.2.1, hSt.2.2.2]; simp
    | idle => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | sending _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | respQueued _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | ready _ => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
    | dropped => rw [filter_req_eq_nil hSt.2.1, filter_resp_eq_nil hSt.2.2.2]; simp
  · split_ifs at hReqLe hRespLe <;> omega
```

#### net_sm_trace_equiv

Proves exact Word-level external trace equivalence between a point-to-point FIFO network and its SWSR channel-log shared-memory simulation, preserving invoke, respond, and stop events.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetToSharedMem.lean#L576)

```lean
/-- **Exact Trace Equivalence (Lynch §17.2.1)**:
a (finite or infinite) action word `trace` is the action sequence of an execution of
`PointToPoint.network P` if and only if it is the action sequence of an execution of the SWSR
shared-memory automaton `smAutomaton P` (preserving all external invocations, responses, and
stopping failures). -/
theorem net_sm_trace_equiv (P : Endpoints G State M Input Output Local)
    (trace : Word (Action Node Edge M Input Output Local)) :
    (∃ rNet : Path ((c : Component Node Edge) → LocalState State M c) (Action Node Edge M Input Output Local),
      rNet.IsExecution (PointToPoint.network P) ∧ wordMap Prod.fst rNet.events = trace) ↔
    (∃ rSM : Path (SMConfig G State M) (Action Node Edge M Input Output Local),
      rSM.IsExecution (smAutomaton P) ∧ wordMap Prod.fst rSM.events = trace) := by
  constructor
  · rintro ⟨rNet, hEx, hTr⟩
    have ⟨hExSM, hTrSM, _⟩ := net_to_sm_execution P rNet hEx
    exact ⟨_, hExSM, hTrSM.trans hTr⟩
  · rintro ⟨rSM, hExSM, hTrSM⟩
    have ⟨hExNet, hTrNet⟩ := sm_to_net_execution P rSM hExSM
    exact ⟨_, hExNet, hTrNet.trans hTrSM⟩
```

#### sm_swsr_access_discipline

Proves that each simulated channel register (src, dst) is written exclusively by src and read exclusively by dst.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetToSharedMem.lean#L134)

```lean
/-- **SWSR Access Discipline**:
1. Only a `.send e m` action (controlled by `G.source e`) modifies register `sentLog e`.
2. Only a `.receive e m` action (listened to by `G.target e`) modifies cursor `delivered e`. -/
theorem sm_swsr_access_discipline (P : Endpoints G State M Input Output Local)
    {s s' : SMConfig G State M} {a : Action Node Edge M Input Output Local}
    (hStep : (smAutomaton P).step s a s') (e : Edge) :
    (s'.sentLog e ≠ s.sentLog e → ∃ m, a = .send e m ∧ PointToPoint.control G a = some (.inl (G.source e), .output)) ∧
    (s'.delivered e ≠ s.delivered e → ∃ m, a = .receive e m ∧ listener G a = some (.inl (G.target e))) := by
  obtain ⟨_, hCh⟩ := hStep
  cases a with
  | send d m =>
    obtain ⟨hLog, hDel⟩ := hCh
    refine ⟨fun hNe => ?_, fun hNe => absurd (congrFun hDel e) hNe⟩
    by_cases hEd : e = d
    · subst hEd; exact ⟨m, rfl, rfl⟩
    · rw [hLog, Function.update_of_ne hEd] at hNe; exact absurd rfl hNe
  | receive d m =>
    obtain ⟨hLog, _, hDel⟩ := hCh
    refine ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => ?_⟩
    by_cases hEd : e = d
    · subst hEd; exact ⟨m, rfl, rfl⟩
    · rw [hDel, Function.update_of_ne hEd] at hNe; exact absurd rfl hNe
  | invoke _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | respond _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | stop _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
  | internal _ _ =>
    obtain ⟨hLog, hDel⟩ := hCh
    exact ⟨fun hNe => absurd (congrFun hLog e) hNe, fun hNe => absurd (congrFun hDel e) hNe⟩
```

#### majority_partition_impossibility

Proves Lynch Theorem 17.5: no asynchronous network protocol with n ≤ 2f can implement an atomic read/write register tolerating f stopping failures.

[Lean source](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L988)

```lean
/-- **§17.1.4 Majority Partition Impossibility (`n ≤ 2f`, Lynch Theorem 17.5 — General MWMR Form)**:
For `n ≥ 2`, `n ≤ 2 * f`, and `v0 ≠ v1`, no asynchronous point-to-point network protocol on `Fin n`
can implement an `f`-resilient wait-free MWMR atomic register. -/
theorem majority_partition_impossibility {n f : Nat} {State : Fin n → Type} {M Val Local : Type}
    (hn : 2 ≤ n) (hf : n ≤ 2 * f)
    {v0 v1 : Val} (hNeVal : v0 ≠ v1)
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local)
    (hAll : ∀ w rd : Fin n, w ≠ rd → ImplementsSWSRAtomicRegister P v0 v1 w rd f) :
    False := by
  let w : Fin n := ⟨0, by omega⟩
  let rd : Fin n := ⟨1, by omega⟩
  have hNe : w ≠ rd := by intro h; have := congrArg Fin.val h; simp [w, rd] at this
  exact swsr_partition_impossibility hn hf hNeVal hNe P (hAll w rd hNe)
```

#### partition_glue

Glues two executions running on disjoint halves of a partitioned network into a single valid network execution with buffered cross-partition traffic.

[Lean source](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L620)

```lean
theorem partition_glue {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    {Pset Qset : Finset (Fin n)} (hDisj : Disjoint Pset Qset) (hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset)
    (eP eQ : FinExec P) (hSameStart : eP.start = eQ.start)
    (hActP : ∀ p ∈ eP.steps, ActiveOutside Qset p.1)
    (hActQ : ∀ p ∈ eQ.steps, ActiveOutside Pset p.1) :
    ∃ ePQ : FinExec P,
      NoStopsList ePQ.steps ∧
      ePQ.history = eP.history ++ eQ.history := by
  let sP := lastStateOf eP.start eP.steps
  have hEmp0 : ∀ e : Fin n × Fin n, eP.start (.inr e) = ([] : List M) := init_channels_empty (P := P) eP.init
  have hEmp0Q : ∀ e : Fin n × Fin n, eQ.start (.inr e) = ([] : List M) := init_channels_empty (P := P) eQ.init
  have ⟨hPresQ, hPresE⟩ :=
    activeOutside_lastState_preserves_Q eP.valid hActP (fun e _ => hEmp0 e)
  have hGlueStart : glueConfig Qset sP eQ.start = sP := by
    apply glueConfig_eq_sP_when_Q_initial
    · intro q hq; rw [← hSameStart]; exact hPresQ q hq
    · intro e he; simp only [sP]; rw [hPresE e he, hEmp0Q e]
  let gluedQ := eQ.steps.map (fun p => (p.1, glueConfig Qset sP p.2))
  have hValidQ : ValidSteps P sP gluedQ := by
    rw [← hGlueStart]
    exact validSteps_glue_Q hDisj hCover sP eQ.valid hActQ (fun e _ => hEmp0Q e)
  have hValidPQ : ValidSteps P eP.start (eP.steps ++ gluedQ) :=
    validSteps_append eP.valid hValidQ
  refine ⟨⟨eP.start, eP.steps ++ gluedQ, eP.init, hValidPQ⟩, ?_, ?_⟩
  · intro p hp i hEq
    rcases List.mem_append.mp hp with hp1 | hp2
    · have := hActP p hp1; rw [hEq] at this; exact this
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
      have := hActQ q hq; rw [hEq] at this; exact this
  · simp only [FinExec.history, historyOfSteps_append, gluedQ, historyOfSteps_map_state]
    congr 1
    apply historyOfSteps_congr_active Pset _ _ hActQ
    intro i hiNotP
    have hiQ : i ∈ Qset := by rcases hCover i with hp | hq; exact absurd hp hiNotP; exact hq
    exact seqAfter_activeOutside Qset (fun _ => 0) hActP i hiQ
```

#### strip_stops_on_silent

Removes stop events on silent processes from a finite network execution without altering any surviving process state or external trace.

[Lean source](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L378)

```lean
/-- **Lemma 1 (Stop-Stripping Indistinguishability)**:
Stripping all `.stop q` (`q ∈ Q`) events from any finite execution silent on `Q` produces a
valid failure-free finite execution of `PointToPoint.network P` from the exact same `start`
configuration, active strictly outside `Q`, with identical external register history. -/
theorem strip_stops_on_silent {n : Nat} {State : Fin n → Type} {M Val Local : Type}
    {P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local}
    (Q : Finset (Fin n)) (e : FinExec P) (hSil : SilentOn Q e.steps) :
    ∃ e' : FinExec P,
      e'.start = e.start ∧
      (∀ p ∈ e'.steps, ActiveOutside Q p.1) ∧
      NoStopsList e'.steps ∧
      e'.history = e.history := by
  have hValid : ValidSteps P e.start (stripSteps Q e.start e.steps) := by
    have h := stripSteps_valid Q e.start e.valid hSil
    rwa [resetQ_self] at h
  refine ⟨⟨e.start, stripSteps Q e.start e.steps, e.init, hValid⟩, rfl,
    stripSteps_activeOutside Q e.start hSil, ?_, stripSteps_history Q e.start (fun _ => 0) e.steps⟩
  intro p hp i hEq
  have hAct := stripSteps_activeOutside Q e.start hSil p hp
  rw [hEq] at hAct
  exact hAct
```

#### swsr_partition_impossibility

Proves no asynchronous network protocol with n ≤ 2f can implement a single-writer single-reader atomic register tolerating f stopping failures.

[Lean source](../DistributedAlgorithms/IOA/AsyncRegisterPartitionBound.lean#L897)

```lean
/-- **§17.1.4 Majority Partition Impossibility (`n ≤ 2f`, Lynch Theorem 17.5 — SWSR Form)**:
For `n ≥ 2`, `n ≤ 2 * f`, `v0 ≠ v1`, and distinct writer/reader `w ≠ rd`, NO asynchronous
point-to-point network protocol on `Fin n` can implement an `f`-resilient wait-free atomic
register! -/
theorem swsr_partition_impossibility {n f : Nat} {State : Fin n → Type} {M Val Local : Type}
    (hn : 2 ≤ n) (hf : n ≤ 2 * f)
    {v0 v1 : Val} (hNeVal : v0 ≠ v1)
    {w rd : Fin n} (hNeWR : w ≠ rd)
    (P : Endpoints (completeTopo n) State M (RegInput Val) (RegOutput Val) Local) :
    ¬ ImplementsSWSRAtomicRegister P v0 v1 w rd f := by
  intro hImpl
  -- Partition `Fin n` into two disjoint subsets `Pset` and `Qset` with `w ∈ Pset`, `rd ∈ Qset`,
  -- `Pset.card ≤ f`, and `Qset.card ≤ f`!
  let others := (Finset.univ : Finset (Fin n)).erase w |>.erase rd
  have hOthersCard : others.card = n - 2 := by
    have h1 : ((Finset.univ : Finset (Fin n)).erase w).card = n - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ w), Finset.card_univ, Fintype.card_fin]
    have hRdMem : rd ∈ (Finset.univ : Finset (Fin n)).erase w :=
      Finset.mem_erase.mpr ⟨hNeWR.symm, Finset.mem_univ rd⟩
    rw [Finset.card_erase_of_mem hRdMem, h1]; omega
  obtain ⟨S, hSSub, hSCard⟩ := Finset.exists_subset_card_eq (s := others) (n := n / 2 - 1) (by omega)
  let Pset : Finset (Fin n) := insert w S
  let Qset : Finset (Fin n) := Finset.univ \ Pset
  have hwNotS : w ∉ S := fun hw => (Finset.mem_erase.mp (Finset.mem_erase.mp (hSSub hw)).2).1 rfl
  have hrdNotS : rd ∉ S := fun hr => (Finset.mem_erase.mp (hSSub hr)).1 rfl
  have hwP : w ∈ Pset := Finset.mem_insert_self w S
  have hrdNotP : rd ∉ Pset := by
    intro hMem
    rcases Finset.mem_insert.mp hMem with hEq | hInS
    · exact hNeWR hEq.symm
    · exact hrdNotS hInS
  have hrdQ : rd ∈ Qset := Finset.mem_sdiff.mpr ⟨Finset.mem_univ rd, hrdNotP⟩
  have hwNotQ : w ∉ Qset := fun h => (Finset.mem_sdiff.mp h).2 hwP
  have hDisj : Disjoint Pset Qset := disjoint_sdiff_self_right
  have hCover : ∀ i : Fin n, i ∈ Pset ∨ i ∈ Qset := fun i => by
    by_cases hi : i ∈ Pset
    · exact Or.inl hi
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hi⟩)
  have hPCard : Pset.card ≤ f := by
    rw [Finset.card_insert_of_notMem hwNotS, hSCard]; omega
  have hQCard : Qset.card ≤ f := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_insert_of_notMem hwNotS, hSCard]
    omega
  -- Obtain the two `f`-crash solo executions from the common initial state `s0`.
  obtain ⟨s0, hSoloW, hSoloR⟩ := hImpl.commonInit
  obtain ⟨eW_raw, hStartW, hSilW, hHistW⟩ := hSoloW Qset hQCard hwNotQ
  obtain ⟨eR_raw, out, hStartR, hSilR, hHistR⟩ := hSoloR Pset hPCard hrdNotP
  -- Strip `.stop` events from both executions.
  obtain ⟨eP, hStartP, hActP, _, hHistP⟩ := strip_stops_on_silent Qset eW_raw hSilW
  obtain ⟨eQ, hStartQ, hActQ, hNoStopQ, hHistQ⟩ := strip_stops_on_silent Pset eR_raw hSilR
  have hHistP' : eP.history = [.invoke ⟨w.val, 0⟩ (.write v1), .respond ⟨w.val, 0⟩ .ack] :=
    hHistP.trans hHistW
  have hHistQ' : eQ.history = [.invoke ⟨rd.val, 0⟩ .read, .respond ⟨rd.val, 0⟩ (.value out)] :=
    hHistQ.trans hHistR
  -- Step 1: By linearizability of `eQ` alone, `out = v0`.
  have hWFQ : WellFormed eQ.history := by
    rw [hHistQ']; exact wellFormed_two_event_history ⟨rd.val, 0⟩ .read (.value out)
  obtain ⟨opsQ, hLinQ⟩ := hImpl.atomic eQ hNoStopQ hWFQ
  have hOutV0 : out = v0 := by
    have hEx : ∃ ops, Linearization registerStep v0
        ([Event.invoke ⟨rd.val, 0⟩ .read, Event.respond ⟨rd.val, 0⟩ (.value out)] : History (RegInput Val) (RegOutput Val)) ops :=
      hHistQ' ▸ ⟨opsQ, hLinQ⟩
    obtain ⟨opsQ', hLinQ'⟩ := hEx
    exact read_alone_returns_v0
      (hNoWrites := fun idx k v hEq => by fin_cases idx <;> simp at hEq)
      (rIdx := ⟨1, by simp⟩) (k := ⟨rd.val, 0⟩) rfl hLinQ'
  -- Step 2: Glue `eP` followed by `eQ` into a single failure-free execution `ePQ`.
  have hSameStart : eP.start = eQ.start := by rw [hStartP, hStartW, hStartQ, hStartR]
  obtain ⟨ePQ, hNoStopPQ, hHistPQ⟩ := partition_glue hDisj hCover eP eQ hSameStart hActP hActQ
  have hHistPQ' : ePQ.history =
      [.invoke ⟨w.val, 0⟩ (.write v1), .respond ⟨w.val, 0⟩ .ack] ++
      [.invoke ⟨rd.val, 0⟩ .read, .respond ⟨rd.val, 0⟩ (.value out)] := by
    rw [hHistPQ, hHistP', hHistQ']
  -- Step 3: By linearizability of `ePQ`, `out = v1`.
  have hWFPQ : WellFormed ePQ.history := by
    rw [hHistPQ']; exact wellFormed_four_event_history hNeWR v1 out
  obtain ⟨opsPQ, hLinPQ⟩ := hImpl.atomic ePQ hNoStopPQ hWFPQ
  have hOutV1 : out = v1 := by
    have hEx : ∃ ops, Linearization registerStep v0
        ([Event.invoke ⟨w.val, 0⟩ (.write v1), Event.respond ⟨w.val, 0⟩ .ack] ++
         [Event.invoke ⟨rd.val, 0⟩ .read, Event.respond ⟨rd.val, 0⟩ (.value out)] : History (RegInput Val) (RegOutput Val)) ops :=
      hHistPQ' ▸ ⟨opsPQ, hLinPQ⟩
    obtain ⟨opsPQ', hLinPQ'⟩ := hEx
    exact write_then_read_returns_v1
      (iW := ⟨0, by simp⟩) (rW := ⟨1, by simp⟩) rfl rfl
      (iR := ⟨0, by simp⟩) (rR := ⟨1, by simp⟩) rfl rfl
      (hUniqueWrite := fun idx k v hEq => by fin_cases idx <;> simp at hEq ⊢)
      hLinPQ'
  exact hNeVal (hOutV0.symm.trans hOutV1)
```
