# Chapter 12 · Agreement in shared memory

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Bivalence and the power of shared objects limit which agreements can be implemented.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 39 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[12.1 · Agreement with stopping failures](#section-12-1) · [12.2 · Agreement using atomic reads and writes](#section-12-2) · [12.3 · Wait-free agreement using one read-modify-write cell](#section-12-3) · [12.4 · Agreement and restricted atomic operations](#section-12-4) · [12.5 · Decision problems and bounded-failure set agreement](#section-12-5) · [12.6 · Bibliographic notes](#section-12-6) · [12.7 · Exercise evidence](#section-12-7)

<a id="section-12-1"></a>

## 12.1 · Agreement with stopping failures

Each user supplies at most one input. Even on an unfair execution, every decision follows the same port’s input, each port decides at most once, and all decisions agree. If all inputs that occur have the same value, every decision has that value. Termination in Lemma 12.1 is conditional on fair execution and input at all ports. The budget counts distinct ports with a stop event. Zero gives failure-free termination, one gives single-failure termination, and n gives wait-free termination. [FFailureTermination](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L133) [lemma_12_1](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L190)

<a id="section-12-2"></a>

## 12.2 · Agreement using atomic reads and writes

With at least two processes, Lynch's Theorem 12.6 rules out deterministic binary consensus using atomic multi-reader, multi-writer registers. A process chooses its operation from local state. Reading one cell cannot change shared memory, and writing one cell does not return its old value. The proof uses the input-first normal form, with an enabled local step for each initialized live process. To apply the all-input wait-free trace contract to an arbitrary schedule, the construction inserts a stop for every process scheduled only finitely often, after its last step. No inserted stop changes shared memory or the states of surviving processes. Lemmas 12.2–12.4 give valence classification, a bivalent initialization, and a prefix where any next process step fixes the decision. Lemma 12.5 rules out that prefix: nonwriting steps are invisible to peers, writes to different cells commute, and the later write to the same cell erases the earlier one. The single-failure strengthening in §12.2.5 remains a separate result. [schedule_contract](../DistributedAlgorithms/SharedMemory/StoppingSchedule.lean#L723) [lemma_12_2](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L983) [lemma_12_3](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1034) [lemma_12_4](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1153) [lemma_12_5](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1212) [theorem_12_6](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1473) [Wait-free read/write impossibility in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.ReadWriteWaitFree.theorem_12_6) Theorem 12.8 strengthens the impossibility result to agreement with single-failure termination. For Lemma 12.7, start from an input-first bivalent prefix and designate the next process to be served. A finite failure-free extension can include its step and still end bivalent. The indistinguishability argument omits at most one process while all other processes continue. Theorem 12.8 serves processes in round-robin order by extending those prefixes. The resulting execution is fair and failure-free, yet every finite prefix can be extended to either decision, so none can already contain a decision. [lemma_12_7](../DistributedAlgorithms/SharedMemory/ReadWriteSingleFailure.lean#L223) [theorem_12_8](../DistributedAlgorithms/SharedMemory/ReadWriteSingleFailure.lean#L694) [Atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.ReadWriteSingleFailure.theorem_12_8)

<a id="section-12-3"></a>

## 12.3 · Wait-free agreement using one read-modify-write cell

The first atomic access installs its input in an empty cell. Every later access returns the stored value and leaves the cell unchanged. A stop disables that port’s access and decision steps. An input at a stopped port is still accepted. Each surviving port with an input remains enabled until it accesses and then decides. The progress argument still works if other ports have not supplied inputs. Theorem 12.9 establishes safety and wait-free termination for this algorithm. [stopped_flag_iff_before](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L637) [step_access_iff](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L238) [trace_strong_validity](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L899) [trace_per_port_progress](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L932) [theorem_12_9](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L947) [RMWAgreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.StoppingRMWAgreement.theorem_12_9)

<a id="section-12-4"></a>

## 12.4 · Agreement and restricted atomic operations

For any finite number of processes, Lynch’s Theorem 12.10 uses one compare-and-swap cell. The Lean model assumes decidable equality for cell values. The expected value is always the empty marker. Each process proposes its own input and the operation returns the old cell value. The process uses its own proposal if that return is empty, or adopts the stored proposal otherwise. If the first process stops before deciding, other processes can still obtain its proposal from the cell. The CAS transition has the same effect as the single atomic access in §12.3 and preserves its process tasks. The proof in §12.3 therefore establishes the §12.1 safety and wait-free termination contract for CAS. This construction proves the claim assigned as Exercise 12.7. [step_iff_rmw](../DistributedAlgorithms/SharedMemory/CompareAndSwapAgreement.lean#L149) [theorem_12_10](../DistributedAlgorithms/SharedMemory/CompareAndSwapAgreement.lean#L281) [CAS agreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.CompareAndSwapAgreement.theorem_12_10)

Theorem 12.11 gives the complementary limit. For three or more processes, deterministic binary agreement in the input-first normal form cannot terminate wait-free when cells support only read, write, swap, test-and-set and fetch-and-add with ordinary addition. At a critical state, two next steps can lead to opposite decision values. For two accesses to the same cell, their updates either commute or one overwrites the other. The two processes can receive different old values, but the proof finds prefixes with the same heap and the same local state at a third process. Its solo execution must decide and must see the same behavior from both prefixes. Exercises 12.8–12.9 supply the argument for the main-text theorem. [AdditiveCell.toCellSpec_commutesOrOverwrites](../DistributedAlgorithms/SharedMemory/RestrictedRMWWaitFree.lean#L1142) [theorem_12_11](../DistributedAlgorithms/SharedMemory/RestrictedRMWWaitFree.lean#L1279) [Restricted atomic operations in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.RestrictedRMWWaitFree.theorem_12_11)

<a id="section-12-5"></a>

## 12.5 · Decision problems and bounded-failure set agreement

A decision mapping assigns each full input vector a nonempty set of permissible full decision vectors. When every port has received its input, the decisions already made must extend to one of those vectors. Ordinary agreement uses constant decision vectors and restricts the constant to the common input when all inputs are equal. For set agreement, every entry must be an input value and the completed vector may have at most k distinct entries. Theorem 12.12 solves this problem for positive k using atomic single-writer, multi-reader registers. A fixed set of eligible processes publishes its input, one value per register. Each process scans until it reads a published value. The proof checks decision provenance and the number of distinct decisions on every legal trace. Once all inputs arrive, weak fairness of each process's task guarantees that every survivor decides when at most k−1 ports stop. Exercise 12.10(a) relates ordinary agreement to its decision mapping. Exercise 12.11 proves the construction in Theorem 12.12. [DecisionMapping](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L44) [agreementMapping](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L101) [agreement_correspondence_automaton](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L714) [theorem_12_12](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L2491) [Set agreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.SetAgreement.theorem_12_12)

Theorem 12.13 gives the matching lower bound for atomic multi-writer, multi-reader read/write registers. Suppose k is positive, there are more than k processes, and the input domain contains k+1 distinct values. The trace contract requires every survivor to decide on fair runs with at most k stops. Every decision on an ordinary legal trace, including one by a process that later stops, must fit the same allowed decision vector. Exercise 12.12 assigns the proof of this main-text theorem.

The register compiler preserves those requirements in an atomic snapshot model. The Borowsky–Gafni simulation then uses k+1 simulators, each of which can block at most one virtual actor when it stops. At the smaller population, weakly synchronous executions give the weighted flag cells used in the Saks–Zaharoglou parity argument. A fully labeled cell forces k+1 distinct decisions in one execution prefix. [theorem_12_13](../DistributedAlgorithms/SharedMemory/ReadWriteSetAgreementImpossibility.lean#L20) [schedule_contract](../DistributedAlgorithms/SharedMemory/ReadWriteSetAgreement.lean#L37) [compiled_snapshotSolution](../DistributedAlgorithms/SharedMemory/ReadWriteSnapshotReplay.lean#L757) [bg_snapshot_reduction](../DistributedAlgorithms/SharedMemory/BGSnapshotReduction.lean#L168) [virtCfgAt_invariant](../DistributedAlgorithms/SharedMemory/BGSnapshotReplay.lean#L1460) [runAt_bounded_permanent_blocks](../DistributedAlgorithms/SharedMemory/BGSnapshotProgress.lean#L444) [snapshot_minimal_kAgreement_impossible](../DistributedAlgorithms/SharedMemory/SnapshotSetAgreement.lean#L129) [Borowsky, Gafni, Lynch and Rajsbaum](https://groups.csail.mit.edu/tds/papers/Borowsky/TM-573.pdf) [Saks and Zaharoglou](https://courses.csail.mit.edu/6.852/08/papers/SaksZaharoglu.pdf) [The read/write lower bound in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.ReadWriteSetAgreementImpossibility.theorem_12_13)

Theorem 12.14 solves approximate agreement for any finite number of processes with real inputs and a common positive tolerance. Every decision lies between two earlier inputs, and the distance between any two decisions is at most the tolerance, including decisions by processes that later stop. Under weak process fairness, a surviving port that receives an input eventually decides even if some peers never receive theirs. This establishes the main-text result assigned in Exercises 12.13–12.14. The specialized two-process time analysis remains deferred.

The program adapts the phased midpoint idea of Attiya, Lynch and Shavit. Each process publishes one immutable estimate per phase to its own register. It then reads the phase's registers one at a time, followed by the next phase's registers and the preceding phase's registers. The first publication is visible to every current-phase gather. The shared value makes the interval of possible midpoints contract by half. A process can decide when its preceding-phase readings are close enough to its own estimate. A slower process either sees a publication in the next phase or finishes its current-phase reads before the deciding port publishes. The latter case places those readings inside the decision guard's interval. This order argument handles late arrivals with individual atomic reads and writes. [theorem_12_14](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L450) [history_valid](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L179) [phaseDiam_initDiam_pow](../DistributedAlgorithms/SharedMemory/ApproximateAgreementHistory.lean#L412) [pub_in_decision_interval](../DistributedAlgorithms/SharedMemory/ApproximateAgreementHistory.lean#L444) [trace_per_port_progress](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L432) [approximateAgreementMapping](../DistributedAlgorithms/SharedMemory/ApproximateAgreementSpec.lean#L16) [Attiya, Lynch and Shavit](https://groups.csail.mit.edu/tds/papers/Lynch/jacm94-waitfree.pdf) [Approximate agreement in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.ApproximateAgreement.theorem_12_14) [program](../DistributedAlgorithms/SharedMemory/ReadWriteApproximateAgreement.lean#L79) [register_spec](../DistributedAlgorithms/SharedMemory/ReadWriteApproximateAgreementHistory.lean#L394)

Theorem 12.15 gives necessary conditions for solving a decision problem with at most one stopping failure over atomic read/write registers. For each input, take the nonempty subset of decision vectors actually produced by complete input-first schedules. Inputs that differ at one port admit output witnesses that agree at every other port. For a fixed input, any two attainable decision vectors are connected by a finite path of attainable vectors that change one coordinate per edge. The proof replays the same suffix without one port, then lets every port finish. If the output graph were disconnected, scheduling each process in turn could preserve disconnection forever, contrary to termination. Exercise 12.17 supplies this main-text proof. [theorem_12_15](../DistributedAlgorithms/SharedMemory/ReadWriteDecisionMapping.lean#L1396) [Decision mapping connectivity in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/12/DistributedAlgorithms.SharedMemory.ReadWriteDecisionMapping.theorem_12_15)

<a id="section-12-6"></a>

## 12.6 · Bibliographic notes

Lynch, pp. 391–392.

| Reference | Reading guide |
| --- | --- |
| Fischer–Lynch–Paterson [123]; Loui–Abu-Amara [199] | The asynchronous message-passing lower bound and its shared-memory counterpart. See §12.2 for the read/write proof. |
| Herlihy [150] | Wait-free consensus and the power of atomic objects to implement one another. See §§12.2–12.4 for the register and restricted-object results. |
| Chaudhuri [73]; Borowsky–Gafni [55]; Herlihy–Shavit [151, 152]; Saks–Zaharoglou [253] | The original set agreement problem, the independent lower bounds, and a topological characterization that also handles restricted input domains. |
| Dolev–Lynch–Pinter–Stark–Weihl [98]; Attiya–Lynch–Shavit [24] | The asynchronous approximate agreement problem and its wait-free shared-memory solution. See Theorem 12.14. |
| Moran–Wolfstahl [230]; Biran–Moran–Zaks [51] | The impossibility argument and the one-failure computability characterization behind Theorem 12.15. The theorem here gives necessary conditions on the unrestricted input domain. |
| Chor–Israeli–Li [78]; Abrahamson [2]; Aspnes–Herlihy [16] | Randomized read/write agreement. Their algorithms use randomness beyond the deterministic model of the lower bounds in this chapter. |

Reference numbers follow Lynch’s bibliography.

<a id="section-12-7"></a>

## 12.7 · Exercise evidence

Lynch, pp. 392–395. Evidence is recorded for the parts used by the chapter proofs.

| Exercise | Scope | Evidence status | Chapter proof |
| --- | --- | --- | --- |
| 12.1 | Equivalence of all-input and per-port wait-free termination | Deferred | — |
| 12.2 | Failure-free read/write protocols with bivalent or all-univalent initializations | Deferred | — |
| 12.3 | Existence of decider executions, including for two processes | Deferred | — |
| 12.4 | Theorem 12.8 with weaker validity | Deferred | — |
| 12.5 | Single-failure and wait-free termination when stops occur only at startup | Deferred | — |
| 12.6 | Bivalent initialization for one-failure RMW agreement | Deferred | — |
| 12.7 | Single-cell compare-and-swap solution | Verified main-text dependency | 12.10 |
| 12.8 | Wait-free lower bound for interfering object types | Named operations verified. General form deferred. | 12.11 |
| 12.9 | Apply interference to the named operations | Verified main-text dependency | 12.11 |
| 12.10 | Decision mappings for set and approximate agreement | Verified main-text dependency | 12.12–12.14 |
| 12.11 | Set agreement with k−1 failures | Verified main-text dependency | 12.12 |
| 12.12 | Read/write set agreement lower bound with k failures | Verified main-text dependency | 12.13 |
| 12.13 | Two-process approximate agreement and its time analysis | Existence covered by the general algorithm. Specialized analysis deferred. | 12.14 |
| 12.14 | Arbitrary-population approximate agreement | Verified main-text dependency | 12.14 |
| 12.15 | Rounding approximate decisions to binary agreement | Deferred | — |
| 12.16 | Graphs of attainable decision vectors for two-process approximate agreement | Deferred | — |
| 12.17 | One-failure decision mapping adjacency and connectivity | Verified main-text dependency | [theorem_12_15](../DistributedAlgorithms/SharedMemory/ReadWriteDecisionMapping.lean#L1396) |
| 12.18 | Derive Theorem 12.8 from Theorem 12.15 | Deferred | — |
| 12.19 | Additional lower bounds from Theorem 12.15 | Deferred | — |
| 12.20 | A general computability characterization | Deferred | — |

Exercise numbering follows Lynch.

## Supporting definitions and lemmas

#### phaseDiam_initDiam_pow

The first publication shared by all current gathers gives a factor-of-two contraction.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementHistory.lean#L412)

```lean
theorem phaseDiam_initDiam_pow {H : History n} {ε : ℝ} (hV : ValidHistory H ε) (r : ℕ) :
    H.PhaseDiam r (H.initDiam / (2 : ℝ) ^ r) :=
  phaseDiam_pow hV (phaseDiam_zero_initDiam H) r
```

#### pub_in_decision_interval

The ordered reads make the decision guard cover later proposals even when their writers start late.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementHistory.lean#L444)

```lean
theorem pub_in_decision_interval {H : History n} {ε : ℝ} (hV : ValidHistory H ε)
    {d : Fin n} {r r' : ℕ} {vd : ℝ}
    (hdec : H.Decides ε d r vd) (hr : r ≤ r') :
    ∀ i t v, H.pub i r' = some (t, v) → vd - ε / 2 ≤ v ∧ v ≤ vd + ε / 2 := by
  obtain ⟨r0, rfl⟩ : ∃ r0, r = r0 + 1 := ⟨r - 1, by have := hdec.phase_pos; omega⟩
  have hsame : ∀ i t v, H.pub i (r0 + 1) = some (t, v) →
      vd - ε / 2 ≤ v ∧ v ≤ vd + ε / 2 :=
    succ_pub_in_Icc_of_base hV fun i t' v' hb => base_in_decision_interval hV hdec hb
  exact pub_in_Icc_of_le hV hr hsame
```

#### approximateAgreementMapping

Every output is between two inputs and every pair of outputs is within the common tolerance.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementSpec.lean#L14)

```lean
/-- Every decision lies between two input values, and every pair of decisions
is at distance at most the common tolerance. -/
def approximateAgreementMapping (n : Nat) (ε : ℝ) (positive : 0 < ε) :
    DecisionMapping n ℝ where
  allowed x d :=
    (∀ i, ∃ lo hi, x lo ≤ d i ∧ d i ≤ x hi) ∧
    (∀ i j, |d i - d j| ≤ ε)
  nonempty x := by
    classical
    by_cases h : Nonempty (Fin n)
    · let i₀ := Classical.choice h
      exact ⟨fun _ => x i₀, fun _ => ⟨i₀, i₀, le_rfl, le_rfl⟩,
        fun _ _ => by simpa using positive.le⟩
    · exact ⟨x, fun i => (h ⟨i⟩).elim, fun i => (h ⟨i⟩).elim⟩
```

#### history_valid

Program counters and the single-cell read rule recover each gather and its order in the legal execution.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L179)

```lean
theorem history_valid {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system)) :
    (toHistory r).ValidHistory ε := by
  classical
  constructor
  · intro i phase t' v' published
    have write := ((history_pub_iff run users).1 published).1
    have lt := (phase_start_lt_current n phase i).trans
      ((current_slot_lt_check n phase i).trans (check_lt_successor n phase))
    obtain ⟨t, _, before⟩ := performed_at_smaller_pc run users
      (i := i) (t := t') (write.2.2.symm ▸ lt)
    exact ⟨t, (control r t i).estimate, (history_pub_iff run users).2 ⟨before, rfl⟩⟩
  · intro i phase t v t' v' published later j
    have write := ((history_pub_iff run users).1 published).1
    have after := ((history_pub_iff run users).1 later).1
    change t < instructionTime r i (currentStart n phase + j.val)
    rw [← instructionTime_spec run users write]
    exact earlier_instructions_order run users after
      ((current_slot_lt_check n phase j).trans (check_lt_successor n phase))
      (phase_start_lt_current n phase j)
  · intro i phase t' v' later j k
    have after := ((history_pub_iff run users).1 later).1
    exact earlier_instructions_order run users after
      ((next_slot_lt_check n phase k).trans (check_lt_successor n phase))
      (current_slot_lt_next n phase j k)
  · intro i phase t' v' later j
    exact instruction_before_at run users ((history_pub_iff run users).1 later).1
      ((current_slot_lt_check n phase j).trans (check_lt_successor n phase))
  · intro i phase t' v' later j
    exact instruction_before_at run users ((history_pub_iff run users).1 later).1
      ((next_slot_lt_check n phase j).trans (check_lt_successor n phase))
  · intro i phase t' v' later
    obtain ⟨write, value⟩ := (history_pub_iff run users).1 later
    obtain ⟨u, _, check, _, chosen⟩ := check_before_successor run users write
    rw [← value, chosen]
    unfold chooseEstimate
    rw [current_gather run users check, next_gather run users check]
    have current := check_current_nonempty run users check
    by_cases next : ((toHistory r).nextGather i phase).Nonempty
    · simp [midpoint, Kernel.midpoint, next]
    · simp [midpoint, Kernel.midpoint, current, next]
  · intro i phase t v t' v' published later
    obtain ⟨write, value⟩ := (history_pub_iff run users).1 published
    obtain ⟨u, _, check, failed, _⟩ :=
      check_before_successor run users ((history_pub_iff run users).1 later).1
    have estimate : (control r u i).estimate = v :=
      (estimate_at_check run users write check).trans value
    by_contra noWitness
    apply failed
    refine ⟨Nat.succ_pos _, ?_⟩
    rw [previous_gather run users check, estimate]
    intro x seen
    exact le_of_not_gt (fun big => noWitness ⟨x, seen, big⟩)
```

#### program

Each instruction uses only local state and, for a read, the value of one register.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteApproximateAgreement.lean#L79)

```lean
noncomputable def program (n : Nat) (ε : ℝ) :
    Program n (Address n) (Option ℝ) Local ℝ where
  initState := fun _ => initialLocal
  initHeap := fun _ => none
  stepOp := stepOp ε
```

#### register_spec

A read sees exactly the publication for that owner and phase if it has already occurred.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteApproximateAgreementHistory.lean#L394)

```lean
theorem register_spec {r : Run n} (run : r.IsExecution (machine n ε).system)
    (users : UserWellFormed (r.observable (machine n ε).system))
    (time : Nat) (i : Fin n) (phase : Nat) (v : ℝ) :
    register r time (i, phase) = some v ↔ ∃ t < time, Published r t i phase v := by
  induction time with
  | zero =>
    have origin : r.start = (machine n ε).start := run.1
    simp [register, Path.stateAt, origin, StoppingSchedule.Machine.start,
      Program.stoppingMachine, Program.initConfig, program]
  | succ time ih =>
    have unchanged (same : register r (time + 1) (i, phase) = register r time (i, phase))
        (noWrite : ¬ Published r time i phase v) :
        register r (time + 1) (i, phase) = some v ↔
          ∃ t < time + 1, Published r t i phase v := by
      rw [same, ih]
      constructor
      · rintro ⟨t, ht, pub⟩
        exact ⟨t, by omega, pub⟩
      · rintro ⟨t, ht, pub⟩
        have lt : t < time := by
          by_contra bad
          have eq : t = time := by omega
          exact noWrite (eq ▸ pub)
        exact ⟨t, lt, pub⟩
    cases hit : r.events.get? time with
    | none =>
      exact unchanged (by simp [register, Path.stateAt, hit])
        (by simp [Published, AtInstruction, Takes, Occurs, hit])
    | some event =>
      obtain ⟨a, s⟩ := event
      have atS : r.stateAt (time + 1) = s := by simp [Path.stateAt, hit]
      have step : (machine n ε).Step (r.stateAt time) a s := run.2 time a s hit
      cases step with
      | init j u =>
        apply unchanged
        · classical
          simp only [register, atS]
          unfold StoppingSchedule.Machine.input
          split <;> rfl
        · simp [Published, AtInstruction, Takes, Occurs, hit, owner]
      | stop j =>
        exact unchanged (by simp only [register, atS]; rfl)
          (by simp [Published, AtInstruction, Takes, Occurs, hit, owner])
      | run j started live =>
        have noWrite (opNo : ∀ v' next,
            stepOp ε j (control r time j) ≠ .write (i, phase) v' next) :
            ¬ Published r time i phase v := by
          rintro ⟨⟨⟨a, ⟨s, sameHit⟩, who⟩, alive, counter⟩, value⟩
          have label := congrArg Prod.fst (Option.some.inj (sameHit.symm.trans hit))
          have eq : i = j := by
            change a = (machine n ε).action (r.stateAt time).data j at label
            rw [label, (machine n ε).owner_action] at who
            exact (Option.some.inj who).symm
          subst j
          exact opNo _ _ (writeAt_phase alive counter)
        have expose : register r (time + 1) (i, phase) =
            ((program n ε).stepConfig (r.stateAt time).data j).heap (i, phase) := by
          rw [register, atS]
          rfl
        cases op : stepOp ε j ((r.stateAt time).data.locals j) with
        | read addr resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | decide value resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | noop resume =>
          exact unchanged (by rw [expose]; simp [Program.stepConfig, program, op, register])
            (noWrite (by simp [control, op]))
        | write addr value resume =>
          by_cases address : addr = (i, phase)
          · subst addr
            obtain ⟨alive, eq, counter, valueEq⟩ := write_op_inverse op
            dsimp at eq
            subst j
            have thisStep : AtInstruction r time i (phase * phaseLength n) :=
              ⟨⟨_, ⟨_, hit⟩, (machine n ε).owner_action _ _⟩, alive, counter⟩
            rw [expose]
            simp only [Program.stepConfig, program, op, Function.update_self]
            rw [valueEq, Option.some.injEq]
            constructor
            · intro same
              exact ⟨time, by omega, thisStep, same⟩
            · rintro ⟨t, _, prior, same⟩
              obtain rfl := instruction_unique run users thisStep prior
              exact same
          · exact unchanged (by rw [expose]; simp [Program.stepConfig, program,
              op, register, Function.update_of_ne (Ne.symm address)]) (noWrite (by simp [control, op, address]))
```

#### theorem_12_14

A deterministic read/write program satisfies the decision mapping and wait-free termination for every positive tolerance.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L444)

```lean
/-- Lynch, *Distributed Algorithms* (1996), §12.5.3, Theorem 12.14.
For arbitrary finite populations and positive tolerance, an actual
deterministic single-writer, multi-reader atomic read/write program solves
approximate agreement. All decisions, including those of ports that stop,
obey pairwise approximation and validity with respect to earlier inputs.
A fair surviving initialized port decides even if some inputs never arrive. -/
theorem theorem_12_14 (n : Nat) (ε : ℝ) (positive : 0 < ε) :
    (∀ w, IsTrace (machine n ε).system w → UserWellFormed w →
      SetAgreement.TraceDecisionSafety (approximateAgreementMapping n ε positive) w ∧
      TraceIntervalValidity w ∧ TraceApproximation ε w) ∧
    (∀ w, IsFairTrace (machine n ε).tasks w → UserWellFormed w →
      StoppingRMWAgreement.WaitFreeTermination w) := by
  constructor
  · intro w trace users
    have ports := trace_port_well_formed trace users
    have valid : TraceIntervalValidity w := trace_interval_validity trace users
    have approx : TraceApproximation ε w := trace_approximation positive trace users
    exact ⟨⟨ports, traceDecisionValidity_of_properties positive ports valid approx⟩, valid, approx⟩
  · intro w trace users
    exact StoppingRMWAgreement.perPortProgress_implies_waitFree
      (trace_per_port_progress positive trace users)
```

#### trace_per_port_progress

A surviving initialized port decides on every fair run, even when some peer inputs never arrive.

[Lean source](../DistributedAlgorithms/SharedMemory/ApproximateAgreementTrace.lean#L432)

```lean
theorem trace_per_port_progress {w : Word (Action n ℝ)} (positive : 0 < ε)
    (trace : IsFairTrace (machine n ε).tasks w) (users : UserWellFormed w) :
    StoppingRMWAgreement.PerPortProgress w := by
  obtain ⟨r, fair, rfl⟩ := trace
  rintro i ⟨k, v, input⟩ survives
  obtain ⟨t, _, init⟩ := ((machine n ε).observable_get?_iff rfl k).1 input
  have alive : ¬ ∃ q, Occurs r q (.stop i) := by
    rintro ⟨q, stopped⟩
    exact survives ⟨_, observed_at (ε := ε) rfl stopped⟩
  obtain ⟨u, x, decided⟩ := received_survivor_decides fair users positive init alive
  exact ⟨_, x, observed_at (ε := ε) rfl decided⟩
```

#### virtCfgAt_invariant

The virtual state replays operations in canonical order. At every virtual read, its values equal the most recent preceding writes.

[Lean source](../DistributedAlgorithms/SharedMemory/BGSnapshotReplay.lean#L1457)

```lean
/-- Main operational replay theorem: for every physical time `t`, the sorted prefix of
canonically timed completed events through `t` replays legally on `virtInput` and its
memory matches `sampleWrites (runCfg t).memory` (including version 0). -/
theorem virtCfgAt_invariant {n k : Nat} {Input Local Shared V : Type}
    (T : SnapshotProgram n Input Local Shared V) (hn : 0 < n)
    (hlc : LeastCommittedSlotVal (k + 1) (AgreementVal n k Input Shared))
    (inputs : Fin (k + 1) → Input) (σ : Nat → Fin (k + 1)) (t : Nat) :
    ReplayInv T hn hlc inputs σ t := by
  induction t with
  | zero =>
      have hver0 : ∀ j : Fin n, (sampleWrites (runCfg T hn inputs σ 0).memory j).version = 0 := by
        intro j
        have hsrc := sampleWrites_source (runCfg T hn inputs σ 0).memory j
        have hinit : ((runCfg T hn inputs σ 0).memory
            (sampleWrites (runCfg T hn inputs σ 0).memory j).source).writes j =
              ⟨0, T.initMemory j⟩ := rfl
        rw [hinit] at hsrc
        exact (congrArg WriteEntry.version hsrc).symm
      refine ⟨?_, ?_, ?_⟩
      · intro j
        have hw0 := writeVersionInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ 0)
        have hval := sampleWrites_zero_eq_init T hw0 j (hver0 j)
        simpa [virtCfgAt, schedBefore, eventsBefore, SnapshotConfig.init] using hval.symm
      · intro j _
        exact ⟨rfl, hver0 j⟩
      · intro j t_init inp hs
        have hvi := virtInput_eq_of_settled T hn inputs σ hs
        refine ⟨t_init, ?_⟩
        rw [hver0 j]
        simpa [countBefore, virtCfgAt, schedBefore, eventsBefore, SnapshotConfig.init, hvi] using
          VirtReplay.init hs
  | succ t ih =>
      rcases ih with ⟨hmem, hzero, hrep⟩
      unfold ReplayInv
      cases hev : eventAtTime T hn hlc inputs σ t with
      | none =>
          have hnone := (eventAtTime_eq_none_iff T hn hlc inputs σ t).mp hev
          have hsw : ∀ j : Fin n,
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version =
                (sampleWrites (runCfg T hn inputs σ t).memory j).version ∧
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value =
                (sampleWrites (runCfg T hn inputs σ t).memory j).value := by
            intro j
            rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t j with
              hsame | ⟨s, hc, _, _, _, _, hct, _⟩
            · exact hsame
            · exact absurd hct (hnone ⟨(j, s), hc⟩)
          rw [virtCfgAt_succ_none T hn hlc inputs σ hev]
          refine ⟨?_, ?_, ?_⟩
          · intro j
            rw [(hsw j).2]
            exact hmem j
          · intro j hcnt
            simp only [countBefore, hev] at hcnt
            rw [(hsw j).1]
            exact hzero j hcnt
          · intro j t_init inp hs
            simp only [countBefore, hev]
            rw [(hsw j).1]
            exact hrep j t_init inp hs
      | some e =>
          have ht := (eventAtTime_eq_some_iff T hn hlc inputs σ t e).mp hev
          have hs_eq := eventAtTime_step_eq_countBefore T hn hlc inputs σ hev
          rcases e with ⟨⟨j, s⟩, hcomp⟩
          dsimp only at ht hs_eq
          have hqual := canonTime_spec T hn hlc inputs σ ⟨(j, s), hcomp⟩
          dsimp only at hqual
          rw [ht] at hqual
          rcases hqual with ⟨vlocal, wc, hmode, hcur, hv, hop_qual⟩
          have hr_t : VirtReplay T (runCfg T hn inputs σ t) j s vlocal wc :=
            virtReplayInvariant_reachable T hn inputs (runCfg_reachable T hn inputs σ t)
              (σ t) j vlocal s wc hv
          rcases virtReplay_has_init hr_t with ⟨inp₀, hs₀⟩
          have hrep_j := hrep j t inp₀ hs₀
          rw [← hs_eq] at hrep_j
          obtain ⟨hstate_j, hwc_j⟩ :=
            everVirtReplay_unique T hn inputs σ hrep_j ⟨t, hr_t⟩
          have hsw_ne : ∀ u : Fin n, u ≠ j →
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory u).version =
                (sampleWrites (runCfg T hn inputs σ t).memory u).version ∧
              (sampleWrites (runCfg T hn inputs σ (t + 1)).memory u).value =
                (sampleWrites (runCfg T hn inputs σ t).memory u).value := by
            intro u hne
            rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t u with
              hsame | ⟨s', hc', _, _, _, _, hct', _⟩
            · exact hsame
            · have hinj := canonTime_injective T hn hlc inputs σ (hct'.trans ht.symm)
              exact absurd (congrArg (fun x => x.1.1) hinj) hne
          rw [virtCfgAt_succ_some T hn hlc inputs σ hev]
          dsimp only
          cases hop : T.op j vlocal with
          | put val next =>
              have hput_mem :
                  (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version = wc + 1 ∧
                  (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).value = val := by
                have hput := simStep_put_writes T hn hmode hcur hv hop
                rw [← runCfg_succ] at hput
                have hver_p :
                    (((runCfg T hn inputs σ (t + 1)).memory (σ t)).writes j).version = wc + 1 :=
                  congrArg WriteEntry.version hput.1
                have hge : wc + 1 ≤ (sampleWrites (runCfg T hn inputs σ (t + 1)).memory j).version := by
                  rw [← hver_p]
                  exact sampleWrites_max (runCfg T hn inputs σ (t + 1)).memory j (σ t)
                rcases maxVersion_step_unchanged_or_canonPut T hn hlc inputs σ t j with
                  ⟨hsame_v, _⟩ | ⟨s', hc', vl', next', wc', val', hct', _, _, hv', hop', hwc', hv1', hval1'⟩
                · omega
                · have hinj := canonTime_injective T hn hlc inputs σ (hct'.trans ht.symm)
                  have hs' : s' = s := congrArg (fun x => x.1.2) hinj
                  subst s'
                  have hr' := virtReplayInvariant_reachable T hn inputs
                    (runCfg_reachable T hn inputs σ t) (σ t) j vl' s wc' hv'
                  obtain ⟨hvl_eq, hwc_eq⟩ := virtReplay_unique_across_time T hn inputs σ hr' hr_t
                  subst vl'
                  rw [hwc_eq] at hv1'
                  rw [hop] at hop'
                  injection hop' with hval_eq _
                  exact ⟨hv1', hval1'.trans hval_eq.symm⟩
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j next
                      memory := setAt (virtCfgAt T hn hlc inputs σ t).memory j val
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                by_cases huj : u = j
                · subst huj
                  simp [setAt_self, hput_mem.2]
                · simp [setAt_ne _ huj, (hsw_ne u huj).2, hmem u]
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj, (hsw_ne u huj).1]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, hput_mem.1, ← hs_eq]
                  exact ⟨t, VirtReplay.put hr_t hop⟩
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj, (hsw_ne u huj).1]
                  exact hrep u t_init inp hs
          | read cont =>
              rw [hop] at hop_qual
              rcases hop_qual with ⟨hph_idle, t_set, hset⟩
              have hmem_eq :
                  (runCfg T hn inputs σ (t + 1)).memory = (runCfg T hn inputs σ t).memory := by
                rw [runCfg_succ]
                exact simStep_read_idle_memory T hn hmode hcur hv hop hph_idle
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j
                        (cont (virtCfgAt T hn hlc inputs σ t).memory)
                      memory := (virtCfgAt T hn hlc inputs σ t).memory
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg, hmem_eq]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                exact hmem u
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, ← hs_eq, hwc_j]
                  have hmem_fn : (virtCfgAt T hn hlc inputs σ t).memory =
                      fun w => (sampleWrites (runCfg T hn inputs σ t).memory w).value :=
                    funext hmem
                  rw [hmem_fn]
                  refine ⟨max t t_set, ?_⟩
                  exact VirtReplay.read
                    (virtReplay_mono T hn inputs σ hr_t (Nat.le_max_left t t_set))
                    hop
                    (settled_mono T hn inputs σ hset (Nat.le_max_right t t_set))
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj]
                  exact hrep u t_init inp hs
          | decide val next =>
              have hdec := simStep_decide_effect T hn hmode hcur hv hop
              have hmem_eq :
                  (runCfg T hn inputs σ (t + 1)).memory = (runCfg T hn inputs σ t).memory := by
                rw [runCfg_succ]
                exact hdec.2.1
              have hstep_cfg :
                  snapshotStep T (virtCfgAt T hn hlc inputs σ t) j =
                    { state := setAt (virtCfgAt T hn hlc inputs σ t).state j next
                      memory := (virtCfgAt T hn hlc inputs σ t).memory
                      decisions := (virtCfgAt T hn hlc inputs σ t).decisions ++ [⟨j, val⟩] } := by
                simp [snapshotStep, hstate_j, hop]
              rw [hstep_cfg, hmem_eq]
              refine ⟨?_, ?_, ?_⟩
              · intro u
                exact hmem u
              · intro u hcnt
                simp only [countBefore, hev] at hcnt
                by_cases huj : u = j
                · subst huj
                  simp at hcnt
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte] at hcnt
                  simp [setAt_ne _ huj]
                  exact hzero u hcnt
              · intro u t_init inp hs
                simp only [countBefore, hev]
                by_cases huj : u = j
                · subst huj
                  simp only [↓reduceIte, setAt_self, ← hs_eq, hwc_j]
                  exact ⟨t, VirtReplay.decide hr_t hop⟩
                · have hne : j ≠ u := Ne.symm huj
                  simp only [hne, ↓reduceIte, setAt_ne _ huj]
                  exact hrep u t_init inp hs
          | noop =>
              rw [hop] at hop_qual
              exact False.elim hop_qual
```

#### bg_snapshot_reduction

A snapshot solution that tolerates k stops yields a solution on k+1 simulators.

[Lean source](../DistributedAlgorithms/SharedMemory/BGSnapshotReduction.lean#L166)

```lean
/-- A protocol that tolerates k stopping failures in a larger snapshot population
would do so with k+1 simulators. -/
theorem bg_snapshot_reduction (hsize : k < n) (noNoop : ∀ j st, T.op j st ≠ .noop)
    (sol : SnapshotSolution T k) : SnapshotSolution (bgSimProgram (k := k) T hn) k :=
  bg_solution_of_replay T hn hsize noNoop sol (fun u σ => ⟨legalReplay T hn u σ hsize noNoop⟩)
```

#### runAt_bounded_permanent_blocks

Each stopped simulator can leave one agreement instance permanently unsafe. Every continuing simulator eventually clears each of its unsafe proposals.

[Lean source](../DistributedAlgorithms/SharedMemory/BGSnapshotProgress.lean#L441)

```lean
/-- Outside at most k virtual actors, every individual safe-agreement instance
eventually stays free of unsafe proposals. Each stopped physical simulator can
hold one pending instance, and every continuing simulator clears each unsafe phase. -/
theorem runAt_bounded_permanent_blocks (stopped : Finset (Fin (k + 1)))
    (few : stopped.card ≤ k) (active : ∀ p, p ∉ stopped → Cofinal σ p) :
    ∃ blocked : Finset (Fin n), blocked.card ≤ k ∧
      ∀ key : InstanceKey n, key.vproc ∉ blocked →
        ∃ b, ∀ t ≥ b, ∀ p, ¬ IsUnsafeAt (runAt T hn inputs σ t) p key := by
  classical
  let crashed := stopped.filter (fun p => ¬ Cofinal σ p)
  have alive (p : Fin (k + 1)) (hp : p ∉ crashed) : Cofinal σ p := by
    by_cases dead : Cofinal σ p
    · exact dead
    · exact False.elim (hp (Finset.mem_filter.mpr ⟨by
        by_contra h; exact dead (active p h), dead⟩))
  obtain ⟨s, stoppedAfter⟩ := uniform_finset_bound crashed (fun p t => σ t ≠ p)
    (fun p hp => finite_stop_time σ p (Finset.mem_filter.mp hp).2)
  let covers (p : Fin (k + 1)) : Fin n :=
    match ((runAt T hn inputs σ s).state p).mode with
    | .inPropose key => key.vproc
    | _ => ⟨0, hn⟩
  let blocked := crashed.image covers
  refine ⟨blocked, (Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans few)), ?_⟩
  intro key avoid
  have settles (p : Fin (k + 1)) :
      ∃ b, ∀ t ≥ b, ¬ IsUnsafeAt (runAt T hn inputs σ t) p key := by
    by_cases hp : p ∈ crashed
    · refine ⟨s, fun t ht hUnsafe => ?_⟩
      have eq := runAt_local_eq_of_absent T hn inputs σ p ht
        (fun u lo _ => stoppedAfter p hp u lo)
      have mode := (isUnsafeAt_iff_mode T hn inputs (runAt_reachable T hn inputs σ t) p key).mp hUnsafe
      rw [eq] at mode
      have cover : covers p = key.vproc := by simp [covers, mode]
      exact avoid (Finset.mem_image.mpr ⟨p, hp, cover⟩)
    · exact runAt_cofinal_eventually_safe T hn inputs σ p key (alive p hp)
  obtain ⟨bound, hbound⟩ := uniform_finset_bound Finset.univ
    (fun p t => ¬ IsUnsafeAt (runAt T hn inputs σ t) p key) (fun p _ => settles p)
  exact ⟨bound, fun t ht p => hbound p (Finset.mem_univ p) t ht⟩
```

#### step_iff_rmw

Comparing against the empty marker gives the same return and state update as the RMW access.

[Lean source](../DistributedAlgorithms/SharedMemory/CompareAndSwapAgreement.lean#L147)

```lean
/-- Every CAS transition is equivalent to the corresponding stopping-RMW
transition. -/
theorem step_iff_rmw {s : State n V} {a : Action n V} {t : State n V} :
    Step s a t ↔ StoppingRMWAgreement.Step s a t := by
  cases a with
  | init _ _ => rfl
  | stop _ => rfl
  | access i =>
    constructor
    · rintro ⟨live, acc, hst⟩
      exact ⟨live, (access_iff_rmw s.base t.base i).mp acc, hst⟩
    · rintro ⟨live, acc, hst⟩
      exact ⟨live, (access_iff_rmw s.base t.base i).mpr acc, hst⟩
  | decide _ _ => rfl
```

#### theorem_12_10

The CAS-only algorithm satisfies the Chapter 12 trace safety and wait-free termination contract.

[Lean source](../DistributedAlgorithms/SharedMemory/CompareAndSwapAgreement.lean#L277)

```lean
/-- Lynch (1996), §12.4, Theorem 12.10 and Exercise 12.7. Using a single
compare-and-swap variable, the `n`-process algorithm satisfies agreement safety
on all traces with one-shot user inputs and wait-free termination on all fair
traces. -/
theorem theorem_12_10 :
    (∀ w : Word (Action n V), IsTrace (system (n := n) (V := V)) w →
      UserWellFormed w → UserWellFormed w ∧ TraceSafety w) ∧
    (∀ w : Word (Action n V), IsFairTrace (tasks (n := n) (V := V)) w →
      WaitFreeTermination w) :=
  ⟨fun w tr users =>
      (StoppingRMWAgreement.theorem_12_9 (n := n) (V := V)).1 w
        (isTrace_iff_rmw.mp tr) users,
    fun w tr =>
      (StoppingRMWAgreement.theorem_12_9 (n := n) (V := V)).2 w
        (isFairTrace_iff_rmw.mp tr)⟩
```

#### theorem_12_15

One-failure read/write solvability implies an attainable submapping with adjacent-input witnesses and connected decision fibers.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteDecisionMapping.lean#L1389)

```lean
/-- **Theorem 12.15** (Lynch 1996, §12.5.3, p. 391; proved via Exercise 12.17, p. 395):
if a general decision mapping `D` over arbitrary port values `V` is solvable with
1-failure termination by a deterministic asynchronous atomic MWMR read/write program `P`,
then there exists a nonempty submapping `D'` with `D'(w) ⊆ D(w)` for every `w` such that:
1. whenever input vectors `w` and `w'` differ in exactly one coordinate, there exist
   `y ∈ D'(w)` and `y' ∈ D'(w')` differing in at most one coordinate; and
2. for every input vector `w`, the Hamming-1 graph defined by `D'(w)` is connected. -/
theorem theorem_12_15
    (D : DecisionMapping n V) (P : Program n Addr Val Local V)
    (hsol : Solves D P) :
    ∃ D' : DecisionMapping n V,
      (∀ w y, D'.allowed w y → D.allowed w y) ∧
      (∀ w w', DiffersAtOne w w' →
        ∃ y y', D'.allowed w y ∧ D'.allowed w' y' ∧ DiffersAtMostOne y y') ∧
      (∀ w, VectorGraphConnected (D'.allowed w)) :=
  scheduled_theorem_12_15 D P (schedule_contract D P hsol)
```

#### schedule_contract

The original trace contract transfers safety to every schedule and termination to cofinal actors under the stopping bound.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteSetAgreement.lean#L37)

```lean
theorem schedule_contract (P : Program n Addr Val Local V) (hk : 0 < k)
    (solution : Solves P hk) : ScheduledSolution P hk := by
  have run (u : Fin n → V) (σ : Schedule n) :
      (∃ d, (kAgreementMapping k hk n V).allowed u d ∧
        ∀ r v, P.execDecision u σ r = some v → d (σ r) = v) ∧
      (∀ stopped : Finset (Fin n), stopped.card ≤ k →
        (∀ i, i ∉ stopped → Cofinal σ i) →
        ∀ i, Cofinal σ i →
          ∃ r, σ r = i ∧ ∃ v, P.execDecision u σ r = some v) := by
    let M := P.stoppingMachine
    let cuts := finiteCuts σ
    let w := M.trace u cuts
    have wellFormed : UserWellFormed w := M.trace_wellFormed u cuts
    have allInit : AllInit w := by
      intro i
      obtain ⟨r, hr⟩ := M.trace_has_input u cuts i
      exact ⟨r, u i, hr⟩
    constructor
    · have safety := solution.1 w (M.trace_isTrace u cuts) wellFormed
      obtain ⟨d, hd, decisionAgreement⟩ := safety.2 allInit u (fun h => (M.trace_input_value u cuts h).symm)
      refine ⟨d, hd, ?_⟩
      intro r v hr
      have step : M.output (M.config u σ r) (σ r) = some v := by
        rw [P.stoppingMachine_config]
        exact hr
      obtain ⟨j, hj⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, step⟩
      exact decisionAgreement hj
    · intro stopped bound cofinal i hi
      have count : StoppingRMWAgreement.stoppedCount w ≤ k := by
        refine (Finset.card_le_card ?_).trans bound
        intro j hj
        by_contra hn
        exact M.cofinal_survives u cuts (cofinal j hn)
          (StoppingRMWAgreement.mem_stoppedPorts.mp hj)
      have term := solution.2 w (M.trace_isFairTrace u cuts) wellFormed
      obtain ⟨j, v, hj⟩ := term allInit count i (M.cofinal_survives u cuts hi)
      obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨j, hj⟩
      have step : M.output (M.config u σ r) (σ r) = some v := hr.symm ▸ hv
      rw [P.stoppingMachine_config] at step
      exact ⟨r, hr, v, step⟩
  exact ⟨fun u σ => (run u σ).1, fun u σ => (run u σ).2⟩
```

#### theorem_12_13

With positive k, more than k processes and k+1 available values, the trace contract for k-agreement and k-failure termination is impossible.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteSetAgreementImpossibility.lean#L16)

```lean
/-- For positive `k`, more than `k` processes and at least `k+1` input values,
atomic multi-writer, multi-reader read/write registers cannot solve `k`-agreement
with `k` stopping failures. Safety is required on ordinary legal traces and
termination on fair traces under the stopping bound. -/
theorem theorem_12_13 {n k : Nat} {Addr Val Local V : Type} [DecidableEq Addr] [Inhabited V]
    (P : Program n Addr Val Local V) (positive : 0 < k) (population : k < n)
    (labels : Fin (k + 1) ↪ V) :
    ¬ ReadWriteSetAgreement.Solves P positive := by
  intro solution
  have hn : 0 < n := Nat.zero_lt_of_lt population
  have source := ReadWriteSetAgreement.schedule_contract P positive solution
  have snapshot := ReadWriteToSnapshot.compiled_snapshotSolution P hn source
  have reduced := BGSnapshotSimulation.bg_snapshot_reduction (ReadWriteToSnapshot.compileProgram P)
    hn population (ReadWriteToSnapshot.compileProgram_op_ne_noop P) snapshot
  exact SnapshotToWeaklySynchronous.snapshot_minimal_kAgreement_impossible _ labels reduced
```

#### lemma_12_7

From any bivalent input-first prefix and any designated process, some finite extension followed by that process’s step is still bivalent.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteSingleFailure.lean#L220)

```lean
/-- **Lemma 12.7** (Lynch 1996, pp. 383–386): from any bivalent, initialized, failure-free
finite prefix `π` and any process `i`, there exists a finite extension `τ` such that
`π ++ τ ++ [i]` remains bivalent. -/
theorem lemma_12_7
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n) (spec : OneStopAgreementSpec P)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π) (i : Fin n) :
    ∃ τ : List (Fin n), P.Bivalent inputs (π ++ τ ++ [i]) := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  by_contra hno
  have huniv : ∀ τ : List (Fin n), P.Univalent inputs (π ++ τ ++ [i]) := by
    intro τ
    rcases lemma_12_2 hn0 (spec.termination none) inputs (π ++ τ ++ [i]) with h | hb
    · exact h
    · exact False.elim (hno ⟨τ, hb⟩)
  obtain ⟨v₀, hv₀⟩ := huniv []
  have h_base : P.Valent inputs (π ++ [i]) v₀ := by
    simpa using hv₀
  have hcan_opp : P.CanDecide inputs π (!v₀) := by
    cases v₀ with
    | false => exact hbiv.2
    | true => exact hbiv.1
  obtain ⟨ρ, hρ⟩ := hcan_opp
  have h_end_opp : P.Valent inputs (π ++ ρ ++ [i]) (!v₀) := by
    apply valent_of_prefixDecided spec
    exact P.prefixDecided_append_right inputs (π ++ ρ) [i] (!v₀) hρ
  have h_not_end : ¬ P.Valent inputs (π ++ ρ.take ρ.length ++ [i]) v₀ := by
    rw [List.take_length]
    intro hv
    have hcontra : v₀ = !v₀ := h_end_opp.2 v₀ hv.1
    cases v₀ <;> cases hcontra
  have h_start : P.Valent inputs (π ++ ρ.take 0 ++ [i]) v₀ := by
    simpa using h_base
  obtain ⟨k, hk, hqk, hqnext⟩ :=
    exists_transition (Q := fun m => P.Valent inputs (π ++ ρ.take m ++ [i]) v₀)
      ρ.length h_start h_not_end
  let π' : List (Fin n) := π ++ ρ.take k
  let j : Fin n := ρ[k]'hk
  have h_i : P.Valent inputs (π' ++ [i]) v₀ := hqk
  have htake_eq : π ++ ρ.take (k + 1) = π' ++ [j] := by
    rw [List.take_succ_eq_append_getElem hk, ← List.append_assoc]
  have h_ji : P.Valent inputs (π' ++ [j] ++ [i]) (!v₀) := by
    obtain ⟨w, hw⟩ := huniv (ρ.take (k + 1))
    have hne : w ≠ v₀ := by
      intro heq
      subst heq
      exact hqnext hw
    have hw_eq : w = !v₀ := by
      cases w <;> cases v₀ <;> first | rfl | exact False.elim (hne rfl)
    subst hw_eq
    rwa [htake_eq] at hw
  have hv_ne : v₀ ≠ !v₀ := by
    cases v₀ <;> simp
  -- Case 1: intervening step is by `i` itself (contradicted by monotonicity of valence).
  by_cases hji : i = j
  · rw [← hji] at h_ji
    have hcan : P.CanDecide inputs (π' ++ [i]) (!v₀) := by
      rcases h_ji.1 with ⟨τ, hτ⟩
      exact ⟨[i] ++ τ, by rwa [← List.append_assoc]⟩
    exact hv_ne (h_i.2 (!v₀) hcan).symm
  -- Case 2: `i ≠ j`.
  -- The common prefix `π'` cannot contain a decision since it extends to opposite valences.
  have hnodec_π' : ∀ b : Bool, ¬ P.PrefixDecided inputs π' b := by
    intro b hdec
    have h1 : b = v₀ := h_i.2 b ⟨[], by
      rw [List.append_nil]
      exact P.prefixDecided_append_right inputs π' [i] b hdec⟩
    have h2 : b = !v₀ := h_ji.2 b ⟨[], by
      rw [List.append_nil, List.append_assoc]
      exact P.prefixDecided_append_right inputs π' ([j] ++ [i]) b hdec⟩
    exact hv_ne (h1.symm.trans h2)
  let c : Config n Addr Val State := P.runConfig (P.initConfig inputs) π'
  have h_ij : P.Valent inputs (π' ++ [i] ++ [j]) v₀ :=
    valent_append hn0 spec h_i
  have hci_eq : P.runConfig (P.initConfig inputs) (π' ++ [i]) = P.stepConfig c i := by
    rw [P.runConfig_append]; rfl
  have hcj_eq : P.runConfig (P.initConfig inputs) (π' ++ [j]) = P.stepConfig c j := by
    rw [P.runConfig_append]; rfl
  have hcij_eq : P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]) =
      P.stepConfig (P.stepConfig c i) j := by
    rw [P.runConfig_append, hci_eq]; rfl
  have hcji_eq : P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]) =
      P.stepConfig (P.stepConfig c j) i := by
    rw [P.runConfig_append, hcj_eq]; rfl
  -- Neither `i` nor `j` can immediately decide from `c`, since decision steps are local and
  -- would emit the same decision value in both opposite-valent extensions.
  have hnd_i : (P.stepOp i (c.locals i)).decision? = none := by
    cases hopi : P.stepOp i (c.locals i) with
    | read _ _ => rfl
    | write _ _ _ => rfl
    | noop _ => rfl
    | decide b next =>
        have hdec_i : P.PrefixDecided inputs (π' ++ [i]) b := by
          apply P.prefixDecided_of_suffix inputs π' [i] b
          refine ⟨P.stepEvent c i,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision c i = some b
          rw [P.stepDecision_eq_op_decision, hopi]
          rfl
        have hdec_ji : P.PrefixDecided inputs (π' ++ [j] ++ [i]) b := by
          apply P.prefixDecided_of_suffix inputs (π' ++ [j]) [i] b
          rw [hcj_eq]
          refine ⟨P.stepEvent (P.stepConfig c j) i,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision (P.stepConfig c j) i = some b
          rw [P.stepDecision_eq_op_decision, stepConfig_locals_ne P c hji, hopi]
          rfl
        have hb1 : b = v₀ := h_i.2 b ⟨[], by rwa [List.append_nil]⟩
        have hb2 : b = !v₀ := h_ji.2 b ⟨[], by rwa [List.append_nil]⟩
        exact False.elim (hv_ne (hb1.symm.trans hb2))
  have hnd_j : (P.stepOp j (c.locals j)).decision? = none := by
    cases hopj : P.stepOp j (c.locals j) with
    | read _ _ => rfl
    | write _ _ _ => rfl
    | noop _ => rfl
    | decide b next =>
        have hdec_j : P.PrefixDecided inputs (π' ++ [j]) b := by
          apply P.prefixDecided_of_suffix inputs π' [j] b
          refine ⟨P.stepEvent c j,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision c j = some b
          rw [P.stepDecision_eq_op_decision, hopj]
          rfl
        have hdec_ji : P.PrefixDecided inputs (π' ++ [j] ++ [i]) b :=
          P.prefixDecided_append_right inputs (π' ++ [j]) [i] b hdec_j
        have hdec_ij : P.PrefixDecided inputs (π' ++ [i] ++ [j]) b := by
          apply P.prefixDecided_of_suffix inputs (π' ++ [i]) [j] b
          rw [hci_eq]
          refine ⟨P.stepEvent (P.stepConfig c i) j,
            by rw [P.runEvents_singleton]; exact List.mem_singleton.mpr rfl, ?_⟩
          change P.stepDecision (P.stepConfig c i) j = some b
          rw [P.stepDecision_eq_op_decision, stepConfig_locals_ne P c (Ne.symm hji), hopj]
          rfl
        have hb1 : b = v₀ := h_ij.2 b ⟨[], by rwa [List.append_nil]⟩
        have hb2 : b = !v₀ := h_ji.2 b ⟨[], by rwa [List.append_nil]⟩
        exact False.elim (hv_ne (hb1.symm.trans hb2))
  have hnodec_i : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [i]) b :=
    not_prefixDecided_append_nonDecide P inputs π' i hnodec_π' hnd_i
  have hnodec_j : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [j]) b :=
    not_prefixDecided_append_nonDecide P inputs π' j hnodec_π' hnd_j
  have hnodec_ij : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [i] ++ [j]) b :=
    not_prefixDecided_append_nonDecide P inputs (π' ++ [i]) j hnodec_i (by
      rw [hci_eq, stepConfig_locals_ne P c (Ne.symm hji)]
      exact hnd_j)
  have hnodec_ji : ∀ b : Bool, ¬ P.PrefixDecided inputs (π' ++ [j] ++ [i]) b :=
    not_prefixDecided_append_nonDecide P inputs (π' ++ [j]) i hnodec_j (by
      rw [hcj_eq, stepConfig_locals_ne P c hji]
      exact hnd_i)
  -- Case analysis on `op_i` and `op_j`: non-write (read/noop), distinct writes, or overwrite.
  cases hopi : P.stepOp i (c.locals i) with
  | read _ _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij
  | noop _ =>
      have hnw : (P.stepOp i (c.locals i)).isWrite = false := by rw [hopi]; rfl
      have hagree : ConfigAgreeExcept i
          (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
          (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
        rw [hcij_eq, hcji_eq]
        exact stepConfig_nonWrite_agreeExcept_comm P c hji hnw
      exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij
  | decide _ _ =>
      rw [hopi] at hnd_i
      cases hnd_i
  | write aᵢ vᵢ nextᵢ =>
      cases hopj : P.stepOp j (c.locals j) with
      | read _ _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_agreeExcept_noDec hn spec hv_ne.symm h_ji h_ij hagree hnodec_ji
      | noop _ =>
          have hnw : (P.stepOp j (c.locals j)).isWrite = false := by rw [hopj]; rfl
          have hagree : ConfigAgreeExcept j
              (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i]))
              (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j])) := by
            rw [hcji_eq, hcij_eq]
            exact stepConfig_nonWrite_agreeExcept_comm P c (Ne.symm hji) hnw
          exact contra_of_agreeExcept_noDec hn spec hv_ne.symm h_ji h_ij hagree hnodec_ji
      | decide _ _ =>
          rw [hopj] at hnd_j
          cases hnd_j
      | write aⱼ vⱼ nextⱼ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            have hagree : ConfigAgreeExcept j
                (P.runConfig (P.initConfig inputs) (π' ++ [i]))
                (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
              rw [hci_eq, hcji_eq]
              exact P.stepConfig_write_overwrite c (Ne.symm hji) hopj hopi
            exact contra_of_agreeExcept_noDec hn spec hv_ne h_i h_ji hagree hnodec_i
          · have hcomm : P.stepConfig (P.stepConfig c i) j = P.stepConfig (P.stepConfig c j) i :=
              P.stepConfig_write_comm c hji ha hopi hopj
            have hagree : ConfigAgreeExcept i
                (P.runConfig (P.initConfig inputs) (π' ++ [i] ++ [j]))
                (P.runConfig (P.initConfig inputs) (π' ++ [j] ++ [i])) := by
              rw [hcij_eq, hcji_eq, hcomm]
              exact configAgreeExcept_refl _
            exact contra_of_agreeExcept_noDec hn spec hv_ne h_ij h_ji hagree hnodec_ij
```

#### theorem_12_8

The §12.1 agreement contract with termination under at most one stopped port is impossible for at least two processes using atomic read/write registers in the input-first normal form.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteSingleFailure.lean#L690)

```lean
/-- **Theorem 12.8** (Lynch 1996, pp. 386–387), expressed using the §12.1 trace contract.
For any population of at least two, binary agreement with termination under at most one
stopping failure (`FFailureTermination 1`) has no atomic read/write implementation in the
deterministic, total-step normal form of §12.2.1. -/
theorem theorem_12_8 {n : Nat} {Addr Val Local : Type} [DecidableEq Addr]
    (hn : 2 ≤ n) :
    ¬ ∃ P : Program n Addr Val Local, SolvesOneStopAgreement P := by
  rintro ⟨P, hP⟩
  exact core_theorem_12_8 hn P
    (oneStopAgreementSpec_of_solvesOneStopAgreement P (by omega) hP)
```

#### compiled_snapshotSolution

Timestamp selection and publication give a replay of the original register operations, preserving decisions and cofinal actors.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteSnapshotReplay.lean#L756)

```lean
/-- The register compiler preserves the scheduled safety and progress contract. -/
theorem compiled_snapshotSolution
    {k : Nat} {hk : 0 < k} (hn : 0 < n)
    (sol : ReadWriteSetAgreement.ScheduledSolution P hk) :
    SnapshotToWeaklySynchronous.SnapshotSolution (compileProgram P) k := by
  refine compiled_snapshotSolution_of_decision_vectors P hn sol ?_
  intro inputs σ
  obtain ⟨d, allowed, decisions⟩ := sol.safety inputs σ
  obtain ⟨valid, few⟩ := allowed
  refine ⟨d, ⟨SetAgreement.vectorImage d, few, ?_, ?_⟩, decisions⟩
  · intro v hv
    obtain ⟨i, rfl⟩ := SetAgreement.mem_vectorImage.mp hv
    obtain ⟨j, eq⟩ := valid i
    exact ⟨j, eq.symm⟩
  · intro i
    exact SetAgreement.mem_vectorImage.mpr ⟨i, rfl⟩
```

#### lemma_12_2

Every input-first prefix has a possible decision. With binary values the prefix is univalent or bivalent.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L982)

```lean
/-- **Lemma 12.2** (Lynch 1996, p. 377): every initialized prefix is either univalent or bivalent. -/
theorem lemma_12_2
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 0 < n) (progress : P.TerminationWith none)
    (inputs : Fin n → Bool) (π : List (Fin n)) :
    P.Univalent inputs π ∨ P.Bivalent inputs π := by
  by_cases hf : P.CanDecide inputs π false
  · by_cases ht : P.CanDecide inputs π true
    · exact Or.inr ⟨hf, ht⟩
    · refine Or.inl ⟨false, hf, ?_⟩
      intro b hb
      cases b with
      | false => rfl
      | true => exact False.elim (ht hb)
  · by_cases ht : P.CanDecide inputs π true
    · refine Or.inl ⟨true, ht, ?_⟩
      intro b hb
      cases b with
      | false => exact False.elim (hf hb)
      | true => rfl
    · obtain ⟨b, hb⟩ := P.exists_canDecide hn progress inputs π
      cases b with
      | false => exact False.elim (hf hb)
      | true => exact False.elim (ht hb)
```

#### lemma_12_3

An input chain changes one port at a time. A survivor cannot distinguish adjacent input assignments if the changed port takes no further steps.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1033)

```lean
/-- **Lemma 12.3** (Lynch 1996, p. 378): there exists a bivalent initial configuration. -/
theorem lemma_12_3
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 2 ≤ n)
    (unanimity : ∀ (inputs : Fin n → Bool) (v : Bool) (π : List (Fin n)) (b : Bool),
      (∀ i, inputs i = v) → P.PrefixDecided inputs π b → b = v)
    (progress : ∀ stopped, P.TerminationWith stopped) :
    ∃ inputs : Fin n → Bool, P.Bivalent inputs [] := by
  have hn0 : 0 < n := Nat.le_of_succ_le hn
  by_contra hnobiv
  have huniv : ∀ k : ℕ, P.Univalent (chainInput n k) [] := by
    intro k
    rcases lemma_12_2 hn0 (progress none) (chainInput n k) [] with h | hb
    · exact h
    · exact False.elim (hnobiv ⟨chainInput n k, hb⟩)
  have hval0 : P.Valent (chainInput n 0) [] false := by
    obtain ⟨b, hb⟩ := P.exists_canDecide hn0 (progress none) (chainInput n 0) []
    have huniq : ∀ v : Bool, P.CanDecide (chainInput n 0) [] v → v = false := by
      rintro v ⟨τ, hdec⟩
      exact unanimity (chainInput n 0) false ([] ++ τ) v (chainInput_zero n) hdec
    have hbf : b = false := huniq b hb
    subst hbf
    exact ⟨hb, huniq⟩
  have hvaln : P.Valent (chainInput n n) [] true := by
    obtain ⟨b, hb⟩ := P.exists_canDecide hn0 (progress none) (chainInput n n) []
    have huniq : ∀ v : Bool, P.CanDecide (chainInput n n) [] v → v = true := by
      rintro v ⟨τ, hdec⟩
      exact unanimity (chainInput n n) true ([] ++ τ) v (chainInput_self n) hdec
    have hbt : b = true := huniq b hb
    subst hbt
    exact ⟨hb, huniq⟩
  have hnot_valn_false : ¬ P.Valent (chainInput n n) [] false := by
    intro hf
    have hft : false = true := hvaln.2 false hf.1
    cases hft
  obtain ⟨k, hk, hkf, hknext_not_f⟩ :=
    exists_transition (Q := fun m => P.Valent (chainInput n m) [] false) n hval0 hnot_valn_false
  have hknext_t : P.Valent (chainInput n (k + 1)) [] true := by
    obtain ⟨v, hv⟩ := huniv (k + 1)
    cases v with
    | false => exact False.elim (hknext_not_f hv)
    | true => exact hv
  let i : Fin n := ⟨k, hk⟩
  obtain ⟨j, hji⟩ := otherActor hn i
  have hagree :
      ConfigAgreeExcept i
        (P.initConfig (chainInput n k))
        (P.initConfig (chainInput n (k + 1))) := by
    constructor
    · rfl
    · intro m hm
      change P.initState m (chainInput n k m) = P.initState m (chainInput n (k + 1) m)
      rw [chainInput_eq_of_ne hk hm]
  have hnodec : ∀ b : Bool, ¬ P.PrefixDecided (chainInput n k) [] b := by
    rintro b ⟨e, he, _⟩
    simp [Program.runEvents] at he
  let actors := (List.finRange n).filter (· ≠ i)
  have mem (r : Fin n) : r ∈ actors ↔ r ≠ i := by simp [actors]
  have hlen : 0 < actors.length := List.length_pos_of_mem ((mem j).2 hji)
  let cycle := Schedule.cycle actors hlen
  have fair (r : Fin n) (hr : some r ≠ some i) : Cofinal (Schedule.prepend [] cycle) r :=
    cofinal_prepend [] (Schedule.cycle_cofinal hlen ((mem r).2 (fun h => hr (congrArg some h))))
  obtain ⟨t, b, hb⟩ := progress (some i) (chainInput n k) _ fair j (fair j (by simpa))
  obtain ⟨m, hdec_k⟩ :=
    P.exists_suffix_decision (chainInput n k) [] cycle hnodec hb
  let suffix := Schedule.take cycle (m + 1)
  have hrep_ne : ∀ r ∈ suffix, r ≠ i := by
    intro r hr
    obtain ⟨t, rfl⟩ := Schedule.take_mem hr
    exact (mem _).1 (Schedule.cycle_mem actors hlen t)
  have hdec_k1 :
      P.DecidedInList (P.initConfig (chainInput n (k + 1))) (suffix) b := by
    rcases hdec_k with ⟨e, he, hval⟩
    refine ⟨e, ?_, hval⟩
    rw [← P.runEvents_agreeExcept hagree hrep_ne]
    exact he
  have hbf : b = false := hkf.2 b ⟨suffix, hdec_k⟩
  have hbt : b = true := hknext_t.2 b ⟨suffix, hdec_k1⟩
  rw [hbf] at hbt
  cases hbt
```

#### lemma_12_4

An infinite sequence of bivalent prefixes would schedule some actor infinitely often without a decision, contradicting wait-free termination.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1151)

```lean
/-- **Lemma 12.4** (Lynch 1996, p. 379): from a bivalent initial configuration, some reachable
bivalent prefix has all one-step extensions univalent. -/
theorem lemma_12_4
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (hn : 0 < n) (spec : P.WaitFreeAgreementSpec)
    (inputs : Fin n → Bool) (hinit : P.Bivalent inputs []) :
    ∃ π : List (Fin n), P.Bivalent inputs π ∧ ∀ i : Fin n, P.Univalent inputs (π ++ [i]) := by
  by_contra hno
  have hstep :
      ∀ π : List (Fin n), P.Bivalent inputs π → ∃ i : Fin n, P.Bivalent inputs (π ++ [i]) := by
    intro π hbiv
    by_contra hnochild
    apply hno
    refine ⟨π, hbiv, ?_⟩
    intro i
    rcases lemma_12_2 hn (spec.terminationWith none) inputs (π ++ [i]) with huniv | hbiv_i
    · exact huniv
    · exact False.elim (hnochild ⟨i, hbiv_i⟩)
  exact no_always_bivalent_child spec inputs hinit hstep
```

#### lemma_12_5

Nonwriting steps can be omitted in peer replay. Distinct-cell writes commute and the later same-cell write overwrites the earlier one.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1211)

```lean
/-- **Lemma 12.5** (Lynch 1996, p. 380): no bivalent prefix has every one-step extension univalent. -/
theorem lemma_12_5
    {n : ℕ} {Addr : Type u} {Val : Type v} {State : Type w} [DecidableEq Addr]
    {P : Program n Addr Val State} (spec : P.WaitFreeAgreementSpec)
    {inputs : Fin n → Bool} {π : List (Fin n)}
    (hbiv : P.Bivalent inputs π)
    (hchildren : ∀ k : Fin n, P.Univalent inputs (π ++ [k])) :
    False := by
  have hnodec : ∀ b : Bool, ¬ P.PrefixDecided inputs π b :=
    P.not_prefixDecided_of_bivalent spec hbiv
  obtain ⟨τ₀, hτ₀⟩ := hbiv.1
  have hi_ex : ∃ i : Fin n, P.Valent inputs (π ++ [i]) false := by
    cases τ₀ with
    | nil =>
        rw [List.append_nil] at hτ₀
        exact False.elim (hnodec false hτ₀)
    | cons i rest₀ =>
        have hcan : P.CanDecide inputs (π ++ [i]) false := by
          refine ⟨rest₀, ?_⟩
          rw [List.append_assoc]
          exact hτ₀
        obtain ⟨v, hv⟩ := hchildren i
        have hvf : false = v := hv.2 false hcan
        subst hvf
        exact ⟨i, hv⟩
  obtain ⟨i, hi⟩ := hi_ex
  obtain ⟨τ₁, hτ₁⟩ := hbiv.2
  have hj_ex : ∃ j : Fin n, P.Valent inputs (π ++ [j]) true := by
    cases τ₁ with
    | nil =>
        rw [List.append_nil] at hτ₁
        exact False.elim (hnodec true hτ₁)
    | cons j rest₁ =>
        have hcan : P.CanDecide inputs (π ++ [j]) true := by
          refine ⟨rest₁, ?_⟩
          rw [List.append_assoc]
          exact hτ₁
        obtain ⟨v, hv⟩ := hchildren j
        have hvt : true = v := hv.2 true hcan
        subst hvt
        exact ⟨j, hv⟩
  obtain ⟨j, hj⟩ := hj_ex
  have hne : i ≠ j := by
    intro heq
    subst heq
    have hft : false = true := hj.2 false hi.1
    cases hft
  let c := P.runConfig (P.initConfig inputs) π
  cases hopi : P.stepOp i (c.locals i) with
  | read _ _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | decide _ _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | noop _ =>
      exact contra_of_nonWrite_child spec hbiv hne (by intro h; cases h) hi hj
        (by change (P.stepOp i (c.locals i)).isWrite = false; rw [hopi]; rfl)
  | write aᵢ vᵢ nextᵢ =>
      cases hopj : P.stepOp j (c.locals j) with
      | read _ _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | decide _ _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | noop _ =>
          exact contra_of_nonWrite_child spec hbiv hne.symm (by intro h; cases h) hj hi
            (by change (P.stepOp j (c.locals j)).isWrite = false; rw [hopj]; rfl)
      | write aⱼ vⱼ nextⱼ =>
          by_cases ha : aᵢ = aⱼ
          · subst ha
            have hagree :
                ConfigAgreeExcept i (P.stepConfig c j) (P.stepConfig (P.stepConfig c i) j) :=
              P.stepConfig_write_overwrite c hne hopi hopj
            have hnodec_j : ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [j]) b :=
              P.not_prefixDecided_append_write inputs π j hnodec hopj
            obtain ⟨m, b, hdec_cj⟩ :=
              P.exists_suffix_decision_const spec inputs (π ++ [j]) j hnodec_j
            have hcj_eq : P.runConfig (P.initConfig inputs) (π ++ [j]) = P.stepConfig c j := by
              rw [P.runConfig_append]
              rfl
            have hcij_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [i]) ++ [j]) =
                  P.stepConfig (P.stepConfig c i) j := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hdec_j : P.PrefixDecided inputs ((π ++ [j]) ++ List.replicate (m + 1) j) b :=
              P.prefixDecided_of_suffix inputs (π ++ [j]) (List.replicate (m + 1) j) b hdec_cj
            have hrep_ne : ∀ r ∈ List.replicate (m + 1) j, r ≠ i := by
              intro r hr
              rw [eq_of_mem_replicate hr]
              exact hne.symm
            have hdec_cij :
                P.DecidedInList (P.stepConfig (P.stepConfig c i) j) (List.replicate (m + 1) j) b := by
              rw [hcj_eq] at hdec_cj
              rcases hdec_cj with ⟨e, he, hval⟩
              refine ⟨e, ?_, hval⟩
              rw [← P.runEvents_agreeExcept hagree hrep_ne]
              exact he
            have hdec_i :
                P.PrefixDecided inputs ((π ++ [i]) ++ ([j] ++ List.replicate (m + 1) j)) b := by
              rw [← List.append_assoc]
              apply P.prefixDecided_of_suffix inputs ((π ++ [i]) ++ [j]) (List.replicate (m + 1) j) b
              rw [hcij_eq]
              exact hdec_cij
            have hb_f : b = false := hi.2 b ⟨[j] ++ List.replicate (m + 1) j, hdec_i⟩
            have hb_t : b = true := hj.2 b ⟨List.replicate (m + 1) j, hdec_j⟩
            rw [hb_f] at hb_t
            cases hb_t
          · have hcomm :
                P.stepConfig (P.stepConfig c i) j = P.stepConfig (P.stepConfig c j) i :=
              P.stepConfig_write_comm c hne ha hopi hopj
            have hnodec_i : ∀ b : Bool, ¬ P.PrefixDecided inputs (π ++ [i]) b :=
              P.not_prefixDecided_append_write inputs π i hnodec hopi
            have hci_eq : P.runConfig (P.initConfig inputs) (π ++ [i]) = P.stepConfig c i := by
              rw [P.runConfig_append]
              rfl
            have hopj_ci :
                P.stepOp j ((P.runConfig (P.initConfig inputs) (π ++ [i])).locals j) =
                  .write aⱼ vⱼ nextⱼ := by
              rw [hci_eq, P.stepConfig_of_write c i hopi]
              change P.stepOp j (Function.update c.locals i nextᵢ j) = .write aⱼ vⱼ nextⱼ
              rw [update_apply_ne c.locals i j nextᵢ hne.symm]
              exact hopj
            have hnodec_ij : ∀ b : Bool, ¬ P.PrefixDecided inputs ((π ++ [i]) ++ [j]) b :=
              P.not_prefixDecided_append_write inputs (π ++ [i]) j hnodec_i hopj_ci
            obtain ⟨m, b, hdec_cij⟩ :=
              P.exists_suffix_decision_const spec inputs ((π ++ [i]) ++ [j]) i hnodec_ij
            have hcij_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [i]) ++ [j]) =
                  P.stepConfig (P.stepConfig c i) j := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hcji_eq :
                P.runConfig (P.initConfig inputs) ((π ++ [j]) ++ [i]) =
                  P.stepConfig (P.stepConfig c j) i := by
              rw [P.runConfig_append, P.runConfig_append]
              rfl
            have hdec_i :
                P.PrefixDecided inputs ((π ++ [i]) ++ ([j] ++ List.replicate (m + 1) i)) b := by
              rw [← List.append_assoc]
              exact P.prefixDecided_of_suffix inputs ((π ++ [i]) ++ [j]) (List.replicate (m + 1) i) b
                hdec_cij
            have hdec_j :
                P.PrefixDecided inputs ((π ++ [j]) ++ ([i] ++ List.replicate (m + 1) i)) b := by
              rw [← List.append_assoc]
              apply P.prefixDecided_of_suffix inputs ((π ++ [j]) ++ [i]) (List.replicate (m + 1) i) b
              rw [hcji_eq, ← hcomm, ← hcij_eq]
              exact hdec_cij
            have hb_f : b = false := hi.2 b ⟨[j] ++ List.replicate (m + 1) i, hdec_i⟩
            have hb_t : b = true := hj.2 b ⟨[i] ++ List.replicate (m + 1) i, hdec_j⟩
            rw [hb_f] at hb_t
            cases hb_t
```

#### theorem_12_6

For at least two processes, no binary atomic read/write program in Lynch's input-first normal form satisfies the §12.1 agreement and fair wait-free contracts.

[Lean source](../DistributedAlgorithms/SharedMemory/ReadWriteWaitFree.lean#L1469)

```lean
/-- Lynch's Theorem 12.6 (p. 383), expressed using the §12.1 trace contract.
For any population of at least two, binary agreement with wait-free termination
has no atomic read/write implementation in the deterministic, total-step
normal form of §12.2.1. -/
theorem theorem_12_6 (hn : 2 ≤ n) :
    ¬ ∃ P : Program n Addr Val Local, P.SolvesStoppingAgreement := by
  rintro ⟨P, hP⟩
  exact core_theorem_12_6 hn P
    (P.waitFreeAgreementSpec_of_solvesStoppingAgreement (by omega) hP)
```

#### toCellSpec_commutesOrOverwrites

The classification concerns the new cell value. An operation's return may still depend on the previous value.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedRMWWaitFree.lean#L1139)

```lean
/-- **Exercise 12.9** (Lynch 1996, §12.4): any cell supporting `read`, `write`, `swap`,
`test-and-set`, and commutative/associative `fetch-and-add` satisfies the commute-or-overwrite
property on all pairs of invocations. -/
theorem AdditiveCell.toCellSpec_commutesOrOverwrites (C : AdditiveCell.{v}) :
    C.toCellSpec.CommutesOrOverwrites := by
  intro a b
  cases a with
  | read =>
      left; intro x; rfl
  | write _ =>
      right; right; intro x; rfl
  | swap _ =>
      right; right; intro x; rfl
  | testAndSet =>
      right; right; intro x; rfl
  | fetchAndAdd d₁ =>
      cases b with
      | read =>
          left; intro x; rfl
      | write _ =>
          right; left; intro x; rfl
      | swap _ =>
          right; left; intro x; rfl
      | testAndSet =>
          right; left; intro x; rfl
      | fetchAndAdd d₂ =>
          left
          intro x
          change C.Val at x
          change C.add (C.add x d₁) d₂ = C.add (C.add x d₂) d₁
          rw [C.add_assoc, C.add_comm d₁ d₂, ← C.add_assoc]
```

#### theorem_12_11

At least three processes cannot solve the wait-free agreement trace contract using only the allowed cell operations.

[Lean source](../DistributedAlgorithms/SharedMemory/RestrictedRMWWaitFree.lean#L1275)

```lean
/-- **Theorem 12.11** (Lynch 1996, §12.4, p. 388), expressed using the §12.1 stopping
trace contract: for `n ≥ 3`, wait-free binary agreement has no deterministic atomic
implementation using any family of heterogeneous cells each supporting any combination
of `read`, `write`, `swap`, `test-and-set`, and `fetch-and-add`. -/
theorem theorem_12_11 {n : ℕ} {Addr Local : Type} [DecidableEq Addr]
    (cells : Addr → AdditiveCell.{0}) (hn : 3 ≤ n) :
    ¬ ∃ P : StandardProgram n cells Local, P.SolvesStoppingAgreement := by
  rintro ⟨P, hP⟩
  unfold StandardProgram.SolvesStoppingAgreement at hP
  rw [P.toMachine_eq_toCellProgram] at hP
  exact exercise_12_8_impossibility (fun a => (cells a).toCellSpec)
    (fun a => (cells a).toCellSpec_commutesOrOverwrites) hn ⟨P.toCellProgram, hP⟩
```

#### DecisionMapping

The fiber contains the possible full decision vectors for one full input vector.

[Lean source](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L41)

```lean
/-- A general decision mapping (Lynch §12.5, p. 389) associates every total
input vector `x : Fin n → V` with a nonempty set (predicate) of allowed total
decision vectors `d : Fin n → V`. -/
structure DecisionMapping (n : Nat) (V : Type) where
  allowed : (Fin n → V) → (Fin n → V) → Prop
  nonempty : ∀ x : Fin n → V, ∃ d : Fin n → V, allowed x d
```

#### agreementMapping

Constant decisions satisfy unanimity validity for the full input vector.

[Lean source](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L98)

```lean
/-- Ordinary agreement decision mapping (Lynch §12.5, Example 12.5.1): every
allowed decision vector is constant, and a unanimous input vector forces that
constant value. Inhabited for all `n` (including `n = 0`) and all `V`. -/
def agreementMapping (n : Nat) (V : Type) : DecisionMapping n V where
  allowed x d :=
    (∀ i j : Fin n, d i = d j) ∧
    (∀ v₀ : V, (∀ i : Fin n, x i = v₀) → ∀ i : Fin n, d i = v₀)
  nonempty x := by
    cases n with
    | zero => exact ⟨x, fun i => Fin.elim0 i, fun _ _ i => Fin.elim0 i⟩
    | succ m =>
      refine ⟨fun _ => x ⟨0, Nat.zero_lt_succ m⟩, fun _ _ => rfl, ?_⟩
      intro v₀ hunan _
      exact hunan ⟨0, Nat.zero_lt_succ m⟩
```

#### agreement_correspondence_automaton

Input-enabledness lets a finite observed prefix extend to include every input.

[Lean source](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L713)

```lean
/-- Exercise 12.10(a) correspondence for any I/O automaton with `role = algorithmRole`. -/
theorem agreement_correspondence_automaton {S : Type} (A : Automaton S (Action n V))
    (hrole : A.role = algorithmRole) :
    (∀ w, IsTrace A w → UserWellFormed w → TraceSafety w) ↔
    (∀ w, IsTrace A w → UserWellFormed w → TraceDecisionSafety (agreementMapping n V) w) :=
  agreement_correspondence_of_closed (isTrace_inputCompletionClosed A hrole)
```

#### theorem_12_12

The designated writers bound the number of decisions, and weak process fairness lets every survivor find a publication.

[Lean source](../DistributedAlgorithms/SharedMemory/SetAgreement.lean#L2483)

```lean
/-- Lynch, Theorem 12.12 (printed p. 390): for `0 < k` and arbitrary finite `n`
and value type `V`, the SWMR read/write register algorithm solves `k`-agreement
with `k - 1` stopping failures under weak process-task fairness.
- On every trace with one-shot user inputs (and in fact even without
  `UserWellFormed` or full inputs), port well-formedness, strong validity,
  at-most-`k` distinct decisions, and `kAgreementMapping` trace validity hold.
- On every fair trace under the one-task-per-process partition `tasks k`,
  `(k - 1)`-failure termination holds. -/
theorem theorem_12_12 {k : Nat} (hk : 0 < k) :
    (∀ w : Word (Action n V), IsTrace (system (n := n) (V := V) k) w →
      UserWellFormed w →
        UserWellFormed w ∧
        PortWellFormed w ∧
        TraceStrongValidity w ∧
        TraceAtMostKDecisions k w ∧
        TraceDecisionValidity (kAgreementMapping k hk n V) w) ∧
    (∀ w : Word (Action n V), IsFairTrace (tasks (n := n) (V := V) k) w →
      FFailureTermination (k - 1) w) :=
  ⟨fun _ tr users =>
    ⟨users,
     trace_port_well_formed tr,
     trace_strong_validity tr,
     trace_atMostKDecisions tr,
     trace_decision_validity hk tr⟩,
   fun _ tr => trace_fFailureTermination hk tr⟩
```

#### snapshot_minimal_kAgreement_impossible

The weakly synchronous execution representation realizes the weighted flag cells required by the parity proof.

[Lean source](../DistributedAlgorithms/SharedMemory/SnapshotSetAgreement.lean#L127)

```lean
/-- At the minimal population, a single-writer snapshot program cannot
solve `k`-agreement with `k` stopping failures. -/
theorem snapshot_minimal_kAgreement_impossible
    (P : SnapshotProgram (k + 1) V Local Shared V) (labels : Fin (k + 1) ↪ V) :
    ¬ SnapshotSolution P k := by
  intro solution
  exact snapshot_minimal_contradiction_of_flags P labels solution
    (exists_weighted_flag_chains (k + 1))
```

#### FFailureTermination

After all inputs arrive, every survivor decides when the number of distinct stopped ports is within the budget.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L131)

```lean
/-- `f`-failure termination (Lynch §12.1, p. 373): if every port receives an
input and at most `f` distinct ports stop, then every surviving port decides. -/
def FFailureTermination (f : Nat) (w : Word (Action n V)) : Prop :=
  AllInit w → stoppedCount w ≤ f → ∀ i : Fin n, ¬ Stopped w i → ∃ k, DecideAt w i k
```

#### lemma_12_1

Wait-free termination implies termination under each failure budget. Every failure budget includes the no-failure case.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L188)

```lean
/-- Lynch, Lemma 12.1. Any failure budget inherits wait-free termination.
Termination under any budget in turn implies failure-free termination. -/
theorem lemma_12_1 (f : Nat) (w : Word (Action n V)) :
    (WaitFreeTermination w → FFailureTermination f w) ∧
    (FFailureTermination f w → FailureFreeTermination w) :=
  ⟨waitFree_implies_fFailure f, fun h =>
    zeroFailure_iff_failureFree.mp (fFailureTermination_mono (Nat.zero_le f) h)⟩
```

#### step_access_iff

A live port in the access phase invokes the Chapter 9 RMW cell. The equivalence fixes the cell and every local poststate.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L236)

```lean
/-- Equivalence of the guarded `access` step with `AtomicFirstAgreement.access`
via `ReadModifyWriteAgreement.access_iff`. -/
theorem step_access_iff {s t : State n V} {i : Fin n} :
    Step s (.access i) t ↔
      s.stopped i = false ∧ (s.base.proc i).phase = .access ∧
      t = { s with base := AtomicFirstAgreement.access s.base i } := by
  constructor
  · rintro ⟨live, acc, hst⟩
    obtain ⟨ready, hbase⟩ := (ReadModifyWriteAgreement.access_iff s.base t.base i).mp acc
    refine ⟨live, ready, ?_⟩
    cases t
    exact congrArg₂ State.mk hbase hst
  · rintro ⟨live, ready, rfl⟩
    exact ⟨live, (ReadModifyWriteAgreement.access_iff s.base _ i).mpr ⟨ready, rfl⟩, rfl⟩
```

#### stopped_flag_iff_before

The flag at a port is set exactly when that port has an earlier stop event.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L635)

```lean
/-- Exact correspondence between the `stopped` flag at state `k` and a prior
`stop` event before index `k`. -/
theorem stopped_flag_iff_before {r : Run n V} (run : r.IsExecution system)
    (k : Nat) (i : Fin n) :
    (r.stateAt k).stopped i = true ↔ Before r k (.stop i) :=
  (history run k).stopped i
```

#### theorem_12_9

Safety holds for ordinary traces with one-shot users. On a fair trace, each surviving port decides when all ports receive their inputs.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L943)

```lean
/-- Lynch, Theorem 12.9. The single-cell RMW algorithm gives agreement safety on
all executions with one-shot inputs, and wait-free termination on fair executions.
The first conjunct includes the users' at-most-once input restriction as part
of port well-formedness. -/
theorem theorem_12_9 :
    (∀ w : Word (Action n V), IsTrace system w → UserWellFormed w →
      UserWellFormed w ∧ TraceSafety w) ∧
    (∀ w : Word (Action n V), IsFairTrace tasks w → WaitFreeTermination w) :=
  ⟨fun _ tr users => ⟨users, trace_safety tr⟩,
    fun _ tr => perPortProgress_implies_waitFree (trace_per_port_progress tr)⟩
```

#### trace_per_port_progress

Once a surviving port receives its input, fair execution carries it through access and decision even when peer inputs never arrive.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L930)

```lean
/-- A surviving initialized port decides on every fair execution of the
RMW algorithm, even if other ports have yet to supply inputs. -/
theorem trace_per_port_progress {w : Word (Action n V)} (tr : IsFairTrace tasks w) :
    PerPortProgress w := by
  obtain ⟨r, fair, rfl⟩ := tr
  rintro i ⟨k, v, input⟩ live
  obtain ⟨j, _, e⟩ := (observable_iff rfl k).1 input
  have alive : ¬ PathStopped r i := by
    rintro ⟨p, stop⟩
    exact live ⟨visibleCount r p, (observable_iff rfl _).2 ⟨p, rfl, stop⟩⟩
  obtain ⟨m, d, dec⟩ := input_has_decision fair e alive
  exact ⟨visibleCount r m, d, (observable_iff rfl _).2 ⟨m, rfl, dec⟩⟩
```

#### trace_strong_validity

The cell preserves the first published value, and each visible decision has an earlier input carrying that value.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingRMWAgreement.lean#L897)

```lean
/-- The selected cell value always comes from an earlier input, also on unfair
executions and in traces missing inputs at some ports. -/
theorem trace_strong_validity {w : Word (Action n V)} (tr : IsTrace system w) :
    TraceStrongValidity w := by
  obtain ⟨r, run, rfl⟩ := tr
  intro k i v hit
  obtain ⟨j, rfl, e⟩ := (observable_iff rfl k).1 hit
  obtain ⟨m, lt, p, h⟩ := path_strong_validity run e
  obtain ⟨l, before, input⟩ := observable_before rfl ⟨m, lt, h⟩
  exact ⟨l, before, p, input⟩
```

#### schedule_contract

Insert a stop after each finitely scheduled actor's last step. A cofinally scheduled actor never stops, and its decisions match the decisions in the visible trace.

[Lean source](../DistributedAlgorithms/SharedMemory/StoppingSchedule.lean#L719)

```lean
/-- The §12.1 trace contract implies agreement, unanimous validity, and
termination for every cofinally scheduled process. The finite cut construction
is used for all three properties, so safety still applies to arbitrary finite
prefixes, even when their chosen continuation stops processes. -/
theorem schedule_contract
    (safety : ∀ w, IsTrace M.system w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.TraceSafety w)
    (termination : ∀ w, IsFairTrace M.tasks w → StoppingRMWAgreement.UserWellFormed w →
      StoppingRMWAgreement.WaitFreeTermination w)
    (u : Fin n → V) (σ : Nat → Fin n) :
    (∀ {r q v b}, M.output (M.config u σ r) (σ r) = some v →
      M.output (M.config u σ q) (σ q) = some b → v = b) ∧
    (∀ {r v b}, (∀ i, u i = b) → M.output (M.config u σ r) (σ r) = some v → v = b) ∧
    (∀ i, Cofinal σ i →
      ∃ r, σ r = i ∧ ∃ v, M.output (M.config u σ r) i = some v) := by
  let cuts := finiteCuts σ
  let w := M.trace u cuts
  have hw : StoppingRMWAgreement.UserWellFormed w := M.trace_wellFormed u cuts
  have hs := safety w (M.trace_isTrace u cuts) hw
  refine ⟨?_, ?_, ?_⟩
  · intro r q v b hv hb
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    obtain ⟨l, hl⟩ := (M.trace_decision_iff u cuts).2 ⟨q, rfl, hb⟩
    exact hs.agreement hk hl
  · intro r v b hu hv
    obtain ⟨k, hk⟩ := (M.trace_decision_iff u cuts).2 ⟨r, rfl, hv⟩
    exact hs.validity (fun {_ i _} hi => (M.trace_input_value u cuts hi).trans (hu i)) hk
  · intro i hi
    have allInit : StoppingRMWAgreement.AllInit w := by
      intro j
      obtain ⟨k, hk⟩ := M.trace_has_input u cuts j
      exact ⟨k, u j, hk⟩
    obtain ⟨k, v, hk⟩ := termination w (M.trace_isFairTrace u cuts) hw allInit i
      (M.cofinal_survives u cuts hi)
    obtain ⟨r, hr, hv⟩ := (M.trace_decision_iff u cuts).1 ⟨k, hk⟩
    exact ⟨r, hr, v, hv⟩
```
