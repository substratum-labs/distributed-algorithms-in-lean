# Chapter 16 · Simulating rounds

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Local synchronizer (O(|E|) messages/round, FIFO queue bound ≤ 2, O(R(ℓ + d)) time), Safe Synchronizer architecture (2 × synchronous messages, modular Safe Controller), Awerbuch’s Alpha, Beta, and Gamma synchronizers (with Cluster Decomposition Theorem), applications (FloodMax, BFS, polynomial-message asynchronous Bellman–Ford, tree registration, D-round tree broadcast and randomized maximal independent set), and the Arjomandi–Fischer–Lynch asynchronous s-session lower bound via causal replay.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/16"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 45 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[16.1 · Synchronizer specification](#section-16-1) · [16.2 · The local synchronizer](#section-16-2) · [16.3 · The safe synchronizer](#section-16-3) · [16.4 · Synchronizers Alpha, Beta, and Gamma](#section-16-4) · [16.5 · Applications of synchronizers](#section-16-5) · [16.6 · Lower bound on asynchronous session time](#section-16-6) · [16.7 · Bibliographic notes and boundaries](#section-16-7)

<a id="section-16-1"></a>

## 16.1 · Synchronizer specification

A synchronizer runs a synchronous network protocol on top of an asynchronous point-to-point FIFO network so that every process steps through the exact sequence of synchronous states produced by round-by-round execution. The specification pairs the synchronous protocol state machine with a simulation relation over asynchronous executions, requiring both prefix safety (every reached round matches the synchronous run) and liveness (every node reaches every round). [Inspect the simulation contract](../DistributedAlgorithms/IOA/AsyncSyncSpec.lean#L33)

<a id="section-16-2"></a>

## 16.2 · The local synchronizer

The local synchronizer sends one explicit round packet (carrying either a message or a null placeholder) along every directed edge in every round, advancing a node to round r + 1 once it has received round-r packets from all in-neighbors. Prefix safety holds unconditionally without fairness or stop-freedom assumptions, and adjacent nodes on symmetric graphs never differ by more than one round. [Prove prefix safety](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L471) [Bound neighbor round gap](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L478)

Because neighbor rounds differ by at most one, every directed FIFO channel holds at most two in-flight packets at any time, total sends up to a global round R equal R · |E|, weak fairness guarantees every node reaches every round, and parallel round progression completes R rounds within time O(R(ℓ + d)) directly under per-channel FIFO delivery caps. [Count exact round traffic](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L528) [Bound FIFO queue occupancy](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L672) [Prove full simulation](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L1030) [Prove parallel round timing](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L1543)

<a id="section-16-3"></a>

## 16.3 · The safe synchronizer

To eliminate null placeholder traffic on silent edges, the safe synchronizer splits synchronization into an acknowledgment front-end and a modular safe controller. Each application message triggers one acknowledgment back to its sender; once a node has received acknowledgments for all round-r messages it actually sent, it declares itself safe for round r and waits for the controller to issue go(v, r) after all in-neighbors are safe. [Inspect controller soundness](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L310) [Inspect controller liveness](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L318) [Inspect controller latency](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L326)

Any sound controller guarantees unconditional prefix safety and caps combined application plus acknowledgment sends at twice the synchronous protocol message count; any live and timed controller with latency T_ctrl yields full simulation and parallel round completion within time 0 + R · (4ℓ + 2·wireD + T_ctrl). [Prove safe prefix safety](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L530) [Bound app and ack traffic](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L1196) [Prove safe simulation](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L1766) [Prove safe round timing](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L2127)

<a id="section-16-4"></a>

## 16.4 · Synchronizers Alpha, Beta, and Gamma

Synchronizer Alpha notifies every neighbor directly upon becoming safe, achieving O(ℓ + d) controller latency at the cost of R · |E| synchronization messages across R rounds. [Prove Alpha soundness](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L361) [Bound Alpha messages](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L373) [Prove Alpha liveness](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L598) [Bound Alpha latency](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L691)

Synchronizer Beta converges safe notifications up a rooted spanning tree of height H and broadcasts pulse authorizations back down, reducing synchronization traffic to R · 2(n − 1) messages while increasing controller latency to (2H + 1)ℓ + 2H·wireD. [Prove Beta soundness](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L569) [Bound Beta messages](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L586) [Prove Beta liveness](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L969) [Bound Beta latency](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L1135)

Synchronizer Gamma interpolates smoothly between Alpha and Beta using Awerbuch’s Cluster Decomposition Theorem: for any parameter k ≥ 2, the graph partitions into clusters with intra-cluster spanning-tree height at most log_k n and at most (k − 1)n adjacent cluster pairs. Running Beta inside clusters and Alpha across preferred inter-cluster edges achieves R · (2k + 2)n synchronization messages and (4·log_k n + 2)ℓ + (4·log_k n + 1)·wireD controller latency. [Prove cluster decomposition](../DistributedAlgorithms/IOA/AsyncSyncGammaCluster.lean#L437) [Prove Gamma soundness](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L918) [Bound Gamma messages](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L952) [Prove Gamma liveness](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L1798) [Bound Gamma latency](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L2037)

<a id="section-16-5"></a>

## 16.5 · Applications of synchronizers

Lifting synchronous network protocols through LocalSync and SafeSync directly transfers round-based correctness and complexity to asynchronous networks. FloodMax disseminates the maximum identifier in D simulated rounds over strong-diameter-D graphs, and Chapter 4’s synchronous BFS protocol discovers exact shortest-path parents for every vertex at distance d + 1 in d + 1 simulated rounds. [Prove FloodMax correctness](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L116) [Lift FloodMax via LocalSync](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L127) [Lift BFS via SafeSync](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L227)

For weighted shortest paths, running synchronous Bellman–Ford for n − 1 rounds under LocalSync eliminates the exponential message blowup of unsynchronized asynchronous Bellman–Ford, capping total traffic at (n − 1)|E| while preserving both optimality over all weighted walks and conditional walk witnesses. Finally, SafeSync lifts both the 1-round child-registration stage and a full D-round tree broadcast protocol with traffic bounded by twice the synchronous message count. [Prove synchronous Bellman–Ford](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L542) [Lift polynomial Bellman–Ford](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L557) [Lift 1-round tree registration](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L643) [Lift D-round tree broadcast](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L895)

For §16.5.5, LocalSync runs the three-round Luby MIS protocol over reliable FIFO links on a finite undirected loopless graph. Each process uses its own realized priority tape. At any execution prefix, even when local rounds differ, the selected vertices form an independent set. Under independent uniform priorities, with probability one every stop-free weakly fair schedule eventually has a common cut where all local decisions form a maximal independent set. The synchronizer keeps exchanging round packets after a local decision. The timed theorem assumes finite send, delivery and advance bounds and turns a successful simulated round into an elapsed deadline. [Verify prefix independence](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L260) [Transfer almost-sure MIS](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L399) [Translate round bounds into time](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L420)

<a id="section-16-6"></a>

## 16.6 · Lower bound on asynchronous session time

An s-session trace has s consecutive segments, each containing at least one special action from every node. Synchronously, s rounds of duration d suffice. [Inspect the session specification](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L103) [Prove the synchronous upper bound](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L212)

In the clock-free FIFO model, every causal permutation of a legal complete execution preserves each process's local actions, every matched payload, and FIFO order. The replay can be timed with zero message delays, which belong to the admissible interval [0,d]. If every legal complete schedule meets the specification and a legal complete execution is timed with every delivery taking exactly d, that execution contains a special action at or after (s − 1) D d, where D is a lower bound on the distance between two nodes. The alternating-block proof tracks the special actions, so later nonspecial work cannot account for the lower bound. [Replay every causal permutation](../DistributedAlgorithms/IOA/AsyncSessionProtocolBound.lean#L315) [Derive the protocol-level lower bound](../DistributedAlgorithms/IOA/AsyncSessionProtocolBound.lean#L389) [Bound the time of a special action](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L656)

<a id="section-16-7"></a>

## 16.7 · Bibliographic notes and boundaries

The synchronizer framework, Safe Synchronizer decomposition, Alpha/Beta/Gamma protocols, Cluster Decomposition Theorem, and polynomial-message synchronized Bellman–Ford are due to Awerbuch (1985); the s-session asynchronous time lower bound is due to Arjomandi, Fischer, and Lynch (1983); sparse cluster-spanner trade-offs were further developed by Peleg and Ullman (1989). The formalization retains unbounded round-indexed inboxes (not claiming O(1)-space rolling buffers), keeps the Safe Controller and wire-delivery caps modular at their interface boundaries, and defers standalone §16.8 exercises.

## Supporting definitions and lemmas

#### alpha_live

Proves that once all nodes are safe for round r, every live fair Alpha execution eventually emits go(v, r) at every node.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L598)

```lean
/-- **§16.4.1 Alpha Weak-Fairness Liveness**: whenever all in-neighbors `w` of `v` have
`selfSafe r' = true` at step `k`, Alpha eventually emits `respond v r'` (`go(v, r')`). -/
theorem alpha_live (fair : r.IsFairExecution (tasks edge)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) := by
  have hSelfMono : ∀ w t, k ≤ t → edge w v = true → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht hE
    induction t, ht using Nat.le_induction with
    | base => exact hAll w hE
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact selfSafe_preserved (fair.1.2 t' aT uT hEvT) w r' iht
  have hNbMono : ∀ w t1 t2, t1 ≤ t2 → (node (r.stateAt t1) v).nbSafe r' w = true →
      (node (r.stateAt t2) v).nbSafe r' w = true := by
    intro w t1 t2 h12 h
    induction t2, h12 using Nat.le_induction with
    | base => exact h
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact nbSafe_preserved (fair.1.2 t' aT uT hEvT) v w r' iht
  -- Step 1: every incoming edge `e = (w, v)` delivers `safeMsg r'` to `v`!
  let inEdge := { e : SyncEdge edge // e.1.2 = v }
  have hInDeliv : ∀ e : inEdge, ∃ k1, (node (r.stateAt k1) v).nbSafe r' e.1.1.1 = true := by
    intro ⟨e, hTgt⟩
    have hE : edge e.1.1 v = true := by rw [← hTgt]; exact e.2
    have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e r', uS) := by
      rcases fair.2 ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ with hOcc | hDis
      · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc k
        change taskOf e.1.1 aS = some (.inl (⟨e, rfl⟩, r')) at hMemS
        cases aS with
        | send eS rS =>
          simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
          have hP := Sum.inl.inj (Option.some.inj hMemS)
          have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
          have hEqR : rS = r' := (Prod.mk.inj hP).2
          subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
        | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
        | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
        | internal _ x => exact x.elim
      · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis k
        cases hS : (node (r.stateAt jD) e.1.1).sentSafe r' e.1.2 with
        | true => obtain ⟨jS, _, uS, hEvS⟩ := sentSafe_witness fair.1 jD e r' hS; exact ⟨jS, uS, hEvS⟩
        | false =>
          exact (hNotEnD (send_task_enabled fair.1 noStops jD e r' (hSelfMono e.1.1 jD hgeD hE) hS)).elim
    obtain ⟨jS, uS, hEvS⟩ := hSent
    obtain ⟨jR, _, uR, hEvR, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints edge) (processTasks edge) r e fair hEvS
    have hLocR := step_node_local (fair.1.2 jR (.receive e r') uR hEvR)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hTgt])
    rcases hLocR with ⟨_, hEqR⟩
    have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
    exact ⟨jR + 1, by rw [hPostR, hEqR]; simp⟩
  classical
  choose kIn hkIn using hInDeliv
  let kAll := Finset.univ.sup kIn
  have hAllNb : ∀ t, kAll ≤ t → ∀ w, edge w v = true → (node (r.stateAt t) v).nbSafe r' w = true := by
    intro t ht w hE
    let e : inEdge := ⟨⟨(w, v), hE⟩, rfl⟩
    exact hNbMono w (kIn e) t ((Finset.le_sup (Finset.mem_univ e)).trans ht) (hkIn e)
  -- Step 2: `respond v r'` fires!
  rcases fair.2 ⟨.inl v, .inr r'⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kAll
    change taskOf v a = some (.inr r') at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'
      have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMemJ)
      subst hEqR; exact ⟨j, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ _ => simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kAll
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true => obtain ⟨j, _, u, hEvJ⟩ := goEmitted_witness fair.1 jD v r' hG; exact ⟨j, u, hEvJ⟩
    | false => exact (hNotEnD (go_task_enabled fair.1 noStops jD v r' hG (hAllNb jD hgeD))).elim
```

#### alpha_sends_le_rounds_mul_edges

Bounds total Alpha synchronization messages up to round R by R · |E|.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L373)

```lean
/-- **§16.4.1 Alpha Exact Sync Message Bound (`≤ R * |E|`)**:
if no node has sent `safeMsg r'` for `r' ≥ R` by step `k`, then `syncSends r k = ∑ e, ∑ r' < R, sentSafe`,
hence `syncSends r k ≤ R * |E|`. -/
theorem alpha_sends_le_rounds_mul_edges (run : r.IsExecution (network edge)) (k R : Nat)
    (hMaxR : ∀ t < k, ∀ e r' u, r.events.get? t = some (.send e r', u) → r' < R) :
    syncSends r k ≤ R * Fintype.card (SyncEdge edge) := by
  have hEq : ∀ t ≤ k,
      syncSends r t = ∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
        if (node (r.stateAt t) e.1.1).sentSafe r' e.1.2 then 1 else 0 := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends]; symm; apply Finset.sum_eq_zero; intro e _
      apply Finset.sum_eq_zero; intro r' _
      have h0 := run.1 (.inl e.1.1); change node (r.stateAt 0) e.1.1 = _ at h0
      simp [h0, initialLocal]
    | succ t' ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      simp only [syncSends]
      cases hEv : r.events.get? t' with
      | none =>
        have hEqS : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
        rw [hEqS]; simp [ih']
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t' a u hEv
        rw [hPost]
        cases a with
        | internal _ x => exact x.elim
        | invoke j r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | stop j =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | receive e' r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.receive e' r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, hE⟩; rw [hE]
          simp [ih', hSEq]
        | respond j r0 =>
          have hSEq : ∀ e : SyncEdge edge, ∀ r', (node u e.1.1).sentSafe r' e.1.2 = (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 := by
            intro e r'
            by_cases hAct : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hAct]
            · rcases step_node_local hStep hAct with ⟨_, _, _, _, hE⟩; rw [hE]
          simp [ih', hSEq]
        | send e0 r0 =>
          have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 r0 u hEv
          have hLoc0 := step_node_local hStep (v := e0.1.1)
            (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          rcases hLoc0 with ⟨_, _, _, hSF, hEq0⟩
          have hSumEq : (∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
                if (node u e.1.1).sentSafe r' e.1.2 then 1 else 0) =
              (∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R,
                if (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 then 1 else 0) + 1 := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ e0),
                ← Finset.add_sum_erase _ _ (Finset.mem_univ e0)]
            have hAt0 : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSafe r' e0.1.2 then 1 else 0) =
                (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSafe r' e0.1.2 then 1 else 0) + 1 := by
              have hMem : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
              rw [← Finset.add_sum_erase _ _ hMem, ← Finset.add_sum_erase _ _ hMem]
              have hAtR0 : (if (node u e0.1.1).sentSafe r0 e0.1.2 then 1 else 0) =
                  (if (node (r.stateAt t') e0.1.1).sentSafe r0 e0.1.2 then 1 else 0) + 1 := by
                rw [hEq0]; simp [hSF]
              have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                  (if (node u e0.1.1).sentSafe r' e0.1.2 then 1 else 0) =
                  (if (node (r.stateAt t') e0.1.1).sentSafe r' e0.1.2 then 1 else 0) := by
                intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hEq0]; simp [hne]
              rw [hAtR0, Finset.sum_congr rfl hRestR]; ring
            have hRestE : ∀ e ∈ Finset.univ.erase e0,
                (∑ r' ∈ Finset.range R, if (node u e.1.1).sentSafe r' e.1.2 then 1 else 0) =
                (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentSafe r' e.1.2 then 1 else 0) := by
              intro e he
              have hne := (Finset.mem_erase.mp he).1
              apply Finset.sum_congr rfl; intro r' _
              by_cases hSrc : e.1.1 = e0.1.1
              · have hTgtNe : e.1.2 ≠ e0.1.2 := fun hT => hne (Subtype.ext (Prod.ext hSrc hT))
                rw [hSrc, hEq0]; simp [hTgtNe]
              · have hAbs : PointToPoint.role (syncTopology edge) (.inl e.1.1) (.send e0 r0 : Act edge) = .absent := by
                  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hSrc]
                rw [step_node_other hStep hAbs]
            rw [hAt0, Finset.sum_congr rfl hRestE]; ring
          rw [ih', hSumEq]
  rw [hEq k le_rfl]
  calc ∑ e : SyncEdge edge, ∑ r' ∈ Finset.range R, (if (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 then 1 else 0)
      ≤ ∑ _e : SyncEdge edge, ∑ _r' ∈ Finset.range R, 1 := by
          apply Finset.sum_le_sum; intro e _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
    _ = Fintype.card (SyncEdge edge) * R := by simp
    _ = R * Fintype.card (SyncEdge edge) := Nat.mul_comm _ _
```

#### alpha_sound

Proves that Synchronizer Alpha emits go(v, r) only after v and every in-neighbor of v have declared safe for round r.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L361)

```lean
/-- **§16.4.1 Alpha Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Alpha emits `go(v, r')` (`respond v r'`) at step `k`, every in-neighbor `w` of `v`
already has `selfSafe r' = true` at step `k`. -/
theorem alpha_sound (run : r.IsExecution (network edge)) (k : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? k = some (.respond v r', u)) :
    ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 k (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hAllNb, _⟩
  intro w hE
  exact (alpha_safety_inv run k).2 v w r' (hAllNb w hE)
```

#### alpha_timed

Proves that Alpha authorizes round r at every node within 2ℓ + wireD after all nodes become safe.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncAlpha.lean#L691)

```lean
/-- **§16.4.1 Alpha Parallel Elapsed-Time Bound (`T_ctrl = 2 * ell + wireD`)**:
whenever all in-neighbors `w` of `v` have `selfSafe r' = true` at step `k`, Alpha emits
`respond v r'` (`go(v, r')`) at some step `j` with `time (j + 1) ≤ time k + 2 * ell + wireD`. -/
theorem alpha_timed {bound : (tasks edge).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network edge)) (noStops : NoStops r)
    (clock : r.Admissible (tasks edge) bound time)
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ (e : SyncEdge edge) (r' : Nat), ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat), ∃ b, bound ⟨.inl v, .inr r'⟩ = some b ∧ b.val ≤ ell)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k + 2 * ell + wireD := by
  have hSelfMono : ∀ w t, k ≤ t → edge w v = true → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht hE
    induction t, ht using Nat.le_induction with
    | base => exact hAll w hE
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact selfSafe_preserved (run.2 t' aT uT hEvT) w r' iht
  have hNbMono : ∀ w t1 t2, t1 ≤ t2 → (node (r.stateAt t1) v).nbSafe r' w = true →
      (node (r.stateAt t2) v).nbSafe r' w = true := by
    intro w t1 t2 h12 h
    induction t2, h12 using Nat.le_induction with
    | base => exact h
    | succ t' _ iht =>
      cases hEvT : r.events.get? t' with
      | none => simpa [Path.stateAt, hEvT] using iht
      | some evT =>
        rcases evT with ⟨aT, uT⟩
        have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
        rw [hPT]; exact nbSafe_preserved (run.2 t' aT uT hEvT) v w r' iht
  let inEdge := { e : SyncEdge edge // e.1.2 = v }
  have hInBy : ∀ e : inEdge, ∃ k1, (node (r.stateAt k1) v).nbSafe r' e.1.1.1 = true ∧
      time k1 ≤ time k + ell + wireD := by
    intro ⟨e, hTgt⟩
    have hE : edge e.1.1 v = true := by rw [← hTgt]; exact e.2
    have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e r', uS) ∧
        time (jS + 1) ≤ time k + ell := by
      cases hS : (node (r.stateAt k) e.1.1).sentSafe r' e.1.2 with
      | true =>
        obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentSafe_witness run k e r' hS
        exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (le_add_of_nonneg_right zero_le)⟩
      | false =>
        obtain ⟨bS, hbSEq, hbSLe⟩ := sendCap e r'
        obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
          clock.wait ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ k bS hbSEq
            (send_task_enabled run noStops k e r' (hAll e.1.1 hE) hS)
        have hTimeEll : time (j + 1) ≤ time k + ell := hTimeJ.trans (add_le_add le_rfl hbSLe)
        rcases hOr with hMem | hDis
        · change taskOf e.1.1 a = some (.inl (⟨e, rfl⟩, r')) at hMem
          cases a with
          | send eS rS =>
            simp only [taskOf] at hMem; split_ifs at hMem with hSS
            have hP := Sum.inl.inj (Option.some.inj hMem)
            have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
            have hEqR : rS = r' := (Prod.mk.inj hP).2
            subst hEqE; subst hEqR; exact ⟨j, u, hEvJ, hTimeEll⟩
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
          | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
          | internal _ x => exact x.elim
        · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
          cases hS1 : (node (r.stateAt (j + 1)) e.1.1).sentSafe r' e.1.2 with
          | true =>
            obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentSafe_witness run (j + 1) e r' hS1
            exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
          | false =>
            have hEn1 := send_task_enabled run noStops (j + 1) e r' (hSelfMono e.1.1 (j + 1) (Nat.le_succ_of_le hge) hE) hS1
            exact (hDis (hPost ▸ hEn1)).elim
    obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
    obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS r' uS hEvS
    have hLocR := step_node_local (run.2 jR (.receive e r') uR hEvR)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, hTgt])
    rcases hLocR with ⟨_, hEqR⟩
    have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
    exact ⟨jR + 1, by rw [hPostR, hEqR]; simp, hTimeR.trans (add_le_add hTimeS le_rfl)⟩
  classical
  choose kIn hkIn using hInBy
  let kAll := Finset.univ.sup kIn
  have hkAllT : time kAll ≤ time k + ell + wireD := by
    by_cases hEmp : (Finset.univ : Finset inEdge) = ∅
    · simp only [kAll, hEmp, Finset.sup_empty, bot_eq_zero]
      exact (clock.mono (Nat.zero_le k)).trans ((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le))
    · obtain ⟨eMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
      rw [show kAll = kIn eMax from hMaxEq]; exact (hkIn eMax).2
  have hAllNb : ∀ t, kAll ≤ t → ∀ w, edge w v = true → (node (r.stateAt t) v).nbSafe r' w = true := by
    intro t ht w hE
    let e : inEdge := ⟨⟨(w, v), hE⟩, rfl⟩
    exact hNbMono w (kIn e) t ((Finset.le_sup (Finset.mem_univ e)).trans ht) (hkIn e).1
  cases hG : (node (r.stateAt kAll) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_witness run kAll v r' hG
    refine ⟨j, u, hEvJ, ?_⟩
    calc time (j + 1) ≤ time kAll := clock.mono hjLt
      _ ≤ time k + ell + wireD := hkAllT
      _ ≤ time k + 2 * ell + wireD := by
          have : time k + ell + wireD ≤ (time k + ell + wireD) + ell := le_add_of_nonneg_right zero_le
          convert this using 1; ring
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl v, .inr r'⟩ kAll bG hbGEq (go_task_enabled run noStops kAll v r' hG (hAllNb kAll le_rfl))
    have hTimeGoal : time (j + 1) ≤ time k + 2 * ell + wireD := by
      calc time (j + 1) ≤ time kAll + bG.val := hTimeJ
        _ ≤ (time k + ell + wireD) + ell := add_le_add hkAllT hbGLe
        _ = time k + 2 * ell + wireD := by ring
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr r') at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'
        have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMem)
        subst hEqR; exact ⟨j, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_witness run (j + 1) v r' hG1
        exact ⟨j0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        exact (hDis (hPost ▸ go_task_enabled run noStops (j + 1) v r' hG1 (hAllNb (j + 1) (Nat.le_succ_of_le hge)))).elim
```

#### async_bellmanFord_poly_via_localSync

Eliminates exponential async Bellman–Ford message blowup by running n − 1 rounds under LocalSync with at most (n − 1)|E| messages and O(n(ℓ + d_wire)) time.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L557)

```lean
/-- **§16.5.3 Flagship Polynomial-Message Asynchronous Bellman–Ford via `LocalSync`**:
solves asynchronous single-source shortest paths on any symmetric graph in:
- **Time**: `time 0 + (n - 1) * (2 * ell + 2 * d_wire)` (`O(n * (ell + d_wire))`)
- **Messages**: at most `(n - 1) * |E|` at global round `n - 1` (polynomial `O(n * |E|)`,
  eliminating the exponential message blowup of unsynchronized AsyncBellmanFord!). -/
theorem async_bellmanFord_poly_via_localSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {w : Fin n → Fin n → Nat} {root : Fin n}
    {r : Path (LocalSync.Config edge (Option Nat) Nat) (LocalSync.Act edge Nat)}
    {bound : (LocalSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (LocalSync.network (bellmanFordProtocol edge w root) (fun _ => ())))
    (noStops : LocalSync.NoStops r)
    (clock : r.Admissible (LocalSync.tasks (bellmanFordProtocol edge w root) (fun _ => ())) bound time)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (v : Fin n) :
    (∃ k,
      (∀ len cost, WWalk edge w len cost root v →
        optLe (LocalSync.node (r.stateAt k) v).state (some cost)) ∧
      (∀ d, (LocalSync.node (r.stateAt k) v).state = some d →
        ∃ len, WWalk edge w len d root v) ∧
      time k ≤ time 0 + ((n - 1 : Nat) : ℝ≥0) * (2 * ell + 2 * d_wire)) ∧
    (∀ k, (∀ u : Fin n, (LocalSync.node (r.stateAt k) u).round ≤ n - 1 ∧
        ((LocalSync.node (r.stateAt k) u).round = n - 1 → ∀ x, (LocalSync.node (r.stateAt k) u).sent x = false)) →
      LocalSync.prefixSends r k ≤ (n - 1) * Fintype.card (SyncEdge edge)) := by
  refine ⟨?_, fun k hR => LocalSync.localSync_sends_le_of_rounds_le runExec k (n - 1) hR⟩
  obtain ⟨k, hkR, hkT⟩ :=
    LocalSync.localSync_parallel_round_time_of_fifo_cap runExec noStops hSymm clock sendCap advCap fifoCap (n - 1) v
  have hSt : (LocalSync.node (r.stateAt k) v).state =
      run (bellmanFordProtocol edge w root) (fun _ => ()) (LocalSync.node (r.stateAt k) v).round v :=
    LocalSync.localSync_state_eq_synchronous runExec k v
  obtain ⟨hOpt, hWit⟩ := bellmanFord_global_shortest edge w root hkR v
  exact ⟨k, fun len cost hw => by rw [hSt]; exact hOpt len cost hw,
    fun d hd => by rw [hSt] at hd; obtain ⟨len, _, hw⟩ := hWit d hd; exact ⟨len, hw⟩, hkT⟩
```

#### async_bfs_via_safeSync

Lifts Chapter 4 BFS through SafeSync, establishing exact shortest-path parent discovery at distance d + 1 within (d + 1)(4ℓ + 2·wireD + T_ctrl) time.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L227)

```lean
/-- **§16.5.2 Asynchronous BFS via `SafeSync`**:
under any timed Safe Controller with latency `T_ctrl`, every node at distance `d + 1` from `root`
discovers its shortest-path BFS parent within `time 0 + (d + 1) * (4 * ell + 2 * wireD + T_ctrl)`. -/
theorem async_bfs_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool} {root : Fin n}
    {r : Path (SafeSync.Config edge (BFS.State n) Unit) (SafeSync.Act edge Unit)}
    {bound : (SafeSync.tasks (BFS.protocol edge root) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (BFS.protocol edge root) (fun _ => ())))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (BFS.protocol edge root) (fun _ => ())) bound time)
    (wire : SafeSync.WireDeliveryCap (p := BFS.protocol edge root) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) (d : Nat) (hDist : BFS.AtDistance edge root v (d + 1)) :
    ∃ k, (SafeSync.node (r.stateAt k) v).state.marked = true ∧
      (∃ u, (SafeSync.node (r.stateAt k) v).state.parent = some u ∧
        edge u v = true ∧ BFS.AtDistance edge root u d) ∧
      time k ≤ time 0 + ((d + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap (d + 1) v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  obtain ⟨u, hPar, _, hEdge, hUD⟩ := BFS.parent_at_discovery edge root v d hDist
  have hMarkD : (run (BFS.protocol edge root) (fun _ => ()) (d + 1) v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v (d + 1) (by rw [hPar]; rfl)
  have hParK : (run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v).parent = some u :=
    (BFS.parent_stable edge root v hkR hMarkD).trans hPar
  have hMarkK : (run (BFS.protocol edge root) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v).marked = true :=
    TreeBroadcast.parent_some_marked edge root v _ (by rw [hParK]; rfl)
  exact ⟨k, by rw [hSt]; exact hMarkK, ⟨u, by rw [hSt]; exact hParK, hEdge, hUD⟩, hkT⟩
```

#### async_floodMax_via_localSync

Lifts FloodMax through LocalSync with O(D(ℓ + d_wire)) time and at most D · |E| messages.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L127)

```lean
/-- **§16.5.1 Asynchronous Leader Election via `LocalSync`**:
on a symmetric diameter-`D` graph with concrete FIFO head-delivery caps `d_wire`, every node
learns the exact maximum UID `Finset.univ.sup uid` within `time 0 + D * (2 * ell + 2 * d_wire)`
(and total messages through clean global round `D` are `D * |E|`). -/
theorem async_floodMax_via_localSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {uid : Fin n → Nat} {D : Nat}
    {r : Path (LocalSync.Config edge Nat Nat) (LocalSync.Act edge Nat)}
    {bound : (LocalSync.tasks (floodMaxProtocol edge) uid).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (hDiam : ∀ u v : Fin n, ∃ d ≤ D, Walk edge d u v)
    (runExec : r.IsExecution (LocalSync.network (floodMaxProtocol edge) uid))
    (noStops : LocalSync.NoStops r)
    (clock : r.Admissible (LocalSync.tasks (floodMaxProtocol edge) uid) bound time)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (v : Fin n) :
    ∃ k, (LocalSync.node (r.stateAt k) v).state = Finset.univ.sup uid ∧
      time k ≤ time 0 + (D : ℝ≥0) * (2 * ell + 2 * d_wire) := by
  obtain ⟨k, hkR, hkT⟩ :=
    LocalSync.localSync_parallel_round_time_of_fifo_cap runExec noStops hSymm clock sendCap advCap fifoCap D v
  refine ⟨k, ?_, hkT⟩
  have hSt : (LocalSync.node (r.stateAt k) v).state =
      run (floodMaxProtocol edge) uid (LocalSync.node (r.stateAt k) v).round v :=
    LocalSync.localSync_state_eq_synchronous runExec k v
  exact hSt.trans (floodMax_correct edge uid D hDiam hkR v)
```

#### async_treeBroadcast_via_safeSync

Lifts a D-round spanning-tree broadcast protocol through SafeSync in time D · (4ℓ + 2·wireD + T_ctrl) and at most twice the synchronous tree messages.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L895)

```lean
/-- **§16.5.4b Asynchronous `D`-Round Tree Broadcast via `SafeSync`**:
given any tree child relation `isChild` of height `≤ D` from `root`:
1. Every node `v` reachable in `≤ D` tree hops receives `some msg` within
   `time 0 + D * (4 * ell + 2 * wireD + T_ctrl)`.
2. Total app + ack messages up to the pre-send boundary of round `D` are at most
   `2 * Synchronous.messages (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) D`. -/
theorem async_treeBroadcast_via_safeSync {n : Nat} {V : Type} [Nonempty V]
    {edge : Fin n → Fin n → Bool} {root : Fin n} {isChild : Fin n → Fin n → Bool} {msg : V}
    {r : Path (SafeSync.Config edge (BroadcastState V) V) (SafeSync.Act edge V)}
    {bound : (SafeSync.tasks (treeBroadcastProtocol edge root isChild msg) (fun _ => ())).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (treeBroadcastProtocol edge root isChild msg) (fun _ => ())))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (treeBroadcastProtocol edge root isChild msg) (fun _ => ())) bound time)
    (wire : SafeSync.WireDeliveryCap (p := treeBroadcastProtocol edge root isChild msg) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (D : Nat) (v : Fin n)
    (hTree : ∃ len ≤ D, Walk (fun u w => edge u w && isChild u w) len root v) :
    (∃ k, (SafeSync.node (r.stateAt k) v).state.val = some msg ∧
      time k ≤ time 0 + (D : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl)) ∧
    (∀ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) u).round ≤ D ∧
        ((SafeSync.node (r.stateAt k) u).round = D → ∀ x, (SafeSync.node (r.stateAt k) u).sentApp x = false)) →
      SafeSync.appSends r k + SafeSync.ackSends r k ≤
        2 * Synchronous.messages (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) D) := by
  refine ⟨?_, fun k hR => SafeSync.safeSync_total_sends_le_two_mul_messages runExec hSymm ctrlSound k D hR⟩
  obtain ⟨len, hlen, hw⟩ := hTree
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap D v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (treeBroadcastProtocol edge root isChild msg) (fun _ => ()) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  exact ⟨k, by rw [hSt]; exact treeBroadcast_correct edge root isChild msg hw (hlen.trans hkR), hkT⟩
```

#### async_tree_registration_via_safeSync

Lifts Chapter 4 TreeBroadcast.registration through SafeSync in one safe round with at most twice the synchronous registration messages.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L643)

```lean
/-- **§16.5.4 Asynchronous Tree Registration via `SafeSync`**:
directly instantiating the book's Chapter 4 `TreeBroadcast.registration edge` inside `SafeSync`:
1. Within `time 0 + (4 * ell + 2 * wireD + T_ctrl)` (1 round), every node `v` learns its exact
   set of BFS children (`children u = true ↔ BFS parent of u = some v`).
2. Total app+ack messages through round 1 are at most `2 * Synchronous.messages (TreeBroadcast.registration edge) ... 1`
   (zero dummy messages on non-parent edges!). -/
theorem async_tree_registration_via_safeSync {n : Nat} {edge : Fin n → Fin n → Bool}
    {root : Fin n} {D : Nat}
    {r : Path (SafeSync.Config edge (TreeBroadcast.RegistrationState n) Unit) (SafeSync.Act edge Unit)}
    {bound : (SafeSync.tasks (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, edge u v = edge v u)
    (runExec : r.IsExecution (SafeSync.network (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)))
    (noStops : SafeSync.NoStops r)
    (ctrlSound : SafeSync.SafeControllerSound r)
    (ctrlTimed : SafeSync.SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (SafeSync.tasks (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D)) bound time)
    (wire : SafeSync.WireDeliveryCap (p := TreeBroadcast.registration edge) r time wireD)
    (appSendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (v : Fin n) :
    (∃ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) v).state.children u = true ↔
        (run (BFS.protocol edge root) (fun _ => ()) D u).parent = some v) ∧
      time k ≤ time 0 + (4 * ell + 2 * wireD + T_ctrl)) ∧
    (∀ k, (∀ u : Fin n, (SafeSync.node (r.stateAt k) u).round ≤ 1 ∧
        ((SafeSync.node (r.stateAt k) u).round = 1 → ∀ x, (SafeSync.node (r.stateAt k) u).sentApp x = false)) →
      SafeSync.appSends r k + SafeSync.ackSends r k ≤
        2 * Synchronous.messages (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1) := by
  refine ⟨?_, fun k hR => SafeSync.safeSync_total_sends_le_two_mul_messages runExec hSymm ctrlSound k 1 hR⟩
  obtain ⟨k, hkR, hkT⟩ :=
    SafeSync.safeSync_parallel_round_time_bound hSymm runExec noStops ctrlSound ctrlTimed clock wire
      appSendCap ackSendCap safeCap advCap 1 v
  have hSt : (SafeSync.node (r.stateAt k) v).state =
      run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) (SafeSync.node (r.stateAt k) v).round v :=
    SafeSync.safeSync_state_eq_synchronous runExec ctrlSound k v
  have hStable : ∀ t, 1 ≤ t →
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t v).children =
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1 v).children := by
    intro t ht; induction t, ht using Nat.le_induction with
    | base => rfl
    | succ t' ht' iht =>
      have hSent : ∀ u, (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).sent = true := by
        intro u
        cases t' with
        | zero => omega
        | succ t'' => simp [run_succ, Synchronous.round, Synchronous.step, TreeBroadcast.registration]
      funext u
      have hEqU := congrFun iht u
      have hStep : (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) (t' + 1) v).children u =
          ((run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' v).children u ||
           (delivery (TreeBroadcast.registration edge) (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t') u v).isSome) := rfl
      have hDelNone : delivery (TreeBroadcast.registration edge) (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t') u v = none := by
        change (if edge u v = true then
          if (!(run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).sent &&
              ((run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) t' u).parent == some v)) = true
          then some () else none else none) = none
        simp [hSent u]
      rw [hStep, hDelNone]; simpa using hEqU
  refine ⟨k, fun u => ?_, by simpa using hkT⟩
  have hC : (SafeSync.node (r.stateAt k) v).state.children u =
      (run (TreeBroadcast.registration edge) (TreeBroadcast.registrationInput edge root D) 1 v).children u := by
    rw [hSt]
    exact congrFun (hStable _ hkR) u
  rw [hC]
  exact TreeBroadcast.registration_iff_parent edge root D hSymm u v
```

#### bellmanFord_global_shortest

Proves that after n − 1 rounds, every node distance is optimal over all weighted walks and every finite distance is witnessed by a realized walk.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L542)

```lean
/-- **Exact Synchronous Bellman–Ford Optimality in `n - 1` Rounds**:
at any round `t ≥ n - 1`:
1. Every reachable vertex `v` with any walk of weight `cost` from `root` has `dist(t, v) ≤ cost`.
2. Every finite `dist(t, v) = some d` is realized by an actual walk from `root` to `v` of weight `d`. -/
theorem bellmanFord_global_shortest {n : Nat} (edge : Fin n → Fin n → Bool) (w : Fin n → Fin n → Nat)
    (root : Fin n) {t : Nat} (ht : n - 1 ≤ t) (v : Fin n) :
    (∀ len cost, WWalk edge w len cost root v →
      optLe (run (bellmanFordProtocol edge w root) (fun _ => ()) t v) (some cost)) ∧
    (∀ d, run (bellmanFordProtocol edge w root) (fun _ => ()) t v = some d →
      ∃ len ≤ t, WWalk edge w len d root v) := by
  refine ⟨fun len cost hw => ?_, fun d hd => bellmanFord_witness_walk edge w root t v hd⟩
  obtain ⟨len', hlt', cost', hcle, hw'⟩ := wwalk_shorten edge w hw
  have hLe' := bellmanFord_le_walk edge w root hw' (t := t) (by omega)
  exact optLe_trans hLe' (by simp [optLe]; exact hcle)
```

#### floodMax_correct

Proves that FloodMax disseminates the global maximum identifier to every node within D rounds on any graph of strong diameter ≤ D.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncApplications.lean#L116)

```lean
/-- Synchronous FloodMax correctness: if every pair of nodes is connected by a walk of length `≤ D`,
then at every round `t ≥ D`, every node holds `Finset.univ.sup uid`. -/
theorem floodMax_correct {n : Nat} (edge : Fin n → Fin n → Bool) (uid : Fin n → Nat)
    (D : Nat) (hDiam : ∀ u v : Fin n, ∃ d ≤ D, Walk edge d u v)
    {t : Nat} (ht : D ≤ t) (v : Fin n) :
    run (floodMaxProtocol edge) uid t v = Finset.univ.sup uid := by
  apply Nat.le_antisymm (floodMax_le_sup edge uid t v)
  refine Finset.sup_le fun u _ => ?_
  obtain ⟨d, hdLe, hw⟩ := hDiam u v
  exact (floodMax_walk_ge edge uid hw).trans (floodMax_mono edge uid v (hdLe.trans ht))
```

#### almost_sure_async_maximal_independent_set

Almost every independent uniform local priority tape yields a finite cut with complete MIS decisions in every stop-free weakly fair FIFO execution.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L399)

```lean
/-- Almost-sure correctness with genuine schedule quantification inside `∀ᵐ`:
for almost every priority tape, every weakly fair nonstopping `LocalSync` schedule reaches
a finite common physical cut `K` from which onward decisions agree with a synchronous MIS
(with no physical-time probability claim). -/
theorem almost_sure_async_maximal_independent_set {n : Nat}
    {edge : Fin n → Fin n → Bool} (hG : SyncLubyMIS.UndirectedLoopless edge) :
    ∀ᵐ tape ∂SyncLubyMIS.uniformPriorityTape n,
      ∀ (r : AsyncPath edge),
        r.IsFairExecution (asyncTasks edge tape) →
        LocalSync.NoStops r →
        ∃ K : Nat, ∀ k ≥ K,
          (∀ v : Fin n, asyncDecision (r.stateAt k) v ≠ none) ∧
          SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) ∧
          ∃ m : Nat, ∀ v : Fin n,
            asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape (3 * m) v :=
  (SyncLubyMIS.almost_sure_maximal_independent_set hG).mono fun tape htape => by
    obtain ⟨m, hdec, _⟩ := htape
    intro r fair noStops
    obtain ⟨K, hK⟩ := async_mis_of_sync_success hG fair noStops (3 * m) hdec
    exact ⟨K, fun k hk => ⟨(hK k hk).2.1, (hK k hk).2.2, ⟨m, (hK k hk).1⟩⟩⟩
```

#### asyncDecision_independent

Adjacent nodes cannot both select themselves, even if they are at different simulated rounds.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L260)

```lean
/-- Independence at every boundary `k` of every legal execution (no fairness or `NoStops`). -/
theorem asyncDecision_independent {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape)) (k : Nat) :
    SyncLubyMIS.IsIndependentSet edge (asyncSelected (r.stateAt k)) := by
  intro u v hu hv
  have hu' := asyncDecision_reflect_at_maxRound run k u true
    ((asyncSelected_eq_true_iff _ u).mp hu)
  have hv' := asyncDecision_reflect_at_maxRound run k v true
    ((asyncSelected_eq_true_iff _ v).mp hv)
  exact SyncLubyMIS.decision_independent hG tape (maxLocalRound (r.stateAt k)) u v
    ((SyncLubyMIS.selectedAt_eq_true_iff _ _ _ _).mpr hu')
    ((SyncLubyMIS.selectedAt_eq_true_iff _ _ _ _).mpr hv')
```

#### async_mis_by_round_deadline

Under bounded local and wire delays, translates a successful logical round into a common timed decision cut.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncMIS.lean#L420)

```lean
/-- A successful logical round yields a common elapsed deadline under bounded
local send and advance times and a FIFO wire delivery cap. -/
theorem async_mis_by_round_deadline {n : Nat} {edge : Fin n → Fin n → Bool}
    (hG : SyncLubyMIS.UndirectedLoopless edge) {tape : SyncLubyMIS.Tape n}
    {r : AsyncPath edge} (run : r.IsExecution (asyncNetwork edge tape))
    (noStops : LocalSync.NoStops r)
    {bound : (asyncTasks edge tape).Task → Option Duration} {time : Nat → ℝ≥0}
    {ell wireD : ℝ≥0}
    (clock : r.Admissible (asyncTasks edge tape) bound time)
    (wire : LocalSync.WireDeliveryCap (p := lubySyncProtocol edge) r time wireD)
    (sendCap : ∀ e : SyncEdge edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (T : Nat) (hdec : ∀ v, SyncLubyMIS.decision edge tape T v ≠ none) :
    ∃ k, time k ≤ time 0 + (T : ℝ≥0) * (2 * ell + wireD) ∧
      (∀ v, asyncDecision (r.stateAt k) v = SyncLubyMIS.decision edge tape T v) ∧
      (∀ v, asyncDecision (r.stateAt k) v ≠ none) ∧
      SyncLubyMIS.IsMaximalIndependentSet edge (asyncSelected (r.stateAt k)) := by
  obtain ⟨k, deadline, rounds⟩ :=
    LocalSync.common_timed_round (lubySyncProtocol edge) (privateTape tape)
      run noStops clock wire sendCap advCap T
  exact ⟨k, deadline, mis_at_round_cut hG run T k hdec rounds⟩
```

#### beta_live

Proves that once all nodes are safe for round r, every live fair Beta execution eventually emits go(v, r) at every node.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L969)

```lean
/-- **§16.4.2 Beta Weak-Fairness Liveness**: whenever all nodes have `selfSafe r' = true` at step `k`,
every node `v` eventually emits `respond v r'` (`go(v, r')`). -/
theorem beta_live (fair : r.IsFairExecution (tasks T)) (noStops : NoStops r)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) := by
  have hSelfAt : ∀ w t, k ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact selfSafe_preserved (fair.1.2 t' a u hEv) w r' iht
  -- Phase 1 (Convergecast): by induction on `d = T.height - T.depth u`, every `u` reaches `subtreeReady`!
  have hConv : ∀ d, ∀ u : Fin n, T.height - T.depth u ≤ d →
      ∃ ku ≥ k, subtreeReady T u (node (r.stateAt ku) u) r' := by
    intro d
    induction d with
    | zero =>
      intro u hu
      refine ⟨k, le_rfl, hAll u, fun c hc hp => ?_⟩
      have hD1 := T.depth_step c hc; rw [hp] at hD1
      have hD2 := T.depth_le c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ T.root ∧ T.parent c = u }
      have hChildDeliv : ∀ c : Child, ∃ kc ≥ k, (node (r.stateAt kc) u).childSafe r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : T.height - T.depth c ≤ d' := by
          have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
        obtain ⟨kc0, hkc0Ge, hReadyC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, T.parent c), T.edge_up c hc⟩
        have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.subtreeSafe r'), uS) := by
          rcases fair.2 ⟨.inl c, .inl (⟨e, rfl⟩, r')⟩ with hOcc | hDis
          · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc kc0
            change taskOf c aS = some (.inl (⟨e, rfl⟩, r')) at hMemS
            cases aS with
            | send eS pktS =>
              cases pktS with
              | subtreeSafe rS =>
                simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
                have hP := Sum.inl.inj (Option.some.inj hMemS)
                have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                have hEqR : rS = r' := (Prod.mk.inj hP).2
                subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
              | pulse _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
            | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
            | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
            | internal _ x => exact x.elim
          · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kc0
            cases hS : (node (r.stateAt jD) c).sentUp r' with
            | true => obtain ⟨jS, _, uS, hEvS⟩ := sentUp_witness fair.1 jD c hc r' hS; exact ⟨jS, uS, hEvS⟩
            | false =>
              exact (hNotEnD (subtreeSafe_task_enabled fair.1 noStops jD c hc r' hS
                (subtreeReady_mono fair.1 hgeD c r' hReadyC))).elim
        obtain ⟨jS, uS, hEvS⟩ := hSent
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints T) (processTasks T) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by rw [hPostR, hEqR]; simp [e]
        refine ⟨max k (jR + 1), le_max_left _ _, ?_⟩
        have hMono : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT =>
              rcases evT with ⟨aT, uT⟩
              have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
              rw [hPT]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hMono _ (le_max_right _ _)
      classical
      choose kC hkC using hChildDeliv
      let kU := max k (Finset.univ.sup kC)
      refine ⟨kU, le_max_left _ _, hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hLe : kC ch ≤ kU := (Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _)
      have hMono : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
      exact hMono kU hLe
  -- Phase 2 (Broadcast): by induction on `d = T.depth u`, every `u` reaches `pulseReady`!
  have hBcast : ∀ d, ∀ u : Fin n, T.depth u = d → ∃ ku, pulseReady T u (node (r.stateAt ku) u) r' := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hR : u = T.root := by
        by_contra hne; have := T.depth_step u hne; omega
      subst hR
      obtain ⟨kR, _, hReadyR⟩ := hConv T.height T.root (by omega)
      exact ⟨kR, by simp [pulseReady, hReadyR]⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ T.root := by intro h; rw [h, T.depth_root] at hu; omega
      have hParD : T.depth (T.parent u) = d' := by have := T.depth_step u hNe; omega
      obtain ⟨kP, hReadyP⟩ := ih (T.parent u) hParD
      let e : SyncEdge edge := ⟨(T.parent u, u), T.edge_down u hNe⟩
      have hSent : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.pulse r'), uS) := by
        rcases fair.2 ⟨.inl (T.parent u), .inr (.inl (⟨e, rfl⟩, r'))⟩ with hOcc | hDis
        · obtain ⟨jS, _, aS, uS, hEvS, hMemS⟩ := hOcc kP
          change taskOf (T.parent u) aS = some (.inr (.inl (⟨e, rfl⟩, r'))) at hMemS
          cases aS with
          | send eS pktS =>
            cases pktS with
            | pulse rS =>
              simp only [taskOf] at hMemS; split_ifs at hMemS with hSS
              have hP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMemS))
              have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
              have hEqR : rS = r' := (Prod.mk.inj hP).2
              subst hEqE; subst hEqR; exact ⟨jS, uS, hEvS⟩
            | subtreeSafe _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
          | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemS
          | respond _ _ => simp only [taskOf] at hMemS; split_ifs at hMemS; cases hMemS
          | internal _ x => exact x.elim
        · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kP
          cases hS : (node (r.stateAt jD) (T.parent u)).sentDown r' u with
          | true => obtain ⟨jS, _, uS, hEvS⟩ := sentDown_witness fair.1 jD u hNe r' hS; exact ⟨jS, uS, hEvS⟩
          | false =>
            exact (hNotEnD (pulse_task_enabled fair.1 noStops jD u hNe r' hS
              (pulseReady_mono fair.1 hgeD (T.parent u) r' hReadyP))).elim
      obtain ⟨jS, uS, hEvS⟩ := hSent
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints T) (processTasks T) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      exact ⟨jR + 1, by simp [pulseReady, hNe, hPostR, hEqR, e]⟩
  -- Phase 3: emit `respond v r'`!
  obtain ⟨kV, hReadyV⟩ := hBcast (T.depth v) v rfl
  rcases fair.2 ⟨.inl v, .inr (.inr r')⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kV
    change taskOf v a = some (.inr (.inr r')) at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'
      have hEqR : r0 = r' := Sum.inr.inj (Sum.inr.inj (Option.some.inj hMemJ))
      subst hEqR; exact ⟨j, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ pkt => cases pkt <;> (simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ)
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kV
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true => obtain ⟨j, _, u, hEvJ⟩ := goEmitted_witness fair.1 jD v r' hG; exact ⟨j, u, hEvJ⟩
    | false =>
      exact (hNotEnD (go_task_enabled fair.1 noStops jD v r' hG (pulseReady_mono fair.1 hgeD v r' hReadyV))).elim
```

#### beta_sends_le_rounds_mul_two_tree_edges

Bounds total Beta convergecast and pulse-broadcast messages up to round R by R · 2(n − 1).

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L586)

```lean
/-- **§16.4.2 Beta Exact Sync Message Bound (`≤ R * 2 * (n - 1)`)**:
if no Beta packet is sent for round `r' ≥ R` by step `k`, total sync messages are at most
`R * (2 * (n - 1))` (one `.subtreeSafe` up and one `.pulse` down per non-root node per round). -/
theorem beta_sends_le_rounds_mul_two_tree_edges (run : r.IsExecution (network T)) (k R : Nat)
    (hMaxR : ∀ t < k, ∀ e pkt u, r.events.get? t = some (.send e pkt, u) →
      match pkt with | .subtreeSafe r' => r' < R | .pulse r' => r' < R) :
    syncSends r k ≤ R * (2 * (n - 1)) := by
  let nonRoots : Finset (Fin n) := Finset.univ.erase T.root
  have hCardNR : nonRoots.card = n - 1 := by
    simp [nonRoots, Finset.card_erase_of_mem (Finset.mem_univ T.root)]
  have hEq : ∀ t ≤ k,
      syncSends r t =
        (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t) v).sentUp r' then 1 else 0) +
        (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t) (T.parent c)).sentDown r' c then 1 else 0) := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends]; symm
      have h1 : ∀ v : Fin n, ∀ r', (node (r.stateAt 0) v).sentUp r' = false := by
        intro v r'; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal]
      have h2 : ∀ v c : Fin n, ∀ r', (node (r.stateAt 0) v).sentDown r' c = false := by
        intro v c r'; have h0 := run.1 (.inl v); change node (r.stateAt 0) v = _ at h0; simp [h0, initialLocal]
      simp [h1, h2]
    | succ t' ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      simp only [syncSends]
      cases hEv : r.events.get? t' with
      | none =>
        have hEqS : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
        rw [hEqS]; simp [ih']
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t' a u hEv
        rw [hPost]
        cases a with
        | internal _ x => exact x.elim
        | invoke j r0 =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | stop j =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | respond j r0 =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]
          simp [ih', hUp, hDn]
        | receive e' pkt' =>
          have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
            intro v r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE])
          have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
            intro v c r'
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE])
          simp [ih', hUp, hDn]
        | send e0 pkt =>
          cases pkt with
          | subtreeSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeSafe r0) u hEv
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, hNeR, _, _, hSUF, _, hEq0⟩
            have hDn : ∀ v c r', (node u v).sentDown r' c = (node (r.stateAt t') v).sentDown r' c := by
              intro v c r'
              by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.subtreeSafe r0) : Act edge) = .absent
              · rw [step_node_other hStep hA]
              · rcases step_node_local hStep hA with ⟨_, _, _, _, _, _, hE⟩; rw [hE]
            have hUpSum : (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node u v).sentUp r' then 1 else 0) =
                (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentUp r' then 1 else 0) + 1 := by
              have hMemV : e0.1.1 ∈ nonRoots := Finset.mem_erase.mpr ⟨hNeR, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentUp r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentUp r' then 1 else 0) + 1 := by
                have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hAtR : (if (node u e0.1.1).sentUp r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentUp r0 then 1 else 0) + 1 := by
                  rw [hEq0]; simp [hSUF]
                have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                    (if (node u e0.1.1).sentUp r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentUp r' then 1 else 0) := by
                  intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hEq0]; simp [Function.update_of_ne hne]
                rw [hAtR, Finset.sum_congr rfl hRestR]; ring
              have hRestV : ∀ v ∈ nonRoots.erase e0.1.1,
                  (∑ r' ∈ Finset.range R, if (node u v).sentUp r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentUp r' then 1 else 0) := by
                intro v hv; have hne := (Finset.mem_erase.mp hv).1
                have hAbs : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.subtreeSafe r0) : Act edge) = .absent := by
                  simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hne]
                simp [step_node_other hStep hAbs]
              rw [hAtV, Finset.sum_congr rfl hRestV]; ring
            simp only [ih', hUpSum, hDn]; ring
          | pulse r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.pulse r0) u hEv
            have hLoc0 := step_node_local hStep (v := e0.1.1)
              (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
            rcases hLoc0 with ⟨_, hNeR, hParEq, _, hSDF, _, hEq0⟩
            have hUp : ∀ v r', (node u v).sentUp r' = (node (r.stateAt t') v).sentUp r' := by
              intro v r'
              by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.send e0 (.pulse r0) : Act edge) = .absent
              · rw [step_node_other hStep hA]
              · rcases step_node_local hStep hA with ⟨_, _, _, _, _, _, hE⟩; rw [hE]
            have hDnSum : (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node u (T.parent c)).sentDown r' c then 1 else 0) =
                (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent c)).sentDown r' c then 1 else 0) + 1 := by
              have hMemC : e0.1.2 ∈ nonRoots := Finset.mem_erase.mpr ⟨hNeR, Finset.mem_univ _⟩
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) + 1 := by
                have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hAtR : (if (node u (T.parent e0.1.2)).sentDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r0 e0.1.2 then 1 else 0) + 1 := by
                  rw [hParEq, hEq0]; simp [hSDF]
                have hRestR : ∀ r' ∈ (Finset.range R).erase r0,
                    (if (node u (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (T.parent e0.1.2)).sentDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; have hne := (Finset.mem_erase.mp hr').1; rw [hParEq, hEq0]; simp [hne]
                rw [hAtR, Finset.sum_congr rfl hRestR]; ring
              have hRestC : ∀ c ∈ nonRoots.erase e0.1.2,
                  (∑ r' ∈ Finset.range R, if (node u (T.parent c)).sentDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (T.parent c)).sentDown r' c then 1 else 0) := by
                intro c hc; have hne := (Finset.mem_erase.mp hc).1
                apply Finset.sum_congr rfl; intro r' _
                by_cases hP : T.parent c = e0.1.1
                · rw [hP, hEq0]; simp [hne]
                · have hAbs : PointToPoint.role (syncTopology edge) (.inl (T.parent c)) (.send e0 (.pulse r0) : Act edge) = .absent := by
                    simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hP]
                  rw [step_node_other hStep hAbs]
              rw [hAtC, Finset.sum_congr rfl hRestC]; ring
            simp only [ih', hUp, hDnSum]; ring
  rw [hEq k le_rfl]
  have h1 : (∑ v ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt k) v).sentUp r' then 1 else 0) ≤
      nonRoots.card * R := by
    calc _ ≤ ∑ _v ∈ nonRoots, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro v _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = nonRoots.card * R := by simp
  have h2 : (∑ c ∈ nonRoots, ∑ r' ∈ Finset.range R, if (node (r.stateAt k) (T.parent c)).sentDown r' c then 1 else 0) ≤
      nonRoots.card * R := by
    calc _ ≤ ∑ _c ∈ nonRoots, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro c _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = nonRoots.card * R := by simp
  rw [hCardNR] at h1 h2
  have hMul : R * (2 * (n - 1)) = (n - 1) * R + (n - 1) * R := by ring
  omega
```

#### beta_sound

Proves that Synchronizer Beta emits go(v, r) only after every node in the spanning tree has declared safe for round r.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L569)

```lean
/-- **§16.4.2 Beta Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Beta emits `go(v, r')` (`respond v r'`) at step `k`, EVERY node `w : Fin n`
(and hence every in-neighbor of `v`) already has `selfSafe r' = true` at step `k`. -/
theorem beta_sound (run : r.IsExecution (network T)) (k : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? k = some (.respond v r', u)) :
    ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 k (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hPR, _⟩
  have hInv := beta_safety_inv run k
  unfold pulseReady at hPR
  split_ifs at hPR with hR
  · rw [hR] at hPR
    intro w
    exact all_descendants_safe_of_subtreeReady (fun a c hc hp hcs => hInv.2.1 a c r' hc hp hcs) hPR w (isDescendant_root T w)
  · exact hInv.2.2.2 v r' hPR
```

#### beta_timed

Proves that Beta authorizes round r at every node within (2H + 1)ℓ + 2H·wireD over a spanning tree of height H.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncBeta.lean#L1135)

```lean
/-- **§16.4.2 Beta Parallel Elapsed-Time Bound (`T_ctrl = (2*H + 1)*ell + 2*H*wireD`)**:
whenever all nodes have `selfSafe r' = true` at step `k`, every node `v` emits `respond v r'`
at some step `j` with `time (j + 1) ≤ time k + (2 * T.height + 1) * ell + 2 * T.height * wireD`. -/
theorem beta_timed {bound : (tasks T).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network T)) (noStops : NoStops r)
    (clock : r.Admissible (tasks T) bound time)
    (wire : WireDeliveryCap r time wireD)
    (upCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, r')⟩ = some b ∧ b.val ≤ ell)
    (downCap : ∀ (e : SyncEdge edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat),
      ∃ b, bound ⟨.inl v, .inr (.inr r')⟩ = some b ∧ b.val ≤ ell)
    (k : Nat) (v : Fin n) (r' : Nat)
    (hAll : ∀ w : Fin n, (node (r.stateAt k) w).selfSafe r' = true) :
    ∃ j, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
  have hSelfAt : ∀ w t, k ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hP : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        rw [hP]; exact selfSafe_preserved (run.2 t' a u hEv) w r' iht
  -- Phase 1 (Convergecast): `subtreeReady` at `u` by `time k + d * (ell + wireD)` for `T.height - T.depth u ≤ d`!
  have hConv : ∀ d, ∀ u : Fin n, T.height - T.depth u ≤ d →
      ∃ ku ≥ k, subtreeReady T u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k + (d : ℝ≥0) * (ell + wireD) := by
    intro d
    induction d with
    | zero =>
      intro u hu
      refine ⟨k, le_rfl, ⟨hAll u, fun c hc hp => ?_⟩, by simp⟩
      have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ T.root ∧ T.parent c = u }
      have hChildBy : ∀ c : Child, ∃ kc ≥ k, (node (r.stateAt kc) u).childSafe r' c.1 = true ∧
          time kc ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : T.height - T.depth c ≤ d' := by
          have h1 := T.depth_step c hc; rw [hp] at h1; have h2 := T.depth_le c; omega
        obtain ⟨kc0, hkc0Ge, hReadyC, hTimeC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, T.parent c), T.edge_up c hc⟩
        have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.subtreeSafe r'), uS) ∧
            time (jS + 1) ≤ time k + (d' : ℝ≥0) * (ell + wireD) + ell := by
          cases hS : (node (r.stateAt kc0) c).sentUp r' with
          | true =>
            obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentUp_witness run kc0 c hc r' hS
            exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (hTimeC0.trans (le_add_of_nonneg_right zero_le))⟩
          | false =>
            obtain ⟨bU, hbUEq, hbULe⟩ := upCap e r'
            obtain ⟨j, hge, ⟨a, u0, hEvJ, hOr⟩, hTimeJ⟩ :=
              clock.wait ⟨.inl c, .inl (⟨e, rfl⟩, r')⟩ kc0 bU hbUEq
                (subtreeSafe_task_enabled run noStops kc0 c hc r' hS hReadyC)
            have hTimeEll : time (j + 1) ≤ time k + (d' : ℝ≥0) * (ell + wireD) + ell :=
              (hTimeJ.trans (add_le_add le_rfl hbULe)).trans (add_le_add hTimeC0 le_rfl)
            rcases hOr with hMem | hDis
            · change taskOf c a = some (.inl (⟨e, rfl⟩, r')) at hMem
              cases a with
              | send eS pktS =>
                cases pktS with
                | subtreeSafe rS =>
                  simp only [taskOf] at hMem; split_ifs at hMem with hSS
                  have hP := Sum.inl.inj (Option.some.inj hMem)
                  have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                  have hEqR : rS = r' := (Prod.mk.inj hP).2
                  subst hEqE; subst hEqR; exact ⟨j, u0, hEvJ, hTimeEll⟩
                | pulse _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
              | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
              | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
              | internal _ x => exact x.elim
            · have hPost : r.stateAt (j + 1) = u0 := by simp [Path.stateAt, hEvJ]
              cases hS1 : (node (r.stateAt (j + 1)) c).sentUp r' with
              | true =>
                obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentUp_witness run (j + 1) c hc r' hS1
                exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
              | false =>
                have hEn1 := subtreeSafe_task_enabled run noStops (j + 1) c hc r' hS1
                  (subtreeReady_mono run (Nat.le_succ_of_le hge) c r' hReadyC)
                exact (hDis (hPost ▸ hEn1)).elim
        obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
        obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS (.subtreeSafe r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by rw [hPostR, hEqR]; simp [e]
        have hTimeGoal : time (jR + 1) ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
            _ ≤ (time k + (d' : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add hTimeS le_rfl
            _ = time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
        have hTimeMax : time (max k (jR + 1)) ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          rcases le_total k (jR + 1) with h | h
          · rw [max_eq_right h]; exact hTimeGoal
          · rw [max_eq_left h]; exact le_add_of_nonneg_right zero_le
        refine ⟨max k (jR + 1), le_max_left _ _, ?_, hTimeMax⟩
        have hMono : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht
          induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT =>
              rcases evT with ⟨aT, uT⟩
              have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
              rw [hPT]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hMono _ (le_max_right _ _)
      classical
      choose kC hkC using hChildBy
      let kU := max k (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        rcases le_total k (Finset.univ.sup kC) with h | h
        · rw [show kU = Finset.univ.sup kC from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
            exact (clock.mono (Nat.zero_le k)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hMaxEq]; exact (hkC cMax).2.2
        · rw [show kU = k from max_eq_left h]; exact le_add_of_nonneg_right zero_le
      refine ⟨kU, le_max_left _ _, ⟨hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩, hkUT⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hLe : kC ch ≤ kU := (Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _)
      have hMono : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2.1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT =>
            rcases evT with ⟨aT, uT⟩
            have hPT : r.stateAt (t' + 1) = uT := by simp [Path.stateAt, hEvT]
            rw [hPT]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
      exact hMono kU hLe
  -- Phase 2 (Broadcast): `pulseReady` at `u` by `time k + (T.height + T.depth u) * (ell + wireD)`!
  have hBcast : ∀ d, ∀ u : Fin n, T.depth u = d →
      ∃ ku, pulseReady T u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k + ((T.height + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d
    induction d with
    | zero =>
      intro u hu
      have hR : u = T.root := by by_contra hne; have := T.depth_step u hne; omega
      subst hR
      obtain ⟨kR, _, hReadyR, hTimeR⟩ := hConv T.height T.root (by omega)
      exact ⟨kR, by simp [pulseReady, hReadyR], by simpa using hTimeR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ T.root := by intro h; rw [h, T.depth_root] at hu; omega
      have hParD : T.depth (T.parent u) = d' := by have := T.depth_step u hNe; omega
      obtain ⟨kP, hReadyP, hTimeP⟩ := ih (T.parent u) hParD
      let e : SyncEdge edge := ⟨(T.parent u, u), T.edge_down u hNe⟩
      have hSentBy : ∃ jS, ∃ uS, r.events.get? jS = some (.send e (.pulse r'), uS) ∧
          time (jS + 1) ≤ time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell := by
        cases hS : (node (r.stateAt kP) (T.parent u)).sentDown r' u with
        | true =>
          obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentDown_witness run kP u hNe r' hS
          exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans (hTimeP.trans (le_add_of_nonneg_right zero_le))⟩
        | false =>
          obtain ⟨bD, hbDEq, hbDLe⟩ := downCap e r'
          obtain ⟨j, hge, ⟨a, u0, hEvJ, hOr⟩, hTimeJ⟩ :=
            clock.wait ⟨.inl (T.parent u), .inr (.inl (⟨e, rfl⟩, r'))⟩ kP bD hbDEq
              (pulse_task_enabled run noStops kP u hNe r' hS hReadyP)
          have hTimeEll : time (j + 1) ≤ time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell :=
            (hTimeJ.trans (add_le_add le_rfl hbDLe)).trans (add_le_add hTimeP le_rfl)
          rcases hOr with hMem | hDis
          · change taskOf (T.parent u) a = some (.inr (.inl (⟨e, rfl⟩, r'))) at hMem
            cases a with
            | send eS pktS =>
              cases pktS with
              | pulse rS =>
                simp only [taskOf] at hMem; split_ifs at hMem with hSS
                have hP := Sum.inl.inj (Sum.inr.inj (Option.some.inj hMem))
                have hEqE : eS = e := congrArg Subtype.val (Prod.mk.inj hP).1
                have hEqR : rS = r' := (Prod.mk.inj hP).2
                subst hEqE; subst hEqR; exact ⟨j, u0, hEvJ, hTimeEll⟩
              | subtreeSafe _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
            | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
            | internal _ x => exact x.elim
          · have hPost : r.stateAt (j + 1) = u0 := by simp [Path.stateAt, hEvJ]
            cases hS1 : (node (r.stateAt (j + 1)) (T.parent u)).sentDown r' u with
            | true =>
              obtain ⟨jS, hjSLt, uS, hEvS⟩ := sentDown_witness run (j + 1) u hNe r' hS1
              exact ⟨jS, uS, hEvS, (clock.mono hjSLt).trans hTimeEll⟩
            | false =>
              have hEn1 := pulse_task_enabled run noStops (j + 1) u hNe r' hS1
                (pulseReady_mono run (Nat.le_succ_of_le hge) (T.parent u) r' hReadyP)
              exact (hDis (hPost ▸ hEn1)).elim
      obtain ⟨jS, uS, hEvS, hTimeS⟩ := hSentBy
      obtain ⟨jR, _, uR, hEvR, hTimeR⟩ := wire e jS (.pulse r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      have hPostR : r.stateAt (jR + 1) = uR := by simp [Path.stateAt, hEvR]
      refine ⟨jR + 1, by simp [pulseReady, hNe, hPostR, hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTimeR
        _ ≤ (time k + ((T.height + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add hTimeS le_rfl
        _ = time k + ((T.height + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Phase 3: emit `respond v r'` within `+ ell`!
  obtain ⟨kV, hReadyV, hTimeV⟩ := hBcast (T.depth v) v rfl
  have hTimeV' : time kV ≤ time k + ((2 * T.height : Nat) : ℝ≥0) * (ell + wireD) := by
    have hLe : ((T.height + T.depth v : Nat) : ℝ≥0) ≤ ((2 * T.height : Nat) : ℝ≥0) := by
      have := T.depth_le v; exact_mod_cast (show T.height + T.depth v ≤ 2 * T.height by omega)
    exact hTimeV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
  have hTargetEq : time k + ((2 * T.height : Nat) : ℝ≥0) * (ell + wireD) + ell =
      time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
    push_cast; ring
  cases hG : (node (r.stateAt kV) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_witness run kV v r' hG
    refine ⟨j, u, hEvJ, ?_⟩
    rw [← hTargetEq]
    exact (clock.mono hjLt).trans (hTimeV'.trans (le_add_of_nonneg_right zero_le))
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
      clock.wait ⟨.inl v, .inr (.inr r')⟩ kV bG hbGEq (go_task_enabled run noStops kV v r' hG hReadyV)
    have hTimeGoal : time (j + 1) ≤ time k + ((2 * T.height + 1 : Nat) : ℝ≥0) * ell + ((2 * T.height : Nat) : ℝ≥0) * wireD := by
      rw [← hTargetEq]
      exact (hTimeJ.trans (add_le_add le_rfl hbGLe)).trans (add_le_add hTimeV' le_rfl)
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr (.inr r')) at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'
        have hEqR : r0 = r' := Sum.inr.inj (Sum.inr.inj (Option.some.inj hMem))
        subst hEqR; exact ⟨j, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_witness run (j + 1) v r' hG1
        exact ⟨j0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        exact (hDis (hPost ▸ go_task_enabled run noStops (j + 1) v r' hG1
          (pulseReady_mono run (Nat.le_succ_of_le hge) v r' hReadyV))).elim
```

#### gamma_live

Proves that once all nodes are safe for round r, every live fair Gamma execution eventually emits go(v, r) at every node.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L1798)

```lean
/-- **§16.4.3 Gamma Weak-Fairness Liveness**: whenever all nodes have `selfSafe r' = true` at step `k0`
and `v` has not yet emitted `go(v, r')`, `v` emits `respond v r'` at some step `j ≥ k0`. -/
theorem gamma_live (fair : r.IsFairExecution (tasks D hSymm)) (noStops : NoStops r)
    (k0 : Nat) (v : Fin n) (r' : Nat)
    (hNotYet : (node (r.stateAt k0) v).goEmitted r' = false)
    (hAll : ∀ w : Fin n, (node (r.stateAt k0) w).selfSafe r' = true) :
    ∃ j ≥ k0, ∃ u, r.events.get? j = some (.respond v r', u) := by
  let H := Nat.log k n
  have hSelfAt : ∀ w t, k0 ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; rw [show r.stateAt (t' + 1) = u by simp [Path.stateAt, hEv]]
        exact selfSafe_preserved (fair.1.2 t' a u hEv) w r' iht
  -- Phase 1: intra-cluster convergecast of `subtreeSafe` up to each cluster leader!
  have hP1 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d → ∃ ku ≥ k0, subSafeReady D u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu; refine ⟨k0, le_rfl, hAll u, fun c hc hp => ?_⟩
      have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc ≥ k0, (node (r.stateAt kc) u).childSafe r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, _, hRC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.subtreeSafe r') kc0 (fun st => st.sentSubSafe r')
          (sentSubSafe_wit fair.1 c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeSafe r')))).mpr ?_
            exact ⟨.send e (.subtreeSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running fair.1 noStops t c, hF, subSafeReady_mono fair.1 ht c r' hRC, rfl⟩⟩)
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by
          rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]
        refine ⟨max k0 (jR + 1), le_max_left _ _, ?_⟩
        have hM : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hM _ (le_max_right _ _)
      classical
      choose kC hkC using hCh
      let kU := max k0 (Finset.univ.sup kC)
      refine ⟨kU, le_max_left _ _, hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
      exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 2a: intra-cluster broadcast of `clusterSafe` down to every node!
  have hP2a : ∀ d, ∀ u : Fin n, D.depth u = d → ∃ ku, csReady D u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, _, hR⟩ := hP1 H u (by omega)
      exact ⟨ku, by unfold csReady; split_ifs; exact hR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.clusterSafe r') kP (fun st => st.sentCSDown r' u)
        (sentCSDown_wit fair.1 u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.clusterSafe r')))).mpr ?_
          exact ⟨.send e (.clusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running fair.1 noStops t (D.parent u), hF, csReady_mono fair.1 ht (D.parent u) r' hRP, rfl⟩⟩)
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.clusterSafe r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      exact ⟨jR + 1, by simp [csReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e]⟩
  -- Phase 2b: every preferred edge delivers `nbClusterSafe`!
  have hP2b : ∀ e : SyncEdge edge, isPrefEdge D hSymm e = true → ∃ ke, (node (r.stateAt ke) e.1.2).prefRecv r' e.1.1 = true := by
    intro e hPref
    obtain ⟨kSrc, hRSrc⟩ := hP2a (D.depth e.1.1) e.1.1 rfl
    obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.nbClusterSafe r') kSrc (fun st => st.sentPref r' e.1.2)
      (sentPref_wit fair.1 e r') (fun t ht hF => by
        let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
        refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt t) (.inl e.1.1) (.inl (⟨e, rfl⟩, pktTag (.nbClusterSafe r')))).mpr ?_
        exact ⟨.send e (.nbClusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, hPref, gamma_running fair.1 noStops t e.1.1, hF, csReady_mono fair.1 ht e.1.1 r' hRSrc, rfl⟩⟩)
    obtain ⟨jR, _, uR, hEvR, _⟩ :=
      PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
    have hLocR := step_node_local (fair.1.2 jR (.receive e (.nbClusterSafe r')) uR hEvR)
      (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
    rcases hLocR with ⟨_, hEqR⟩
    exact ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp⟩
  -- Phase 3: intra-cluster convergecast of `subtreeReady` up to each cluster leader!
  have hP3 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d → ∃ ku, subReadyReady D hSymm u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS⟩ := hP2a (D.depth u) u rfl
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke⟩
      choose kIn hkIn using hIn
      let kU := max kCS (Finset.univ.sup kIn)
      refine ⟨kU, csReady_mono fair.1 (le_max_left _ _) u r' hRCS, ?_, fun c hc hp => ?_⟩
      · intro e ht hp
        let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkIn ie
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (fair.1.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans (le_max_right _ _))
      · have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS⟩ := hP2a (D.depth u) u rfl
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke⟩
      choose kIn hkIn using hIn
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc, (node (r.stateAt kc) u).childReady r' c.1 = true := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, hRC⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.subtreeReady r') kc0 (fun st => st.sentSubReady r')
          (sentSubReady_wit fair.1 c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeReady r')))).mpr ?_
            exact ⟨.send e (.subtreeReady r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running fair.1 noStops t c, hF, subReadyReady_mono fair.1 ht c r' hRC, rfl⟩⟩)
        obtain ⟨jR, _, uR, hEvR, _⟩ :=
          PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
        have hLocR := step_node_local (fair.1.2 jR (.receive e (.subtreeReady r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        exact ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]⟩
      choose kC hkC using hCh
      let kU := max (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC)
      refine ⟨kU, csReady_mono fair.1 ((le_max_left _ _).trans (le_max_left _ _)) u r' hRCS, ?_, ?_⟩
      · intro e ht hp
        let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkIn ie
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (fair.1.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · intro c hc hp
        let ch : Child := ⟨c, hc, hp⟩
        have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childReady r' c = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact hkC ch
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childReady_preserved (fair.1.2 t' aT uT hEvT) u c r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 4: intra-cluster broadcast of `pulse` + emit `respond v r'`!
  have hP4 : ∀ d, ∀ u : Fin n, D.depth u = d → ∃ ku, pulseReady D hSymm u (node (r.stateAt ku) u) r' := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, hR⟩ := hP3 H u (by omega)
      exact ⟨ku, by unfold pulseReady; split_ifs; exact hR⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS⟩ := wait_send_fair fair e (.pulse r') kP (fun st => st.sentPulseDown r' u)
        (sentPulseDown_wit fair.1 u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.pulse r')))).mpr ?_
          exact ⟨.send e (.pulse r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running fair.1 noStops t (D.parent u), hF, pulseReady_mono fair.1 ht (D.parent u) r' hRP, rfl⟩⟩)
      obtain ⟨jR, _, uR, hEvR, _⟩ :=
        PointToPoint.network_send_eventually_received (endpoints D hSymm) (processTasks D hSymm) r e fair hEvS
      have hLocR := step_node_local (fair.1.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      exact ⟨jR + 1, by simp [pulseReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e]⟩
  obtain ⟨kV, hRV⟩ := hP4 (D.depth v) v rfl
  rcases fair.2 ⟨.inl v, .inr r'⟩ with hOcc | hDis
  · obtain ⟨j, _, a, u, hEvJ, hMemJ⟩ := hOcc kV
    change taskOf v a = some (.inr r') at hMemJ
    cases a with
    | respond j' r0 =>
      simp only [taskOf] at hMemJ; split_ifs at hMemJ with hj'
      cases hj'; have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMemJ); subst hEqR
      exact ⟨j, respond_ge_of_not_goEmitted fair.1 hNotYet hEvJ, u, hEvJ⟩
    | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMemJ
    | send _ _ => simp only [taskOf] at hMemJ; split_ifs at hMemJ; cases hMemJ
    | internal _ x => exact x.elim
  · obtain ⟨jD, hgeD, hNotEnD⟩ := hDis kV
    cases hG : (node (r.stateAt jD) v).goEmitted r' with
    | true =>
      obtain ⟨j, _, u, hEvJ⟩ := goEmitted_wit fair.1 v r' jD hG
      exact ⟨j, respond_ge_of_not_goEmitted fair.1 hNotYet hEvJ, u, hEvJ⟩
    | false =>
      let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
      have hEn : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt jD) :=
        (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt jD) (.inl v) (.inr r')).mpr
          ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
            ⟨rfl, gamma_running fair.1 noStops jD v, hG, pulseReady_mono fair.1 hgeD v r' hRV, rfl⟩⟩
      exact (hNotEnD hEn).elim
```

#### gamma_sends_le_rounds_mul_kn

Bounds total Gamma synchronization messages up to round R by R · ((2k + 2) · n).

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L952)

```lean
/-- **§16.4.3 Gamma Exact `O(k * n)` Sync Message Bound (`≤ R * ((2 * k + 2) * n)`)**:
across rounds `< R`, Gamma sends at most `4` intra-cluster tree messages per node plus
`1` inter-cluster message per directed preferred edge (`≤ 2 * (k - 1) * n`), totaling at most
`R * ((2 * k + 2) * n)`. -/
theorem gamma_sends_le_rounds_mul_kn (hk : 2 ≤ k) (run : r.IsExecution (network D hSymm))
    (stepIdx R : Nat)
    (hMaxR : ∀ t < stepIdx, ∀ e pkt u, r.events.get? t = some (.send e pkt, u) →
      match pkt with
      | .subtreeSafe r' | .clusterSafe r' | .nbClusterSafe r' | .subtreeReady r' | .pulse r' => r' < R) :
    syncSends r stepIdx ≤ R * ((2 * k + 2) * n) := by
  classical
  let nonL := Finset.univ.filter (fun v : Fin n => v ≠ D.leader (D.clusterOf v))
  let prefE := Finset.univ.filter (fun e : SyncEdge edge => isPrefEdge D hSymm e = true)
  let pot (s : Config edge) : Nat :=
    (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node s v).sentSubSafe r' then 1 else 0) +
    (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node s (D.parent c)).sentCSDown r' c then 1 else 0) +
    (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node s e.1.1).sentPref r' e.1.2 then 1 else 0) +
    (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node s v).sentSubReady r' then 1 else 0) +
    (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node s (D.parent c)).sentPulseDown r' c then 1 else 0)
  have hEq : ∀ t ≤ stepIdx, syncSends r t = pot (r.stateAt t) := by
    intro t ht
    induction t with
    | zero =>
      simp only [syncSends, pot]
      have hN0 : ∀ v, node (r.stateAt 0) v = initialLocal n := fun v => run.1 (.inl v)
      simp [hN0, initialLocal]
    | succ t' ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      simp only [syncSends]
      cases hEv : r.events.get? t' with
      | none =>
        have hEqS : r.stateAt (t' + 1) = r.stateAt t' := by simp [Path.stateAt, hEv]
        rw [hEqS]; simp [ih']
      | some ev =>
        rcases ev with ⟨a, u⟩
        have hPost : r.stateAt (t' + 1) = u := by simp [Path.stateAt, hEv]
        have hStep := run.2 t' a u hEv; rw [hPost]
        -- Helper: any action that preserves all 5 send flags preserves `pot`:
        have hPres : (∀ v, (node u v).sentSubSafe = (node (r.stateAt t') v).sentSubSafe ∧
            (node u v).sentCSDown = (node (r.stateAt t') v).sentCSDown ∧
            (node u v).sentPref = (node (r.stateAt t') v).sentPref ∧
            (node u v).sentSubReady = (node (r.stateAt t') v).sentSubReady ∧
            (node u v).sentPulseDown = (node (r.stateAt t') v).sentPulseDown) →
            pot u = pot (r.stateAt t') := by
          intro hAll
          have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v r' => congrFun (hAll v).1 r'
          have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v r' c => congrFun (congrFun (hAll v).2.1 r') c
          have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v r' w => congrFun (congrFun (hAll v).2.2.1 r') w
          have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v r' => congrFun (hAll v).2.2.2.1 r'
          have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v r' c => congrFun (congrFun (hAll v).2.2.2.2 r') c
          simp [pot, h1, h2, h3, h4, h5]
        cases a with
        | internal _ x => exact x.elim
        | invoke j r0 =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.invoke j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | stop j =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.stop j : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | respond j r0 =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.respond j r0 : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · rcases step_node_local hStep hA with ⟨_, _, _, _, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
          simp [ih', hP]
        | receive e' pkt' =>
          have hP := hPres (fun v => by
            by_cases hA : PointToPoint.role (syncTopology edge) (.inl v) (.receive e' pkt' : Act edge) = .absent
            · rw [step_node_other hStep hA]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
            · cases pkt' <;> (rcases step_node_local hStep hA with ⟨_, hE⟩; rw [hE]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩))
          simp [ih', hP]
        | send e0 pkt =>
          have hLoc0 := step_node_local hStep (v := e0.1.1) (by simp [PointToPoint.role, PointToPoint.control, syncTopology])
          have hOther : ∀ v, v ≠ e0.1.1 → node u v = node (r.stateAt t') v := fun v hne =>
            step_node_other hStep (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, Ne.symm hne])
          cases pkt with
          | subtreeSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeSafe r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, _, _, hF, _, hEq0⟩
            have hMemV : e0.1.1 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node u v).sentSubSafe r' then 1 else 0) =
                (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubSafe r' then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSubSafe r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSubSafe r' then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentSubSafe r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubSafe r0 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentSubSafe r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubSafe r' then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRV : ∀ v ∈ nonL.erase e0.1.1, (∑ r' ∈ Finset.range R, if (node u v).sentSubSafe r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubSafe r' then 1 else 0) := by
                intro v hv; simp [hOther v (Finset.mem_erase.mp hv).1]
              rw [hAtV, Finset.sum_congr rfl hRV]; ring
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, hInc, h2, h3, h4, h5]; ring
          | clusterSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.clusterSafe r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, hParEq, _, hF, _, hEq0⟩
            have hMemC : e0.1.2 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentCSDown r' c then 1 else 0) =
                (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentCSDown r' c then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u (D.parent e0.1.2)).sentCSDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r0 e0.1.2 then 1 else 0) + 1 := by rw [hParEq, hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentCSDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hParEq, hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRC : ∀ c ∈ nonL.erase e0.1.2, (∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentCSDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentCSDown r' c then 1 else 0) := by
                intro c hc; apply Finset.sum_congr rfl; intro r' _
                by_cases hP : D.parent c = e0.1.1
                · rw [hP, hEq0]; simp [(Finset.mem_erase.mp hc).1]
                · rw [hOther _ hP]
              rw [hAtC, Finset.sum_congr rfl hRC]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, hInc, h3, h4, h5]; ring
          | nbClusterSafe r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.nbClusterSafe r0) u hEv
            rcases hLoc0 with ⟨_, hPref0, _, hF, _, hEq0⟩
            have hMemE : e0 ∈ prefE := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPref0⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node u e.1.1).sentPref r' e.1.2 then 1 else 0) =
                (∑ e ∈ prefE, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentPref r' e.1.2 then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemE, ← Finset.add_sum_erase _ _ hMemE]
              have hAtE : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentPref r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentPref r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentPref r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentPref r0 e0.1.2 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentPref r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentPref r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRE : ∀ e ∈ prefE.erase e0, (∑ r' ∈ Finset.range R, if (node u e.1.1).sentPref r' e.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e.1.1).sentPref r' e.1.2 then 1 else 0) := by
                intro e he; have hne := (Finset.mem_erase.mp he).1
                apply Finset.sum_congr rfl; intro r' _
                by_cases hS : e.1.1 = e0.1.1
                · have hT : e.1.2 ≠ e0.1.2 := fun h => hne (Subtype.ext (Prod.ext hS h))
                  rw [hS, hEq0]; simp [hT]
                · rw [hOther _ hS]
              rw [hAtE, Finset.sum_congr rfl hRE]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, hInc, h4, h5]; ring
          | subtreeReady r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.subtreeReady r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, _, _, hF, _, hEq0⟩
            have hMemV : e0.1.1 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node u v).sentSubReady r' then 1 else 0) =
                (∑ v ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubReady r' then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemV, ← Finset.add_sum_erase _ _ hMemV]
              have hAtV : (∑ r' ∈ Finset.range R, if (node u e0.1.1).sentSubReady r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') e0.1.1).sentSubReady r' then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u e0.1.1).sentSubReady r0 then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubReady r0 then 1 else 0) + 1 := by rw [hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u e0.1.1).sentSubReady r' then 1 else 0) =
                    (if (node (r.stateAt t') e0.1.1).sentSubReady r' then 1 else 0) := by
                  intro r' hr'; rw [hEq0]; simp [Function.update_of_ne (Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRV : ∀ v ∈ nonL.erase e0.1.1, (∑ r' ∈ Finset.range R, if (node u v).sentSubReady r' then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') v).sentSubReady r' then 1 else 0) := by
                intro v hv; simp [hOther v (Finset.mem_erase.mp hv).1]
              rw [hAtV, Finset.sum_congr rfl hRV]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h5 : ∀ v r' c, (node u v).sentPulseDown r' c = (node (r.stateAt t') v).sentPulseDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, h3, hInc, h5]; ring
          | pulse r0 =>
            have hR0Lt : r0 < R := hMaxR t' (Nat.lt_of_succ_le ht) e0 (.pulse r0) u hEv
            rcases hLoc0 with ⟨_, hNeL, hParEq, _, hF, _, hEq0⟩
            have hMemC : e0.1.2 ∈ nonL := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hNeL⟩
            have hMemR : r0 ∈ Finset.range R := Finset.mem_range.mpr hR0Lt
            have hInc : (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentPulseDown r' c then 1 else 0) =
                (∑ c ∈ nonL, ∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentPulseDown r' c then 1 else 0) + 1 := by
              rw [← Finset.add_sum_erase _ _ hMemC, ← Finset.add_sum_erase _ _ hMemC]
              have hAtC : (∑ r' ∈ Finset.range R, if (node u (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) + 1 := by
                rw [← Finset.add_sum_erase _ _ hMemR, ← Finset.add_sum_erase _ _ hMemR]
                have hR0 : (if (node u (D.parent e0.1.2)).sentPulseDown r0 e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r0 e0.1.2 then 1 else 0) + 1 := by rw [hParEq, hEq0]; simp [hF]
                have hRR : ∀ r' ∈ (Finset.range R).erase r0, (if (node u (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) =
                    (if (node (r.stateAt t') (D.parent e0.1.2)).sentPulseDown r' e0.1.2 then 1 else 0) := by
                  intro r' hr'; rw [hParEq, hEq0]; simp [(Finset.mem_erase.mp hr').1]
                rw [hR0, Finset.sum_congr rfl hRR]; ring
              have hRC : ∀ c ∈ nonL.erase e0.1.2, (∑ r' ∈ Finset.range R, if (node u (D.parent c)).sentPulseDown r' c then 1 else 0) =
                  (∑ r' ∈ Finset.range R, if (node (r.stateAt t') (D.parent c)).sentPulseDown r' c then 1 else 0) := by
                intro c hc; apply Finset.sum_congr rfl; intro r' _
                by_cases hP : D.parent c = e0.1.1
                · rw [hP, hEq0]; simp [(Finset.mem_erase.mp hc).1]
                · rw [hOther _ hP]
              rw [hAtC, Finset.sum_congr rfl hRC]; ring
            have h1 : ∀ v r', (node u v).sentSubSafe r' = (node (r.stateAt t') v).sentSubSafe r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h2 : ∀ v r' c, (node u v).sentCSDown r' c = (node (r.stateAt t') v).sentCSDown r' c := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h3 : ∀ v r' w, (node u v).sentPref r' w = (node (r.stateAt t') v).sentPref r' w := fun v _ _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            have h4 : ∀ v r', (node u v).sentSubReady r' = (node (r.stateAt t') v).sentSubReady r' := fun v _ => by
              by_cases hv : v = e0.1.1
              · subst hv; rw [hEq0]
              · rw [hOther v hv]
            simp only [ih', pot, h1, h2, h3, h4, hInc]; ring
  rw [hEq stepIdx le_rfl]
  have hSumLe : ∀ {α : Type} (S : Finset α) (f : α → Nat → Bool),
      (∑ x ∈ S, ∑ r' ∈ Finset.range R, if f x r' then 1 else 0) ≤ S.card * R := by
    intro α S f
    calc _ ≤ ∑ _x ∈ S, ∑ _r' ∈ Finset.range R, 1 := by
            apply Finset.sum_le_sum; intro x _; apply Finset.sum_le_sum; intro r' _; split_ifs <;> omega
      _ = S.card * R := by simp
  have hNonLLe : nonL.card ≤ n := by
    calc nonL.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ _
      _ = n := by simp
  have hPrefLe : prefE.card ≤ 2 * (k - 1) * n := prefEdges_card_le D hSymm
  have h1 := hSumLe nonL (fun v r' => (node (r.stateAt stepIdx) v).sentSubSafe r')
  have h2 := hSumLe nonL (fun c r' => (node (r.stateAt stepIdx) (D.parent c)).sentCSDown r' c)
  have h3 := hSumLe prefE (fun e r' => (node (r.stateAt stepIdx) e.1.1).sentPref r' e.1.2)
  have h4 := hSumLe nonL (fun v r' => (node (r.stateAt stepIdx) v).sentSubReady r')
  have h5 := hSumLe nonL (fun c r' => (node (r.stateAt stepIdx) (D.parent c)).sentPulseDown r' c)
  have hK : 4 * nonL.card + prefE.card ≤ (2 * k + 2) * n := by
    have hA : 4 * nonL.card ≤ 4 * n := Nat.mul_le_mul_left 4 hNonLLe
    have hB : 4 * n + 2 * (k - 1) * n = (2 * k + 2) * n := by
      cases k with
      | zero => omega
      | succ k' => simp; ring
    omega
  calc pot (r.stateAt stepIdx)
      ≤ nonL.card * R + nonL.card * R + prefE.card * R + nonL.card * R + nonL.card * R := by dsimp only [pot]; omega
    _ = (4 * nonL.card + prefE.card) * R := by ring
    _ ≤ ((2 * k + 2) * n) * R := Nat.mul_le_mul_right R hK
    _ = R * ((2 * k + 2) * n) := Nat.mul_comm _ _
```

#### gamma_sound

Proves that Synchronizer Gamma emits go(v, r) only after both v and every in-neighbor of v are safe for round r.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L918)

```lean
/-- **§16.4.3 Gamma Soundness** (unconditional: NO fairness, NO `NoStops`):
whenever Gamma emits `go(v, r')` (`respond v r'`) at step `stepIdx`, BOTH `v` itself AND every
in-neighbor `w` of `v` (`edge w v = true`) already have `selfSafe r' = true` at step `stepIdx`. -/
theorem gamma_sound (run : r.IsExecution (network D hSymm)) (stepIdx : Nat) (v : Fin n) (r' : Nat)
    (u : Config edge) (hEv : r.events.get? stepIdx = some (.respond v r', u)) :
    (node (r.stateAt stepIdx) v).selfSafe r' = true ∧
    ∀ w : Fin n, edge w v = true → (node (r.stateAt stepIdx) w).selfSafe r' = true := by
  have hLoc := step_node_local (run.2 stepIdx (.respond v r') u hEv) (v := v)
    (by simp [PointToPoint.role, PointToPoint.control])
  rcases hLoc with ⟨_, _, _, hPR, _⟩
  have hInv := gamma_safety_inv run stepIdx
  have hCAA : ClusterAndAdjSafe D (r.stateAt stepIdx) (D.clusterOf v) r' := by
    unfold pulseReady at hPR
    split_ifs at hPR with hL
    · have hCS : ClusterAllSafe D (r.stateAt stepIdx) (D.clusterOf v) r' := by
        have hCR := hPR.1
        unfold csReady at hCR; split_ifs at hCR
        intro x hx
        have hDesc : InClusterDesc D v x := by rw [hL, ← hx]; exact inClusterDesc_leader D x
        cases hDesc with
        | refl => exact hCR.1
        | step hc hp hd => exact hInv.2.1 v _ r' hc hp (hCR.2 _ hc hp) x hd
      refine ⟨hCS, fun c' hAdj => ?_⟩
      by_cases hEqC : c' = D.clusterOf v
      · rw [hEqC]; exact hCS
      · obtain ⟨e', _, hPref, hSrcC, hTgtC⟩ := exists_prefEdge_of_adj D hSymm hEqC hAdj
        have hDesc : InClusterDesc D v e'.1.2 := by rw [hL, ← hTgtC]; exact inClusterDesc_leader D e'.1.2
        rw [← hSrcC]
        cases hDesc with
        | refl => exact hInv.2.2.2.2.2.1 e'.1.2 e'.1.1 r' (hPR.2.1 e' rfl hPref)
        | step hc hp hd => exact (hInv.2.2.2.2.2.2.2.1 v _ r' hc hp (hPR.2.2 _ hc hp)).2 e'.1.2 hd e' rfl hPref
    · exact hInv.2.2.2.2.2.2.2.2.2 v r' hPR
  exact ⟨hCAA.1 v rfl, fun w hE => hCAA.2 (D.clusterOf w) ⟨w, v, rfl, rfl, hE⟩ w rfl⟩
```

#### gamma_timed

Proves that Gamma authorizes round r at every node within (4·log_k n + 2)ℓ + (4·log_k n + 1)·wireD.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncGamma.lean#L2037)

```lean
/-- **§16.4.3 Gamma Parallel `O(log_k n * (ell + wireD))` Controller Latency**:
whenever all nodes have `selfSafe r' = true` at step `k0` and `v` has not yet emitted `go(v, r')`,
`v` emits `respond v r'` at some step `j ≥ k0` with
`time (j + 1) ≤ time k0 + (4 * Nat.log k n + 2) * ell + (4 * Nat.log k n + 1) * wireD`. -/
theorem gamma_timed {bound : (tasks D hSymm).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD : ℝ≥0}
    (run : r.IsExecution (network D hSymm)) (noStops : NoStops r)
    (clock : r.Admissible (tasks D hSymm) bound time)
    (wire : WireDeliveryCap r time wireD)
    (sendCap : ∀ (e : SyncEdge edge) (tag : Fin 5 × Nat),
      ∃ b, bound ⟨.inl e.1.1, .inl (⟨e, rfl⟩, tag)⟩ = some b ∧ b.val ≤ ell)
    (goCap : ∀ (v : Fin n) (r' : Nat), ∃ b, bound ⟨.inl v, .inr r'⟩ = some b ∧ b.val ≤ ell)
    (k0 : Nat) (v : Fin n) (r' : Nat)
    (hNotYet : (node (r.stateAt k0) v).goEmitted r' = false)
    (hAll : ∀ w : Fin n, (node (r.stateAt k0) w).selfSafe r' = true) :
    ∃ j ≥ k0, ∃ u, r.events.get? j = some (.respond v r', u) ∧
      time (j + 1) ≤ time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell +
        ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
  let H := Nat.log k n
  have hSelfAt : ∀ w t, k0 ≤ t → (node (r.stateAt t) w).selfSafe r' = true := by
    intro w t ht
    induction t, ht using Nat.le_induction with
    | base => exact hAll w
    | succ t' _ iht =>
      cases hEv : r.events.get? t' with
      | none => simpa [Path.stateAt, hEv] using iht
      | some ev =>
        rcases ev with ⟨a, u⟩; rw [show r.stateAt (t' + 1) = u by simp [Path.stateAt, hEv]]
        exact selfSafe_preserved (run.2 t' a u hEv) w r' iht
  -- Phase 1: `subSafeReady` at `u` by `time k0 + d * (ell + wireD)` for `H - depth u ≤ d`
  have hP1 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d →
      ∃ ku ≥ k0, subSafeReady D u (node (r.stateAt ku) u) r' ∧ time ku ≤ time k0 + (d : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu; refine ⟨k0, le_rfl, ⟨hAll u, fun c hc hp => ?_⟩, by simp⟩
      have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc ≥ k0, (node (r.stateAt kc) u).childSafe r' c.1 = true ∧
          time kc ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, _, hRC, hTC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.subtreeSafe r') kc0 (fun st => st.sentSubSafe r')
          (sentSubSafe_wit run c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeSafe r')))).mpr ?_
            exact ⟨.send e (.subtreeSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running run noStops t c, hF, subSafeReady_mono run ht c r' hRC, rfl⟩⟩)
          (sendCap e (pktTag (.subtreeSafe r')))
        obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.subtreeSafe r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeSafe r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        have hCS : (node (r.stateAt (jR + 1)) u).childSafe r' c = true := by
          rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e]
        have hTR' : time (jR + 1) ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
            _ ≤ (time kc0 + ell) + wireD := add_le_add hTS le_rfl
            _ ≤ (time k0 + (d' : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTC0 le_rfl) le_rfl
            _ = time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
        have hTMax : time (max k0 (jR + 1)) ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
          rcases le_total k0 (jR + 1) with h | h
          · rw [max_eq_right h]; exact hTR'
          · rw [max_eq_left h]; exact le_add_of_nonneg_right zero_le
        refine ⟨max k0 (jR + 1), le_max_left _ _, ?_, hTMax⟩
        have hM : ∀ t, jR + 1 ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
          intro t ht; induction t, ht using Nat.le_induction with
          | base => exact hCS
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hM _ (le_max_right _ _)
      classical
      choose kC hkC using hCh
      let kU := max k0 (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k0 + ((d' + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
        rcases le_total k0 (Finset.univ.sup kC) with h | h
        · rw [show kU = Finset.univ.sup kC from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hME]; exact (hkC cM).2.2
        · rw [show kU = k0 from max_eq_left h]; exact le_add_of_nonneg_right zero_le
      refine ⟨kU, le_max_left _ _, ⟨hSelfAt u kU (le_max_left _ _), fun c hc hp => ?_⟩, hkUT⟩
      let ch : Child := ⟨c, hc, hp⟩
      have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childSafe r' c = true := by
        intro t ht; induction t, ht using Nat.le_induction with
        | base => exact (hkC ch).2.1
        | succ t' _ iht' =>
          cases hEvT : r.events.get? t' with
          | none => simpa [Path.stateAt, hEvT] using iht'
          | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childSafe_preserved (run.2 t' aT uT hEvT) u c r' iht'
      exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 2a: `csReady` at `u` by `time k0 + (H + D.depth u) * (ell + wireD)`
  have hP2a : ∀ d, ∀ u : Fin n, D.depth u = d →
      ∃ ku, csReady D u (node (r.stateAt ku) u) r' ∧ time ku ≤ time k0 + ((H + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, _, hR, hT⟩ := hP1 H u (by omega)
      exact ⟨ku, by unfold csReady; split_ifs; exact hR, by simpa using hT⟩
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP, hTP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.clusterSafe r') kP (fun st => st.sentCSDown r' u)
        (sentCSDown_wit run u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.clusterSafe r')))).mpr ?_
          exact ⟨.send e (.clusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running run noStops t (D.parent u), hF, csReady_mono run ht (D.parent u) r' hRP, rfl⟩⟩)
        (sendCap e (pktTag (.clusterSafe r')))
      obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.clusterSafe r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.clusterSafe r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      refine ⟨jR + 1, by simp [csReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
        _ ≤ (time kP + ell) + wireD := add_le_add hTS le_rfl
        _ ≤ (time k0 + ((H + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTP le_rfl) le_rfl
        _ = time k0 + ((H + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  have hCSAll : ∀ u : Fin n, ∃ ku, csReady D u (node (r.stateAt ku) u) r' ∧
      time ku ≤ time k0 + ((2 * H : Nat) : ℝ≥0) * (ell + wireD) := by
    intro u; obtain ⟨ku, hR, hT⟩ := hP2a (D.depth u) u rfl
    have hLe : ((H + D.depth u : Nat) : ℝ≥0) ≤ ((2 * H : Nat) : ℝ≥0) := by
      have := D.depth_le_log u; exact_mod_cast (show H + D.depth u ≤ 2 * H by omega)
    exact ⟨ku, hR, hT.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))⟩
  -- Phase 2b: preferred edges deliver `nbClusterSafe` by `time k0 + (2*H + 1) * (ell + wireD)`
  have hP2b : ∀ e : SyncEdge edge, isPrefEdge D hSymm e = true →
      ∃ ke, (node (r.stateAt ke) e.1.2).prefRecv r' e.1.1 = true ∧
        time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
    intro e hPref
    obtain ⟨kSrc, hRSrc, hTSrc⟩ := hCSAll e.1.1
    obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.nbClusterSafe r') kSrc (fun st => st.sentPref r' e.1.2)
      (sentPref_wit run e r') (fun t ht hF => by
        let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
        refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
          (r.stateAt t) (.inl e.1.1) (.inl (⟨e, rfl⟩, pktTag (.nbClusterSafe r')))).mpr ?_
        exact ⟨.send e (.nbClusterSafe r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, hPref, gamma_running run noStops t e.1.1, hF, csReady_mono run ht e.1.1 r' hRSrc, rfl⟩⟩)
      (sendCap e (pktTag (.nbClusterSafe r')))
    obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.nbClusterSafe r') uS hEvS
    have hLocR := step_node_local (run.2 jR (.receive e (.nbClusterSafe r')) uR hEvR)
      (v := e.1.2) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology])
    rcases hLocR with ⟨_, hEqR⟩
    refine ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp, ?_⟩
    calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
      _ ≤ (time kSrc + ell) + wireD := add_le_add hTS le_rfl
      _ ≤ (time k0 + ((2 * H : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTSrc le_rfl) le_rfl
      _ = time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Phase 3: `subReadyReady` at `u` by `time k0 + (2*H + 1 + d) * (ell + wireD)` for `H - depth u ≤ d`
  have hP3 : ∀ d, ∀ u : Fin n, H - D.depth u ≤ d →
      ∃ ku, subReadyReady D hSymm u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k0 + ((2 * H + 1 + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS, hTCS⟩ := hCSAll u
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true ∧
          time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke, hte⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke, hte⟩
      choose kIn hkIn using hIn
      let kU := max kCS (Finset.univ.sup kIn)
      have hkUT : time kU ≤ time k0 + ((2 * H + 1 + 0 : Nat) : ℝ≥0) * (ell + wireD) := by
        have hTCS' : time kCS ≤ time k0 + ((2 * H + 1 + 0 : Nat) : ℝ≥0) * (ell + wireD) := by
          have hLe : ((2 * H : Nat) : ℝ≥0) ≤ ((2 * H + 1 + 0 : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H ≤ 2 * H + 1 + 0 by omega)
          exact hTCS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        rcases le_total kCS (Finset.univ.sup kIn) with h | h
        · rw [show kU = Finset.univ.sup kIn from max_eq_right h]
          by_cases hEmp : (Finset.univ : Finset InPref) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]
            exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨eM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
            rw [hME]; simpa using (hkIn eM).2
        · rw [show kU = kCS from max_eq_left h]; exact hTCS'
      refine ⟨kU, ⟨csReady_mono run (le_max_left _ _) u r' hRCS, ?_, fun c hc hp => ?_⟩, hkUT⟩
      · intro e ht hp; let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkIn ie).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (run.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans (le_max_right _ _))
      · have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
    | succ d' ih =>
      intro u hu
      classical
      obtain ⟨kCS, hRCS, hTCS⟩ := hCSAll u
      let InPref := { e : SyncEdge edge // e.1.2 = u ∧ isPrefEdge D hSymm e = true }
      have hIn : ∀ e : InPref, ∃ ke, (node (r.stateAt ke) u).prefRecv r' e.1.1.1 = true ∧
          time ke ≤ time k0 + ((2 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) :=
        fun ⟨e, ht, hp⟩ => by obtain ⟨ke, hke, hte⟩ := hP2b e hp; rw [ht] at hke; exact ⟨ke, hke, hte⟩
      choose kIn hkIn using hIn
      let Child := { c : Fin n // c ≠ D.leader (D.clusterOf c) ∧ D.parent c = u }
      have hCh : ∀ c : Child, ∃ kc, (node (r.stateAt kc) u).childReady r' c.1 = true ∧
          time kc ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
        intro ⟨c, hc, hp⟩
        have hDC : H - D.depth c ≤ d' := by have h1 := D.depth_step c hc; rw [hp] at h1; have h2 := D.depth_le_log c; omega
        obtain ⟨kc0, hRC, hTC0⟩ := ih c hDC
        let e : SyncEdge edge := ⟨(c, D.parent c), D.edge_up c hc⟩
        obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.subtreeReady r') kc0 (fun st => st.sentSubReady r')
          (sentSubReady_wit run c hc r') (fun t ht hF => by
            let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
            refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
              (r.stateAt t) (.inl c) (.inl (⟨e, rfl⟩, pktTag (.subtreeReady r')))).mpr ?_
            exact ⟨.send e (.subtreeReady r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
              ⟨rfl, hc, rfl, gamma_running run noStops t c, hF, subReadyReady_mono run ht c r' hRC, rfl⟩⟩)
          (sendCap e (pktTag (.subtreeReady r')))
        obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.subtreeReady r') uS hEvS
        have hLocR := step_node_local (run.2 jR (.receive e (.subtreeReady r')) uR hEvR)
          (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e, hp])
        rcases hLocR with ⟨_, hEqR⟩
        refine ⟨jR + 1, by rw [show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR]; simp [e], ?_⟩
        calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
          _ ≤ (time kc0 + ell) + wireD := add_le_add hTS le_rfl
          _ ≤ (time k0 + ((2 * H + 1 + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTC0 le_rfl) le_rfl
          _ = time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
      choose kC hkC using hCh
      let kU := max (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC)
      have hkUT : time kU ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
        have h1 : time kCS ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          have hLe : ((2 * H : Nat) : ℝ≥0) ≤ ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H ≤ 2 * H + 1 + (d' + 1) by omega)
          exact hTCS.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        have h2 : time (Finset.univ.sup kIn) ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          by_cases hEmp : (Finset.univ : Finset InPref) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨eM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kIn
            rw [hME]
            have hLe : ((2 * H + 1 : Nat) : ℝ≥0) ≤ ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) := by exact_mod_cast (show 2 * H + 1 ≤ 2 * H + 1 + (d' + 1) by omega)
            exact (hkIn eM).2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
        have h3 : time (Finset.univ.sup kC) ≤ time k0 + ((2 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by
          by_cases hEmp : (Finset.univ : Finset Child) = ∅
          · simp only [hEmp, Finset.sup_empty, bot_eq_zero]; exact (clock.mono (Nat.zero_le k0)).trans (le_add_of_nonneg_right zero_le)
          · obtain ⟨cM, _, hME⟩ := Finset.exists_mem_eq_sup _ (Finset.nonempty_iff_ne_empty.mpr hEmp) kC
            rw [hME]; exact (hkC cM).2
        rcases le_total (max kCS (Finset.univ.sup kIn)) (Finset.univ.sup kC) with hA | hA
        · rw [show kU = Finset.univ.sup kC from max_eq_right hA]; exact h3
        · rw [show kU = max kCS (Finset.univ.sup kIn) from max_eq_left hA]
          rcases le_total kCS (Finset.univ.sup kIn) with hB | hB
          · rw [max_eq_right hB]; exact h2
          · rw [max_eq_left hB]; exact h1
      refine ⟨kU, ⟨csReady_mono run ((le_max_left _ _).trans (le_max_left _ _)) u r' hRCS, ?_, ?_⟩, hkUT⟩
      · intro e ht hp; let ie : InPref := ⟨e, ht, hp⟩
        have hM : ∀ t, kIn ie ≤ t → (node (r.stateAt t) u).prefRecv r' e.1.1 = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkIn ie).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact prefRecv_preserved (run.2 t' aT uT hEvT) u e.1.1 r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ie)).trans ((le_max_right _ _).trans (le_max_left _ _)))
      · intro c hc hp; let ch : Child := ⟨c, hc, hp⟩
        have hM : ∀ t, kC ch ≤ t → (node (r.stateAt t) u).childReady r' c = true := by
          intro t hle; induction t, hle using Nat.le_induction with
          | base => exact (hkC ch).1
          | succ t' _ iht' =>
            cases hEvT : r.events.get? t' with
            | none => simpa [Path.stateAt, hEvT] using iht'
            | some evT => rcases evT with ⟨aT, uT⟩; rw [show r.stateAt (t' + 1) = uT by simp [Path.stateAt, hEvT]]; exact childReady_preserved (run.2 t' aT uT hEvT) u c r' iht'
        exact hM kU ((Finset.le_sup (Finset.mem_univ ch)).trans (le_max_right _ _))
  -- Phase 4: `pulseReady` at `u` by `time k0 + (3*H + 1 + D.depth u) * (ell + wireD)`
  have hP4 : ∀ d, ∀ u : Fin n, D.depth u = d →
      ∃ ku, pulseReady D hSymm u (node (r.stateAt ku) u) r' ∧
        time ku ≤ time k0 + ((3 * H + 1 + d : Nat) : ℝ≥0) * (ell + wireD) := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hL : u = D.leader (D.clusterOf u) := by by_contra hne; have := D.depth_step u hne; omega
      obtain ⟨ku, hR, hT⟩ := hP3 H u (by omega)
      refine ⟨ku, by unfold pulseReady; split_ifs; exact hR, ?_⟩
      have hEqN : 3 * H + 1 + 0 = 2 * H + 1 + H := by omega
      rw [hEqN]; exact hT
    | succ d' ih =>
      intro u hu
      have hNe : u ≠ D.leader (D.clusterOf u) := by intro h; rw [h, D.depth_leader] at hu; omega
      have hPD : D.depth (D.parent u) = d' := by have := D.depth_step u hNe; omega
      obtain ⟨kP, hRP, hTP⟩ := ih (D.parent u) hPD
      let e : SyncEdge edge := ⟨(D.parent u, u), D.edge_down u hNe⟩
      obtain ⟨jS, uS, hEvS, hTS⟩ := wait_send_timed clock e (.pulse r') kP (fun st => st.sentPulseDown r' u)
        (sentPulseDown_wit run u hNe r') (fun t ht hF => by
          let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
          refine (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt t) (.inl (D.parent u)) (.inl (⟨e, rfl⟩, pktTag (.pulse r')))).mpr ?_
          exact ⟨.send e (.pulse r'), _, by simp [family, PointToPoint.localTasks, processTasks, taskOf, e],
            ⟨rfl, hNe, rfl, gamma_running run noStops t (D.parent u), hF, pulseReady_mono run ht (D.parent u) r' hRP, rfl⟩⟩)
        (sendCap e (pktTag (.pulse r')))
      obtain ⟨jR, _, uR, hEvR, hTR⟩ := wire e jS (.pulse r') uS hEvS
      have hLocR := step_node_local (run.2 jR (.receive e (.pulse r')) uR hEvR)
        (v := u) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener, syncTopology, e])
      rcases hLocR with ⟨_, hEqR⟩
      refine ⟨jR + 1, by simp [pulseReady, hNe, show r.stateAt (jR + 1) = uR by simp [Path.stateAt, hEvR], hEqR, e], ?_⟩
      calc time (jR + 1) ≤ time (jS + 1) + wireD := hTR
        _ ≤ (time kP + ell) + wireD := add_le_add hTS le_rfl
        _ ≤ (time k0 + ((3 * H + 1 + d' : Nat) : ℝ≥0) * (ell + wireD) + ell) + wireD := add_le_add (add_le_add hTP le_rfl) le_rfl
        _ = time k0 + ((3 * H + 1 + (d' + 1) : Nat) : ℝ≥0) * (ell + wireD) := by push_cast; ring
  -- Final step: emit `respond v r'` within `+ ell`!
  obtain ⟨kV, hRV, hTV⟩ := hP4 (D.depth v) v rfl
  have hTV' : time kV ≤ time k0 + ((4 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) := by
    have hLe : ((3 * H + 1 + D.depth v : Nat) : ℝ≥0) ≤ ((4 * H + 1 : Nat) : ℝ≥0) := by
      have := D.depth_le_log v; exact_mod_cast (show 3 * H + 1 + D.depth v ≤ 4 * H + 1 by omega)
    exact hTV.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hLe zero_le))
  have hTargetEq : time k0 + ((4 * H + 1 : Nat) : ℝ≥0) * (ell + wireD) + ell =
      time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell + ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
    dsimp only [H]; push_cast; ring
  cases hG : (node (r.stateAt kV) v).goEmitted r' with
  | true =>
    obtain ⟨j, hjLt, u, hEvJ⟩ := goEmitted_wit run v r' kV hG
    refine ⟨j, respond_ge_of_not_goEmitted run hNotYet hEvJ, u, hEvJ, ?_⟩
    rw [← hTargetEq]; exact (clock.mono hjLt).trans (hTV'.trans (le_add_of_nonneg_right zero_le))
  | false =>
    obtain ⟨bG, hbGEq, hbGLe⟩ := goCap v r'
    let family := PointToPoint.localTasks (endpoints D hSymm) (processTasks D hSymm)
    have hEnG : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt kV) :=
      (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
        (r.stateAt kV) (.inl v) (.inr r')).mpr
        ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
          ⟨rfl, gamma_running run noStops kV v, hG, hRV, rfl⟩⟩
    obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ := clock.wait ⟨.inl v, .inr r'⟩ kV bG hbGEq hEnG
    have hTimeGoal : time (j + 1) ≤ time k0 + ((4 * Nat.log k n + 2 : Nat) : ℝ≥0) * ell +
        ((4 * Nat.log k n + 1 : Nat) : ℝ≥0) * wireD := by
      rw [← hTargetEq]; exact (hTimeJ.trans (add_le_add le_rfl hbGLe)).trans (add_le_add hTV' le_rfl)
    rcases hOr with hMem | hDis
    · change taskOf v a = some (.inr r') at hMem
      cases a with
      | respond j' r0 =>
        simp only [taskOf] at hMem; split_ifs at hMem with hj'
        cases hj'; have hEqR : r0 = r' := Sum.inr.inj (Option.some.inj hMem); subst hEqR
        exact ⟨j, respond_ge_of_not_goEmitted run hNotYet hEvJ, u, hEvJ, hTimeGoal⟩
      | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
      | send _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
      | internal _ x => exact x.elim
    · have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      cases hG1 : (node (r.stateAt (j + 1)) v).goEmitted r' with
      | true =>
        obtain ⟨j0, hj0Lt, u0, hEv0⟩ := goEmitted_wit run v r' (j + 1) hG1
        exact ⟨j0, respond_ge_of_not_goEmitted run hNotYet hEv0, u0, hEv0, (clock.mono hj0Lt).trans hTimeGoal⟩
      | false =>
        have hEn1 : (tasks D hSymm).Enabled ⟨.inl v, .inr r'⟩ (r.stateAt (j + 1)) :=
          (family_task_enabled_iff (PointToPoint.compatible (endpoints D hSymm)) family
            (r.stateAt (j + 1)) (.inl v) (.inr r')).mpr
            ⟨.respond v r', _, by simp [family, PointToPoint.localTasks, processTasks, taskOf],
              ⟨rfl, gamma_running run noStops (j + 1) v, hG1, pulseReady_mono run (Nat.le_succ_of_le hge) v r' hRV, rfl⟩⟩
        exact (hDis (hPost ▸ hEn1)).elim
```

#### exists_cluster_decomp

Constructs for any k ≥ 2 a partition into clusters with intra-cluster spanning-tree height ≤ log_k n and at most (k − 1)n unordered adjacent cluster pairs.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncGammaCluster.lean#L437)

```lean
/-- **Awerbuch's Cluster Decomposition Theorem (§16.4.3, Theorem 16.5)**:
for every finite undirected graph `edge : Fin n → Fin n → Bool` and integer `k ≥ 2`, there exists
a `ClusterDecomp edge k` with intra-cluster spanning-tree height `≤ Nat.log k n` and at most
`(k - 1) * n` unordered inter-cluster adjacent pairs (hence `< k * n` for `n > 0`). -/
theorem exists_cluster_decomp (hSymm : ∀ u v, edge u v = edge v u) (k : Nat) (hk : 2 ≤ k) :
    Nonempty (ClusterDecomp edge k) := by
  classical
  obtain ⟨L, hCov, _, hDisj, hPairs⟩ :=
    decompose_subset edge hSymm k hk n Finset.univ (by simp)
  have hUnivCard : (Finset.univ : Finset (Fin n)).card = n := by simp
  rw [hUnivCard] at hPairs
  let cOf : Fin n → Fin L.length := fun v => Classical.choose (hCov v (Finset.mem_univ v))
  have hcOfMem : ∀ v : Fin n, v ∈ (L.get (cOf v)).verts :=
    fun v => Classical.choose_spec (hCov v (Finset.mem_univ v))
  have hcOfUniq : ∀ (v : Fin n) (i : Fin L.length), v ∈ (L.get i).verts → cOf v = i := by
    intro v i hi
    by_contra hne
    exact Finset.disjoint_left.mp (hDisj (cOf v) i hne) (hcOfMem v) hi
  exact ⟨{
    numClusters := L.length
    clusterOf := cOf
    leader := fun c => (L.get c).leader
    parent := fun v => (L.get (cOf v)).parent v
    depth := fun v => (L.get (cOf v)).depth v
    leader_in_cluster := fun c => hcOfUniq _ c (L.get c).leader_mem
    parent_in_cluster := fun v => hcOfUniq _ (cOf v) ((L.get (cOf v)).parent_mem v (hcOfMem v))
    parent_leader := fun c => by
      have hC : cOf (L.get c).leader = c := hcOfUniq _ c (L.get c).leader_mem
      rw [hC]; exact (L.get c).parent_leader
    depth_leader := fun c => by
      have hC : cOf (L.get c).leader = c := hcOfUniq _ c (L.get c).leader_mem
      rw [hC]; exact (L.get c).depth_leader
    edge_up := fun v hne => (L.get (cOf v)).edge_up v (hcOfMem v) hne
    edge_down := fun v hne => (L.get (cOf v)).edge_down v (hcOfMem v) hne
    depth_step := fun v hne => by
      have hParC : cOf ((L.get (cOf v)).parent v) = cOf v :=
        hcOfUniq _ (cOf v) ((L.get (cOf v)).parent_mem v (hcOfMem v))
      rw [hParC]; exact (L.get (cOf v)).depth_step v (hcOfMem v) hne
    depth_le_log := fun v => (L.get (cOf v)).depth_le v (hcOfMem v)
    adjPairs_card_le := by
      have hEq :
          (Finset.univ.filter (fun p : Fin L.length × Fin L.length =>
            p.1 < p.2 ∧ ∃ u v : Fin n, cOf u = p.1 ∧ cOf v = p.2 ∧ edge u v = true)) =
          (Finset.univ.filter (fun p : Fin L.length × Fin L.length =>
            p.1 < p.2 ∧ ∃ u ∈ (L.get p.1).verts, ∃ v ∈ (L.get p.2).verts, edge u v = true)) := by
        ext ⟨c1, c2⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hLt, u, v, hu, hv, hE⟩
          exact ⟨hLt, u, hu ▸ hcOfMem u, v, hv ▸ hcOfMem v, hE⟩
        · rintro ⟨hLt, u, hu, v, hv, hE⟩
          exact ⟨hLt, u, v, hcOfUniq u c1 hu, hcOfUniq v c2 hv, hE⟩
      rw [hEq]; exact hPairs
  }⟩
```

#### localSync_parallel_round_time_of_fifo_cap

Discharges wire-delivery latency from concrete FIFO channel caps using the ≤ 2 queue bound, proving R rounds complete within time 0 + R · (2ℓ + 2·d_wire).

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L1543)

```lean
/-- **Concrete FIFO-Cap Corollary for §16.2 `LocalSync`** on symmetric graphs:
derives `wireD = 2 * d_wire` directly from `localSync_transit_length_le_two` and concrete
FIFO head-delivery caps `d_wire`, giving `time k ≤ time 0 + R * (2 * ell + 2 * d_wire)`
with zero abstract wire-cap premises! -/
theorem localSync_parallel_round_time_of_fifo_cap {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell d_wire : ℝ≥0}
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (clock : r.Admissible (tasks p input) bound time)
    (sendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr ()⟩ = some b ∧ b.val ≤ ell)
    (fifoCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inr e, ()⟩ = some b ∧ b.val ≤ d_wire)
    (R : Nat) (v : Fin n) :
    ∃ k, R ≤ (node (r.stateAt k) v).round ∧
      time k ≤ time 0 + (R : ℝ≥0) * (2 * ell + 2 * d_wire) := by
  have hWire := wire_delivery_cap_of_fifo_cap run clock
    (fun e k => localSync_transit_length_le_two run hSymm e k) fifoCap
  simpa using localSync_parallel_round_time_bound run noStops clock hWire sendCap advCap R v
```

#### localSync_round_gap_symm

Proves that adjacent nodes on any symmetric graph never differ by more than one simulated round in LocalSync.

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L478)

```lean
/-- **Symmetric Round-Gap Bound**: on a symmetric graph, adjacent nodes differ by at most `1` round. -/
theorem localSync_round_gap_symm (run : r.IsExecution (network p input))
    (hSymm : ∀ a b, p.edge a b = p.edge b a) (k : Nat) {u v : Fin n} (hEdge : p.edge u v = true) :
    (node (r.stateAt k) v).round ≤ (node (r.stateAt k) u).round + 1 ∧
    (node (r.stateAt k) u).round ≤ (node (r.stateAt k) v).round + 1 :=
  ⟨localSync_round_gap_le_one run k hEdge,
   localSync_round_gap_le_one run k (by rw [hSymm]; exact hEdge)⟩
```

#### localSync_sends_eq_at_global_round

Proves that total LocalSync sends up to a global pre-send round R equal exactly R · |E|.

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L528)

```lean
/-- **Exact `|E|` Messages per Completed Global Round**:
at any global boundary where every node is at round `R` with no round-`R` sends yet,
`prefixSends r k = R * |E|` exactly. -/
theorem localSync_sends_eq_at_global_round (run : r.IsExecution (network p input))
    (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round = R ∧ ∀ w, (node (r.stateAt k) v).sent w = false) :
    prefixSends r k = R * Fintype.card (SyncEdge p.edge) :=
  Nat.le_antisymm
    (localSync_sends_le_of_rounds_le run k R (fun v => ⟨(hR v).1.le, fun _ => (hR v).2⟩))
    (localSync_sends_ge_of_rounds_ge run k R (fun v => (hR v).1.ge))
```

#### localSync_simulates_synchronous

Combines prefix safety and weak-fairness liveness to establish that every live fair LocalSync execution simulates the underlying synchronous protocol.

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L1030)

```lean
/-- **Main §16.2 Simulation Theorem**: every stop-free weakly fair `LocalSync` execution
faithfully simulates `Synchronous.Protocol p` on `input`. -/
theorem localSync_simulates_synchronous (fair : r.IsFairExecution (tasks p input))
    (noStops : NoStops r) :
    SimulatesSynchronous p input r
      (fun s v => (node s v).round) (fun s v => (node s v).state) where
  startZero v := by
    have h0 := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  roundMono v := localSync_round_mono fair.1 v
  stateSound k v := (localSync_safety_invariant fair.1 k).1 v
  allRoundsReached R v := localSync_all_rounds_reached fair noStops R v
```

#### localSync_state_eq_synchronous

Proves that every node state at every step of any LocalSync execution equals the synchronous protocol state at its current round, without fairness or stop-freedom assumptions.

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L471)

```lean
/-- **Standalone Prefix State Agreement (§16.1 Safety)**: holds on EVERY execution prefix
with NO fairness and NO `NoStops` assumption. -/
theorem localSync_state_eq_synchronous (run : r.IsExecution (network p input))
    (k : Nat) (v : Fin n) :
    (node (r.stateAt k) v).state = Synchronous.run p input (node (r.stateAt k) v).round v :=
  (localSync_safety_invariant run k).1 v
```

#### localSync_transit_length_le_two

Proves that every directed FIFO channel in LocalSync on a symmetric graph holds at most two in-flight packets at any reachable configuration.

[Lean source](../DistributedAlgorithms/IOA/AsyncLocalSyncCorrectness.lean#L672)

```lean
/-- On any symmetric graph (`∀ u v, p.edge u v = p.edge v u`), every FIFO channel holds
at most `2` packets at every step `k`! -/
theorem localSync_transit_length_le_two (run : r.IsExecution (network p input))
    (hSymm : ∀ u v, p.edge u v = p.edge v u) (e : SyncEdge p.edge) (k : Nat) :
    (transit (r.stateAt k) e).length ≤ 2 := by
  obtain ⟨hPair, hLtPot, hNotRecv⟩ := localSync_transit_rounds_strict run k e
  have hRevEdge : p.edge e.1.2 e.1.1 = true := by rw [hSymm]; exact e.2
  have hGap := localSync_round_gap_le_one run k hRevEdge
  -- Every `pkt ∈ transit` has `round(target) ≤ pkt.round` (otherwise `target` already advanced
  -- past `pkt.round`, so `inbox pkt.round source` would be `some _`, contradicting `hNotRecv`!).
  have hGeTgt : ∀ pkt ∈ transit (r.stateAt k) e, (node (r.stateAt k) e.1.2).round ≤ pkt.round := by
    intro pkt hp
    by_contra hLt
    push Not at hLt
    -- Since `pkt.round < round(e.1.2)` at `k` and `round = 0` at `0`, there was a step `j < k`
    -- where `e.1.2` advanced from `pkt.round` to `pkt.round + 1`, so `inbox pkt.round e.1.1` became `some`!
    have hEx : ∃ j < k, (node (r.stateAt j) e.1.2).round = pkt.round ∧
        (node (r.stateAt (j + 1)) e.1.2).round = pkt.round + 1 := by
      have h0 : (node (r.stateAt 0) e.1.2).round = 0 := by
        have hI := run.1 (.inl e.1.2); change node (r.stateAt 0) e.1.2 = _ at hI; rw [hI]; rfl
      have hFind : ∀ t, pkt.round < (node (r.stateAt t) e.1.2).round →
          ∃ j < t, (node (r.stateAt j) e.1.2).round = pkt.round ∧
            (node (r.stateAt (j + 1)) e.1.2).round = pkt.round + 1 := by
        intro t
        induction t with
        | zero => rw [h0]; omega
        | succ t' iht =>
          intro hLt'
          by_cases hPrev : pkt.round < (node (r.stateAt t') e.1.2).round
          · obtain ⟨j, hj, h1, h2⟩ := iht hPrev
            exact ⟨j, Nat.lt_succ_of_lt hj, h1, h2⟩
          · have hStepR := localSync_round_step run t' e.1.2
            exact ⟨t', Nat.lt_succ_self t', by omega, by omega⟩
      exact hFind k hLt
    obtain ⟨j, hjLt, hRJ, hRJ1⟩ := hEx
    cases hEvJ : r.events.get? j with
    | none =>
      have hEq : r.stateAt (j + 1) = r.stateAt j := by simp [Path.stateAt, hEvJ]
      rw [hEq] at hRJ1; omega
    | some evJ =>
      rcases evJ with ⟨aJ, uJ⟩
      have hPostJ : r.stateAt (j + 1) = uJ := by simp [Path.stateAt, hEvJ]
      have hStepJ := run.2 j aJ uJ hEvJ
      rw [hPostJ] at hRJ1
      have hActJ : PointToPoint.role (syncTopology p.edge) (.inl e.1.2) aJ ≠ .absent := by
        intro hAbs; rw [step_node_other hStepJ hAbs] at hRJ1; omega
      have hLocJ := step_node_local hStepJ hActJ
      cases aJ with
      | invoke _ x => exact x.elim
      | respond _ y => exact y.elim
      | stop _ => rcases hLocJ with ⟨_, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | send _ _ => rcases hLocJ with ⟨_, _, _, _, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | receive _ _ => rcases hLocJ with ⟨_, hE⟩; rw [hE] at hRJ1; dsimp only at hRJ1; omega
      | internal _ _ =>
        rcases hLocJ with ⟨_, hReadyJ, _⟩
        have hSomeJ := hReadyJ.2.2 e.1.1 e.2
        rw [hRJ] at hSomeJ
        have hSomeK := localSync_inbox_mono run (Nat.le_of_lt hjLt) e.1.2 e.1.1 pkt.round hSomeJ
        rw [hNotRecv pkt hp] at hSomeK; cases hSomeK
  -- Now `transit` is a list with strictly increasing `.round` in `[round(target), edgeSendPot(e) - 1]`,
  -- and `edgeSendPot(e) ≤ round(source) + 1 ≤ round(target) + 2`, so at most 2 distinct values!
  have hPotLe : edgeSendPot (r.stateAt k) e ≤ (node (r.stateAt k) e.1.2).round + 2 := by
    unfold edgeSendPot; split_ifs <;> omega
  cases hL : transit (r.stateAt k) e with
  | nil => simp
  | cons a tl =>
    cases tl with
    | nil => simp
    | cons b tl2 =>
      cases tl2 with
      | nil => simp
      | cons c tl3 =>
        exfalso
        rw [hL] at hPair hLtPot hGeTgt
        have haGe := hGeTgt a (by simp)
        have hcLt := hLtPot c (by simp)
        have hab : a.round < b.round := (List.pairwise_cons.mp hPair).1 b (by simp)
        have hbc : b.round < c.round := (List.pairwise_cons.mp (List.pairwise_cons.mp hPair).2).1 c (by simp)
        omega
```

#### SafeControllerLive

Requires that once all nodes are safe for round r, the controller eventually authorizes every node to advance.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L318)

```lean
/-- **§16.3.3 Safe Controller Liveness**: whenever every in-neighbor `w` of `v` has emitted
`safe(w, r')` by step `k`, the controller eventually delivers `go(v, r')` (`invoke v r'`). -/
def SafeControllerLive {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat),
    (∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true) →
    ∃ j, ∃ u, r.events.get? j = some (.invoke v r', u)
```

#### SafeControllerSound

Requires that a safe controller issues go(v, r) only after every in-neighbor of v has declared safe for round r.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L310)

```lean
/-- **§16.3.3 Safe Controller Soundness**: whenever the controller delivers `go(v, r')` (`invoke v r'`)
at step `k`, every in-neighbor `u` of `v` has already emitted `safe(u, r')` by step `k`. -/
def SafeControllerSound {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat) (u : Config edge S M),
    r.events.get? k = some (.invoke v r', u) →
    ∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true
```

#### SafeControllerTimed

Requires that once all nodes are safe for round r by time T, the controller authorizes every node within T + T_ctrl.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncModel.lean#L326)

```lean
/-- **§16.3.3 Safe Controller Timed Latency `T_ctrl`**: whenever every in-neighbor `w` of `v` has
emitted `safe(w, r')` by step `k`, `go(v, r')` is delivered at some step `j` with
`time (j + 1) ≤ time k + T_ctrl`. -/
def SafeControllerTimed {n : Nat} {edge : Fin n → Fin n → Bool} {S M : Type}
    (r : Path (Config edge S M) (Act edge M)) (time : Nat → NNReal) (T_ctrl : NNReal) : Prop :=
  ∀ (k : Nat) (v : Fin n) (r' : Nat),
    (∀ w : Fin n, edge w v = true → (node (r.stateAt k) w).safeEmitted r' = true) →
    ∃ j, ∃ u, r.events.get? j = some (.invoke v r', u) ∧ time (j + 1) ≤ time k + T_ctrl
```

#### safeSync_parallel_round_time_bound

Proves that R simulated rounds complete within time 0 + R · (4ℓ + 2·wireD + T_ctrl) under any timed safe controller.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L2127)

```lean
/-- **§16.3.4 Parallel Round Time Bound for `SafeSync`**:
under any `SafeControllerTimed r time T_ctrl`, every node reaches round `R` within
`time 0 + R * (4 * ell + 2 * wireD + T_ctrl)`. -/
theorem safeSync_parallel_round_time_bound [Nonempty M] {bound : (tasks p input).Task → Option Duration}
    {time : Nat → ℝ≥0} {ell wireD T_ctrl : ℝ≥0}
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (run : r.IsExecution (network p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r)
    (ctrlTimed : SafeControllerTimed r time T_ctrl)
    (clock : r.Admissible (tasks p input) bound time)
    (wire : WireDeliveryCap r time wireD)
    (appSendCap : ∀ e : SyncEdge p.edge, ∃ b, bound ⟨.inl e.1.1, .inl ⟨e, rfl⟩⟩ = some b ∧ b.val ≤ ell)
    (ackSendCap : ∀ (e : SyncEdge p.edge) (r' : Nat),
      ∃ b, bound ⟨.inl e.1.1, .inr (.inl (⟨e, rfl⟩, r'))⟩ = some b ∧ b.val ≤ ell)
    (safeCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inl ()))⟩ = some b ∧ b.val ≤ ell)
    (advCap : ∀ v : Fin n, ∃ b, bound ⟨.inl v, .inr (.inr (.inr ()))⟩ = some b ∧ b.val ≤ ell)
    (R : Nat) (v : Fin n) :
    ∃ k, R ≤ (node (r.stateAt k) v).round ∧
      time k ≤ time 0 + (R : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
  induction R generalizing v with
  | zero => exact ⟨0, Nat.zero_le _, by simp⟩
  | succ R' ih =>
    classical
    choose kR hkR using ih
    let T_R : ℝ≥0 := time 0 + (R' : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl)
    have hSafeBy : ∀ u : Fin n, ∃ k, (node (r.stateAt k) u).safeEmitted R' = true ∧
        time k ≤ T_R + 3 * ell + 2 * wireD :=
      fun u => safeSync_safe_time_bound hSymm run noStops ctrlSound clock wire
        appSendCap ackSendCap safeCap R' u (kR u) (hkR u).1 (hkR u).2
    choose kS hkS using hSafeBy
    let kSafeAll := Finset.univ.sup kS
    have hkSafeAllT : time kSafeAll ≤ T_R + 3 * ell + 2 * wireD := by
      have hNe : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ v⟩
      obtain ⟨uMax, _, hMaxEq⟩ := Finset.exists_mem_eq_sup _ hNe kS
      rw [show kSafeAll = kS uMax from hMaxEq]; exact (hkS uMax).2
    have hAllSafeAt : ∀ u : Fin n, (node (r.stateAt kSafeAll) u).safeEmitted R' = true :=
      fun u => safeEmitted_mono run (Finset.le_sup (Finset.mem_univ u)) u R' (hkS u).1
    obtain ⟨jGo, uGo, hEvGo, hTimeGo⟩ := ctrlTimed kSafeAll v R' (fun u _ => hAllSafeAt u)
    have hLocGo := step_node_local (run.2 jGo (.invoke v R') uGo hEvGo)
      (v := v) (by simp [PointToPoint.role, PointToPoint.control, PointToPoint.listener])
    rcases hLocGo with ⟨_, hEqGo⟩
    have hPostGo : r.stateAt (jGo + 1) = uGo := by simp [Path.stateAt, hEvGo]
    have hGoAt : (node (r.stateAt (jGo + 1)) v).goReceived R' = true := by
      rw [hPostGo, hEqGo]; simp
    have hTimeGo' : time (jGo + 1) ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
      hTimeGo.trans (add_le_add hkSafeAllT le_rfl)
    let kReady := max (max (kR v) kSafeAll) (jGo + 1)
    have hkReadyT : time kReady ≤ T_R + 3 * ell + 2 * wireD + T_ctrl := by
      have h1 : time (kR v) ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
        (hkR v).2.trans (((le_add_of_nonneg_right zero_le).trans (le_add_of_nonneg_right zero_le)).trans (le_add_of_nonneg_right zero_le))
      have h2 : time kSafeAll ≤ T_R + 3 * ell + 2 * wireD + T_ctrl :=
        hkSafeAllT.trans (le_add_of_nonneg_right zero_le)
      rcases le_total (max (kR v) kSafeAll) (jGo + 1) with hA | hA
      · rw [show kReady = jGo + 1 from max_eq_right hA]; exact hTimeGo'
      · rw [show kReady = max (kR v) kSafeAll from max_eq_left hA]
        rcases le_total (kR v) kSafeAll with hB | hB
        · rw [max_eq_right hB]; exact h2
        · rw [max_eq_left hB]; exact h1
    have hTargetEq : T_R + 3 * ell + 2 * wireD + T_ctrl + ell =
        time 0 + ((R' + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
      dsimp only [T_R]; push_cast; ring
    have hMonoV : R' ≤ (node (r.stateAt kReady) v).round :=
      (hkR v).1.trans (safeSync_round_mono run v ((le_max_left _ _).trans (le_max_left _ _)))
    have hSafeV : (node (r.stateAt kReady) v).safeEmitted R' = true :=
      safeEmitted_mono run ((le_max_right _ _).trans (le_max_left _ _)) v R' (hAllSafeAt v)
    have hGoV : (node (r.stateAt kReady) v).goReceived R' = true :=
      goReceived_mono run (le_max_right _ _) v R' hGoAt
    by_cases hAlr : R' + 1 ≤ (node (r.stateAt kReady) v).round
    · exact ⟨kReady, hAlr, hkReadyT.trans (by rw [← hTargetEq]; exact le_add_of_nonneg_right zero_le)⟩
    · have hEqR : (node (r.stateAt kReady) v).round = R' := by omega
      obtain ⟨bAdv, hbAdvEq, hbAdvLe⟩ := advCap v
      have hEnAdv := advance_task_enabled run noStops kReady v
        (by rw [hEqR]; exact hSafeV) (by rw [hEqR]; exact hGoV)
      obtain ⟨j, hge, ⟨a, u, hEvJ, hOr⟩, hTimeJ⟩ :=
        clock.wait ⟨.inl v, .inr (.inr (.inr ()))⟩ kReady bAdv hbAdvEq hEnAdv
      have hTimeGoal : time (j + 1) ≤ time 0 + ((R' + 1 : Nat) : ℝ≥0) * (4 * ell + 2 * wireD + T_ctrl) := by
        rw [← hTargetEq]
        exact (hTimeJ.trans (add_le_add le_rfl hbAdvLe)).trans (add_le_add hkReadyT le_rfl)
      have hPost : r.stateAt (j + 1) = u := by simp [Path.stateAt, hEvJ]
      have hMonoJ : (node (r.stateAt kReady) v).round ≤ (node (r.stateAt j) v).round :=
        safeSync_round_mono run v hge
      rcases hOr with hMem | hDis
      · change taskOf v a = some (.inr (.inr (.inr ()))) at hMem
        cases a with
        | internal j' d =>
          cases d; simp only [taskOf] at hMem; split_ifs at hMem with hj'
          cases hj'
          have hLoc := step_node_local (run.2 j (.internal v ()) u hEvJ)
            (v := v) (by simp [PointToPoint.role, PointToPoint.control])
          rcases hLoc with ⟨_, _, _, _, hEqU⟩
          exact ⟨j + 1, by rw [hPost, hEqU]; unfold advanceState; dsimp only; omega, hTimeGoal⟩
        | invoke _ _ | stop _ | receive _ _ => simp [taskOf] at hMem
        | respond _ _ => simp only [taskOf] at hMem; split_ifs at hMem; cases hMem
        | send _ pkt => cases pkt <;> (simp only [taskOf] at hMem; split_ifs at hMem; cases hMem)
      · have hMono1 : (node (r.stateAt kReady) v).round ≤ (node (r.stateAt (j + 1)) v).round :=
          safeSync_round_mono run v (Nat.le_succ_of_le hge)
        by_cases hGt : R' + 1 ≤ (node (r.stateAt (j + 1)) v).round
        · exact ⟨j + 1, hGt, hTimeGoal⟩
        · have hEqR1 : (node (r.stateAt (j + 1)) v).round = R' := by omega
          have hEn1 := advance_task_enabled run noStops (j + 1) v
            (by rw [hEqR1]; exact safeEmitted_mono run (Nat.le_succ_of_le hge) v R' hSafeV)
            (by rw [hEqR1]; exact goReceived_mono run (Nat.le_succ_of_le hge) v R' hGoV)
          exact (hDis (hPost ▸ hEn1)).elim
```

#### safeSync_simulates_synchronous

Proves that any live fair SafeSync execution paired with a sound and live safe controller simulates the underlying synchronous protocol.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L1766)

```lean
/-- **Main §16.3.4 Simulation Theorem**: under any `SafeControllerSound` + `SafeControllerLive`
controller, every stop-free weakly fair `SafeSync` execution simulates `Synchronous.Protocol p`. -/
theorem safeSync_simulates_synchronous [Nonempty M] (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (fair : r.IsFairExecution (tasks p input)) (noStops : NoStops r)
    (ctrlSound : SafeControllerSound r) (ctrlLive : SafeControllerLive r) :
    SimulatesSynchronous p input r
      (fun s v => (node s v).round) (fun s v => (node s v).state) where
  startZero v := by
    have h0 := fair.1.1 (.inl v); change node (r.stateAt 0) v = _ at h0; rw [h0]; rfl
  roundMono v := safeSync_round_mono fair.1 v
  stateSound k v := safeSync_state_eq_synchronous fair.1 ctrlSound k v
  allRoundsReached R v := safeSync_all_rounds_reached hSymm fair noStops ctrlSound ctrlLive R v
```

#### safeSync_state_eq_synchronous

Proves that under any sound safe controller, every node state in SafeSync matches the synchronous protocol state at its current round without fairness assumptions.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L530)

```lean
/-- **Standalone Prefix State Agreement (§16.3.4 Safety)**:
holds on EVERY execution prefix satisfying `SafeControllerSound r`, with NO fairness and NO `NoStops`. -/
theorem safeSync_state_eq_synchronous (run : r.IsExecution (network p input))
    (ctrlSound : SafeControllerSound r) (k : Nat) (v : Fin n) :
    (node (r.stateAt k) v).state = Synchronous.run p input (node (r.stateAt k) v).round v :=
  (safeSync_safety_invariant run ctrlSound k).1 v
```

#### safeSync_total_sends_le_two_mul_messages

Proves that combined application and acknowledgment sends in SafeSync up to round R are at most twice Synchronous.messages p input R, eliminating null traffic on silent edges.

[Lean source](../DistributedAlgorithms/IOA/AsyncSafeSyncCorrectness.lean#L1196)

```lean
/-- **§16.3.4 Total Application + Ack Message Bound (`≤ 2 * Synchronous.messages`)**:
across `R` completed rounds, `SafeSync` sends at most `2 * Synchronous.messages p input R`
application + acknowledgement messages (zero dummy messages!). -/
theorem safeSync_total_sends_le_two_mul_messages (run : r.IsExecution (network p input))
    (hSymm : ∀ u v, p.edge u v = p.edge v u)
    (ctrlSound : SafeControllerSound r) (k R : Nat)
    (hR : ∀ v : Fin n, (node (r.stateAt k) v).round ≤ R ∧
      ((node (r.stateAt k) v).round = R → ∀ w, (node (r.stateAt k) v).sentApp w = false)) :
    appSends r k + ackSends r k ≤ 2 * Synchronous.messages p input R := by
  have hApp := safeSync_app_sends_le_messages run ctrlSound k R hR
  have hAck := safeSync_ack_sends_le_app_sends run hSymm k
  omega
```

#### HasSessions

Defines an s-session trace as a partition into s consecutive segments each containing at least one special event at every node.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L103)

```lean
/-- A trace `seq : List E` contains `s` **sessions** (with respect to node locations `loc` and
special-event predicate `isSpecial`) if it can be partitioned into `s` consecutive segments,
each containing at least one special event at every node `v : Fin n`. -/
def HasSessions {n : Nat} {E : Type} (loc : E → Fin n) (isSpecial : E → Bool) :
    Nat → List E → Prop
  | 0, _ => True
  | s + 1, seq =>
    ∃ pre suf, seq = pre ++ suf ∧
      (∀ v : Fin n, ∃ e ∈ pre, isSpecial e = true ∧ loc e = v) ∧
      HasSessions loc isSpecial s suf
```

#### afl83_reordering_exists

Constructs a valid causal reordering with fewer than s sessions whenever all events of a d-delay execution occur strictly before (s − 1) D d.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L618)

```lean
/-- **Theorem 16.9 Core Construction (Arjomandi–Fischer–Lynch 1983)**:
On any symmetric graph `(Fin n, edge)` with two nodes `u0, v0` at distance `≥ D` (`D ≥ 1`),
for any `d > 0`, `s ≥ 1`, and any `d`-delay execution `E : AsyncTimedExec edge d`:
if every event in `E` occurs strictly before time `(s - 1) * D * d`, then sorting `E`'s events by
`(blockIdx, sortKey, index)` produces a valid causal reordering `perm` that has **fewer than `s`
sessions** (`¬ HasSessions E.loc E.isSpecial s perm`). -/
theorem afl83_reordering_exists
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hFast : ∀ i : Fin E.m, E.time i < ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d) :
    ∃ perm : List (Fin E.m),
      IsCausalReordering E perm ∧
      ¬ HasSessions E.loc E.isSpecial s perm :=
  afl83_reordering_of_early_special_events hSymm u0 v0 D hD hDist hd s hs E (fun i _ => hFast i)
```

#### afl83_s_session_lower_bound

Proves Theorem 16.9: any d-delay execution whose causal reorderings all achieve s sessions must contain an event at timestamp at least (s − 1) D d.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L636)

```lean
/-- **Theorem 16.9 (Arjomandi–Fischer–Lynch 1983, Lynch §16.6)**:
On any symmetric undirected graph `(Fin n, edge)` containing two nodes `u0, v0` at graph distance
`≥ D` (`D ≥ 1`), for any `d > 0` and `s ≥ 1`:
if an asynchronous execution `E` with message delay `≥ d` has the property that every causal
reordering of `E` contains at least `s` sessions (as required for any asynchronous network algorithm
solving the `s`-session problem), then `E` MUST contain an event with timestamp at least
`(s - 1) * D * d`. -/
theorem afl83_s_session_lower_bound
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hSolves : ∀ perm, IsCausalReordering E perm → HasSessions E.loc E.isSpecial s perm) :
    ∃ i : Fin E.m, ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ E.time i := by
  by_contra hAll
  push Not at hAll
  obtain ⟨perm, hReord, hNoSess⟩ := afl83_reordering_exists hSymm u0 v0 D hD hDist hd s hs E hAll
  exact hNoSess (hSolves perm hReord)
```

#### afl83_special_event_lower_bound

With s sessions in every causal reordering, some special action is at or after the bound, regardless of later nonspecial events.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L656)

```lean
/-- The time bound is attained by a special action. Later communication or silent
steps cannot substitute for time spent reaching the final special action. -/
theorem afl83_special_event_lower_bound
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (E : AsyncTimedExec edge d)
    (hSolves : ∀ perm, IsCausalReordering E perm → HasSessions E.loc E.isSpecial s perm) :
    ∃ i : Fin E.m, E.isSpecial i = true ∧ ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ E.time i := by
  by_contra fast
  have early (i : Fin E.m) (h : E.isSpecial i = true) :
      E.time i < ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d :=
    lt_of_not_ge (fun bound => fast ⟨i, h, bound⟩)
  obtain ⟨perm, causal, tooFew⟩ :=
    afl83_reordering_of_early_special_events hSymm u0 v0 D hD hDist hd s hs E early
  exact tooFew (hSolves perm causal)
```

#### causal_reordering_preserves_fifo

Proves that preserving local node order and send-before-receive automatically preserves FIFO delivery order on every directed channel.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L279)

```lean
/-- **FIFO Channel Preservation**: any causal reordering automatically preserves FIFO order on
every directed channel `(u, v)`: if message 1 `(s1, r1)` precedes message 2 `(s2, r2)` on the
same channel `(u, v)` (`s1 < s2` at `u` and `r1 < r2` at `v`), then in `perm`, `s1` precedes `s2`,
`r1` precedes `r2`, and each send precedes its own receive. -/
theorem causal_reordering_preserves_fifo {n : Nat} {edge : Fin n → Fin n → Bool} {d : ℝ≥0}
    {E : AsyncTimedExec edge d} {perm : List (Fin E.m)} (hReord : IsCausalReordering E perm)
    {s1 s2 r1 r2 : Fin E.m}
    (hm1 : E.msgEdge s1 r1) (hm2 : E.msgEdge s2 r2)
    (hSameSrc : E.loc s1 = E.loc s2) (hSameDst : E.loc r1 = E.loc r2)
    (hSendOrd : s1.val < s2.val) (hRecvOrd : r1.val < r2.val) :
    perm.idxOf s1 < perm.idxOf s2 ∧
    perm.idxOf r1 < perm.idxOf r2 ∧
    perm.idxOf s1 < perm.idxOf r1 ∧
    perm.idxOf s2 < perm.idxOf r2 :=
  ⟨hReord.preserves_local s1 s2 hSendOrd hSameSrc,
   hReord.preserves_local r1 r2 hRecvOrd hSameDst,
   hReord.preserves_msg s1 r1 hm1,
   hReord.preserves_msg s2 r2 hm2⟩
```

#### synchronous_s_session_upper_bound

Proves that s synchronous rounds achieve HasSessions s within elapsed time s · d.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionLowerBound.lean#L212)

```lean
/-- **§16.6 Synchronous Upper Bound**: `s` synchronous rounds achieve `HasSessions s` with
all events occurring at round indices `< s` (elapsed time `≤ s * d` for round duration `d`). -/
theorem synchronous_s_session_upper_bound (n s : Nat) (d : ℝ≥0) :
    HasSessions (fun e : Nat × Fin n => e.2) (fun _ => true) s (syncSessionTrace n s) ∧
    ∀ e ∈ syncSessionTrace n s, ((e.1 + 1 : Nat) : ℝ≥0) * d ≤ (s : ℝ≥0) * d := by
  constructor
  · unfold syncSessionTrace
    have hGen : ∀ (k : Nat) (rs : List Nat), rs.length = k →
        HasSessions (fun e : Nat × Fin n => e.2) (fun _ => true) k
          (rs.flatMap (fun r => (List.finRange n).map (fun v => (r, v)))) := by
      intro k
      induction k with
      | zero => intro _ _; trivial
      | succ k ih =>
        intro rs hLen
        cases rs with
        | nil => simp at hLen
        | cons r tl =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          refine ⟨(List.finRange n).map (fun v => (r, v)),
            tl.flatMap (fun r' => (List.finRange n).map (fun v => (r', v))), rfl, ?_, ih tl hLen⟩
          intro v
          exact ⟨(r, v), List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩, rfl, rfl⟩
    exact hGen s (List.range s) (List.length_range)
  · intro e he
    unfold syncSessionTrace at he
    rw [List.mem_flatMap] at he
    obtain ⟨r, hr, hMap⟩ := he
    rw [List.mem_range] at hr
    rw [List.mem_map] at hMap
    obtain ⟨v, _, rfl⟩ := hMap
    have hLe : ((r + 1 : Nat) : ℝ≥0) ≤ (s : ℝ≥0) := by exact_mod_cast hr
    exact mul_le_mul_of_nonneg_right hLe zero_le
```

#### reorderedZeroDelay

Preserves each process's local history and message matching and constructs a legal schedule with admissible timestamps.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionProtocolBound.lean#L315)

```lean
/-- Every causal permutation of a legal complete execution yields a legal complete
bounded-delay execution via identical node projections, relocated FIFO matching, and
zero-delay retiming. -/
def TimedBoundedExec.reorderedZeroDelay {n : Nat} {edge : Fin n → Fin n → Bool}
    {State Msg IntAct : Type} {alg : LocalAlgorithm n edge State Msg IntAct} {d : ℝ≥0}
    (T : TimedBoundedExec alg d) (perm : List (Fin T.word.length))
    (hperm : perm.Perm (List.finRange T.word.length))
    (hloc : ∀ i j : Fin T.word.length, i.val < j.val → T.word[i].node = T.word[j].node →
      perm.idxOf i < perm.idxOf j)
    (hmsg : ∀ i j : Fin T.word.length, (i, j) ∈ T.pairs → perm.idxOf i < perm.idxOf j) :
    TimedBoundedExec alg d :=
  let ev : Fin T.word.length → NetEvent n Msg IntAct := fun i => T.word[i]
  zeroDelayRetiming alg d (perm.map ev)
    (fun v => by
      have hproj := nodeProj_map_eq_of_preserves_local ev hperm hloc v
      rw [map_finRange_getElem T.word] at hproj
      rw [hproj]
      exact T.local_complete v)
    (T.pairs.map fun p => (mapPosOf ev hperm p.1, mapPosOf ev hperm p.2))
    (fifoMatching_causal_reordering T.fifo perm hperm hloc hmsg)
```

#### afl83_protocol_s_session_lower_bound

If every legal complete bounded-delay execution solves the s-session problem, an exact-delay execution has a special action at or after (s − 1) D d.

[Lean source](../DistributedAlgorithms/IOA/AsyncSessionProtocolBound.lean#L389)

```lean
/-- **§16.6 Protocol Bridge to Theorem 16.9 (`afl83_special_event_lower_bound`)**:
If a clock-free FIFO local algorithm `alg` solves the `s`-session problem over all legal
complete `[0, d]`-delay executions, then every admissible exact-`d` reference run `R` must
contain a special action at timestamp at least `(s - 1) * D * d`. -/
theorem afl83_protocol_s_session_lower_bound
    {n : Nat} {edge : Fin n → Fin n → Bool} {State Msg IntAct : Type}
    (hSymm : ∀ u v, edge u v = edge v u)
    (u0 v0 : Fin n) (D : Nat) (hD : 1 ≤ D)
    (hDist : ∀ k < D, ¬ Walk edge k u0 v0)
    {d : ℝ≥0} (hd : 0 < d) (s : Nat) (hs : 1 ≤ s)
    (alg : LocalAlgorithm n edge State Msg IntAct)
    (hSolves : SolvesSessionsTimed alg d s)
    (R : ExactDelayRun alg d) :
    ∃ i : Fin R.word.length, R.word[i].isSpecial = true ∧ ((s - 1 : Nat) : ℝ≥0) * (D : ℝ≥0) * d ≤ R.time i := by
  apply afl83_special_event_lower_bound hSymm u0 v0 D hD hDist hd s hs R.toAsyncTimedExec
  intro perm hReord
  let hTimed : TimedBoundedExec alg d :=
    R.toTimedBoundedExec.reorderedZeroDelay perm hReord.is_perm
      hReord.preserves_local hReord.preserves_msg
  have hSess : HasSessions NetEvent.node NetEvent.isSpecial s hTimed.word :=
    hSolves hTimed
  change HasSessions NetEvent.node NetEvent.isSpecial s (perm.map (fun i => R.word[i])) at hSess
  exact (hasSessions_map (fun i : Fin R.word.length => R.word[i])
    NetEvent.node NetEvent.isSpecial s perm).mp hSess
```

#### SimulatesSynchronous

Specifies when an asynchronous network execution simulates a synchronous protocol: every reached node round matches the synchronous run and every node eventually reaches every round.

[Lean source](../DistributedAlgorithms/IOA/AsyncSyncSpec.lean#L33)

```lean
/-- Synchronous simulation specification (§16.1): an asynchronous execution simulates
`Synchronous.Protocol p` on `input` if every node's local state at every boundary matches
`Synchronous.run p input` at its current round, rounds never regress, and every node
reaches every round `R`. -/
structure SimulatesSynchronous {n : Nat} {I S M : Type}
    (p : Protocol n I S M) (input : Fin n → I)
    {Cfg Act : Type} (r : Path Cfg Act)
    (roundOf : Cfg → Fin n → Nat) (simStateOf : Cfg → Fin n → S) : Prop where
  startZero : ∀ v, roundOf (r.stateAt 0) v = 0
  roundMono : ∀ v, Monotone (fun k => roundOf (r.stateAt k) v)
  stateSound : ∀ k v, simStateOf (r.stateAt k) v = Synchronous.run p input (roundOf (r.stateAt k) v) v
  allRoundsReached : ∀ R v, ∃ k, roundOf (r.stateAt k) v = R
```
