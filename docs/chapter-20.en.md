# Chapter 20 · Allocating resources over a network

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Ring-token, Lamport and Ricart–Agrawala mutual exclusion, with attempt-based prefix counts for the two logical-time protocols and exact counts at their stated boundaries. General allocation includes a FIFO manager protocol over a given coloring, Hygienic Dining Philosophers and dynamic bottle requests.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/20"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 24 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[§20.1.1–20.1.2 · Mutual exclusion and register simulation](#section-20-7) · [§20.1.3 · Ring-token mutual exclusion](#section-20-1) · [§20.1.4 · Lamport’s logical-time mutual exclusion](#section-20-8) · [§20.1.5 · Ricart–Agrawala mutual exclusion](#section-20-2) · [§20.2.1–20.2.2 · Resource allocation with a given coloring](#section-20-3) · [§20.2.3 · Logical time for general resource allocation](#section-20-9) · [§20.2.4 · Hygienic Dining Philosophers](#section-20-4) · [§20.2.5 · Drinking Philosophers and concurrency](#section-20-5) · [§20.3–20.4 · Sources and exercises](#section-20-6)

<a id="section-20-7"></a>

## §20.1.1–20.1.2 · Mutual exclusion and register simulation

The protocol results below give exclusive access and fair progress under their stated assumptions. [Chapter 17](chapter-17.en.md#section-17-2) verifies register implementations separately. Composition with a shared-memory mutex algorithm is deferred.

<a id="section-20-1"></a>

## §20.1.3 · Ring-token mutual exclusion

In an asynchronous unidirectional ring of n ≥ 1 processes, a single conserved privilege token circulates around the ring: an idle holder forwards the token clockwise, a trying holder retains it to enter the critical section, and upon exit forwards it onward. Exact token conservation across all nodes and ring links immediately yields mutual exclusion safety, while weak fairness of delivery, forwarding, entry, and exit guarantees lockout-freedom by induction on clockwise ring distance to any trying process. [Check token conservation](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L266) [Prove ring safety](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L274) [Prove ring liveness](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L313)

<a id="section-20-8"></a>

## §20.1.4 · Lamport’s logical-time mutual exclusion

Lamport’s distributed mutual exclusion algorithm orders requests using the [logical clocks from Chapter 18](chapter-18.en.md#section-18-2). At most one process occupies the critical section, and under weak fairness every trying process eventually enters. Every prefix sends at most 3(n − 1) messages per effective invocation that starts a new attempt. Requests and acknowledgments consume two broadcasts’ worth of sends per attempt, and the release consumes another on exit. The conservation law tracks queued sends and acknowledgments still owed. At a cut with all processes idle and all outboxes and channels empty, the prefix has exactly 3(n − 1) wire sends per completed request–entry–exit cycle. [Prove mutual exclusion](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1248) [Bound prefix sends](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1633) [Track pending sends](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1647) [Count sends for drained cycles](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1697) [Prove lockout-freedom](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L2731)

<a id="section-20-2"></a>

## §20.1.5 · Ricart–Agrawala mutual exclusion

Ricart and Agrawala eliminate explicit RELEASE broadcasts. A process beginning an attempt sends one timestamped REQUEST to each of its n − 1 peers. A peer replies on receipt or defers the reply until it exits its own critical section, according to the request order (timestamp, process ID). Every prefix has at most 2(n − 1) sends per attempt. A reply still owed for an undelivered request or deferred reply makes up the difference. At a boundary where no process is trying, every attempt has entered and total sends equal 2(n − 1) times the number of actual entry actions. Weak fairness gives lockout-freedom. [Prove RA safety](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1300) [Bound prefix sends](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1314) [Track unsent replies](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1336) [Count sends for completed entries](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1497) [Prove RA liveness](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1568)

<a id="section-20-3"></a>

## §20.2.1–20.2.2 · Resource allocation with a given coloring

Clients request their fixed finite resource needs in increasing order of a given proper coloring. Each resource has a separate manager that serves requests in receipt order. Requests, grants, returns, and acknowledgments cross reliable asynchronous links. Flow control prevents a send from overwriting a message. Lean proves that clients with a shared need cannot be in their critical regions together, every invocation in a fair execution reaches an observable entry, and every exit in a fair execution reaches observable cleanup. Progress uses reliable delivery, weak fairness of local actions, and eventual user exit. The formalization uses client-directed acquisition and acknowledged returns over dedicated links. Lynch’s paper describes manager-to-manager request forwarding and also analyzes elapsed response time under quantitative timing assumptions. Those forwarding and time bounds remain outside this model. [Verify resource exclusion](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L1181) [Prove eventual entry](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L2467) [Inspect FIFO service](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L1248) [Lynch’s resource allocation paper](https://groups.csail.mit.edu/tds/papers/Lynch/jcss81.pdf#page=13)

<a id="section-20-9"></a>

## §20.2.3 · Logical time for general resource allocation

The single-resource Lamport and Ricart–Agrawala algorithms are verified above. General allocation by logical time remains deferred.

<a id="section-20-4"></a>

## §20.2.4 · Hygienic Dining Philosophers

Over an arbitrary finite undirected conflict graph G with asynchronous FIFO neighbor channels, Chandy and Misra’s hygienic algorithm maintains one conserved fork and one conserved request token per conflict edge. Forks arrive clean, turn dirty on exiting eating, and a philosopher must yield a dirty requested fork rather than eat with it. The induced hygienic precedence tournament cmPrec G s starts acyclic and remains strictly acyclic at every step (entering eating makes a node a pure source; exiting makes it a pure sink), ensuring both adjacent mutual exclusion and weak-fairness starvation-freedom via a minimal forever-hungry source. [Check fork conservation](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L866) [Prove dining safety](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L877) [Verify acyclic precedence](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L888) [Prove dining liveness](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L960)

<a id="section-20-5"></a>

## §20.2.5 · Drinking Philosophers and concurrency

Drinking Philosophers generalizes Dining Philosophers by letting each thirsty philosopher request an arbitrary dynamic subset of its incident bottles per session, layered over the hygienic dining precedence relation dpPrec G s to break contention on shared bottles without forbidding disjoint sessions. Bottle conservation guarantees per-bottle mutual exclusion, an explicit 8-step reachable execution on the 4-node path 0 — 1 — 2 — 3 witnesses adjacent philosophers 1 and 2 drinking simultaneously on disjoint non-empty needs ({0, 1} vs. {2, 3}), and weak fairness guarantees that every thirsty philosopher eventually enters drinking. [Check bottle conservation](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1172) [Prove drinking safety](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1183) [Witness concurrency advantage](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1205) [Prove drinking liveness](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1416)

<a id="section-20-6"></a>

## §20.3–20.4 · Sources and exercises

Circulating-token mutual exclusion on a logical ring originates with Le Lann (1977), and 2(n − 1) timestamped distributed mutual exclusion is due to Ricart and Agrawala (1981); Raymond (1989) introduced tree-based O(log n) amortized token mutual exclusion. Hygienic Dining Philosophers and Drinking Philosophers over arbitrary conflict graphs originate with Chandy and Misra (1984), while Awerbuch and Saks (1990) achieved polynomial worst-case response time. All results follow Lynch (1996), Chapter 20.

Explicit modeling boundaries: Raymond’s tree-based token protocol, Awerbuch–Saks polynomial-response-time dining, timed response-time bounds under bounded channel delay, and standalone exercises (§20.4) are deferred.

## Supporting definitions and lemmas

#### eventual_entry_of_invoke

Color-ordered acquisition and FIFO service give each actual request eventual entry under the stated fairness conditions.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L2467)

```lean
/-- **Progress Theorem 1 (Eventual Entry / Lockout-Freedom)**:
In every fair execution, every actual `invoke i` action at time `t` is eventually followed
by an actual `enter i` action at some `t' > t`, transitioning client `i` into `.critical`. -/
theorem eventual_entry_of_invoke (hFair : FairExecution exec)
    {i : Fin n} {t : Nat} (hinv : exec.act t = .invoke i) :
    ∃ t' > t, exec.act t' = .enter i ∧ (exec.state (t' + 1)).phase i = .critical := by
  have hst := (exec.valid t).2
  rw [hinv] at hst
  have hph1 : (exec.state (t + 1)).phase i = .acquiring 0 := by
    rw [hst]; simp [applyAction]
  have hAll := (color_induction hFair k).2
  have hQueueAll : ∀ r', True → ∀ (j : Fin n) (m t₀ : Nat),
      j ∈ (exec.state t₀).mgrQueue r' →
      (exec.state t₀).phase j = .waitGrant m →
      (ord.list j)[m]? = some r' →
      ∃ t' ≥ t₀, (exec.state t').phase j = .acquiring (m + 1) := by
    intro r' _
    exact hAll r' (Nat.sub_le k (color r').val)
  obtain ⟨t₁, ht₁, hphEnd⟩ :=
    eventually_acquiring_end hFair hQueueAll (ord.list i).length 0 (t + 1)
      (Nat.zero_add _) hph1 (fun _ _ _ _ => trivial)
  obtain ⟨t₂, ht₂, hact, hcrit⟩ := eventually_enter hFair hphEnd
  exact ⟨t₂, by omega, hact, hcrit⟩
```

#### mutual_exclusion

Clients with a common required resource cannot both occupy their critical regions.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L1181)

```lean
/-- Mutual exclusion: two distinct clients sharing any needed resource can never be in
their critical sections simultaneously. -/
theorem mutual_exclusion {s : State n R} (hReach : Reachable ord s)
    {i j : Fin n} {r : R} (hri : r ∈ needs i) (hrj : r ∈ needs j)
    (hi : s.phase i = .critical) (hj : s.phase j = .critical) : i = j :=
  held_exclusive hReach
    (no_premature_enter hReach hi hri).1
    (no_premature_enter hReach hj hrj).1
```

#### step_hasPrefix

Resource managers serve waiting acquisitions in queue order.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkColoring.lean#L1248)

```lean
/-- FIFO no-overtaking step lemma: if `h :: p'` precedes `j` in `mgrQueue r`, then any
single legal step either pops `h` via `recvRel r h` (shrinking the prefix to `p'`) or
leaves the prefix `h :: p'` ahead of `j` completely unchanged (later arrivals append at
the back and cannot overtake `j`). -/
theorem step_hasPrefix {s s' : State n R} {a : Action n R} {r : R}
    {h j : Fin n} {p' : List (Fin n)}
    (hStep : Step ord s a s') (hp : HasPrefix (s.mgrQueue r) (h :: p') j) :
    (a = .recvRel r h ∧ HasPrefix (s'.mgrQueue r) p' j) ∨
    HasPrefix (s'.mgrQueue r) (h :: p') j := by
  rcases hStep with ⟨hEn, rfl⟩
  rcases hp with ⟨suf, hq⟩
  cases a with
  | recvReq r' x =>
    by_cases hr : r' = r
    · subst hr
      right
      refine ⟨suf ++ [x], ?_⟩
      simp [applyAction, hq, List.append_assoc]
    · right
      refine ⟨suf, ?_⟩
      simp [applyAction, Ne.symm hr, hq]
  | recvRel r' x =>
    by_cases hr : r' = r
    · subst hr
      have hx : x = h := by
        have hhd := hEn.2.1
        rw [hq] at hhd
        simp at hhd
        exact hhd.symm
      subst hx
      left
      refine ⟨rfl, suf, ?_⟩
      simp [applyAction, hq]
    · right
      refine ⟨suf, ?_⟩
      simp [applyAction, Ne.symm hr, hq]
  | sendReq i r' | recvGrant i r' =>
    refine Or.inr ⟨suf, ?_⟩
    simp only [applyAction]
    split <;> exact hq
  | invoke _ | sendGrant _ _ | enter _ | exit _ | sendRel _ _
  | sendAck _ _ | recvAck _ _ | complete _ | idle =>
    exact Or.inr ⟨suf, hq⟩
```

#### lamport_mutex_eventually_enters

Proves under weak fairness that every process entering the trying region eventually enters the critical section.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L2731)

```lean
/-- **Lamport Mutual Exclusion Lockout-Freedom (Liveness, Lamport 1978; Lynch §20.1.4)**:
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

#### lamport_mutex_message_accounting

Adds the messages still queued for sending and the acknowledgments still owed for unreceived requests to the observed wire sends. The resulting total allocates two peer broadcasts per attempt and one per exit.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1647)

```lean
/-- Exact message conservation for Lamport mutual exclusion:
    `sentMsgs + outboxTotal + reqInFlight = (n - 1) * (2 * numEntries + numExits)`. -/
theorem lamport_mutex_message_accounting {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) (k : Nat) :
    sentMsgs r k + outboxTotal (r.stateAt k) + reqInFlight (r.stateAt k) =
      (n - 1) * (2 * numEntries r k + numExits r k) := by
  obtain ⟨_, h2, h3⟩ := mutex_message_conservation hExec k
  have hMul : (n - 1) * (2 * numEntries r k + numExits r k) =
      (n - 1) * numEntries r k + (n - 1) * numEntries r k + (n - 1) * numExits r k := by ring
  omega
```

#### lamport_mutex_messages_at_drained_cut

At a cut with every process idle and all outboxes and wires empty, every effective attempt has exited. The prefix has exactly 3(n − 1) wire sends per exit.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1697)

```lean
/-- Exact `3 * (n - 1)` sent-message cost per completed critical-section exit at a drained cut. -/
theorem lamport_mutex_messages_at_drained_cut {n : Nat} {r : Path (MutexConfig n) (MutexAct n)}
    (hExec : r.IsExecution (network n)) {k : Nat} (hDr : IsDrained (r.stateAt k)) :
    sentMsgs r k = 3 * (n - 1) * numExits r k := by
  have hCons := lamport_mutex_message_accounting hExec k
  have hEq := lamport_mutex_drained_entries_eq_exits hExec hDr
  have hOut := outboxTotal_eq_zero_of_drained hDr
  have hReq := reqInFlight_eq_zero_of_drained hDr
  have hMul : 3 * (n - 1) * numExits r k = (n - 1) * (2 * numExits r k + numExits r k) := by ring
  rw [hEq] at hCons
  omega
```

#### lamport_mutex_messages_bound

Every prefix has at most 3(n − 1) wire sends per effective idle-to-trying invocation in that prefix. A request can be sent before any process enters.

[Lean source](../DistributedAlgorithms/IOA/AsyncLamportMutex.lean#L1633)

```lean
/-- **Lamport Mutual Exclusion Message Complexity Bound (Lamport 1978; Lynch §20.1.4)**:
Across any `k`-step prefix of any execution of `LamportMutex.network n`, the total number of
sent messages is at most `3 * (n - 1) * numEntries r k`, charged to effective attempts. -/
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
/-- **Lamport Mutual Exclusion Safety Theorem (Lamport 1978; Lynch §20.1.4)**:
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

#### cm_fork_conservation

On every conflict edge {u, v}, both the fork token and the request token have exact total count 1 across endpoints and FIFO channels.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L866)

```lean
/-- **Chandy–Misra (1984) Fork & Request Token Conservation (Lynch §20.2.4)**:
    On every conflict edge `{u, v}`, the total count of forks (and separately of
    request tokens) held at endpoints or in transit on the channels equals `1`. -/
theorem cm_fork_conservation {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    ((if s.holdsFork u v then 1 else 0) + (if s.holdsFork v u then 1 else 0) +
      countMsg .fork (s.chan u v) + countMsg .fork (s.chan v u) = 1) ∧
    ((if s.holdsReq u v then 1 else 0) + (if s.holdsReq v u then 1 else 0) +
      countMsg .req (s.chan u v) + countMsg .req (s.chan v u) = 1) :=
  ⟨(cmInv_reach hReach).fork_sum u v hAdj, (cmInv_reach hReach).req_sum u v hAdj⟩
```

#### cm_liveness

Under weak fairness, any minimal forever-hungry source in the acyclic precedence tournament eventually collects all incident forks cleanly and enters eating.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L960)

```lean
/-- **Chandy–Misra (1984) Starvation-Freedom / Liveness (Lynch §20.2.4)**:
    In every weakly fair execution `r`, every hungry philosopher eventually enters `.eating`. -/
theorem cm_liveness {n : Nat} (G : ConflictGraph n) (r : CMFairRun G)
    (i0 : Fin n) (k0 : Nat) (hHung0 : (r.state k0).status i0 = .hungry) :
    ∃ K ≥ k0, (r.state K).status i0 = .eating := by
  classical
  -- Helper 1: Any eating philosopher eventually exits to `.thinking`.
  have hEatExits : ∀ (u : Fin n) (k : Nat), (r.state k).status u = .eating →
      ∃ k1 > k, (r.state k1).status u = .thinking := by
    intro u k hEk
    by_contra hNo
    push Not at hNo
    have hStayE : ∀ m ≥ k, (r.state m).status u = .eating := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hEk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hEk
        · have hEm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterHungry x hTh =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | sendReq _ _ _ _ _ _ => exact hEm
          | sendFork _ _ _ _ _ _ _ => exact hEm
          | recvFork _ _ _ _ _ => exact hEm
          | recvReq _ _ _ _ _ => exact hEm
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | exitEating x _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitEating u k hStayE
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitEating _ =>
      exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Helper 2: Any `.fork` message at head of `chan a b` is eventually delivered (`holdsFork b a = true ∧ forkClean b a = true`).
  have hForkDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countMsg .fork ((r.state k).chan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsFork b a = true ∧ (r.state k1).forkClean b a = true := by
    intro a b k hAdj hIn
    have hHeadOfPos : ∀ m, countMsg .fork ((r.state m).chan a b) > 0 →
        ∃ rest, (r.state m).chan a b = .fork :: rest := by
      intro m hPos
      rcases (cmInv_reach (cmFairRun_reach r m)).chan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countMsg] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countMsg] at hPos
      · exact ⟨[.req], h3⟩
    have hExRF : ∃ m ≥ k, r.act m = .recvFork a b := by
      by_contra hNoRF
      have hStayIn : ∀ m ≥ k, ∃ rest, (r.state m).chan a b = .fork :: rest := by
        intro m hm
        apply hHeadOfPos
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPosM := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨rest0, hHead0⟩ := hHeadOfPos m' hPosM
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterHungry _ _ => exact hPosM
            | sendReq x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_ne (show CMMsg.fork ≠ CMMsg.req by decide), hPosM]
              · simp [h1, hPosM]
            | sendFork x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_self]
              · simp [h1, hPosM]
            | recvFork x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRF
              · dsimp only; simp [h1, hPosM]
            | recvReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hHead0] at hC; cases hC
              · dsimp only; simp [h1, hPosM]
            | enterEating _ _ _ => exact hPosM
            | exitEating _ _ => exact hPosM
      exact hNoRF (r.fair_recvFork a b k hAdj hStayIn)
    obtain ⟨m, hmGe, hActM⟩ := hExRF
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvFork => exact ⟨m + 1, by omega, by rw [hS1]; simp, by rw [hS1]; simp⟩
  -- Helper 3: Once `u` stays `.hungry` forever from `k0'` and holds fork `(u, v)` CLEAN at `k1 ≥ k0'`,
  -- `u` holds fork `(u, v)` CLEAN forever after `k1`!
  have hCleanPersist : ∀ (u v : Fin n) (k0' k1 : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).status u = .hungry) →
      k0' ≤ k1 →
      (r.state k1).holdsFork u v = true → (r.state k1).forkClean u v = true →
      ∀ m ≥ k1, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k1 hAdj hHungU hk1 hF1 hC1 m hm
    induction m with
    | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hF1, hC1⟩
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact ⟨hF1, hC1⟩
      · obtain ⟨hFm, hCm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
        have hHu := hHungU m' (le_trans hk1 (Nat.lt_succ_iff.mp hLt))
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | enterHungry _ _ => exact ⟨hFm, hCm⟩
        | sendReq _ _ _ _ _ _ => exact ⟨hFm, hCm⟩
        | sendFork x y _ _ _ hDirty _ =>
          by_cases h1 : u = x ∧ v = y
          · rcases h1 with ⟨rfl, rfl⟩; rw [hCm] at hDirty; cases hDirty
          · dsimp only; simp [h1, hFm, hCm]
        | recvFork x y _ _ _ =>
          dsimp only
          by_cases h1 : u = y ∧ v = x
          · simp [h1]
          · simp [h1, hFm, hCm]
        | recvReq _ _ _ _ _ => exact ⟨hFm, hCm⟩
        | enterEating _ _ _ => exact ⟨hFm, hCm⟩
        | exitEating x hEat =>
          by_cases hx : u = x
          · subst hx; rw [hHu] at hEat; cases hEat
          · dsimp only; simp [hx, hFm, hCm]
  -- Helper 4 (Core Chandy–Misra Lemma): If `u` stays `.hungry` forever from `k0'`, `G.adj u v = true`,
  -- and `cmPrec G (r.state k) u v` holds at some `k ≥ k0'`, then `u` eventually holds fork `(u, v)` CLEAN forever!
  have hCleanOncePrec : ∀ (u v : Fin n) (k0' k : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).status u = .hungry) →
      k0' ≤ k → cmPrec G (r.state k) u v →
      ∃ K ≥ k, ∀ m ≥ K, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k hAdj hHungU hk hPrec
    have hne := adj_ne G hAdj
    have hAdj' := G.symm u v ▸ hAdj
    rcases hPrec.2 with ⟨hFu, hCu⟩ | hWvu | ⟨hFv, hDv, _⟩
    · rcases hCu with hEu | hCleanU
      · rw [hHungU k hk] at hEu; cases hEu
      · exact ⟨k, le_rfl, hCleanPersist u v k0' k hAdj hHungU hk hFu hCleanU⟩
    · obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u k hAdj' hWvu
      exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
    · -- `v` holds the fork DIRTY at step `k`!
      -- Either `v` eventually sends the fork to `u` (at which point `hForkDeliver` finishes!),
      -- OR `v` holds the fork DIRTY forever from `k` onward — which we refute via `req` delivery + `sendFork` fairness!
      by_cases hEverSent : ∃ m ≥ k, countMsg .fork ((r.state m).chan v u) > 0
      · obtain ⟨m, hmGe, hWm⟩ := hEverSent
        obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u m hAdj' hWm
        exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
      · push Not at hEverSent
        exfalso
        -- Since `v` never puts the fork on `chan v u`, `v` holds the fork DIRTY forever from `k` onward!
        have hVHoldDirty : ∀ m ≥ k, (r.state m).holdsFork v u = true ∧ (r.state m).forkClean v u = false := by
          intro m hm
          induction m with
          | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hFv, hDv⟩
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact ⟨hFv, hDv⟩
            · obtain ⟨hFm, hDm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | enterHungry _ _ => exact ⟨hFm, hDm⟩
              | sendReq _ _ _ _ _ _ => exact ⟨hFm, hDm⟩
              | sendFork x y _ _ _ _ _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩
                  have hW1 : countMsg .fork ((r.state (m' + 1)).chan v u) > 0 := by
                    rw [hS1]; simp [countMsg_append_self]
                  exact absurd hW1 (by have := hEverSent (m' + 1) (by omega); omega)
                · dsimp only; simp [h1, hFm, hDm]
              | recvFork x y _ _ hC =>
                by_cases h1 : v = y ∧ u = x
                · rcases h1 with ⟨rfl, rfl⟩
                  have hSum := (cmInv_reach (cmFairRun_reach r m')).fork_sum u v hAdj
                  rw [hC, countMsg_cons_self] at hSum; simp [hFm] at hSum; omega
                · dsimp only; simp [h1, hFm, hDm]
              | recvReq _ _ _ _ _ => exact ⟨hFm, hDm⟩
              | enterEating _ _ _ => exact ⟨hFm, hDm⟩
              | exitEating x _ =>
                dsimp only
                by_cases hx : v = x
                · subst hx; simp [hFm]
                · simp [hx, hFm, hDm]
        -- Also `u` does NOT hold the fork for any `m ≥ k`, and `chan u v` has no `.fork`!
        have hUNoFork : ∀ m ≥ k, (r.state m).holdsFork u v = false ∧ countMsg .fork ((r.state m).chan u v) = 0 := by
          intro m hm
          have hSum := (cmInv_reach (cmFairRun_reach r m)).fork_sum u v hAdj
          have hFm := (hVHoldDirty m hm).1
          simp [hFm] at hSum
          exact ⟨by cases h : (r.state m).holdsFork u v <;> simp [h] at hSum ⊢; omega, by omega⟩
        -- Step A: `holdsReq v u = true` must hold at some `kR ≥ k`!
        have hReqAtV : ∃ kR ≥ k, (r.state kR).holdsReq v u = true := by
          -- Sub-helper: if `countMsg .req (chan a b) > 0` at `m0 ≥ k` and `chan a b` has no `.fork`, `recvReq a b` fires!
          have hDeliverReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ k →
              (∀ m ≥ m0, countMsg .fork ((r.state m).chan a b) = 0) →
              countMsg .req ((r.state m0).chan a b) > 0 →
              ∃ m1 > m0, (r.state m1).holdsReq b a = true := by
            intro a b m0 hAab hm0 hNoFChan hReqPos
            have hHeadReq : ∀ m ≥ m0, countMsg .req ((r.state m).chan a b) > 0 →
                ∃ rest, (r.state m).chan a b = .req :: rest := by
              intro m hm hPos
              rcases (cmInv_reach (cmFairRun_reach r m)).chan_shape a b hAab with h0 | h1 | h2 | h3
              · rw [h0] at hPos; simp [countMsg] at hPos
              · rw [h1] at hPos; simp [countMsg] at hPos
              · exact ⟨[], h2⟩
              · have hZ := hNoFChan m hm; rw [h3] at hZ; simp [countMsg] at hZ
            have hExRR : ∃ m ≥ m0, r.act m = .recvReq a b := by
              by_contra hNoRR
              have hStayR : ∀ m ≥ m0, ∃ rest, (r.state m).chan a b = .req :: rest := by
                intro m hm
                apply hHeadReq m hm
                induction m with
                | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hReqPos
                | succ m' ihm =>
                  rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                  · exact hReqPos
                  · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
                    obtain ⟨rest0, hH0⟩ := hHeadReq m' (Nat.lt_succ_iff.mp hLt) hPm
                    have hSm := r.step m'
                    generalize hActM : r.act m' = aM at hSm
                    generalize hS1 : r.state (m' + 1) = s1 at hSm
                    cases hSm with
                    | enterHungry _ _ => exact hPm
                    | sendReq x y _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_self]
                      · simp [h1, hPm]
                    | sendFork x y _ _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [countMsg_append_ne (show CMMsg.req ≠ CMMsg.fork by decide), hPm]
                      · simp [h1, hPm]
                    | recvFork x y _ _ hC =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                      · dsimp only; simp [h1, hPm]
                    | recvReq x y _ _ _ =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRR
                      · dsimp only; simp [h1, hPm]
                    | enterEating _ _ _ => exact hPm
                    | exitEating _ _ => exact hPm
              exact hNoRR (r.fair_recvReq a b m0 hAab hStayR)
            obtain ⟨m, hmGe, hActM⟩ := hExRR
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | recvReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
          -- Sub-helper: from `holdsReq u v = true` at `m0 ≥ k`, `u` sends `req` and `v` receives it!
          have hFromReqAtU : ∀ m0 ≥ k, (r.state m0).holdsReq u v = true →
              ∃ kR ≥ k, (r.state kR).holdsReq v u = true := by
            intro m0 hm0 hRU0
            have hExSR : ∃ m ≥ m0, r.act m = .sendReq u v := by
              by_contra hNoSR
              have hStayU : ∀ m ≥ m0, (r.state m).status u = .hungry ∧
                  (r.state m).holdsFork u v = false ∧ (r.state m).holdsReq u v = true := by
                intro m hm
                refine ⟨hHungU m (by omega), (hUNoFork m (by omega)).1, ?_⟩
                induction m with
                | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hRU0
                | succ m' ihm =>
                  rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                  · exact hRU0
                  · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
                    have hSm := r.step m'
                    generalize hActM : r.act m' = aM at hSm
                    generalize hS1 : r.state (m' + 1) = s1 at hSm
                    cases hSm with
                    | enterHungry _ _ => exact hRm
                    | sendReq x y _ _ _ _ =>
                      by_cases h1 : u = x ∧ v = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoSR
                      · dsimp only; simp [h1, hRm]
                    | sendFork _ _ _ _ _ _ _ => exact hRm
                    | recvFork _ _ _ _ _ => exact hRm
                    | recvReq x y _ _ _ =>
                      dsimp only
                      by_cases h1 : u = y ∧ v = x
                      · simp [h1]
                      · simp [h1, hRm]
                    | enterEating _ _ _ => exact hRm
                    | exitEating _ _ => exact hRm
              exact hNoSR (r.fair_sendReq u v m0 hAdj hStayU)
            obtain ⟨m, hmGe, hActM⟩ := hExSR
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | sendReq =>
              have hPos1 : countMsg .req ((r.state (m + 1)).chan u v) > 0 := by
                rw [hS1]; simp [countMsg_append_self]
              obtain ⟨kR, hkRGt, hRV⟩ := hDeliverReq u v (m + 1) hAdj (by omega)
                (fun j hj => (hUNoFork j (by omega)).2) hPos1
              exact ⟨kR, by omega, hRV⟩
          have hRSumK := (cmInv_reach (cmFairRun_reach r k)).req_sum u v hAdj
          by_cases hRVk : (r.state k).holdsReq v u = true
          · exact ⟨k, le_rfl, hRVk⟩
          · by_cases hRUk : (r.state k).holdsReq u v = true
            · exact hFromReqAtU k le_rfl hRUk
            · by_cases hCuv : countMsg .req ((r.state k).chan u v) > 0
              · obtain ⟨kR, hkRGt, hRV⟩ := hDeliverReq u v k hAdj le_rfl
                  (fun j hj => (hUNoFork j hj).2) hCuv
                exact ⟨kR, by omega, hRV⟩
              · have hCvu : countMsg .req ((r.state k).chan v u) > 0 := by
                  simp [hRVk, hRUk] at hRSumK; omega
                obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverReq v u k hAdj' le_rfl
                  (fun j hj => by have := hEverSent j hj; omega) hCvu
                exact hFromReqAtU m1 (by omega) hRU1
        obtain ⟨kR, hkRGe, hRVkR⟩ := hReqAtV
        -- Since `v` holds the fork forever, `v` CANNOT `sendReq v u`, so `holdsReq v u = true` persists forever from `kR`!
        have hReqAtVAll : ∀ m ≥ kR, (r.state m).holdsReq v u = true := by
          intro m hm
          induction m with
          | zero => have : kR = 0 := Nat.le_zero.mp hm; subst this; exact hRVkR
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hRVkR
            · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
              have hFm := (hVHoldDirty m' (by omega)).1
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | enterHungry _ _ => exact hRm
              | sendReq x y _ _ hNoFx _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩; rw [hFm] at hNoFx; cases hNoFx
                · dsimp only; simp [h1, hRm]
              | sendFork _ _ _ _ _ _ _ => exact hRm
              | recvFork _ _ _ _ _ => exact hRm
              | recvReq x y _ _ _ =>
                dsimp only
                by_cases h1 : v = y ∧ u = x
                · simp [h1]
                · simp [h1, hRm]
              | enterEating _ _ _ => exact hRm
              | exitEating _ _ => exact hRm
        -- If `v` is eating at `kR`, it exits at some `kNE ≥ kR`; from `kNE` onward, `v` can NEVER enter `.eating`!
        have hNotEatFrom : ∃ kNE ≥ kR, ∀ m ≥ kNE, (r.state m).status v ≠ .eating := by
          have hNotEatPersist : ∀ m0 ≥ kR, (r.state m0).status v ≠ .eating →
              ∀ m ≥ m0, (r.state m).status v ≠ .eating := by
            intro m0 hm0 hNE0 m hm
            induction m with
            | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hNE0
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hNE0
              · have hNEm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterHungry x _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | sendReq _ _ _ _ _ _ => exact hNEm
                | sendFork _ _ _ _ _ _ _ => exact hNEm
                | recvFork _ _ _ _ _ => exact hNEm
                | recvReq _ _ _ _ _ => exact hNEm
                | enterEating x _ hAllFx =>
                  by_cases hx : v = x
                  · subst hx
                    have hNoDR := (hAllFx u hAdj').2
                    exact absurd ⟨(hVHoldDirty m' (by omega)).2, hReqAtVAll m' (by omega)⟩ hNoDR
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | exitEating x _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
          by_cases hEv : (r.state kR).status v = .eating
          · obtain ⟨k1, hk1Gt, hTh1⟩ := hEatExits v kR hEv
            exact ⟨k1, by omega, hNotEatPersist k1 (by omega) (by simp [hTh1])⟩
          · exact ⟨kR, le_rfl, hNotEatPersist kR le_rfl hEv⟩
        obtain ⟨kNE, hkNEGe, hNEAll⟩ := hNotEatFrom
        -- Now `sendFork v u` is continuously enabled from `kNE` onward → contradiction with `hEverSent`!
        have hEnSF : ∀ m ≥ kNE, (r.state m).status v ≠ .eating ∧ (r.state m).holdsFork v u = true ∧
            (r.state m).forkClean v u = false ∧ (r.state m).holdsReq v u = true :=
          fun m hm => ⟨hNEAll m hm, (hVHoldDirty m (by omega)).1, (hVHoldDirty m (by omega)).2, hReqAtVAll m (by omega)⟩
        obtain ⟨m, hmGe, hActM⟩ := r.fair_sendFork v u kNE hAdj' hEnSF
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | sendFork =>
          have hW1 : countMsg .fork ((r.state (m + 1)).chan v u) > 0 := by
            rw [hS1]; simp [countMsg_append_self]
          have hZ := hEverSent (m + 1) (by omega)
          omega
  -- Now prove `cm_liveness` by contradiction using the set `S` of forever-hungry philosophers!
  by_contra hNever0
  push Not at hNever0
  have hHung0All : ∀ m ≥ k0, (r.state m).status i0 = .hungry := by
    intro m hm
    induction m with
    | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hHung0
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact hHung0
      · have hHm := ihm (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | enterHungry x hTh =>
          by_cases hx : i0 = x
          · subst hx; rw [hHm] at hTh; cases hTh
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
        | sendReq _ _ _ _ _ _ => exact hHm
        | sendFork _ _ _ _ _ _ _ => exact hHm
        | recvFork _ _ _ _ _ => exact hHm
        | recvReq _ _ _ _ _ => exact hHm
        | enterEating x _ _ =>
          by_cases hx : i0 = x
          · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNever0 (m' + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
        | exitEating x hEat =>
          by_cases hx : i0 = x
          · subst hx; rw [hHm] at hEat; cases hEat
          · dsimp only; rw [Function.update_of_ne hx]; exact hHm
  let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => ∃ ku, ∀ m ≥ ku, (r.state m).status u = .hungry)
  have hi0S : i0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨k0, hHung0All⟩⟩
  -- Pick a uniform stabilization time `K0` after which EVERY `u ∈ S` is permanently `.hungry`!
  let fK : Fin n → Nat := fun u =>
    if h : ∃ ku, ∀ m ≥ ku, (r.state m).status u = .hungry then Classical.choose h else 0
  let K0 := Finset.univ.sup fK
  have hSAllHung : ∀ u ∈ S, ∀ m ≥ K0, (r.state m).status u = .hungry := by
    intro u huS m hm
    have hEx := (Finset.mem_filter.mp huS).2
    have hSpec := Classical.choose_spec hEx
    have hLe : Classical.choose hEx ≤ K0 := by
      have h1 : fK u ≤ K0 := Finset.le_sup (f := fK) (Finset.mem_univ u)
      have hEq : fK u = Classical.choose hEx := by simp [fK, hEx]
      omega
    exact hSpec m (le_trans hLe hm)
  -- Pick a source `uStar ∈ S` of the acyclic precedence graph `cmPrec G (r.state K0)` restricted to `S`!
  obtain ⟨uStar, huStarS, huStarMin⟩ := exists_source_of_acyclic
    (cmInv_reach (cmFairRun_reach r K0)).prec_acyclic S ⟨i0, hi0S⟩
  -- Every neighbor `v` of `uStar` eventually gives `uStar` the fork (either CLEAN forever, or DIRTY with `holdsReq = false` forever)!
  have hGoodEdge : ∀ v : Fin n, G.adj uStar v = true →
      ∃ Kv ≥ K0, ∀ m ≥ Kv,
        (r.state m).holdsFork uStar v = true ∧
        ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
    intro v hAdj
    by_cases hvS : v ∈ S
    · -- `v ∈ S`: since `uStar` is a source in `S` at `K0`, `¬ cmPrec G (r.state K0) v uStar`, so `cmPrec G (r.state K0) uStar v`!
      have hPrec : cmPrec G (r.state K0) uStar v := by
        rcases cmPrec_total (cmInv_reach (cmFairRun_reach r K0)) hAdj with h1 | h2
        · exact h1
        · exact absurd h2 (huStarMin v hvS)
      obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 K0 hAdj (hSAllHung uStar huStarS) le_rfl hPrec
      refine ⟨Kv, hKvGe, fun m hm => ⟨(hCleanAll m hm).1, ?_⟩⟩
      intro ⟨hDirty, _⟩
      rw [(hCleanAll m hm).2] at hDirty; cases hDirty
    · -- `v ∉ S`: `v` does NOT stay `.hungry` forever, and cannot stay `.eating` forever, so `v` visits `.thinking` at some `m1 ≥ K0`!
      have hNotHungFor : ¬ ∃ kv, ∀ m ≥ kv, (r.state m).status v = .hungry := by
        intro h; exact hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hVisitThink : ∀ k, ∃ m ≥ k, (r.state m).status v = .thinking := by
        intro k
        have hNotAllH : ∃ m ≥ k, (r.state m).status v ≠ .hungry := by
          by_contra hAll
          push Not at hAll
          exact hNotHungFor ⟨k, hAll⟩
        obtain ⟨m, hmGe, hNH⟩ := hNotAllH
        cases hSt : (r.state m).status v with
        | thinking => exact ⟨m, hmGe, hSt⟩
        | hungry => exact absurd hSt hNH
        | eating =>
          obtain ⟨m1, hm1Gt, hTh1⟩ := hEatExits v m hSt
          exact ⟨m1, by omega, hTh1⟩
      -- If at ANY `m ≥ K0`, `cmPrec G (r.state m) uStar v` holds, `hCleanOncePrec` finishes immediately!
      by_cases hEverPrec : ∃ m ≥ K0, cmPrec G (r.state m) uStar v
      · obtain ⟨m, hmGe, hPm⟩ := hEverPrec
        obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 m hAdj (hSAllHung uStar huStarS) hmGe hPm
        refine ⟨Kv, le_trans hmGe hKvGe, fun j hj => ⟨(hCleanAll j hj).1, ?_⟩⟩
        intro ⟨hDirty, _⟩
        rw [(hCleanAll j hj).2] at hDirty; cases hDirty
      · -- Otherwise, for EVERY `m ≥ K0`, `¬ cmPrec G (r.state m) uStar v`!
        -- At any step `m1 ≥ K0` where `v` is `.thinking`, `v` CANNOT hold the fork clean, CANNOT have fork in transit to `v`,
        -- and CANNOT hold the fork dirty (since that would give `cmPrec uStar v`!).
        -- Hence `uStar` holds the fork DIRTY at `m1`, and if `uStar` EVER has `holdsReq uStar v = true` at any `m2 ≥ m1`,
        -- then `sendFork uStar v` is enabled (or `uStar` sends it) → `v` receives it → `v` visits `.thinking` again → `cmPrec uStar v`!
        push Not at hEverPrec
        obtain ⟨m1, hm1Ge, hTh1⟩ := hVisitThink K0
        have hHoldDirtyNoReq : ∀ m ≥ m1, (r.state m).holdsFork uStar v = true ∧
            ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
          -- First show: at `m1`, `uStar` holds the fork dirty!
          have hF1 : (r.state m1).holdsFork uStar v = true := by
            have hInv1 := cmInv_reach (cmFairRun_reach r m1)
            rcases cmPrec_total hInv1 hAdj with h1 | h2
            · exact absurd h1 (hEverPrec m1 hm1Ge)
            · rcases h2.2 with ⟨hFv, hCv⟩ | hWuv | ⟨hFu, _, _⟩
              · rcases hCv with hEv | hCleanV
                · rw [hTh1] at hEv; cases hEv
                · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFv, hCleanV⟩))
              · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuv))
              · exact hFu
          -- Could `uStar` EVER send the fork to `v` at some `m ≥ m1`?
          -- If so, `v` gets the fork; then `v` later visits `.thinking` at `m2 > m`, where `v` either holds it dirty (`cmPrec uStar v`!) or `uStar` got it clean (`cmPrec uStar v`!) — contradiction!
          have hNeverSentUV : ∀ m ≥ m1, (r.state m).holdsFork uStar v = true := by
            intro m hm
            induction m with
            | zero => have : m1 = 0 := Nat.le_zero.mp hm; subst this; exact hF1
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hF1
              · have hFm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterHungry _ _ => exact hFm
                | sendReq _ _ _ _ _ _ => exact hFm
                | sendFork x y _ _ _ _ _ =>
                  by_cases h1 : uStar = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countMsg .fork ((r.state (m' + 1)).chan uStar v) > 0 := by
                      rw [hS1]; simp [countMsg_append_self]
                    obtain ⟨kD, hkDGt, hFvD, _⟩ := hForkDeliver uStar v (m' + 1) hAdj hW1
                    -- After `kD`, `v` eventually visits `.thinking` at some `kT ≥ kD`!
                    obtain ⟨kT, hkTGe, hThT⟩ := hVisitThink kD
                    have hInvT := cmInv_reach (cmFairRun_reach r kT)
                    -- At `kT`, `v` is `.thinking`, so `v` cannot hold clean fork or have fork in transit to `v`.
                    -- And `uStar` cannot hold fork dirty unless `uStar` got it back (which makes it CLEAN!).
                    -- Wait: `uStar` stays `.hungry` forever from `K0`, so after `kD` (where `uStar` did NOT hold fork),
                    -- the ONLY way `uStar` can get the fork back is via `recvFork v uStar`, which makes `forkClean uStar v = true` (`cmPrec uStar v`)!
                    have hNoU : (r.state kD).holdsFork uStar v = false := by
                      have hSum := (cmInv_reach (cmFairRun_reach r kD)).fork_sum uStar v hAdj
                      simp [hFvD] at hSum
                      cases h : (r.state kD).holdsFork uStar v <;> simp [h] at hSum ⊢; omega
                    have hCleanIfHeld : ∀ j ≥ kD, (r.state j).holdsFork uStar v = true → (r.state j).forkClean uStar v = true := by
                      intro j hj
                      induction j with
                      | zero => have : kD = 0 := Nat.le_zero.mp hj; subst this; rw [hNoU]; intro h; cases h
                      | succ j' ihj =>
                        rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                        · rw [hNoU]; intro h; cases h
                        · intro hFj1
                          have hSj := r.step j'
                          generalize hActJ : r.act j' = aJ at hSj
                          generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                          cases hSj with
                          | enterHungry _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | sendReq _ _ _ _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | sendFork x' y' _ _ _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = x' ∧ v = y'
                            · simp [h2] at hFj1
                            · simp [h2] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | recvFork x' y' _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = y' ∧ v = x'
                            · simp [h2]
                            · simp [h2] at hFj1 ⊢; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | recvReq _ _ _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | enterEating _ _ _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | exitEating x' hEat' =>
                            rw [hSJ1] at hFj1
                            by_cases hx' : uStar = x'
                            · subst hx'; rw [hSAllHung uStar huStarS j' (by omega)] at hEat'; cases hEat'
                            · dsimp only at hFj1 ⊢; simp [hx']; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                    rcases cmPrec_total hInvT hAdj with h1 | h2
                    · exact absurd h1 (hEverPrec kT (by omega))
                    · rcases h2.2 with ⟨hFvT, hCvT⟩ | hWuvT | ⟨hFuT, hDuT, _⟩
                      · rcases hCvT with hEvT | hCleanVT
                        · rw [hThT] at hEvT; cases hEvT
                        · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFvT, hCleanVT⟩))
                      · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuvT))
                      · have hCT := hCleanIfHeld kT hkTGe hFuT
                        rw [hCT] at hDuT; cases hDuT
                  · dsimp only; simp [h1, hFm]
                | recvFork x y _ _ _ =>
                  dsimp only
                  by_cases h1 : uStar = y ∧ v = x
                  · simp [h1]
                  · simp [h1, hFm]
                | recvReq _ _ _ _ _ => exact hFm
                | enterEating _ _ _ => exact hFm
                | exitEating _ _ => exact hFm
          -- Now: could `(r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true` hold at any `m ≥ m1`?
          -- If so, since `uStar` never sends the fork, `holdsReq uStar v = true` and `forkClean uStar v = false` persist forever,
          -- so `fair_sendFork uStar v` fires, contradicting `hNeverSentUV`!
          intro m hm
          refine ⟨hNeverSentUV m hm, ?_⟩
          intro ⟨hDm, hRm⟩
          have hStayDR : ∀ j ≥ m, (r.state j).status uStar ≠ .eating ∧ (r.state j).holdsFork uStar v = true ∧
              (r.state j).forkClean uStar v = false ∧ (r.state j).holdsReq uStar v = true := by
            intro j hj
            refine ⟨by rw [hSAllHung uStar huStarS j (by omega)]; decide, hNeverSentUV j (le_trans hm hj), ?_, ?_⟩
            · have hNotC : (r.state j).forkClean uStar v ≠ true := fun hC =>
                hEverPrec j (by omega) ⟨hAdj, Or.inl ⟨hNeverSentUV j (le_trans hm hj), Or.inr hC⟩⟩
              exact Bool.eq_false_iff.mpr hNotC
            · induction j with
              | zero => have : m = 0 := Nat.le_zero.mp hj; subst this; exact hRm
              | succ j' ihj =>
                rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                · exact hRm
                · have hRj := ihj (Nat.lt_succ_iff.mp hLtJ)
                  have hFj := hNeverSentUV j' (by omega)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | enterHungry _ _ => exact hRj
                  | sendReq x' y' _ _ hNoFx _ =>
                    by_cases h1 : uStar = x' ∧ v = y'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hFj] at hNoFx; cases hNoFx
                    · dsimp only; simp [h1, hRj]
                  | sendFork _ _ _ _ _ _ _ => exact hRj
                  | recvFork _ _ _ _ _ => exact hRj
                  | recvReq x' y' _ _ _ =>
                    dsimp only
                    by_cases h1 : uStar = y' ∧ v = x'
                    · simp [h1]
                    · simp [h1, hRj]
                  | enterEating _ _ _ => exact hRj
                  | exitEating _ _ => exact hRj
          obtain ⟨j, hjGe, hActJ⟩ := r.fair_sendFork uStar v m hAdj hStayDR
          have hSj := r.step j
          generalize hSJ1 : r.state (j + 1) = sJ1 at hSj
          rw [hActJ] at hSj
          cases hSj with
          | sendFork =>
            have hF0 : (r.state (j + 1)).holdsFork uStar v = false := by rw [hSJ1]; simp
            have hF1' := hNeverSentUV (j + 1) (by omega)
            rw [hF0] at hF1'; cases hF1'
        exact ⟨m1, hm1Ge, hHoldDirtyNoReq⟩
  -- Take the uniform maximum `Kmax` across all neighbors `v` of `uStar`!
  let fKv : Fin n → Nat := fun v =>
    if h : G.adj uStar v = true then Classical.choose (hGoodEdge v h) else K0
  let Kmax := max K0 (Finset.univ.sup fKv)
  have hEnEat : ∀ m ≥ Kmax, (r.state m).status uStar = .hungry ∧
      ∀ v : Fin n, G.adj uStar v = true →
        (r.state m).holdsFork uStar v = true ∧ ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsReq uStar v = true) := by
    intro m hm
    refine ⟨hSAllHung uStar huStarS m (le_trans (le_max_left _ _) hm), fun v hAdj => ?_⟩
    have hSpec := Classical.choose_spec (hGoodEdge v hAdj)
    have hLe : Classical.choose (hGoodEdge v hAdj) ≤ Kmax := by
      have h1 : fKv v ≤ Finset.univ.sup fKv := Finset.le_sup (f := fKv) (Finset.mem_univ v)
      have hEq : fKv v = Classical.choose (hGoodEdge v hAdj) := by simp [fKv, hAdj]
      omega
    exact hSpec.2 m (le_trans hLe hm)
  obtain ⟨m, hmGe, hActM⟩ := r.fair_enterEating uStar Kmax hEnEat
  have hSm := r.step m
  generalize hS1 : r.state (m + 1) = s1 at hSm
  rw [hActM] at hSm
  cases hSm with
  | enterEating =>
    have hE1 : (r.state (m + 1)).status uStar = .eating := by rw [hS1]; simp [Function.update]
    have hH1 : (r.state (m + 1)).status uStar = .hungry := hSAllHung uStar huStarS (m + 1) (by omega)
    rw [hH1] at hE1; cases hE1
```

#### cm_mutex_safety

Every eating philosopher holds all incident forks, so no two adjacent philosophers in an arbitrary conflict graph G can eat simultaneously.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L877)

```lean
/-- **Chandy–Misra (1984) Mutual Exclusion Safety (Lynch §20.2.4)**:
    In every reachable configuration, no two adjacent philosophers eat simultaneously. -/
theorem cm_mutex_safety {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) {u v : Fin n} (hAdj : G.adj u v = true)
    (hu : s.status u = .eating) (hv : s.status v = .eating) : False := by
  have hInv := cmInv_reach hReach
  have hFu := hInv.eating_holds u hu v hAdj
  have hFv := hInv.eating_holds v hv u (G.symm u v ▸ hAdj)
  have hSum := hInv.fork_sum u v hAdj
  simp [hFu, hFv] at hSum; omega
```

#### cm_precedence_acyclic

The hygienic precedence orientation cmPrec G s starts acyclic and remains strictly acyclic across every step (eat turns a node into a pure source; exit turns it into a pure sink).

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDining.lean#L888)

```lean
/-- **Chandy–Misra (1984) Acyclic Precedence Graph Invariant (Lynch §20.2.4)**:
    In every reachable configuration, the hygienic precedence graph `cmPrec G s`
    has no directed cycle. -/
theorem cm_precedence_acyclic {n : Nat} (G : ConflictGraph n) {s : CMConfig n}
    (hReach : CMReach G s) (u : Fin n) :
    ¬ Relation.TransGen (cmPrec G s) u u :=
  (cmInv_reach hReach).prec_acyclic u
```

#### dp_bottle_conservation

On every conflict edge {u, v}, both the bottle token and bottle-request token are conserved with total count 1.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1172)

```lean
/-- **Chandy–Misra (1984) Bottle & Fork Conservation (Lynch §20.2.5)**:
    On every conflict edge `{u, v}`, both the bottle token and the bottle-request
    token are strictly conserved with total count `1`. -/
theorem dp_bottle_conservation {n : Nat} (G : BottleGraph n) {s : DPConfig n}
    (hReach : DPReach G s) {u v : Fin n} (hAdj : G.adj u v = true) :
    ((if s.holdsBottle u v then 1 else 0) + (if s.holdsBottle v u then 1 else 0) +
      countBottle .bottle (s.bottleChan u v) + countBottle .bottle (s.bottleChan v u) = 1) ∧
    ((if s.holdsBottleReq u v then 1 else 0) + (if s.holdsBottleReq v u then 1 else 0) +
      countBottle .bottleReq (s.bottleChan u v) + countBottle .bottleReq (s.bottleChan v u) = 1) :=
  ⟨(dpInv_reach hReach).bottle_sum u v hAdj, (dpInv_reach hReach).breq_sum u v hAdj⟩
```

#### dp_concurrency_advantage

Explicit 8-step reachable execution on the 4-node path graph 0 — 1 — 2 — 3 where adjacent philosophers 1 and 2 drink simultaneously on explicit disjoint non-empty needs ({0, 1} vs. {2, 3}).

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1205)

```lean
/-- **Chandy–Misra (1984) Concurrency Advantage over Dining Philosophers (Lynch §20.2.5)**:
    On `path4Graph` (`0 — 1 — 2 — 3`), the adjacent philosophers `1` and `2`
    (`path4Graph.adj 1 2 = true`) can **simultaneously** enter `.drinking` in a
    reachable configuration when `1` needs only `{0, 1}` and `2` needs only
    `{2, 3}` (whereas in Dining Philosophers, `cm_mutex_safety` forbids adjacent
    nodes from ever eating simultaneously). -/
theorem dp_concurrency_advantage :
    ∃ s : DPConfig 4,
      DPReach path4Graph s ∧
      path4Graph.adj ⟨1, by omega⟩ ⟨2, by omega⟩ = true ∧
      s.drinkStatus ⟨1, by omega⟩ = .drinking ∧
      s.drinkStatus ⟨2, by omega⟩ = .drinking ∧
      s.needed ⟨1, by omega⟩ ⟨0, by omega⟩ = true ∧
      s.needed ⟨1, by omega⟩ ⟨2, by omega⟩ = false ∧
      s.needed ⟨2, by omega⟩ ⟨3, by omega⟩ = true ∧
      s.needed ⟨2, by omega⟩ ⟨1, by omega⟩ = false := by
  let p0 : Fin 4 := ⟨0, by omega⟩
  let p1 : Fin 4 := ⟨1, by omega⟩
  let p2 : Fin 4 := ⟨2, by omega⟩
  let p3 : Fin 4 := ⟨3, by omega⟩
  let need1 : Fin 4 → Bool := fun v => decide (v = p0)
  let need2 : Fin 4 → Bool := fun v => decide (v = p3)
  let s0 := dpInit path4Graph
  -- Step 1: p1 becomes thirsty needing {p0, p1} (p1 already holds bottle {p0, p1} since 0 < 1!)
  have h1 : DPStep path4Graph s0 (.enterThirsty p1 need1)
      { s0 with
        drinkStatus := Function.update s0.drinkStatus p1 .thirsty
        needed := Function.update s0.needed p1 need1 } :=
    DPStep.enterThirsty s0 p1 need1 rfl rfl (by intro v hv; fin_cases v <;> simp [need1, p0, p1, path4Graph] at hv ⊢)
  let s1 : DPConfig 4 :=
    { s0 with
      drinkStatus := Function.update s0.drinkStatus p1 .thirsty
      needed := Function.update s0.needed p1 need1 }
  -- Step 2: p1 immediately enters drinking!
  have h2 : DPStep path4Graph s1 (.enterDrinking p1)
      { s1 with drinkStatus := Function.update s1.drinkStatus p1 .drinking } :=
    DPStep.enterDrinking s1 p1 (by simp [s1, Function.update]) (by
      intro v hv
      fin_cases v <;> simp [s1, s0, dpInit, need1, p0, p1, path4Graph, Function.update] at hv ⊢)
  let s2 : DPConfig 4 := { s1 with drinkStatus := Function.update s1.drinkStatus p1 .drinking }
  -- Step 3: p2 becomes thirsty needing {p2, p3}
  have h3 : DPStep path4Graph s2 (.enterThirsty p2 need2)
      { s2 with
        drinkStatus := Function.update s2.drinkStatus p2 .thirsty
        needed := Function.update s2.needed p2 need2 } :=
    DPStep.enterThirsty s2 p2 need2 (by simp [s2, s1, s0, dpInit, p1, p2, Function.update]) rfl
      (by intro v hv; fin_cases v <;> simp [need2, p3, p2, path4Graph] at hv ⊢)
  let s3 : DPConfig 4 :=
    { s2 with
      drinkStatus := Function.update s2.drinkStatus p2 .thirsty
      needed := Function.update s2.needed p2 need2 }
  -- Step 4: p2 sends bottleReq to p3
  have h4 : DPStep path4Graph s3 (.sendBottleReq p2 p3)
      { s3 with
        holdsBottleReq := fun a b => if a = p2 ∧ b = p3 then false else s3.holdsBottleReq a b
        bottleChan := fun a b => if a = p2 ∧ b = p3 then s3.bottleChan a b ++ [.bottleReq] else s3.bottleChan a b } :=
    DPStep.sendBottleReq s3 p2 p3 (by decide)
      (by simp [s3, Function.update])
      (by simp [s3, need2, p3, Function.update])
      (by simp [s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
      (by simp [s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
  let s4 : DPConfig 4 :=
    { s3 with
      holdsBottleReq := fun a b => if a = p2 ∧ b = p3 then false else s3.holdsBottleReq a b
      bottleChan := fun a b => if a = p2 ∧ b = p3 then s3.bottleChan a b ++ [.bottleReq] else s3.bottleChan a b }
  -- Step 5: p3 receives bottleReq from p2
  have h5 : DPStep path4Graph s4 (.recvBottleReq p2 p3)
      { s4 with
        holdsBottleReq := fun a b => if a = p3 ∧ b = p2 then true else s4.holdsBottleReq a b
        bottleChan := fun a b => if a = p2 ∧ b = p3 then [] else s4.bottleChan a b } :=
    DPStep.recvBottleReq s4 p2 p3 [] (by decide) (by simp [s4, s3, s2, s1, s0, dpInit])
  let s5 : DPConfig 4 :=
    { s4 with
      holdsBottleReq := fun a b => if a = p3 ∧ b = p2 then true else s4.holdsBottleReq a b
      bottleChan := fun a b => if a = p2 ∧ b = p3 then [] else s4.bottleChan a b }
  -- Step 6: p3 sends bottle {p2, p3} to p2 (p3 does not need it!)
  have h6 : DPStep path4Graph s5 (.sendBottle p3 p2)
      { s5 with
        holdsBottle := fun a b => if a = p3 ∧ b = p2 then false else s5.holdsBottle a b
        bottleChan := fun a b => if a = p3 ∧ b = p2 then s5.bottleChan a b ++ [.bottle] else s5.bottleChan a b } :=
    DPStep.sendBottle s5 p3 p2 (by decide)
      (by simp [s5, s4, s3, s2, s1, s0, dpInit, p2, p3, path4Graph])
      (by simp [s5])
      (Or.inl (by simp [s5, s4, s3, s2, s1, s0, dpInit, p1, p2, p3, Function.update]))
  let s6 : DPConfig 4 :=
    { s5 with
      holdsBottle := fun a b => if a = p3 ∧ b = p2 then false else s5.holdsBottle a b
      bottleChan := fun a b => if a = p3 ∧ b = p2 then s5.bottleChan a b ++ [.bottle] else s5.bottleChan a b }
  -- Step 7: p2 receives bottle {p2, p3} from p3
  have h7 : DPStep path4Graph s6 (.recvBottle p3 p2)
      { s6 with
        holdsBottle := fun a b => if a = p2 ∧ b = p3 then true else s6.holdsBottle a b
        bottleChan := fun a b => if a = p3 ∧ b = p2 then [] else s6.bottleChan a b } :=
    DPStep.recvBottle s6 p3 p2 [] (by decide) (by simp [s6, s5, s4, s3, s2, s1, s0, dpInit, p2, p3])
  let s7 : DPConfig 4 :=
    { s6 with
      holdsBottle := fun a b => if a = p2 ∧ b = p3 then true else s6.holdsBottle a b
      bottleChan := fun a b => if a = p3 ∧ b = p2 then [] else s6.bottleChan a b }
  -- Step 8: p2 enters drinking while p1 is STILL drinking!
  have h8 : DPStep path4Graph s7 (.enterDrinking p2)
      { s7 with drinkStatus := Function.update s7.drinkStatus p2 .drinking } :=
    DPStep.enterDrinking s7 p2 (by simp [s7, s6, s5, s4, s3, Function.update]) (by
      intro v hv
      fin_cases v <;> simp [s7, s6, s5, s4, s3, s2, s1, s0, dpInit, need2, p2, p3, Function.update] at hv ⊢)
  let s8 : DPConfig 4 := { s7 with drinkStatus := Function.update s7.drinkStatus p2 .drinking }
  have hReach8 : DPReach path4Graph s8 := by
    refine Relation.ReflTransGen.tail ?_ ⟨_, h8⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h7⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h6⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h5⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h4⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h3⟩
    refine Relation.ReflTransGen.tail ?_ ⟨_, h2⟩
    exact Relation.ReflTransGen.tail Relation.ReflTransGen.refl ⟨_, h1⟩
  refine ⟨s8, hReach8, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [s8, s7, s6, s5, s4, s3, s2, p1, p2, Function.update]
  · simp [s8, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, need1, p0, p1, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, s2, s1, need1, p0, p1, p2, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, need2, p2, p3, Function.update]
  · simp [s8, s7, s6, s5, s4, s3, need2, p2, p3, Function.update]
```

#### dp_liveness

Under weak fairness, the underlying hygienic dining precedence guarantees that every thirsty philosopher eventually acquires its dynamic bottle subset and enters drinking.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1416)

```lean
/-- **Chandy–Misra (1984) Drinking Philosophers Starvation-Freedom / Liveness (Lynch §20.2.5)**:
    In every weakly fair execution `r`, every thirsty philosopher eventually enters `.drinking`. -/
theorem dp_liveness {n : Nat} (G : BottleGraph n) (r : DPFairRun G)
    (i0 : Fin n) (k0 : Nat) (hThirsty0 : (r.state k0).drinkStatus i0 = .thirsty) :
    ∃ K ≥ k0, (r.state K).drinkStatus i0 = .drinking := by
  classical
  -- Step 1: Any drinking philosopher eventually exits `.drinking` to `.tranquil`.
  have hDrinkExits : ∀ (u : Fin n) (k : Nat), (r.state k).drinkStatus u = .drinking →
      ∃ k1 > k, (r.state k1).drinkStatus u = .tranquil := by
    intro u k hDk
    by_contra hNo; push Not at hNo
    have hStayD : ∀ m ≥ k, (r.state m).drinkStatus u = .drinking := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hDk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hDk
        · have hDm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ hTr _ _ =>
            by_cases hx : u = x
            · subst hx; rw [hDm] at hTr; cases hTr
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | exitDrinking x _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hDm
          | _ => exact hDm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitDrinking u k hStayD
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitDrinking _ => exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 2: Any `.bottle` message in `bottleChan a b` is eventually delivered.
  have hBottleDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countBottle .bottle ((r.state k).bottleChan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsBottle b a = true := by
    intro a b k hAdj hIn
    have hHead : ∀ m, countBottle .bottle ((r.state m).bottleChan a b) > 0 →
        ∃ rest, (r.state m).bottleChan a b = .bottle :: rest := by
      intro m hPos
      rcases (dpInv_reach (dpFairRun_reach r m)).bchan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countBottle] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countBottle] at hPos
      · exact ⟨[.bottleReq], h3⟩
    have hEx : ∃ m ≥ k, r.act m = .recvBottle a b := by
      by_contra hNo
      have hStay : ∀ m ≥ k, ∃ rest, (r.state m).bottleChan a b = .bottle :: rest := by
        intro m hm
        apply hHead
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨_, hH0⟩ := hHead m' hPm
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | sendBottleReq x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide), hPm]
              · simp [h1, hPm]
            | sendBottle x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_self]
              · simp [h1, hPm]
            | recvBottle x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
              · dsimp only; simp [h1, hPm]
            | recvBottleReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
              · dsimp only; simp [h1, hPm]
            | _ => exact hPm
      exact hNo (r.fair_recvBottle a b k hAdj hStay)
    obtain ⟨m, hmGe, hActM⟩ := hEx
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvBottle => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
  -- Step 3 (Bridge Lemma): If `u` is `.eating` in the dining layer AND `.thirsty` at `k`,
  -- then `u` eventually enters `.drinking`!
  have hEatThirstyDrinks : ∀ (u : Fin n) (k : Nat),
      (r.state k).dineStatus u = .eating → (r.state k).drinkStatus u = .thirsty →
      ∃ K ≥ k, (r.state K).drinkStatus u = .drinking := by
    intro u k hEk hTk
    by_contra hNeverD; push Not at hNeverD
    -- `u` stays `.thirsty`, `needed u` is constant, AND `u` stays `.eating` forever (since `exitEating` requires `≠ .thirsty`)!
    have hStayTE : ∀ m ≥ k, (r.state m).drinkStatus u = .thirsty ∧
        (r.state m).needed u = (r.state k).needed u ∧ (r.state m).dineStatus u = .eating := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTk, rfl, hEk⟩
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact ⟨hTk, rfl, hEk⟩
        · obtain ⟨hTm, hNm, hEm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ hTr _ _ =>
            by_cases hx : u = x
            · subst hx; rw [hTm] at hTr; cases hTr
            · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverD (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | exitDrinking x hDr =>
            by_cases hx : u = x
            · subst hx; rw [hTm] at hDr; cases hDr
            · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterHungry x hTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update, hTm, hNm]
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | exitEating x _ hNT =>
            by_cases hx : u = x
            · subst hx; exact absurd hTm hNT
            · dsimp only; rw [Function.update_of_ne hx]; exact ⟨hTm, hNm, hEm⟩
          | _ => exact ⟨hTm, hNm, hEm⟩
    -- Since `u` stays `.eating` forever, `u` holds EVERY fork `(u, v)` and every neighbor `v` has `holdsFork v u = false`!
    have hHoldsAllForks : ∀ m ≥ k, ∀ v : Fin n, G.adj u v = true →
        (r.state m).holdsFork u v = true ∧ (r.state m).holdsFork v u = false := by
      intro m hm v hAdj
      have hInvM := dpInv_reach (dpFairRun_reach r m)
      have hFu := hInvM.eating_holds u (hStayTE m hm).2.2 v hAdj
      have hSum := hInvM.fork_sum u v hAdj
      refine ⟨hFu, ?_⟩
      cases h : (r.state m).holdsFork v u <;> simp [hFu, h] at hSum ⊢; omega
    -- For every bottle `(u, v)` that `u` needs, once `u` holds it, `u` NEVER yields it (since `needed u v = true` and `holdsFork u v = true`)!
    have hBottlePersist : ∀ (v : Fin n) (k1 : Nat), (r.state k).needed u v = true → k ≤ k1 →
        (r.state k1).holdsBottle u v = true → ∀ m ≥ k1, (r.state m).holdsBottle u v = true := by
      intro v k1 hNeed hk1 hB1 m hm
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNeed
      induction m with
      | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact hB1
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hB1
        · have hBm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | sendBottle x y _ _ _ hY =>
            by_cases h1 : u = x ∧ v = y
            · rcases h1 with ⟨rfl, rfl⟩
              rcases hY with hNoN | ⟨_, hNoF⟩
              · have hNm : (r.state m').needed u v = true := by rw [(hStayTE m' (by omega)).2.1]; exact hNeed
                rw [hNm] at hNoN; cases hNoN
              · exact False.elim (hNoF ⟨hAdj, Or.inl ⟨(hHoldsAllForks m' (by omega) v hAdj).1, Or.inl (hStayTE m' (by omega)).2.2⟩⟩)
            · dsimp only; simp [h1, hBm]
          | recvBottle x y _ _ _ =>
            dsimp only
            by_cases h1 : u = y ∧ v = x
            · simp [h1]
            · simp [h1, hBm]
          | _ => exact hBm
    -- Every bottle `(u, v)` that `u` needs is eventually held by `u`!
    have hGetBottle : ∀ v : Fin n, (r.state k).needed u v = true →
        ∃ kv ≥ k, (r.state kv).holdsBottle u v = true := by
      intro v hNeed
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNeed
      have hAdj' := G.symm u v ▸ hAdj
      by_cases hEverHold : ∃ m ≥ k, (r.state m).holdsBottle u v = true
      · exact hEverHold
      · by_cases hEverSent : ∃ m ≥ k, countBottle .bottle ((r.state m).bottleChan v u) > 0
        · obtain ⟨m, hmGe, hWm⟩ := hEverSent
          obtain ⟨k1, hk1Gt, hB1⟩ := hBottleDeliver v u m hAdj' hWm
          exact ⟨k1, by omega, hB1⟩
        · push Not at hEverHold hEverSent
          exfalso
          -- Neither `u` nor `bottleChan v u` ever has the bottle, and `bottleChan u v` has no bottle once `v` holds it!
          have hNoB_uv : ∀ m ≥ k, countBottle .bottle ((r.state m).bottleChan u v) = 0 →
              ∀ j ≥ m, (r.state j).holdsBottle v u = true ∧ countBottle .bottle ((r.state j).bottleChan u v) = 0 := by
            intro m hm hZ0 j hj
            have hSum0 := (dpInv_reach (dpFairRun_reach r m)).bottle_sum u v hAdj
            have hU0 := hEverHold m hm
            have hVu0 := hEverSent m hm
            have hBv0 : (r.state m).holdsBottle v u = true := by
              cases h : (r.state m).holdsBottle v u <;> simp [hU0, h, hZ0] at hSum0 ⊢; omega
            induction j with
            | zero => have : m = 0 := Nat.le_zero.mp hj; subst this; exact ⟨hBv0, hZ0⟩
            | succ j' ihj =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact ⟨hBv0, hZ0⟩
              · obtain ⟨hBj, hZj⟩ := ihj (Nat.lt_succ_iff.mp hLt)
                have hSj := r.step j'
                generalize hActJ : r.act j' = aJ at hSj
                generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                cases hSj with
                | sendBottleReq x y _ _ _ _ _ =>
                  refine ⟨hBj, ?_⟩; dsimp only
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide), hZj]
                  · simp [h1, hZj]
                | sendBottle x y _ hBx _ _ =>
                  by_cases h1 : v = x ∧ u = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countBottle .bottle ((r.state (j' + 1)).bottleChan v u) > 0 := by
                      rw [hSJ1]; simp [cb_app_self]
                    have := hEverSent (j' + 1) (by omega); omega
                  · by_cases h2 : u = x ∧ v = y
                    · rcases h2 with ⟨rfl, rfl⟩; exact absurd hBx (hEverHold j' (by omega))
                    · dsimp only; simp [h1, h2, hBj, hZj]
                | recvBottle x y _ _ hC =>
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩; rw [hC, cb_cons_self] at hZj; omega
                  · dsimp only; simp [h1, hZj]; by_cases h2 : v = y ∧ u = x <;> simp [h2, hBj]
                | recvBottleReq x y _ _ hC =>
                  refine ⟨hBj, ?_⟩; dsimp only
                  by_cases h1 : u = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    rw [hC, cb_cons_ne (show BottleMsg.bottle ≠ BottleMsg.bottleReq by decide)] at hZj
                    simp [hZj]
                  · simp [h1, hZj]
                | _ => exact ⟨hBj, hZj⟩
          -- First get a step `kB ≥ k` where `v` holds the bottle (if bottle is on `bottleChan u v` at `k`, deliver it!)
          have hExVB : ∃ kB ≥ k, (r.state kB).holdsBottle v u = true ∧ countBottle .bottle ((r.state kB).bottleChan u v) = 0 := by
            by_cases hZ : countBottle .bottle ((r.state k).bottleChan u v) = 0
            · exact ⟨k, le_rfl, hNoB_uv k le_rfl hZ k le_rfl⟩
            · obtain ⟨k1, hk1Gt, hBv1⟩ := hBottleDeliver u v k hAdj (Nat.pos_of_ne_zero hZ)
              have hSum1 := (dpInv_reach (dpFairRun_reach r k1)).bottle_sum u v hAdj
              have hZ1 : countBottle .bottle ((r.state k1).bottleChan u v) = 0 := by simp [hBv1] at hSum1; omega
              exact ⟨k1, by omega, hBv1, hZ1⟩
          obtain ⟨kB, hkBGe, _, hZ_kB⟩ := hExVB
          have hVHoldAll : ∀ j ≥ kB, (r.state j).holdsBottle v u = true ∧ countBottle .bottle ((r.state j).bottleChan u v) = 0 :=
            hNoB_uv kB hkBGe hZ_kB
          -- Deliver bottleReq to `v`!
          have hDeliverBReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ kB →
              (∀ j ≥ m0, countBottle .bottle ((r.state j).bottleChan a b) = 0) →
              countBottle .bottleReq ((r.state m0).bottleChan a b) > 0 →
              ∃ m1 > m0, (r.state m1).holdsBottleReq b a = true := by
            intro a b m0 hAab hm0 hNoBChan hPos0
            have hHeadR : ∀ j ≥ m0, countBottle .bottleReq ((r.state j).bottleChan a b) > 0 →
                ∃ rest, (r.state j).bottleChan a b = .bottleReq :: rest := by
              intro j hj hPos
              rcases (dpInv_reach (dpFairRun_reach r j)).bchan_shape a b hAab with h0 | h1 | h2 | h3
              · rw [h0] at hPos; simp [countBottle] at hPos
              · rw [h1] at hPos; simp [countBottle] at hPos
              · exact ⟨[], h2⟩
              · have hZ := hNoBChan j hj; rw [h3] at hZ; simp [countBottle] at hZ
            have hEx : ∃ m ≥ m0, r.act m = .recvBottleReq a b := by
              by_contra hNo
              have hStay : ∀ j ≥ m0, ∃ rest, (r.state j).bottleChan a b = .bottleReq :: rest := by
                intro j hj
                apply hHeadR j hj
                induction j with
                | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact hPos0
                | succ j' ihj =>
                  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                  · exact hPos0
                  · have hPj := ihj (Nat.lt_succ_iff.mp hLt)
                    obtain ⟨_, hH0⟩ := hHeadR j' (Nat.lt_succ_iff.mp hLt) hPj
                    have hSj := r.step j'
                    generalize hActJ : r.act j' = aJ at hSj
                    generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                    cases hSj with
                    | sendBottleReq x y _ _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_self]
                      · simp [h1, hPj]
                    | sendBottle x y _ _ _ _ =>
                      dsimp only
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; simp [cb_app_ne (show BottleMsg.bottleReq ≠ BottleMsg.bottle by decide), hPj]
                      · simp [h1, hPj]
                    | recvBottle x y _ _ hC =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                      · dsimp only; simp [h1, hPj]
                    | recvBottleReq x y _ _ _ =>
                      by_cases h1 : a = x ∧ b = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨j', Nat.lt_succ_iff.mp hLt, hActJ⟩ hNo
                      · dsimp only; simp [h1, hPj]
                    | _ => exact hPj
              exact hNo (r.fair_recvBottleReq a b m0 hAab hStay)
            obtain ⟨m, hmGe, hActM⟩ := hEx
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | recvBottleReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
          have hFromUReq : ∀ m0 ≥ kB, (r.state m0).holdsBottleReq u v = true →
              ∃ kR ≥ kB, (r.state kR).holdsBottleReq v u = true := by
            intro m0 hm0 hRU0
            have hEx : ∃ m ≥ m0, r.act m = .sendBottleReq u v := by
              by_contra hNo
              have hStay : ∀ j ≥ m0, (r.state j).drinkStatus u = .thirsty ∧ (r.state j).needed u v = true ∧
                  (r.state j).holdsBottle u v = false ∧ (r.state j).holdsBottleReq u v = true := by
                intro j hj
                refine ⟨(hStayTE j (by omega)).1, by rw [(hStayTE j (by omega)).2.1]; exact hNeed,
                  Bool.eq_false_iff.mpr (hEverHold j (by omega)), ?_⟩
                induction j with
                | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact hRU0
                | succ j' ihj =>
                  rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                  · exact hRU0
                  · have hRj := ihj (Nat.lt_succ_iff.mp hLt)
                    have hSj := r.step j'
                    generalize hActJ : r.act j' = aJ at hSj
                    generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                    cases hSj with
                    | sendBottleReq x y _ _ _ _ _ =>
                      by_cases h1 : u = x ∧ v = y
                      · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨j', Nat.lt_succ_iff.mp hLt, hActJ⟩ hNo
                      · dsimp only; simp [h1, hRj]
                    | recvBottleReq x y _ _ _ =>
                      dsimp only
                      by_cases h1 : u = y ∧ v = x
                      · simp [h1]
                      · simp [h1, hRj]
                    | _ => exact hRj
              exact hNo (r.fair_sendBottleReq u v m0 hAdj hStay)
            obtain ⟨m, hmGe, hActM⟩ := hEx
            have hSm := r.step m
            generalize hS1 : r.state (m + 1) = s1 at hSm
            rw [hActM] at hSm
            cases hSm with
            | sendBottleReq =>
              have hPos1 : countBottle .bottleReq ((r.state (m + 1)).bottleChan u v) > 0 := by
                rw [hS1]; simp [cb_app_self]
              obtain ⟨kR, hkRGt, hRV⟩ := hDeliverBReq u v (m + 1) hAdj (by omega)
                (fun j hj => (hVHoldAll j (by omega)).2) hPos1
              exact ⟨kR, by omega, hRV⟩
          have hBReqAtV : ∃ kR ≥ kB, (r.state kR).holdsBottleReq v u = true := by
            have hRSum := (dpInv_reach (dpFairRun_reach r kB)).breq_sum u v hAdj
            by_cases hRV : (r.state kB).holdsBottleReq v u = true
            · exact ⟨kB, le_rfl, hRV⟩
            · by_cases hRU : (r.state kB).holdsBottleReq u v = true
              · exact hFromUReq kB le_rfl hRU
              · by_cases hCuv : countBottle .bottleReq ((r.state kB).bottleChan u v) > 0
                · obtain ⟨kR, hkRGt, hR⟩ := hDeliverBReq u v kB hAdj le_rfl (fun j hj => (hVHoldAll j hj).2) hCuv
                  exact ⟨kR, by omega, hR⟩
                · have hCvu : countBottle .bottleReq ((r.state kB).bottleChan v u) > 0 := by
                    simp [hRV, hRU] at hRSum; omega
                  obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverBReq v u kB hAdj' le_rfl
                    (fun j hj => by have := hEverSent j (by omega); omega) hCvu
                  exact hFromUReq m1 (by omega) hRU1
          obtain ⟨kR, hkRGe, hRVkR⟩ := hBReqAtV
          -- `holdsBottleReq v u = true` persists forever from `kR` (since `v` holds the bottle forever)!
          have hRVAll : ∀ j ≥ kR, (r.state j).holdsBottleReq v u = true := by
            intro j hj
            induction j with
            | zero => have : kR = 0 := Nat.le_zero.mp hj; subst this; exact hRVkR
            | succ j' ihj =>
              rcases Nat.eq_or_lt_of_le hj with rfl | hLt
              · exact hRVkR
              · have hRj := ihj (Nat.lt_succ_iff.mp hLt)
                have hSj := r.step j'
                generalize hActJ : r.act j' = aJ at hSj
                generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                cases hSj with
                | sendBottleReq x y _ _ _ hNoB _ =>
                  by_cases h1 : v = x ∧ u = y
                  · rcases h1 with ⟨rfl, rfl⟩; rw [(hVHoldAll j' (by omega)).1] at hNoB; cases hNoB
                  · dsimp only; simp [h1, hRj]
                | recvBottleReq x y _ _ _ =>
                  dsimp only
                  by_cases h1 : v = y ∧ u = x
                  · simp [h1]
                  · simp [h1, hRj]
                | _ => exact hRj
          -- If `v` is drinking at `kR`, `v` exits at `kND`; from `kND` onward, `v` can NEVER drink with `needed v u = true`!
          have hYieldFrom : ∃ kND ≥ kR, ∀ j ≥ kND,
              (r.state j).needed v u = false ∨ ((r.state j).drinkStatus v ≠ .drinking ∧ ¬ dpPrec G (r.state j) v u) := by
            have hNotPrioV : ∀ j ≥ k, ¬ dpPrec G (r.state j) v u := by
              intro j hj hP
              have hInvJ := dpInv_reach (dpFairRun_reach r j)
              have hFu := (hHoldsAllForks j hj v hAdj).1
              have hSum := hInvJ.fork_sum u v hAdj
              rcases hP.2 with ⟨hFv, _⟩ | hW | ⟨_, _, hNEu⟩
              · simp [hFu, hFv] at hSum; omega
              · simp [hFu] at hSum; omega
              · exact hNEu (hStayTE j hj).2.2
            have hPersistYield : ∀ m0 ≥ kR,
                ((r.state m0).needed v u = false ∨ (r.state m0).drinkStatus v ≠ .drinking) →
                ∀ j ≥ m0, (r.state j).needed v u = false ∨ (r.state j).drinkStatus v ≠ .drinking := by
              intro m0 hm0 h0 j hj
              induction j with
              | zero => have : m0 = 0 := Nat.le_zero.mp hj; subst this; exact h0
              | succ j' ihj =>
                rcases Nat.eq_or_lt_of_le hj with rfl | hLt
                · exact h0
                · have hPrev := ihj (Nat.lt_succ_iff.mp hLt)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | enterThirsty x _ _ _ _ =>
                    by_cases hx : v = x
                    · subst hx; right; simp [Function.update]
                    · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact hPrev
                  | enterDrinking x _ hAllBx =>
                    by_cases hx : v = x
                    · subst hx
                      left
                      cases hN : (r.state j').needed v u with
                      | false => rfl
                      | true =>
                        exact absurd ⟨hRVAll j' (by omega), hNotPrioV j' (by omega)⟩ (hAllBx u hN).2
                    · dsimp only; rw [Function.update_of_ne hx]; exact hPrev
                  | exitDrinking x _ =>
                    by_cases hx : v = x
                    · subst hx; left; simp [Function.update]
                    · dsimp only; rw [Function.update_of_ne hx, Function.update_of_ne hx]; exact hPrev
                  | _ => exact hPrev
            by_cases hDv : (r.state kR).drinkStatus v = .drinking
            · obtain ⟨k1, hk1Gt, hTr1⟩ := hDrinkExits v kR hDv
              refine ⟨k1, by omega, fun j hj => ?_⟩
              rcases hPersistYield k1 (by omega) (Or.inr (by simp [hTr1])) j hj with hN | hND
              · exact Or.inl hN
              · exact Or.inr ⟨hND, hNotPrioV j (by omega)⟩
            · refine ⟨kR, le_rfl, fun j hj => ?_⟩
              rcases hPersistYield kR le_rfl (Or.inr hDv) j hj with hN | hND
              · exact Or.inl hN
              · exact Or.inr ⟨hND, hNotPrioV j (by omega)⟩
          obtain ⟨kND, hkNDGe, hYieldAll⟩ := hYieldFrom
          have hEnSB : ∀ j ≥ kND, (r.state j).holdsBottle v u = true ∧ (r.state j).holdsBottleReq v u = true ∧
              ((r.state j).needed v u = false ∨ ((r.state j).drinkStatus v ≠ .drinking ∧ ¬ dpPrec G (r.state j) v u)) :=
            fun j hj => ⟨(hVHoldAll j (by omega)).1, hRVAll j (by omega), hYieldAll j hj⟩
          obtain ⟨m, hmGe, hActM⟩ := r.fair_sendBottle v u kND hAdj' hEnSB
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | sendBottle =>
            have hW1 : countBottle .bottle ((r.state (m + 1)).bottleChan v u) > 0 := by
              rw [hS1]; simp [cb_app_self]
            have := hEverSent (m + 1) (by omega); omega
    -- Uniformly collect all needed bottles at `Kmax`, then `fair_enterDrinking` fires → contradiction!
    let fKb : Fin n → Nat := fun v =>
      if h : (r.state k).needed u v = true then Classical.choose (hGetBottle v h) else k
    let Kmax := max k (Finset.univ.sup fKb)
    have hEnDrink : ∀ m ≥ Kmax, (r.state m).drinkStatus u = .thirsty ∧
        ∀ v : Fin n, (r.state m).needed u v = true →
          (r.state m).holdsBottle u v = true ∧ ¬ ((r.state m).holdsBottleReq u v = true ∧ ¬ dpPrec G (r.state m) u v) := by
      intro m hm
      have hmk : k ≤ m := le_trans (le_max_left _ _) hm
      refine ⟨(hStayTE m hmk).1, fun v hNm => ?_⟩
      have hNk : (r.state k).needed u v = true := by rw [← (hStayTE m hmk).2.1]; exact hNm
      have hAdj := (dpInv_reach (dpFairRun_reach r k)).needed_valid u v hNk
      have hSpec := Classical.choose_spec (hGetBottle v hNk)
      have hLe : Classical.choose (hGetBottle v hNk) ≤ Kmax := by
        have h1 : fKb v ≤ Finset.univ.sup fKb := Finset.le_sup (f := fKb) (Finset.mem_univ v)
        have hEq : fKb v = Classical.choose (hGetBottle v hNk) := by simp [fKb, hNk]
        omega
      refine ⟨hBottlePersist v _ hNk hSpec.1 hSpec.2 m (le_trans hLe hm), ?_⟩
      intro ⟨_, hNoP⟩
      exact hNoP ⟨hAdj, Or.inl ⟨(hHoldsAllForks m hmk v hAdj).1, Or.inl (hStayTE m hmk).2.2⟩⟩
    obtain ⟨m, hmGe, hActM⟩ := r.fair_enterDrinking u Kmax hEnDrink
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | enterDrinking => exact hNeverD (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 4: Every `.eating` philosopher eventually exits `.eating` to `.thinking`!
  have hEatExits : ∀ (u : Fin n) (k : Nat), (r.state k).dineStatus u = .eating →
      ∃ k1 > k, (r.state k1).dineStatus u = .thinking := by
    intro u k hEk
    by_contra hNo; push Not at hNo
    have hStayE : ∀ m ≥ k, (r.state m).dineStatus u = .eating := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hEk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hEk
        · have hEm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterHungry x hTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hEm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | enterEating x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | exitEating x _ _ =>
            by_cases hx : u = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hEm
          | _ => exact hEm
    -- Since `enterThirsty` requires `dineStatus u = .thinking`, once `drinkStatus u ≠ .thirsty`,
    -- `drinkStatus u ≠ .thirsty` holds permanently while `u` stays `.eating`!
    have hNotThirstyPersist : ∀ m0 ≥ k, (r.state m0).drinkStatus u ≠ .thirsty →
        ∀ m ≥ m0, (r.state m).dineStatus u = .eating ∧ (r.state m).drinkStatus u ≠ .thirsty := by
      intro m0 hm0 hNT0 m hm
      refine ⟨hStayE m (le_trans hm0 hm), ?_⟩
      induction m with
      | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hNT0
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hNT0
        · have hNTm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterThirsty x _ _ hDineTh _ =>
            by_cases hx : u = x
            · subst hx; rw [hStayE m' (by omega)] at hDineTh; cases hDineTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | enterDrinking x _ _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | exitDrinking x _ =>
            by_cases hx : u = x
            · subst hx; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hx]; exact hNTm
          | _ => exact hNTm
    have hExNT : ∃ m0 ≥ k, (r.state m0).drinkStatus u ≠ .thirsty := by
      by_cases hTk : (r.state k).drinkStatus u = .thirsty
      · obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks u k hEk hTk
        exact ⟨K, hKGe, by simp [hDK]⟩
      · exact ⟨k, le_rfl, hTk⟩
    obtain ⟨m0, hm0Ge, hNT0⟩ := hExNT
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitEating u m0 (hNotThirstyPersist m0 hm0Ge hNT0)
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitEating => exact hNo (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
  -- Step 5: Any `.fork` message in `forkChan a b` is eventually delivered.
  have hForkDeliver : ∀ (a b : Fin n) (k : Nat), G.adj a b = true →
      countFork .fork ((r.state k).forkChan a b) > 0 →
      ∃ k1 > k, (r.state k1).holdsFork b a = true ∧ (r.state k1).forkClean b a = true := by
    intro a b k hAdj hIn
    have hHead : ∀ m, countFork .fork ((r.state m).forkChan a b) > 0 →
        ∃ rest, (r.state m).forkChan a b = .fork :: rest := by
      intro m hPos
      rcases (dpInv_reach (dpFairRun_reach r m)).fchan_shape a b hAdj with h0 | h1 | h2 | h3
      · rw [h0] at hPos; simp [countFork] at hPos
      · exact ⟨[], h1⟩
      · rw [h2] at hPos; simp [countFork] at hPos
      · exact ⟨[.forkReq], h3⟩
    have hEx : ∃ m ≥ k, r.act m = .recvFork a b := by
      by_contra hNo
      have hStay : ∀ m ≥ k, ∃ rest, (r.state m).forkChan a b = .fork :: rest := by
        intro m hm
        apply hHead
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hIn
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hIn
          · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
            obtain ⟨_, hH0⟩ := hHead m' hPm
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | sendForkReq x y _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_ne (show ForkMsg.fork ≠ ForkMsg.forkReq by decide), hPm]
              · simp [h1, hPm]
            | sendFork x y _ _ _ _ _ =>
              dsimp only
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_self]
              · simp [h1, hPm]
            | recvFork x y _ _ _ =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
              · dsimp only; simp [h1, hPm]
            | recvForkReq x y _ _ hC =>
              by_cases h1 : a = x ∧ b = y
              · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
              · dsimp only; simp [h1, hPm]
            | _ => exact hPm
      exact hNo (r.fair_recvFork a b k hAdj hStay)
    obtain ⟨m, hmGe, hActM⟩ := hEx
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | recvFork => exact ⟨m + 1, by omega, by rw [hS1]; simp, by rw [hS1]; simp⟩
  -- Step 6: Clean-fork persistence and `hCleanOncePrec` for forever-hungry dining nodes (identical to Chandy–Misra dining!).
  have hCleanPersist : ∀ (u v : Fin n) (k0' k1 : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).dineStatus u = .hungry) → k0' ≤ k1 →
      (r.state k1).holdsFork u v = true → (r.state k1).forkClean u v = true →
      ∀ m ≥ k1, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k1 hAdj hHungU hk1 hF1 hC1 m hm
    induction m with
    | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hF1, hC1⟩
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact ⟨hF1, hC1⟩
      · obtain ⟨hFm, hCm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
        have hHu := hHungU m' (le_trans hk1 (Nat.lt_succ_iff.mp hLt))
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | sendFork x y _ _ _ hDirty _ =>
          by_cases h1 : u = x ∧ v = y
          · rcases h1 with ⟨rfl, rfl⟩; rw [hCm] at hDirty; cases hDirty
          · dsimp only; simp [h1, hFm, hCm]
        | recvFork x y _ _ _ =>
          dsimp only
          by_cases h1 : u = y ∧ v = x
          · simp [h1]
          · simp [h1, hFm, hCm]
        | exitEating x hEat _ =>
          by_cases hx : u = x
          · subst hx; rw [hHu] at hEat; cases hEat
          · dsimp only; simp [hx, hFm, hCm]
        | _ => exact ⟨hFm, hCm⟩
  have hCleanOncePrec : ∀ (u v : Fin n) (k0' k : Nat), G.adj u v = true →
      (∀ m ≥ k0', (r.state m).dineStatus u = .hungry) → k0' ≤ k → dpPrec G (r.state k) u v →
      ∃ K ≥ k, ∀ m ≥ K, (r.state m).holdsFork u v = true ∧ (r.state m).forkClean u v = true := by
    intro u v k0' k hAdj hHungU hk hPrec
    have hAdj' := G.symm u v ▸ hAdj
    rcases hPrec.2 with ⟨hFu, hCu⟩ | hWvu | ⟨hFv, hDv, _⟩
    · rcases hCu with hEu | hCleanU
      · rw [hHungU k hk] at hEu; cases hEu
      · exact ⟨k, le_rfl, hCleanPersist u v k0' k hAdj hHungU hk hFu hCleanU⟩
    · obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u k hAdj' hWvu
      exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
    · by_cases hEverSent : ∃ m ≥ k, countFork .fork ((r.state m).forkChan v u) > 0
      · obtain ⟨m, hmGe, hWm⟩ := hEverSent
        obtain ⟨k1, hk1Gt, hF1, hC1⟩ := hForkDeliver v u m hAdj' hWm
        exact ⟨k1, by omega, hCleanPersist u v k0' k1 hAdj hHungU (by omega) hF1 hC1⟩
      · push Not at hEverSent; exfalso
        have hVHoldDirty : ∀ m ≥ k, (r.state m).holdsFork v u = true ∧ (r.state m).forkClean v u = false := by
          intro m hm
          induction m with
          | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hFv, hDv⟩
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact ⟨hFv, hDv⟩
            · obtain ⟨hFm, hDm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | sendFork x y _ _ _ _ _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩
                  have hW1 : countFork .fork ((r.state (m' + 1)).forkChan v u) > 0 := by rw [hS1]; simp [cf_app_self]
                  have := hEverSent (m' + 1) (by omega); omega
                · dsimp only; simp [h1, hFm, hDm]
              | recvFork x y _ _ hC =>
                by_cases h1 : v = y ∧ u = x
                · rcases h1 with ⟨rfl, rfl⟩
                  have hSum := (dpInv_reach (dpFairRun_reach r m')).fork_sum u v hAdj
                  rw [hC, cf_cons_self] at hSum; simp [hFm] at hSum; omega
                · dsimp only; simp [h1, hFm, hDm]
              | exitEating x _ _ =>
                dsimp only
                by_cases hx : v = x
                · subst hx; simp [hFm]
                · simp [hx, hFm, hDm]
              | _ => exact ⟨hFm, hDm⟩
        have hUNoFork : ∀ m ≥ k, (r.state m).holdsFork u v = false ∧ countFork .fork ((r.state m).forkChan u v) = 0 := by
          intro m hm
          have hSum := (dpInv_reach (dpFairRun_reach r m)).fork_sum u v hAdj
          have hFm := (hVHoldDirty m hm).1
          simp [hFm] at hSum
          exact ⟨by cases h : (r.state m).holdsFork u v <;> simp [h] at hSum ⊢; omega, by omega⟩
        have hDeliverFReq : ∀ (a b : Fin n) (m0 : Nat), G.adj a b = true → m0 ≥ k →
            (∀ m ≥ m0, countFork .fork ((r.state m).forkChan a b) = 0) →
            countFork .forkReq ((r.state m0).forkChan a b) > 0 →
            ∃ m1 > m0, (r.state m1).holdsForkReq b a = true := by
          intro a b m0 hAab hm0 hNoFChan hReqPos
          have hHeadR : ∀ m ≥ m0, countFork .forkReq ((r.state m).forkChan a b) > 0 →
              ∃ rest, (r.state m).forkChan a b = .forkReq :: rest := by
            intro m hm hPos
            rcases (dpInv_reach (dpFairRun_reach r m)).fchan_shape a b hAab with h0 | h1 | h2 | h3
            · rw [h0] at hPos; simp [countFork] at hPos
            · rw [h1] at hPos; simp [countFork] at hPos
            · exact ⟨[], h2⟩
            · have hZ := hNoFChan m hm; rw [h3] at hZ; simp [countFork] at hZ
          have hEx : ∃ m ≥ m0, r.act m = .recvForkReq a b := by
            by_contra hNo
            have hStay : ∀ m ≥ m0, ∃ rest, (r.state m).forkChan a b = .forkReq :: rest := by
              intro m hm
              apply hHeadR m hm
              induction m with
              | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hReqPos
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hReqPos
                · have hPm := ihm (Nat.lt_succ_iff.mp hLt)
                  obtain ⟨_, hH0⟩ := hHeadR m' (Nat.lt_succ_iff.mp hLt) hPm
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | sendForkReq x y _ _ _ _ =>
                    dsimp only
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_self]
                    · simp [h1, hPm]
                  | sendFork x y _ _ _ _ _ =>
                    dsimp only
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; simp [cf_app_ne (show ForkMsg.forkReq ≠ ForkMsg.fork by decide), hPm]
                    · simp [h1, hPm]
                  | recvFork x y _ _ hC =>
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hH0] at hC; cases hC
                    · dsimp only; simp [h1, hPm]
                  | recvForkReq x y _ _ _ =>
                    by_cases h1 : a = x ∧ b = y
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
                    · dsimp only; simp [h1, hPm]
                  | _ => exact hPm
            exact hNo (r.fair_recvForkReq a b m0 hAab hStay)
          obtain ⟨m, hmGe, hActM⟩ := hEx
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | recvForkReq => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
        have hFromReqAtU : ∀ m0 ≥ k, (r.state m0).holdsForkReq u v = true →
            ∃ kR ≥ k, (r.state kR).holdsForkReq v u = true := by
          intro m0 hm0 hRU0
          have hEx : ∃ m ≥ m0, r.act m = .sendForkReq u v := by
            by_contra hNo
            have hStay : ∀ m ≥ m0, (r.state m).dineStatus u = .hungry ∧
                (r.state m).holdsFork u v = false ∧ (r.state m).holdsForkReq u v = true := by
              intro m hm
              refine ⟨hHungU m (by omega), (hUNoFork m (by omega)).1, ?_⟩
              induction m with
              | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hRU0
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hRU0
                · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | sendForkReq x y _ _ _ _ =>
                    by_cases h1 : u = x ∧ v = y
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNo
                    · dsimp only; simp [h1, hRm]
                  | recvForkReq x y _ _ _ =>
                    dsimp only
                    by_cases h1 : u = y ∧ v = x
                    · simp [h1]
                    · simp [h1, hRm]
                  | _ => exact hRm
            exact hNo (r.fair_sendForkReq u v m0 hAdj hStay)
          obtain ⟨m, hmGe, hActM⟩ := hEx
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | sendForkReq =>
            have hPos1 : countFork .forkReq ((r.state (m + 1)).forkChan u v) > 0 := by rw [hS1]; simp [cf_app_self]
            obtain ⟨kR, hkRGt, hRV⟩ := hDeliverFReq u v (m + 1) hAdj (by omega)
              (fun j hj => (hUNoFork j (by omega)).2) hPos1
            exact ⟨kR, by omega, hRV⟩
        have hReqAtV : ∃ kR ≥ k, (r.state kR).holdsForkReq v u = true := by
          have hRSumK := (dpInv_reach (dpFairRun_reach r k)).freq_sum u v hAdj
          by_cases hRVk : (r.state k).holdsForkReq v u = true
          · exact ⟨k, le_rfl, hRVk⟩
          · by_cases hRUk : (r.state k).holdsForkReq u v = true
            · exact hFromReqAtU k le_rfl hRUk
            · by_cases hCuv : countFork .forkReq ((r.state k).forkChan u v) > 0
              · obtain ⟨kR, hkRGt, hRV⟩ := hDeliverFReq u v k hAdj le_rfl (fun j hj => (hUNoFork j hj).2) hCuv
                exact ⟨kR, by omega, hRV⟩
              · have hCvu : countFork .forkReq ((r.state k).forkChan v u) > 0 := by
                  simp [hRVk, hRUk] at hRSumK; omega
                obtain ⟨m1, hm1Gt, hRU1⟩ := hDeliverFReq v u k hAdj' le_rfl
                  (fun j hj => by have := hEverSent j hj; omega) hCvu
                exact hFromReqAtU m1 (by omega) hRU1
        obtain ⟨kR, hkRGe, hRVkR⟩ := hReqAtV
        have hReqAtVAll : ∀ m ≥ kR, (r.state m).holdsForkReq v u = true := by
          intro m hm
          induction m with
          | zero => have : kR = 0 := Nat.le_zero.mp hm; subst this; exact hRVkR
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hRVkR
            · have hRm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | sendForkReq x y _ _ hNoFx _ =>
                by_cases h1 : v = x ∧ u = y
                · rcases h1 with ⟨rfl, rfl⟩; rw [(hVHoldDirty m' (by omega)).1] at hNoFx; cases hNoFx
                · dsimp only; simp [h1, hRm]
              | recvForkReq x y _ _ _ =>
                dsimp only
                by_cases h1 : v = y ∧ u = x
                · simp [h1]
                · simp [h1, hRm]
              | _ => exact hRm
        have hNotEatFrom : ∃ kNE ≥ kR, ∀ m ≥ kNE, (r.state m).dineStatus v ≠ .eating := by
          have hNotEatPersist : ∀ m0 ≥ kR, (r.state m0).dineStatus v ≠ .eating →
              ∀ m ≥ m0, (r.state m).dineStatus v ≠ .eating := by
            intro m0 hm0 hNE0 m hm
            induction m with
            | zero => have : m0 = 0 := Nat.le_zero.mp hm; subst this; exact hNE0
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hNE0
              · have hNEm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterHungry x _ _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | enterEating x _ hAllFx =>
                  by_cases hx : v = x
                  · subst hx; exact absurd ⟨(hVHoldDirty m' (by omega)).2, hReqAtVAll m' (by omega)⟩ (hAllFx u hAdj').2
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | exitEating x _ _ =>
                  by_cases hx : v = x
                  · subst hx; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hx]; exact hNEm
                | _ => exact hNEm
          by_cases hEv : (r.state kR).dineStatus v = .eating
          · obtain ⟨k1, hk1Gt, hTh1⟩ := hEatExits v kR hEv
            exact ⟨k1, by omega, hNotEatPersist k1 (by omega) (by simp [hTh1])⟩
          · exact ⟨kR, le_rfl, hNotEatPersist kR le_rfl hEv⟩
        obtain ⟨kNE, hkNEGe, hNEAll⟩ := hNotEatFrom
        have hEnSF : ∀ m ≥ kNE, (r.state m).dineStatus v ≠ .eating ∧ (r.state m).holdsFork v u = true ∧
            (r.state m).forkClean v u = false ∧ (r.state m).holdsForkReq v u = true :=
          fun m hm => ⟨hNEAll m hm, (hVHoldDirty m (by omega)).1, (hVHoldDirty m (by omega)).2, hReqAtVAll m (by omega)⟩
        obtain ⟨m, hmGe, hActM⟩ := r.fair_sendFork v u kNE hAdj' hEnSF
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | sendFork =>
          have hW1 : countFork .fork ((r.state (m + 1)).forkChan v u) > 0 := by rw [hS1]; simp [cf_app_self]
          have := hEverSent (m + 1) (by omega); omega
  -- Step 7: Any node that is `.hungry` in the dining layer eventually enters `.eating` (same `S`-source argument as Chandy–Misra dining!).
  have hHungryEats : ∀ (u0 : Fin n) (kH : Nat), (r.state kH).dineStatus u0 = .hungry →
      ∃ K ≥ kH, (r.state K).dineStatus u0 = .eating := by
    intro u0 kH hH0
    by_contra hNeverE; push Not at hNeverE
    have hH0All : ∀ m ≥ kH, (r.state m).dineStatus u0 = .hungry := by
      intro m hm
      induction m with
      | zero => have : kH = 0 := Nat.le_zero.mp hm; subst this; exact hH0
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hH0
        · have hHm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterHungry x hTh _ =>
            by_cases hx : u0 = x
            · subst hx; rw [hHm] at hTh; cases hTh
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | enterEating x _ _ =>
            by_cases hx : u0 = x
            · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverE (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | exitEating x hEat _ =>
            by_cases hx : u0 = x
            · subst hx; rw [hHm] at hEat; cases hEat
            · dsimp only; rw [Function.update_of_ne hx]; exact hHm
          | _ => exact hHm
    let S : Finset (Fin n) := Finset.univ.filter (fun u : Fin n => ∃ ku, ∀ m ≥ ku, (r.state m).dineStatus u = .hungry)
    have hu0S : u0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨kH, hH0All⟩⟩
    let fK : Fin n → Nat := fun u =>
      if h : ∃ ku, ∀ m ≥ ku, (r.state m).dineStatus u = .hungry then Classical.choose h else 0
    let K0 := Finset.univ.sup fK
    have hSAllHung : ∀ u ∈ S, ∀ m ≥ K0, (r.state m).dineStatus u = .hungry := by
      intro u huS m hm
      have hEx := (Finset.mem_filter.mp huS).2
      have hSpec := Classical.choose_spec hEx
      have hLe : Classical.choose hEx ≤ K0 := by
        have h1 : fK u ≤ K0 := Finset.le_sup (f := fK) (Finset.mem_univ u)
        have hEq : fK u = Classical.choose hEx := by simp [fK, hEx]
        omega
      exact hSpec m (le_trans hLe hm)
    obtain ⟨uStar, huStarS, huStarMin⟩ := dp_exists_source
      (dpInv_reach (dpFairRun_reach r K0)).prec_acyclic S ⟨u0, hu0S⟩
    have hGoodEdge : ∀ v : Fin n, G.adj uStar v = true →
        ∃ Kv ≥ K0, ∀ m ≥ Kv,
          (r.state m).holdsFork uStar v = true ∧
          ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsForkReq uStar v = true) := by
      intro v hAdj
      by_cases hvS : v ∈ S
      · have hPrec : dpPrec G (r.state K0) uStar v := by
          rcases dpPrec_total (dpInv_reach (dpFairRun_reach r K0)) hAdj with h1 | h2
          · exact h1
          · exact absurd h2 (huStarMin v hvS)
        obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 K0 hAdj (hSAllHung uStar huStarS) le_rfl hPrec
        refine ⟨Kv, hKvGe, fun m hm => ⟨(hCleanAll m hm).1, ?_⟩⟩
        intro ⟨hDirty, _⟩; rw [(hCleanAll m hm).2] at hDirty; cases hDirty
      · have hNotHungFor : ¬ ∃ kv, ∀ m ≥ kv, (r.state m).dineStatus v = .hungry := fun h =>
          hvS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        have hVisitThink : ∀ k, ∃ m ≥ k, (r.state m).dineStatus v = .thinking := by
          intro k
          have hNotAllH : ∃ m ≥ k, (r.state m).dineStatus v ≠ .hungry := by
            by_contra hAll; push Not at hAll; exact hNotHungFor ⟨k, hAll⟩
          obtain ⟨m, hmGe, hNH⟩ := hNotAllH
          cases hSt : (r.state m).dineStatus v with
          | thinking => exact ⟨m, hmGe, hSt⟩
          | hungry => exact absurd hSt hNH
          | eating => obtain ⟨m1, hm1Gt, hTh1⟩ := hEatExits v m hSt; exact ⟨m1, by omega, hTh1⟩
        by_cases hEverPrec : ∃ m ≥ K0, dpPrec G (r.state m) uStar v
        · obtain ⟨m, hmGe, hPm⟩ := hEverPrec
          obtain ⟨Kv, hKvGe, hCleanAll⟩ := hCleanOncePrec uStar v K0 m hAdj (hSAllHung uStar huStarS) hmGe hPm
          refine ⟨Kv, le_trans hmGe hKvGe, fun j hj => ⟨(hCleanAll j hj).1, ?_⟩⟩
          intro ⟨hDirty, _⟩; rw [(hCleanAll j hj).2] at hDirty; cases hDirty
        · push Not at hEverPrec
          obtain ⟨m1, hm1Ge, hTh1⟩ := hVisitThink K0
          have hF1 : (r.state m1).holdsFork uStar v = true := by
            have hInv1 := dpInv_reach (dpFairRun_reach r m1)
            rcases dpPrec_total hInv1 hAdj with h1 | h2
            · exact absurd h1 (hEverPrec m1 hm1Ge)
            · rcases h2.2 with ⟨hFv, hCv⟩ | hWuv | ⟨hFu, _, _⟩
              · rcases hCv with hEv | hCleanV
                · rw [hTh1] at hEv; cases hEv
                · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFv, hCleanV⟩))
              · exact absurd hTh1 (hInv1.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuv))
              · exact hFu
          have hNeverSentUV : ∀ m ≥ m1, (r.state m).holdsFork uStar v = true := by
            intro m hm
            induction m with
            | zero => have : m1 = 0 := Nat.le_zero.mp hm; subst this; exact hF1
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hF1
              · have hFm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | sendFork x y _ _ _ _ _ =>
                  by_cases h1 : uStar = x ∧ v = y
                  · rcases h1 with ⟨rfl, rfl⟩
                    have hW1 : countFork .fork ((r.state (m' + 1)).forkChan uStar v) > 0 := by rw [hS1]; simp [cf_app_self]
                    obtain ⟨kD, hkDGt, hFvD, _⟩ := hForkDeliver uStar v (m' + 1) hAdj hW1
                    obtain ⟨kT, hkTGe, hThT⟩ := hVisitThink kD
                    have hInvT := dpInv_reach (dpFairRun_reach r kT)
                    have hNoU : (r.state kD).holdsFork uStar v = false := by
                      have hSum := (dpInv_reach (dpFairRun_reach r kD)).fork_sum uStar v hAdj
                      simp [hFvD] at hSum
                      cases h : (r.state kD).holdsFork uStar v <;> simp [h] at hSum ⊢; omega
                    have hCleanIfHeld : ∀ j ≥ kD, (r.state j).holdsFork uStar v = true → (r.state j).forkClean uStar v = true := by
                      intro j hj
                      induction j with
                      | zero => have : kD = 0 := Nat.le_zero.mp hj; subst this; rw [hNoU]; intro h; cases h
                      | succ j' ihj =>
                        rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                        · rw [hNoU]; intro h; cases h
                        · intro hFj1
                          have hSj := r.step j'
                          generalize hActJ : r.act j' = aJ at hSj
                          generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                          cases hSj with
                          | sendFork x' y' _ _ _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = x' ∧ v = y'
                            · simp [h2] at hFj1
                            · simp [h2] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | recvFork x' y' _ _ _ =>
                            rw [hSJ1] at hFj1; dsimp only at hFj1 ⊢
                            by_cases h2 : uStar = y' ∧ v = x'
                            · simp [h2]
                            · simp [h2] at hFj1 ⊢; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | exitEating x' hEat' _ =>
                            rw [hSJ1] at hFj1
                            by_cases hx' : uStar = x'
                            · subst hx'; rw [hSAllHung uStar huStarS j' (by omega)] at hEat'; cases hEat'
                            · dsimp only at hFj1 ⊢; simp [hx']; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                          | _ => rw [hSJ1] at hFj1; exact ihj (Nat.lt_succ_iff.mp hLtJ) hFj1
                    rcases dpPrec_total hInvT hAdj with h1 | h2
                    · exact absurd h1 (hEverPrec kT (by omega))
                    · rcases h2.2 with ⟨hFvT, hCvT⟩ | hWuvT | ⟨hFuT, hDuT, _⟩
                      · rcases hCvT with hEvT | hCleanVT
                        · rw [hThT] at hEvT; cases hEvT
                        · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inl ⟨hFvT, hCleanVT⟩))
                      · exact absurd hThT (hInvT.clean_not_thinking v uStar (G.symm uStar v ▸ hAdj) (Or.inr hWuvT))
                      · have hCT := hCleanIfHeld kT hkTGe hFuT; rw [hCT] at hDuT; cases hDuT
                  · dsimp only; simp [h1, hFm]
                | recvFork x y _ _ _ =>
                  dsimp only
                  by_cases h1 : uStar = y ∧ v = x
                  · simp [h1]
                  · simp [h1, hFm]
                | _ => exact hFm
          refine ⟨m1, hm1Ge, fun m hm => ⟨hNeverSentUV m hm, ?_⟩⟩
          intro ⟨_, hRm⟩
          have hStayDR : ∀ j ≥ m, (r.state j).dineStatus uStar ≠ .eating ∧ (r.state j).holdsFork uStar v = true ∧
              (r.state j).forkClean uStar v = false ∧ (r.state j).holdsForkReq uStar v = true := by
            intro j hj
            refine ⟨by rw [hSAllHung uStar huStarS j (by omega)]; decide, hNeverSentUV j (le_trans hm hj), ?_, ?_⟩
            · have hNotC : (r.state j).forkClean uStar v ≠ true := fun hC =>
                hEverPrec j (by omega) ⟨hAdj, Or.inl ⟨hNeverSentUV j (le_trans hm hj), Or.inr hC⟩⟩
              exact Bool.eq_false_iff.mpr hNotC
            · induction j with
              | zero => have : m = 0 := Nat.le_zero.mp hj; subst this; exact hRm
              | succ j' ihj =>
                rcases Nat.eq_or_lt_of_le hj with rfl | hLtJ
                · exact hRm
                · have hRj := ihj (Nat.lt_succ_iff.mp hLtJ)
                  have hSj := r.step j'
                  generalize hActJ : r.act j' = aJ at hSj
                  generalize hSJ1 : r.state (j' + 1) = sJ1 at hSj
                  cases hSj with
                  | sendForkReq x' y' _ _ hNoFx _ =>
                    by_cases h1 : uStar = x' ∧ v = y'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hNeverSentUV j' (by omega)] at hNoFx; cases hNoFx
                    · dsimp only; simp [h1, hRj]
                  | recvForkReq x' y' _ _ _ =>
                    dsimp only
                    by_cases h1 : uStar = y' ∧ v = x'
                    · simp [h1]
                    · simp [h1, hRj]
                  | _ => exact hRj
          obtain ⟨j, hjGe, hActJ⟩ := r.fair_sendFork uStar v m hAdj hStayDR
          have hSj := r.step j
          generalize hSJ1 : r.state (j + 1) = sJ1 at hSj
          rw [hActJ] at hSj
          cases hSj with
          | sendFork =>
            have hF0 : (r.state (j + 1)).holdsFork uStar v = false := by rw [hSJ1]; simp
            have hF1' := hNeverSentUV (j + 1) (by omega); rw [hF0] at hF1'; cases hF1'
    let fKv : Fin n → Nat := fun v =>
      if h : G.adj uStar v = true then Classical.choose (hGoodEdge v h) else K0
    let Kmax := max K0 (Finset.univ.sup fKv)
    have hEnEat : ∀ m ≥ Kmax, (r.state m).dineStatus uStar = .hungry ∧
        ∀ v : Fin n, G.adj uStar v = true →
          (r.state m).holdsFork uStar v = true ∧ ¬ ((r.state m).forkClean uStar v = false ∧ (r.state m).holdsForkReq uStar v = true) := by
      intro m hm
      refine ⟨hSAllHung uStar huStarS m (le_trans (le_max_left _ _) hm), fun v hAdj => ?_⟩
      have hSpec := Classical.choose_spec (hGoodEdge v hAdj)
      have hLe : Classical.choose (hGoodEdge v hAdj) ≤ Kmax := by
        have h1 : fKv v ≤ Finset.univ.sup fKv := Finset.le_sup (f := fKv) (Finset.mem_univ v)
        have hEq : fKv v = Classical.choose (hGoodEdge v hAdj) := by simp [fKv, hAdj]
        omega
      exact hSpec.2 m (le_trans hLe hm)
    obtain ⟨m, hmGe, hActM⟩ := r.fair_enterEating uStar Kmax hEnEat
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | enterEating =>
      have hE1 : (r.state (m + 1)).dineStatus uStar = .eating := by rw [hS1]; simp [Function.update]
      have hH1 : (r.state (m + 1)).dineStatus uStar = .hungry := hSAllHung uStar huStarS (m + 1) (by omega)
      rw [hH1] at hE1; cases hE1
  -- Step 8: Finish `dp_liveness` for `i0`!
  by_contra hNeverDrink; push Not at hNeverDrink
  have hStayThirsty : ∀ m ≥ k0, (r.state m).drinkStatus i0 = .thirsty := by
    intro m hm
    induction m with
    | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hThirsty0
    | succ m' ihm =>
      rcases Nat.eq_or_lt_of_le hm with rfl | hLt
      · exact hThirsty0
      · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m'
        generalize hActM : r.act m' = aM at hSm
        generalize hS1 : r.state (m' + 1) = s1 at hSm
        cases hSm with
        | enterThirsty x _ hTr _ _ =>
          by_cases hx : i0 = x
          · subst hx; rw [hTm] at hTr; cases hTr
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | enterDrinking x _ _ =>
          by_cases hx : i0 = x
          · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNeverDrink (m' + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | exitDrinking x hDr =>
          by_cases hx : i0 = x
          · subst hx; rw [hTm] at hDr; cases hDr
          · dsimp only; rw [Function.update_of_ne hx]; exact hTm
        | _ => exact hTm
  cases hD0 : (r.state k0).dineStatus i0 with
  | eating =>
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 k0 hD0 hThirsty0
    exact hNeverDrink K hKGe hDK
  | hungry =>
    obtain ⟨kE, hkEGe, hEE⟩ := hHungryEats i0 k0 hD0
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 kE hEE (hStayThirsty kE hkEGe)
    exact hNeverDrink K (le_trans hkEGe hKGe) hDK
  | thinking =>
    have hExHung : ∃ kH ≥ k0, (r.state kH).dineStatus i0 = .hungry := by
      by_contra hNoH; push Not at hNoH
      have hStayTh : ∀ m ≥ k0, (r.state m).dineStatus i0 = .thinking ∧ (r.state m).drinkStatus i0 = .thirsty := by
        intro m hm
        refine ⟨?_, hStayThirsty m hm⟩
        induction m with
        | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact hD0
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact hD0
          · have hThm := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterHungry x _ _ =>
              by_cases hx : i0 = x
              · subst hx; exact absurd (by rw [hS1]; simp [Function.update]) (hNoH (m' + 1) (by omega))
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | enterEating x hH _ =>
              by_cases hx : i0 = x
              · subst hx; rw [hThm] at hH; cases hH
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | exitEating x hE _ =>
              by_cases hx : i0 = x
              · subst hx; rw [hThm] at hE; cases hE
              · dsimp only; rw [Function.update_of_ne hx]; exact hThm
            | _ => exact hThm
      obtain ⟨m, hmGe, hActM⟩ := r.fair_enterHungry i0 k0 hStayTh
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | enterHungry => exact hNoH (m + 1) (by omega) (by rw [hS1]; simp [Function.update])
    obtain ⟨kH, hkHGe, hHH⟩ := hExHung
    obtain ⟨kE, hkEGe, hEE⟩ := hHungryEats i0 kH hHH
    obtain ⟨K, hKGe, hDK⟩ := hEatThirstyDrinks i0 kE hEE (hStayThirsty kE (le_trans hkHGe hkEGe))
    exact hNeverDrink K (le_trans hkHGe (le_trans hkEGe hKGe)) hDK
```

#### dp_mutex_safety

No two adjacent philosophers simultaneously drink while both needing their shared bottle {u, v}.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkDrinking.lean#L1183)

```lean
/-- **Chandy–Misra (1984) Drinking Mutual Exclusion Safety (Lynch §20.2.5)**:
    No two adjacent philosophers simultaneously drink while both needing their
    shared bottle `{u, v}`. -/
theorem dp_mutex_safety {n : Nat} (G : BottleGraph n) {s : DPConfig n}
    (hReach : DPReach G s) {u v : Fin n} (hAdj : G.adj u v = true)
    (huD : s.drinkStatus u = .drinking) (hvD : s.drinkStatus v = .drinking)
    (huN : s.needed u v = true) (hvN : s.needed v u = true) : False := by
  have hInv := dpInv_reach hReach
  have hBu := hInv.drinking_holds u huD v huN
  have hBv := hInv.drinking_holds v hvD u hvN
  have hSum := hInv.bottle_sum u v hAdj
  simp [hBu, hBv] at hSum; omega
```

#### ra_message_accounting

Adds one unsent reply for each undelivered request or deferred reply to the observed sends. The total is exactly 2(n − 1) per attempt.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1336)

```lean
/-- Exact message conservation for Ricart–Agrawala (1981):
    `reqSends + replySends + raPendingReplies = 2 * (n - 1) * numTries`. -/
theorem ra_message_accounting {n : Nat} {s : RAConfig n} (hReach : RAReach n s) :
    raTotalSends s + raPendingReplies s = 2 * (n - 1) * s.numTries := by
  have hInv := raInv_reach hReach
  have hReq := hInv.req_count
  have hRep : s.replySends + raPendingReplies s = s.reqSends := hInv.reply_balance
  have hTwo : 2 * (n - 1) * s.numTries = (n - 1) * s.numTries + (n - 1) * s.numTries := by ring
  unfold raTotalSends
  omega
```

#### ra_message_complexity

Every prefix has exactly (n − 1) request sends per attempt and at most as many reply sends. An attempt may send requests before it enters.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1314)

```lean
/-- **Ricart–Agrawala (1981) `2(n − 1)` Message Complexity (Lynch §20.1.5)**:
    In every reachable configuration, `reqSends = (n - 1) * numTries`,
    `replySends ≤ reqSends`, and `reqSends + replySends ≤ 2 * (n - 1) * numTries`.
    The denominator counts attempts, including those still waiting to enter. -/
theorem ra_message_complexity {n : Nat} {s : RAConfig n} (hReach : RAReach n s) :
    s.reqSends = (n - 1) * s.numTries ∧
    s.replySends ≤ s.reqSends ∧
    s.reqSends + s.replySends ≤ 2 * (n - 1) * s.numTries := by
  have hInv := raInv_reach hReach
  have h1 := hInv.req_count
  have h2 := hInv.reply_balance
  have h3 : 2 * (n - 1) * s.numTries = 2 * ((n - 1) * s.numTries) := by ring
  refine ⟨h1, by omega, by omega⟩
```

#### ra_messages_at_completed_entries

Counts actual entry actions in a legal initialized history. If nobody is still trying, all attempts have entered and total sends are exactly 2(n − 1) per entry.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1497)

```lean
/-- **Ricart–Agrawala (1981) Exact `2 * (n - 1)` Messages per Completed Entry**:
    When no attempts remain in `.trying`, total messages sent equal exactly
    `2 * (n - 1) * raEnterCritCount as`. -/
theorem ra_messages_at_completed_entries {n : Nat} {s : RAConfig n} {as : List (RAAction n)}
    (hSteps : RASteps n (raInit n) as s)
    (hNoTrying : ∀ i : Fin n, s.status i ≠ .trying) :
    raTotalSends s = 2 * (n - 1) * raEnterCritCount as := by
  have hReach : RAReach n s := hSteps.to_raReach
  have hCons := ra_message_accounting hReach
  have hPend := ra_pendingReplies_eq_zero_of_no_trying hReach hNoTrying
  have hEntries := ra_entries_eq_tries_of_no_trying hSteps hNoTrying
  rw [hEntries]
  omega
```

#### ra_mutex_liveness

Once a trying process’s request is delivered to all peers, their Lamport clocks strictly exceed its timestamp, bounding the set of higher-priority contenders and guaranteeing eventual critical-section entry.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1568)

```lean
/-- **Ricart–Agrawala (1981) Mutual Exclusion Liveness (Lynch §20.1.5)**:
    In any weakly fair run `r`, every process `i0` in `.trying` at step `k0`
    eventually enters `.crit` (lockout-freedom). -/
theorem ra_mutex_liveness {n : Nat} (r : RAFairRun n)
    (i0 : Fin n) (k0 : Nat) (hTry0 : (r.state k0).status i0 = .trying) :
    ∃ K ≥ k0, (r.state K).status i0 = .crit := by
  classical
  -- Step 1: Any process `c` in `.crit` at step `k` eventually exits `.crit`!
  have hCritExits : ∀ (c : Fin n) (k : Nat), (r.state k).status c = .crit →
      ∃ k1 > k, (r.state k1).status c = .rem := by
    intro c k hCk
    by_contra hNo
    push Not at hNo
    have hStayC : ∀ m ≥ k, (r.state m).status c = .crit := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hCk
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact hCk
        · have hCm := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : c = i
            · subst hi; rw [hCm] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
          | recvReq _ _ _ _ _ _ => exact hCm
          | recvReply _ _ _ _ => exact hCm
          | enterCrit i _ _ =>
            by_cases hi : c = i
            · subst hi; simp [Function.update]
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
          | exitCrit i _ =>
            by_cases hi : c = i
            · subst hi
              have hR : (r.state (m' + 1)).status c = .rem := by rw [hS1]; simp [Function.update]
              exact absurd hR (hNo (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hi]; exact hCm
    obtain ⟨m, hmGe, hActM⟩ := r.fair_exitCrit c k hStayC
    have hSm := r.step m
    generalize hS1 : r.state (m + 1) = s1 at hSm
    rw [hActM] at hSm
    cases hSm with
    | exitCrit _ =>
      have hR : (r.state (m + 1)).status c = .rem := by rw [hS1]; simp [Function.update]
      exact hNo (m + 1) (by omega) hR
  -- Step 2: Any process `u` in `.trying` at step `k` with `reqTS = t` that stays in `.trying` forever
  -- eventually gets its request processed by EVERY `j ≠ u`, which guarantees `clock j > t`!
  have hReqDelivered : ∀ (u j : Fin n) (k : Nat), u ≠ j →
      (∀ m ≥ k, (r.state m).status u = .trying) →
      ∃ k1 ≥ k, (r.state k1).reqWire u j = [] ∧ (r.state k1).reqTS u < (r.state k1).clock j := by
    intro u j k huj hTryU
    have hInvK := raInv_reach (raFairRun_reach r k)
    have hTSConst : ∀ m ≥ k, (r.state m).reqTS u = (r.state k).reqTS u := by
      intro m hm
      induction m with
      | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; rfl
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · rfl
        · have hPrev := ihm (Nat.lt_succ_iff.mp hLt)
          have hTryM := hTryU m' (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : u = i
            · subst hi; rw [hTryM] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi]; exact hPrev
          | recvReq _ _ _ _ _ _ => exact hPrev
          | recvReply _ _ _ _ => exact hPrev
          | enterCrit _ _ _ => exact hPrev
          | exitCrit _ _ => exact hPrev
    by_cases hEmptyK : (r.state k).reqWire u j = []
    · have hBal := hInvK.pair_balance u j huj
      rw [hTryU k le_rfl, hEmptyK] at hBal; simp at hBal
      have hSeen : (r.state k).deferred j u = true ∨ (r.state k).replyWire j u > 0 ∨ (r.state k).repliesRecvd u j = true := by
        cases hD : (r.state k).deferred j u <;> cases hR : (r.state k).repliesRecvd u j <;> simp [hD, hR] at hBal ⊢
        omega
      exact ⟨k, le_rfl, hEmptyK, hInvK.seen_clock_gt j u huj.symm hSeen⟩
    · have hExRecv : ∃ m ≥ k, ∃ ts, r.act m = .recvReq u j ts := by
        by_contra hNo
        have hStayNE : ∀ m ≥ k, (r.state m).reqWire u j ≠ [] := by
          intro m hm
          induction m with
          | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact hEmptyK
          | succ m' ihm =>
            rcases Nat.eq_or_lt_of_le hm with rfl | hLt
            · exact hEmptyK
            · have hNE := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m'
              generalize hActM : r.act m' = aM at hSm
              generalize hS1 : r.state (m' + 1) = s1 at hSm
              cases hSm with
              | enterTry i _ =>
                dsimp only
                by_cases h1 : u = i ∧ j ≠ i
                · simp [h1]
                · simp [h1, hNE]
              | recvReq i' j' ts _ _ _ =>
                by_cases h1 : u = i' ∧ j = j'
                · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, ts, hActM⟩ hNo
                · dsimp only; simp [h1, hNE]
              | recvReply _ _ _ _ => exact hNE
              | enterCrit _ _ _ => exact hNE
              | exitCrit _ _ => exact hNE
        exact hNo (r.fair_recvReq u j k huj hStayNE)
      obtain ⟨m, hmGe, ts, hActM⟩ := hExRecv
      have hInvM := raInv_reach (raFairRun_reach r m)
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | recvReq =>
        rename_i rest _ hWire
        have hBalM := hInvM.pair_balance u j huj
        rw [hTryU m hmGe, hWire, List.length_cons] at hBalM; simp at hBalM
        have hRestNil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hTsEq : ts = (r.state m).reqTS u := hInvM.req_ts_eq u j ts (by rw [hWire]; simp)
        refine ⟨m + 1, by omega, ?_, ?_⟩
        · rw [hS1]; simp [hRestNil]
        · rw [hS1]; dsimp only; rw [Function.update_self, ← hTsEq]; omega
  -- Step 3: Now prove `ra_mutex_liveness` by strong induction on the number of processes `j`
  -- that can EVER have higher priority than `(t, u)`!
  -- Specifically, prove a general helper: if `u` is in `.trying` at `k` with `reqTS u = t`,
  -- AND EVERY `j ≠ u` satisfies `t < (r.state k).clock j`, then `u` eventually enters `.crit`!
  -- (By induction on `D = (Finset.univ.filter (fun j => j ≠ u ∧ (r.state k).status j ≠ .rem ∧ raLt (r.state k).reqTS j j t u)).card`!)
  have hEnterOnceSeen : ∀ D : Nat, ∀ (u : Fin n) (k : Nat),
      (r.state k).status u = .trying →
      (∀ j : Fin n, j ≠ u → (r.state k).reqTS u < (r.state k).clock j) →
      (Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state k).status j ≠ .rem ∧
        raLt ((r.state k).reqTS j) j ((r.state k).reqTS u) u)).card ≤ D →
      ∃ K ≥ k, (r.state K).status u = .crit := by
    intro D
    induction D with
    | zero =>
      intro u k hTryU hClkGt hCard0
      by_contra hNeverU
      push Not at hNeverU
      have hTryAll : ∀ m ≥ k, (r.state m).status u = .trying ∧ (r.state m).reqTS u = (r.state k).reqTS u := by
        intro m hm
        induction m with
        | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTryU, rfl⟩
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with rfl | hLt
          · exact ⟨hTryU, rfl⟩
          · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i hRem =>
              by_cases hi : u = i
              · subst hi; rw [hTm] at hRem; cases hRem
              · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
            | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
            | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
            | enterCrit i _ _ =>
              by_cases hi : u = i
              · subst hi
                have hC : (r.state (m' + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
                exact absurd hC (hNeverU (m' + 1) (by omega))
              · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
            | exitCrit i hCrit =>
              by_cases hi : u = i
              · subst hi; rw [hTm] at hCrit; cases hCrit
              · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
      -- No `j ≠ u` EVER has higher priority than `u` for any `m ≥ k`!
      have hNoHigher : ∀ m ≥ k, ∀ j : Fin n, j ≠ u →
          (r.state m).status j ≠ .rem → ¬ raLt ((r.state m).reqTS j) j ((r.state k).reqTS u) u := by
        intro m hm
        induction m with
        | zero =>
          have : k = 0 := Nat.le_zero.mp hm; subst this
          intro j hju hSj hLt
          have hMem : j ∈ Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state 0).status x ≠ .rem ∧
              raLt ((r.state 0).reqTS x) x ((r.state 0).reqTS u) u) := by
            simp [hju, hSj, hLt]
          have hPos : 0 < (Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state 0).status x ≠ .rem ∧
              raLt ((r.state 0).reqTS x) x ((r.state 0).reqTS u) u)).card := Finset.card_pos.mpr ⟨j, hMem⟩
          omega
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hm with hEqK | hLtM
          · subst hEqK
            intro j hju hSj hLt
            have hMem : j ∈ Finset.univ.filter (fun x : Fin n => x ≠ u ∧ (r.state (m' + 1)).status x ≠ .rem ∧
                raLt ((r.state (m' + 1)).reqTS x) x ((r.state (m' + 1)).reqTS u) u) := by
              simp [hju, hSj, hLt]
            have hPos := Finset.card_pos.mpr ⟨j, hMem⟩; omega
          · have hPrev := ihm (Nat.lt_succ_iff.mp hLtM)
            intro j hju hSj hLt
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i _ =>
              by_cases hji : j = i
              · subst hji
                have hClkM : (r.state k).reqTS u < (r.state m').clock j :=
                  lt_of_lt_of_le (hClkGt j hju) (ra_clock_mono r j (Nat.lt_succ_iff.mp hLtM))
                have hTSNew : (r.state (m' + 1)).reqTS j = (r.state m').clock j + 1 := by
                  rw [hS1]; simp [Function.update]
                rw [hTSNew] at hLt; unfold raLt at hLt; omega
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj hLt
                exact hPrev j hju hSj hLt
            | recvReq _ _ _ _ _ _ => rw [hS1] at hSj hLt; exact hPrev j hju hSj hLt
            | recvReply _ _ _ _ => rw [hS1] at hSj hLt; exact hPrev j hju hSj hLt
            | enterCrit i hTryI _ =>
              by_cases hji : j = i
              · subst hji; rw [hS1] at hLt; exact hPrev j hju (by simp [hTryI]) hLt
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj
                exact hPrev j hju hSj hLt
            | exitCrit i _ =>
              by_cases hji : j = i
              · subst hji; rw [hS1] at hSj; simp [Function.update] at hSj
              · rw [hS1] at hSj hLt; dsimp only at hSj hLt
                rw [Function.update_of_ne hji] at hSj
                exact hPrev j hju hSj hLt
      -- Therefore EVERY `j ≠ u` eventually sends its reply and `u` receives it (`repliesRecvd u j = true`)!
      have hRecvdEventually : ∀ j : Fin n, j ≠ u → ∃ kj ≥ k, (r.state kj).repliesRecvd u j = true := by
        intro j hju
        -- Wait until `reqWire u j = []`!
        obtain ⟨k1, hk1Ge, hWEmpty, _⟩ := hReqDelivered u j k hju.symm (fun m hm => (hTryAll m hm).1)
        -- Helper: `repliesRecvd u j = true` is permanent while `u` stays in `.trying`!
        -- Check `pair_balance` at `k1`: either `repliesRecvd u j = true`, `replyWire j u > 0`, or `deferred j u = true`!
        have hInv1 := raInv_reach (raFairRun_reach r k1)
        have hBal1 := hInv1.pair_balance u j hju.symm
        rw [(hTryAll k1 hk1Ge).1, hWEmpty] at hBal1; simp at hBal1
        -- Helper: if `replyWire j u > 0` at `k2 ≥ k`, then `u` eventually receives it!
        have hFromReplyWire : ∀ k2 ≥ k, (r.state k2).replyWire j u > 0 →
            ∃ k3 ≥ k, (r.state k3).repliesRecvd u j = true := by
          intro k2 hk2 hRW2
          have hExRR : ∃ m ≥ k2, r.act m = .recvReply j u := by
            by_contra hNoRR
            have hStayRW : ∀ m ≥ k2, (r.state m).replyWire j u > 0 := by
              intro m hm
              induction m with
              | zero => have : k2 = 0 := Nat.le_zero.mp hm; subst this; exact hRW2
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLt
                · exact hRW2
                · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | enterTry _ _ => exact hWm
                  | recvReq i' j' _ _ _ _ =>
                    dsimp only
                    by_cases h1 : j = j' ∧ u = i'
                    · rcases h1 with ⟨rfl, rfl⟩; simp only [and_self, ite_true]; split_ifs <;> omega
                    · simp [h1, hWm]
                  | recvReply j' i' _ _ =>
                    by_cases h1 : j = j' ∧ u = i'
                    · rcases h1 with ⟨rfl, rfl⟩; exact absurd ⟨m', Nat.lt_succ_iff.mp hLt, hActM⟩ hNoRR
                    · dsimp only; simp [h1, hWm]
                  | enterCrit _ _ _ => exact hWm
                  | exitCrit i' _ =>
                    dsimp only
                    by_cases h1 : j = i' ∧ (r.state m').deferred i' u = true
                    · simp [h1]
                    · simp [h1, hWm]
            exact hNoRR (r.fair_recvReply j u k2 hju.symm hStayRW)
          obtain ⟨m, hmGe, hActM⟩ := hExRR
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | recvReply _ _ => exact ⟨m + 1, by omega, by rw [hS1]; simp⟩
        by_cases hR1 : (r.state k1).repliesRecvd u j = true
        · exact ⟨k1, hk1Ge, hR1⟩
        · by_cases hRW1 : (r.state k1).replyWire j u > 0
          · exact hFromReplyWire k1 hk1Ge hRW1
          · -- Must have `deferred j u = true` at `k1`!
            have hDef1 : (r.state k1).deferred j u = true := by
              cases hd : (r.state k1).deferred j u <;> simp [hd, hR1] at hBal1 ⊢; omega
            have hCritJ : (r.state k1).status j = .crit := by
              rcases hInv1.deferred_sound j u hju hDef1 with hC | ⟨hT, hLt⟩
              · exact hC
              · rw [(hTryAll k1 hk1Ge).2] at hLt
                exact absurd hLt (hNoHigher k1 hk1Ge j hju (by simp [hT]))
            obtain ⟨k2, hk2Gt, hRemJ⟩ := hCritExits j k1 hCritJ
            have hReqStillEmpty : ∀ m ≥ k1, (r.state m).reqWire u j = [] := by
              intro m hm
              induction m with
              | zero => have : k1 = 0 := Nat.le_zero.mp hm; subst this; exact hWEmpty
              | succ m' ihm =>
                rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
                · exact hWEmpty
                · have hEm := ihm (Nat.lt_succ_iff.mp hLtM)
                  have hTryM := (hTryAll m' (le_trans hk1Ge (Nat.lt_succ_iff.mp hLtM))).1
                  have hSm := r.step m'
                  generalize hActM : r.act m' = aM at hSm
                  generalize hS1 : r.state (m' + 1) = s1 at hSm
                  cases hSm with
                  | enterTry i hRem =>
                    by_cases hi : u = i
                    · subst hi; rw [hTryM] at hRem; cases hRem
                    · dsimp only; have hNot : ¬ (u = i ∧ j ≠ i) := fun h => hi h.1; simp [hNot, hEm]
                  | recvReq i' j' _ _ _ hW =>
                    by_cases h1 : u = i' ∧ j = j'
                    · rcases h1 with ⟨rfl, rfl⟩; rw [hEm] at hW; cases hW
                    · dsimp only; simp [h1, hEm]
                  | recvReply _ _ _ _ => exact hEm
                  | enterCrit _ _ _ => exact hEm
                  | exitCrit _ _ => exact hEm
            have hInv2 := raInv_reach (raFairRun_reach r k2)
            have hDef2F : (r.state k2).deferred j u = false := by
              cases hd : (r.state k2).deferred j u with
              | false => rfl
              | true =>
                rcases hInv2.deferred_sound j u hju hd with hC | ⟨hT, _⟩
                · rw [hRemJ] at hC; cases hC
                · rw [hRemJ] at hT; cases hT
            have hBal2 := hInv2.pair_balance u j hju.symm
            rw [(hTryAll k2 (by omega)).1, hReqStillEmpty k2 (by omega), hDef2F] at hBal2; simp at hBal2
            by_cases hR2 : (r.state k2).repliesRecvd u j = true
            · exact ⟨k2, by omega, hR2⟩
            · have hRW2 : (r.state k2).replyWire j u > 0 := by simp [hR2] at hBal2; omega
              exact hFromReplyWire k2 (by omega) hRW2
      have hRecvdPersist : ∀ j : Fin n, ∀ k1 k2, k ≤ k1 → k1 ≤ k2 →
          (r.state k1).repliesRecvd u j = true → (r.state k2).repliesRecvd u j = true := by
        intro j k1 k2 hk1 hk12 hR1
        induction k2 with
        | zero => have : k1 = 0 := Nat.le_zero.mp hk12; subst this; exact hR1
        | succ m' ihm =>
          rcases Nat.eq_or_lt_of_le hk12 with rfl | hLtM
          · exact hR1
          · have hRm := ihm (Nat.lt_succ_iff.mp hLtM)
            have hTryM := (hTryAll m' (le_trans hk1 (Nat.lt_succ_iff.mp hLtM))).1
            have hSm := r.step m'
            generalize hActM : r.act m' = aM at hSm
            generalize hS1 : r.state (m' + 1) = s1 at hSm
            cases hSm with
            | enterTry i hRem =>
              by_cases hi : u = i
              · subst hi; rw [hTryM] at hRem; cases hRem
              · dsimp only; simp [hi, hRm]
            | recvReq _ _ _ _ _ _ => exact hRm
            | recvReply j' i' _ _ =>
              dsimp only
              by_cases h1 : u = i' ∧ j = j'
              · simp [h1]
              · simp [h1, hRm]
            | enterCrit _ _ _ => exact hRm
            | exitCrit i hCrit =>
              by_cases hi : u = i
              · subst hi; rw [hTryM] at hCrit; cases hCrit
              · dsimp only; simp [hi, hRm]
      have hUniform : ∃ Kmax ≥ k, ∀ j : Fin n, j ≠ u → (r.state Kmax).repliesRecvd u j = true := by
        let fK : Fin n → Nat := fun j =>
          if h : j ≠ u then Classical.choose (hRecvdEventually j h) else k
        let Kmax := Finset.univ.sup (fun j : Fin n => max k (fK j))
        refine ⟨max k Kmax, le_max_left _ _, fun j hju => ?_⟩
        have hSpec := Classical.choose_spec (hRecvdEventually j hju)
        have hLe : fK j ≤ max k Kmax := by
          have h1 : max k (fK j) ≤ Kmax := Finset.le_sup (f := fun x : Fin n => max k (fK x)) (Finset.mem_univ j)
          exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
        have hEqFK : fK j = Classical.choose (hRecvdEventually j hju) := by simp [fK, hju]
        rw [hEqFK] at hLe
        exact hRecvdPersist j _ (max k Kmax) hSpec.1 hLe hSpec.2
      obtain ⟨Kmax, hKmaxGe, hAllR⟩ := hUniform
      have hStayAll : ∀ m ≥ Kmax, (r.state m).status u = .trying ∧ ∀ j, j ≠ u → (r.state m).repliesRecvd u j = true :=
        fun m hm => ⟨(hTryAll m (le_trans hKmaxGe hm)).1, fun j hju =>
          hRecvdPersist j Kmax m hKmaxGe hm (hAllR j hju)⟩
      obtain ⟨m, hmGe, hActM⟩ := r.fair_enterCrit u Kmax hStayAll
      have hSm := r.step m
      generalize hS1 : r.state (m + 1) = s1 at hSm
      rw [hActM] at hSm
      cases hSm with
      | enterCrit _ _ =>
        have hC : (r.state (m + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
        exact hNeverU (m + 1) (by omega) hC
    | succ D' ih =>
      intro u k hTryU hClkGt hCardLe
      let S : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state k).status j ≠ .rem ∧
        raLt ((r.state k).reqTS j) j ((r.state k).reqTS u) u)
      by_cases hEmpty : S = ∅
      · exact ih u k hTryU hClkGt (by change S.card ≤ D'; rw [hEmpty]; simp)
      · have hSNE : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hEmpty
        let key : Fin n → Nat := fun j => (r.state k).reqTS j * n + j.1
        obtain ⟨v, hvS, hvMin⟩ := Finset.exists_min_image S key hSNE
        have hvSpec := (Finset.mem_filter.mp hvS).2
        have hvNeU : v ≠ u := hvSpec.1
        have hvNeRem : (r.state k).status v ≠ .rem := hvSpec.2.1
        have hvLtU : raLt ((r.state k).reqTS v) v ((r.state k).reqTS u) u := hvSpec.2.2
        by_cases hEarly : ∃ K ≥ k, (r.state K).status u = .crit
        · exact hEarly
        · push Not at hEarly
          have hTryUAll : ∀ m ≥ k, (r.state m).status u = .trying ∧ (r.state m).reqTS u = (r.state k).reqTS u := by
            intro m hm
            induction m with
            | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTryU, rfl⟩
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact ⟨hTryU, rfl⟩
              · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
                | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hEarly (m' + 1) (by omega))
                  · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                | exitCrit i hCrit =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hCrit; cases hCrit
                  · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          have hAheadSub : ∀ m ≥ k, ∀ x : Fin n,
              x ≠ u → (r.state m).status x ≠ .rem →
              raLt ((r.state m).reqTS x) x ((r.state k).reqTS u) u →
              x ∈ S ∧ (r.state m).reqTS x = (r.state k).reqTS x := by
            intro m hm
            induction m with
            | zero =>
              have : k = 0 := Nat.le_zero.mp hm; subst this
              intro x hxu hSx hLt; exact ⟨by simp [S, hxu, hSx, hLt], rfl⟩
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
              · intro x hxu hSx hLt; exact ⟨by simp [S, hxu, hSx, hLt], rfl⟩
              · have hPrev := ihm (Nat.lt_succ_iff.mp hLtM)
                intro x hxu hSx hLt
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i _ =>
                  by_cases hxi : x = i
                  · subst hxi
                    have hClkM : (r.state k).reqTS u < (r.state m').clock x :=
                      lt_of_lt_of_le (hClkGt x hxu) (ra_clock_mono r x (Nat.lt_succ_iff.mp hLtM))
                    have hTSNew : (r.state (m' + 1)).reqTS x = (r.state m').clock x + 1 := by
                      rw [hS1]; simp [Function.update]
                    rw [hTSNew] at hLt; unfold raLt at hLt; omega
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt
                    rw [Function.update_of_ne hxi] at hSx hLt
                    have ⟨h1, h2⟩ := hPrev x hxu hSx hLt
                    refine ⟨h1, ?_⟩
                    dsimp only; rw [Function.update_of_ne hxi]; exact h2
                | recvReq _ _ _ _ _ _ => rw [hS1] at hSx hLt; exact hPrev x hxu hSx hLt
                | recvReply _ _ _ _ => rw [hS1] at hSx hLt; exact hPrev x hxu hSx hLt
                | enterCrit i hTryI _ =>
                  by_cases hxi : x = i
                  · subst hxi; rw [hS1] at hLt; exact hPrev x hxu (by simp [hTryI]) hLt
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt; rw [Function.update_of_ne hxi] at hSx
                    exact hPrev x hxu hSx hLt
                | exitCrit i _ =>
                  by_cases hxi : x = i
                  · subst hxi; rw [hS1] at hSx; simp [Function.update] at hSx
                  · rw [hS1] at hSx hLt; dsimp only at hSx hLt; rw [Function.update_of_ne hxi] at hSx
                    exact hPrev x hxu hSx hLt
          have hVExits : ∃ kEnd ≥ k, (r.state kEnd).status v = .rem := by
            cases hStV : (r.state k).status v with
            | rem => exact absurd hStV hvNeRem
            | crit =>
              obtain ⟨k1, hk1Gt, hRemV⟩ := hCritExits v k hStV
              exact ⟨k1, by omega, hRemV⟩
            | trying =>
              by_cases hVCrit : ∃ kC ≥ k, (r.state kC).status v = .crit
              · obtain ⟨kC, hkCGe, hCV⟩ := hVCrit
                obtain ⟨k1, hk1Gt, hRemV⟩ := hCritExits v kC hCV
                exact ⟨k1, by omega, hRemV⟩
              · push Not at hVCrit
                have hTryVAll : ∀ m ≥ k, (r.state m).status v = .trying ∧ (r.state m).reqTS v = (r.state k).reqTS v := by
                  intro m hm
                  induction m with
                  | zero => have : k = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hStV, rfl⟩
                  | succ m' ihm =>
                    rcases Nat.eq_or_lt_of_le hm with rfl | hLtM
                    · exact ⟨hStV, rfl⟩
                    · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLtM)
                      have hSm := r.step m'
                      generalize hActM : r.act m' = aM at hSm
                      generalize hS1 : r.state (m' + 1) = s1 at hSm
                      cases hSm with
                      | enterTry i hRem =>
                        by_cases hi : v = i
                        · subst hi; rw [hTm] at hRem; cases hRem
                        · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                      | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
                      | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
                      | enterCrit i _ _ =>
                        by_cases hi : v = i
                        · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hVCrit (m' + 1) (by omega))
                        · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                      | exitCrit i hCrit =>
                        by_cases hi : v = i
                        · subst hi; rw [hTm] at hCrit; cases hCrit
                        · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
                have hAllSeenV : ∃ kV ≥ k, ∀ j : Fin n, j ≠ v → (r.state kV).reqTS v < (r.state kV).clock j := by
                  let fK : Fin n → Nat := fun j =>
                    if h : j ≠ v then Classical.choose (hReqDelivered v j k h.symm (fun m hm => (hTryVAll m hm).1)) else k
                  let kV := max k (Finset.univ.sup (fun j : Fin n => max k (fK j)))
                  refine ⟨kV, le_max_left _ _, fun j hjv => ?_⟩
                  have hSpec := Classical.choose_spec (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1))
                  have hLe : Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)) ≤ kV := by
                    have h1 : max k (fK j) ≤ Finset.univ.sup (fun x : Fin n => max k (fK x)) :=
                      Finset.le_sup (f := fun x : Fin n => max k (fK x)) (Finset.mem_univ j)
                    have hEq : fK j = Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)) := by simp [fK, hjv]
                    rw [← hEq]; exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
                  have hTS1 : (r.state kV).reqTS v = (r.state (Classical.choose (hReqDelivered v j k hjv.symm (fun m hm => (hTryVAll m hm).1)))).reqTS v := by
                    rw [(hTryVAll kV (le_max_left _ _)).2, (hTryVAll _ hSpec.1).2]
                  rw [hTS1]
                  exact lt_of_lt_of_le hSpec.2.2 (ra_clock_mono r j hLe)
                obtain ⟨kV, hkVGe, hClkV⟩ := hAllSeenV
                have hCardV0 : (Finset.univ.filter (fun j : Fin n => j ≠ v ∧ (r.state kV).status j ≠ .rem ∧
                    raLt ((r.state kV).reqTS j) j ((r.state kV).reqTS v) v)).card ≤ 0 := by
                  rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro j _ ⟨hjv, hSj, hLtV⟩
                  rw [(hTryVAll kV hkVGe).2] at hLtV
                  have hLtU' : raLt ((r.state kV).reqTS j) j ((r.state k).reqTS u) u := raLt_trans hLtV hvLtU
                  by_cases hju : j = u
                  · subst hju; rw [(hTryUAll kV hkVGe).2] at hLtU'; exact raLt_irrefl _ _ hLtU'
                  · obtain ⟨hjInS, hjTSEq⟩ := hAheadSub kV hkVGe j hju hSj hLtU'
                    rw [hjTSEq] at hLtV
                    have hKeyLe : key v ≤ key j := hvMin j hjInS
                    dsimp only [key] at hKeyLe
                    unfold raLt at hLtV
                    rcases hLtV with hT | ⟨hEq, hId⟩
                    · have h1 : (r.state k).reqTS j * n + j.1 < ((r.state k).reqTS j + 1) * n := by
                        rw [Nat.add_mul, Nat.one_mul]; omega
                      have h2 : ((r.state k).reqTS j + 1) * n ≤ (r.state k).reqTS v * n :=
                        Nat.mul_le_mul_right n (Nat.succ_le_of_lt hT)
                      omega
                    · rw [hEq] at hKeyLe; omega
                obtain ⟨kC, hkCGe, hCV⟩ := ih v kV (hTryVAll kV hkVGe).1 hClkV (Nat.le_trans hCardV0 (Nat.zero_le D'))
                exact absurd hCV (hVCrit kC (le_trans hkVGe hkCGe))
          obtain ⟨kEnd, hkEndGe, hRemV⟩ := hVExits
          have hSubErase : Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state kEnd).status j ≠ .rem ∧
              raLt ((r.state kEnd).reqTS j) j ((r.state kEnd).reqTS u) u) ⊆ S.erase v := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            rw [Finset.mem_erase]
            refine ⟨?_, ?_⟩
            · intro hEq; subst hEq; exact hj.2.1 hRemV
            · rw [(hTryUAll kEnd hkEndGe).2] at hj
              exact (hAheadSub kEnd hkEndGe j hj.1 hj.2.1 hj.2.2).1
          have hCardDrop : (Finset.univ.filter (fun j : Fin n => j ≠ u ∧ (r.state kEnd).status j ≠ .rem ∧
              raLt ((r.state kEnd).reqTS j) j ((r.state kEnd).reqTS u) u)).card ≤ D' := by
            have h1 := Finset.card_le_card hSubErase
            rw [Finset.card_erase_of_mem hvS] at h1
            have hSCard : S.card ≤ D' + 1 := hCardLe
            have hSPos : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hvS⟩
            omega
          have hClkEnd : ∀ j : Fin n, j ≠ u → (r.state kEnd).reqTS u < (r.state kEnd).clock j := fun j hju => by
            rw [(hTryUAll kEnd hkEndGe).2]
            exact lt_of_lt_of_le (hClkGt j hju) (ra_clock_mono r j hkEndGe)
          obtain ⟨K, hKGe, hCritU⟩ := ih u kEnd (hTryUAll kEnd hkEndGe).1 hClkEnd hCardDrop
          exact ⟨K, le_trans hkEndGe hKGe, hCritU⟩
  by_cases hEarly : ∃ K ≥ k0, (r.state K).status i0 = .crit
  · exact hEarly
  · push Not at hEarly
    have hTry0All : ∀ m ≥ k0, (r.state m).status i0 = .trying ∧ (r.state m).reqTS i0 = (r.state k0).reqTS i0 := by
      intro m hm
      induction m with
      | zero => have : k0 = 0 := Nat.le_zero.mp hm; subst this; exact ⟨hTry0, rfl⟩
      | succ m' ihm =>
        rcases Nat.eq_or_lt_of_le hm with rfl | hLt
        · exact ⟨hTry0, rfl⟩
        · obtain ⟨hTm, hTSm⟩ := ihm (Nat.lt_succ_iff.mp hLt)
          have hSm := r.step m'
          generalize hActM : r.act m' = aM at hSm
          generalize hS1 : r.state (m' + 1) = s1 at hSm
          cases hSm with
          | enterTry i hRem =>
            by_cases hi : i0 = i
            · subst hi; rw [hTm] at hRem; cases hRem
            · dsimp only; rw [Function.update_of_ne hi, Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          | recvReq _ _ _ _ _ _ => exact ⟨hTm, hTSm⟩
          | recvReply _ _ _ _ => exact ⟨hTm, hTSm⟩
          | enterCrit i _ _ =>
            by_cases hi : i0 = i
            · subst hi; exact absurd (by rw [hS1]; simp [Function.update]) (hEarly (m' + 1) (by omega))
            · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
          | exitCrit i hCrit =>
            by_cases hi : i0 = i
            · subst hi; rw [hTm] at hCrit; cases hCrit
            · dsimp only; rw [Function.update_of_ne hi]; exact ⟨hTm, hTSm⟩
    have hAllSeen0 : ∃ k1 ≥ k0, ∀ j : Fin n, j ≠ i0 → (r.state k1).reqTS i0 < (r.state k1).clock j := by
      let fK : Fin n → Nat := fun j =>
        if h : j ≠ i0 then Classical.choose (hReqDelivered i0 j k0 h.symm (fun m hm => (hTry0All m hm).1)) else k0
      let k1 := max k0 (Finset.univ.sup (fun j : Fin n => max k0 (fK j)))
      refine ⟨k1, le_max_left _ _, fun j hji => ?_⟩
      have hSpec := Classical.choose_spec (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1))
      have hLe : Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)) ≤ k1 := by
        have h1 : max k0 (fK j) ≤ Finset.univ.sup (fun x : Fin n => max k0 (fK x)) :=
          Finset.le_sup (f := fun x : Fin n => max k0 (fK x)) (Finset.mem_univ j)
        have hEq : fK j = Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)) := by simp [fK, hji]
        rw [← hEq]; exact le_trans (le_max_right _ _) (le_trans h1 (le_max_right _ _))
      have hTS1 : (r.state k1).reqTS i0 = (r.state (Classical.choose (hReqDelivered i0 j k0 hji.symm (fun m hm => (hTry0All m hm).1)))).reqTS i0 := by
        rw [(hTry0All k1 (le_max_left _ _)).2, (hTry0All _ hSpec.1).2]
      rw [hTS1]
      exact lt_of_lt_of_le hSpec.2.2 (ra_clock_mono r j hLe)
    obtain ⟨k1, hk1Ge, hClk1⟩ := hAllSeen0
    have hCardLeN : (Finset.univ.filter (fun j : Fin n => j ≠ i0 ∧ (r.state k1).status j ≠ .rem ∧
        raLt ((r.state k1).reqTS j) j ((r.state k1).reqTS i0) i0)).card ≤ n := by
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_card (Finset.filter_subset _ _)
        _ = n := Finset.card_fin n
    obtain ⟨K, hKGe, hCrit⟩ := hEnterOnceSeen n i0 k1 (hTry0All k1 hk1Ge).1 hClk1 hCardLeN
    exact ⟨K, le_trans hk1Ge hKGe, hCrit⟩
```

#### ra_mutex_safety

Strict total ordering on (reqTS, id) with priority exclusion prevents any two distinct processes from holding all n − 1 replies simultaneously.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L1300)

```lean
/-- **Ricart–Agrawala (1981) Mutual Exclusion Safety (Lynch §20.1.5)**:
    In every reachable configuration, at most one process is in `.crit`. -/
theorem ra_mutex_safety {n : Nat} {s : RAConfig n} (hReach : RAReach n s)
    {i j : Fin n} (hi : s.status i = .crit) (hj : s.status j = .crit) : i = j := by
  have hInv := raInv_reach hReach
  by_contra hne
  have hRecIJ := hInv.crit_all_replies i hi j (Ne.symm hne)
  have hRecJI := hInv.crit_all_replies j hj i hne
  rcases raLt_trichotomy (s.reqTS i) i (s.reqTS j) j hne with hLt | hGt
  · have := (hInv.priority_excl i j hne (by simp [hi]) (by simp [hj]) hLt).2
    rw [hRecJI] at this; cases this
  · have := (hInv.priority_excl j i (Ne.symm hne) (by simp [hj]) (by simp [hi]) hGt).2
    rw [hRecIJ] at this; cases this
```

#### ring_mutex_liveness

Under weak fairness of delivery, forwarding, entry, and exit, every trying process eventually enters the critical section by clockwise ring-distance induction.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L313)

```lean
/-- **Le Lann (1977) Ring-Token Mutual Exclusion Liveness (Lynch §20.1.3)**:
    In any weakly fair run `r`, every process `i0` in `.trying` at step `k0`
    eventually enters `.crit` (lockout-freedom). -/
theorem ring_mutex_liveness {n : Nat} [NeZero n] (r : RingFairRun n)
    (i0 : Fin n) (k0 : Nat) (hTry0 : (r.state k0).status i0 = .trying) :
    ∃ K ≥ k0, (r.state K).status i0 = .crit := by
  classical
  by_contra hNever
  push Not at hNever
  -- `i0` stays in `.trying` forever after `k0`!
  have hTryAll : ∀ k ≥ k0, (r.state k).status i0 = .trying := by
    intro k hk
    induction k with
    | zero => have : k0 = 0 := Nat.le_zero.mp hk; subst this; exact hTry0
    | succ m ih =>
      rcases Nat.eq_or_lt_of_le hk with rfl | hLt
      · exact hTry0
      · have hPm := ih (Nat.lt_succ_iff.mp hLt)
        have hSm := r.step m
        generalize hActM : r.act m = aM at hSm
        generalize hS1 : r.state (m + 1) = s1 at hSm
        cases hSm with
        | enterTry i hRem =>
          by_cases hi : i0 = i
          · subst hi; rw [hPm] at hRem; cases hRem
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | enterCrit i _ _ =>
          by_cases hi : i0 = i
          · subst hi
            have hC : (r.state (m + 1)).status i0 = .crit := by rw [hS1]; simp [Function.update]
            exact absurd hC (hNever (m + 1) (by omega))
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | exitCrit i hCrit =>
          by_cases hi : i0 = i
          · subst hi; rw [hPm] at hCrit; cases hCrit
          · dsimp only; rw [Function.update_of_ne hi]; exact hPm
        | passToken _ _ _ => exact hPm
        | recvToken _ _ => exact hPm
  -- Helper: from any step `k ≥ k0`, if node `u` holds the token, then `i0` eventually enters `.crit`
  -- (by induction on `d = ringDist u i0`)!
  have hHoldContra : ∀ d : Nat, ∀ k ≥ k0, ∀ u : Fin n,
      (r.state k).holdsToken u = true → ringDist u i0 = d → False := by
    intro d
    induction d with
    | zero =>
      intro k hk u hTok hDist0
      have huEq : u = i0 := by
        by_contra hne
        have := ringDist_next (n := n) hne
        omega
      rw [huEq] at hTok
      -- `i0` holds the token AND is in `.trying` forever, so `enterCrit i0` stays enabled forever!
      have hStayTok : ∀ j ≥ k, (r.state j).status i0 = .trying ∧ (r.state j).holdsToken i0 = true := by
        intro j hj
        refine ⟨hTryAll j (le_trans hk hj), ?_⟩
        induction j with
        | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact hTok
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact hTok
          · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
            have hTryM := hTryAll m (le_trans hk (Nat.lt_succ_iff.mp hLt))
            have hSm := r.step m
            generalize hActM : r.act m = aM at hSm
            generalize hS1 : r.state (m + 1) = s1 at hSm
            cases hSm with
            | enterTry _ _ => exact hTm
            | enterCrit _ _ _ => exact hTm
            | exitCrit i hCrit =>
              by_cases hi : i0 = i
              · subst hi; rw [hTryM] at hCrit; cases hCrit
              · dsimp only; rw [Function.update_of_ne hi]; exact hTm
            | passToken i hRem _ =>
              by_cases hi : i0 = i
              · subst hi; rw [hTryM] at hRem; cases hRem
              · dsimp only; rw [Function.update_of_ne hi]; exact hTm
            | recvToken i _ =>
              dsimp only
              by_cases hi : i0 = ringNext i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hTm
      obtain ⟨j, hjGe, hActJ⟩ := r.fair_enterCrit i0 k hStayTok
      have hSj := r.step j
      generalize hS1 : r.state (j + 1) = s1 at hSj
      rw [hActJ] at hSj
      cases hSj with
      | enterCrit _ _ =>
        have hC : (r.state (j + 1)).status i0 = .crit := by rw [hS1]; simp [Function.update]
        exact hNever (j + 1) (by omega) hC
    | succ d' ih =>
      intro k hk u hTok hDistS
      have huNe : u ≠ i0 := by
        intro hEq; subst hEq; rw [ringDist_self] at hDistS; omega
      -- First, node `u` eventually puts the token on `wire u` (via `passToken u` or `exitCrit u`)!
      have hExWire : ∃ k1 ≥ k, (r.state k1).wire u > 0 := by
        by_contra hNoW
        push Not at hNoW
        -- So `u` holds the token forever from `k` onwards!
        have hHoldAll : ∀ j ≥ k, (r.state j).holdsToken u = true := by
          intro j hj
          induction j with
          | zero => have : k = 0 := Nat.le_zero.mp hj; subst this; exact hTok
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hj with rfl | hLt
            · exact hTok
            · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m
              generalize hActM : r.act m = aM at hSm
              generalize hS1 : r.state (m + 1) = s1 at hSm
              cases hSm with
              | enterTry _ _ => exact hTm
              | enterCrit _ _ _ => exact hTm
              | exitCrit i _ =>
                by_cases hi : u = i
                · subst hi
                  have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                  have := hNoW (m + 1) (by omega); omega
                · dsimp only; rw [Function.update_of_ne hi]; exact hTm
              | passToken i _ _ =>
                by_cases hi : u = i
                · subst hi
                  have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                  have := hNoW (m + 1) (by omega); omega
                · dsimp only; rw [Function.update_of_ne hi]; exact hTm
              | recvToken i _ =>
                dsimp only
                by_cases hi : u = ringNext i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hTm
        -- Once `u` enters `.crit`, `fair_exitCrit` fires `exitCrit u` putting token on `wire u`!
        have hNoCrit : ∀ j ≥ k, (r.state j).status u ≠ .crit := by
          intro j hj hCritJ
          have hCritAll : ∀ m ≥ j, (r.state m).status u = .crit := by
            intro m hm
            induction m with
            | zero => have : j = 0 := Nat.le_zero.mp hm; subst this; exact hCritJ
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hCritJ
              · have hCm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hCm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi; simp [Function.update]
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | exitCrit i _ =>
                  by_cases hi : u = i
                  · subst hi
                    have hWPos : (r.state (m' + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
                    have := hNoW (m' + 1) (by omega); omega
                  · dsimp only; rw [Function.update_of_ne hi]; exact hCm
                | passToken _ _ _ => exact hCm
                | recvToken _ _ => exact hCm
          obtain ⟨m, hmGe, hActM⟩ := r.fair_exitCrit u j hCritAll
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | exitCrit _ =>
            have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
            have := hNoW (m + 1) (by omega); omega
        -- Once `u` is in `.trying`, `fair_enterCrit` fires `enterCrit u`, contradicting `hNoCrit`!
        have hNoTry : ∀ j ≥ k, (r.state j).status u ≠ .trying := by
          intro j hj hTryJ
          have hTryAllU : ∀ m ≥ j, (r.state m).status u = .trying ∧ (r.state m).holdsToken u = true := by
            intro m hm
            refine ⟨?_, hHoldAll m (le_trans hj hm)⟩
            induction m with
            | zero => have : j = 0 := Nat.le_zero.mp hm; subst this; exact hTryJ
            | succ m' ihm =>
              rcases Nat.eq_or_lt_of_le hm with rfl | hLt
              · exact hTryJ
              · have hTm := ihm (Nat.lt_succ_iff.mp hLt)
                have hSm := r.step m'
                generalize hActM : r.act m' = aM at hSm
                generalize hS1 : r.state (m' + 1) = s1 at hSm
                cases hSm with
                | enterTry i hRem =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hRem; cases hRem
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | enterCrit i _ _ =>
                  by_cases hi : u = i
                  · subst hi
                    have hC : (r.state (m' + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
                    exact absurd hC (hNoCrit (m' + 1) (by omega))
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | exitCrit i hCrit =>
                  by_cases hi : u = i
                  · subst hi; rw [hTm] at hCrit; cases hCrit
                  · dsimp only; rw [Function.update_of_ne hi]; exact hTm
                | passToken _ _ _ => exact hTm
                | recvToken _ _ => exact hTm
          obtain ⟨m, hmGe, hActM⟩ := r.fair_enterCrit u j hTryAllU
          have hSm := r.step m
          generalize hS1 : r.state (m + 1) = s1 at hSm
          rw [hActM] at hSm
          cases hSm with
          | enterCrit _ _ =>
            have hC : (r.state (m + 1)).status u = .crit := by rw [hS1]; simp [Function.update]
            exact hNoCrit (m + 1) (by omega) hC
        -- Therefore `u` stays in `.rem` with `holdsToken u = true` forever!
        have hRemAllU : ∀ j ≥ k, (r.state j).status u = .rem ∧ (r.state j).holdsToken u = true := by
          intro j hj
          refine ⟨?_, hHoldAll j hj⟩
          cases hSt : (r.state j).status u with
          | rem => rfl
          | trying => exact absurd hSt (hNoTry j hj)
          | crit => exact absurd hSt (hNoCrit j hj)
        obtain ⟨m, hmGe, hActM⟩ := r.fair_passToken u k hRemAllU
        have hSm := r.step m
        generalize hS1 : r.state (m + 1) = s1 at hSm
        rw [hActM] at hSm
        cases hSm with
        | passToken _ _ =>
          have hWPos : (r.state (m + 1)).wire u > 0 := by rw [hS1]; simp [Function.update]
          have := hNoW (m + 1) (by omega); omega
      -- Now from `k1` where `wire u > 0`, `fair_recvToken u` delivers the token to `ringNext u`!
      obtain ⟨k1, hk1Ge, hW1⟩ := hExWire
      have hExRecv : ∃ j ≥ k1, r.act j = .recvToken u := by
        by_contra hNoR
        have hStayW : ∀ j ≥ k1, (r.state j).wire u > 0 := by
          intro j hj
          induction j with
          | zero => have : k1 = 0 := Nat.le_zero.mp hj; subst this; exact hW1
          | succ m ihm =>
            rcases Nat.eq_or_lt_of_le hj with rfl | hLt
            · exact hW1
            · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
              have hSm := r.step m
              generalize hActM : r.act m = aM at hSm
              generalize hS1 : r.state (m + 1) = s1 at hSm
              cases hSm with
              | enterTry _ _ => exact hWm
              | enterCrit _ _ _ => exact hWm
              | exitCrit i _ =>
                dsimp only
                by_cases hi : u = i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hWm
              | passToken i _ _ =>
                dsimp only
                by_cases hi : u = i
                · subst hi; simp [Function.update]
                · rw [Function.update_of_ne hi]; exact hWm
              | recvToken i _ =>
                by_cases hi : u = i
                · subst hi; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, hActM⟩ hNoR
                · dsimp only; rw [Function.update_of_ne hi]; exact hWm
        exact hNoR (r.fair_recvToken u k1 hStayW)
      obtain ⟨j, hjGe, hActJ⟩ := hExRecv
      have hSj := r.step j
      generalize hS1 : r.state (j + 1) = s1 at hSj
      rw [hActJ] at hSj
      cases hSj with
      | recvToken _ =>
        have hTokNext : (r.state (j + 1)).holdsToken (ringNext u) = true := by
          rw [hS1]; simp [Function.update]
        have hDistNext : ringDist (ringNext u) i0 = d' := by
          have := ringDist_next (n := n) huNe; omega
        exact ih (j + 1) (by omega) (ringNext u) hTokNext hDistNext
  -- Finally, at `k0`, by token conservation, either some `u` holds the token OR some `wire u > 0`!
  have hInv0 := ringInv_reach (ringFairRun_reach r k0)
  by_cases hExHold : ∃ u : Fin n, (r.state k0).holdsToken u = true
  · obtain ⟨u, hu⟩ := hExHold
    exact hHoldContra (ringDist u i0) k0 le_rfl u hu rfl
  · push Not at hExHold
    have hHoldSum0 : ∑ u : Fin n, (if (r.state k0).holdsToken u then (1 : Nat) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro u _
      have hF : (r.state k0).holdsToken u = false := Bool.eq_false_iff.mpr (hExHold u)
      simp [hF]
    have hExW : ∃ u : Fin n, (r.state k0).wire u > 0 := by
      by_contra hAll0
      push Not at hAll0
      have hWSum0 : ∑ u : Fin n, (r.state k0).wire u = 0 := by
        apply Finset.sum_eq_zero; intro u _; exact Nat.le_zero.mp (hAll0 u)
      have := hInv0.token_sum; omega
    obtain ⟨u, hWu⟩ := hExW
    have hExRecv : ∃ j ≥ k0, r.act j = .recvToken u := by
      by_contra hNoR
      have hStayW : ∀ j ≥ k0, (r.state j).wire u > 0 := by
        intro j hj
        induction j with
        | zero => have : k0 = 0 := Nat.le_zero.mp hj; subst this; exact hWu
        | succ m ihm =>
          rcases Nat.eq_or_lt_of_le hj with rfl | hLt
          · exact hWu
          · have hWm := ihm (Nat.lt_succ_iff.mp hLt)
            have hSm := r.step m
            generalize hActM : r.act m = aM at hSm
            generalize hS1 : r.state (m + 1) = s1 at hSm
            cases hSm with
            | enterTry _ _ => exact hWm
            | enterCrit _ _ _ => exact hWm
            | exitCrit i _ =>
              dsimp only
              by_cases hi : u = i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hWm
            | passToken i _ _ =>
              dsimp only
              by_cases hi : u = i
              · subst hi; simp [Function.update]
              · rw [Function.update_of_ne hi]; exact hWm
            | recvToken i _ =>
              by_cases hi : u = i
              · subst hi; exact absurd ⟨m, Nat.lt_succ_iff.mp hLt, hActM⟩ hNoR
              · dsimp only; rw [Function.update_of_ne hi]; exact hWm
      exact hNoR (r.fair_recvToken u k0 hStayW)
    obtain ⟨j, hjGe, hActJ⟩ := hExRecv
    have hSj := r.step j
    generalize hS1 : r.state (j + 1) = s1 at hSj
    rw [hActJ] at hSj
    cases hSj with
    | recvToken _ =>
      have hTokNext : (r.state (j + 1)).holdsToken (ringNext u) = true := by
        rw [hS1]; simp [Function.update]
      exact hHoldContra (ringDist (ringNext u) i0) (j + 1) (by omega) (ringNext u) hTokNext rfl
```

#### ring_mutex_safety

At most one process is in the critical section in any reachable configuration.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L274)

```lean
/-- **Le Lann (1977) Ring-Token Mutual Exclusion Safety (Lynch §20.1.3)**:
    In every reachable configuration, at most one process is in `.crit`. -/
theorem ring_mutex_safety {n : Nat} [NeZero n] {s : RingConfig n}
    (hReach : RingReach n s) {i j : Fin n}
    (hi : s.status i = .crit) (hj : s.status j = .crit) : i = j := by
  have hInv := ringInv_reach hReach
  have hTi := hInv.crit_holds i hi
  have hTj := hInv.crit_holds j hj
  by_contra hne
  have hSub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
  have hLe := Finset.sum_le_sum_of_subset (f := fun u : Fin n => if s.holdsToken u then (1 : Nat) else 0) hSub
  rw [Finset.sum_pair hne, hTi, hTj] at hLe
  simp only [ite_true] at hLe
  have := hInv.token_sum
  omega
```

#### ring_token_conservation

In every reachable configuration, the total number of tokens held at nodes plus tokens in transit on ring links equals 1.

[Lean source](../DistributedAlgorithms/IOA/AsyncNetworkMutex.lean#L266)

```lean
/-- **Ring-Token Conservation**:
    In every reachable configuration, the total number of tokens held by nodes
    plus tokens in transit on ring channels equals `1`. -/
theorem ring_token_conservation {n : Nat} [NeZero n] {s : RingConfig n}
    (hReach : RingReach n s) :
    (∑ i : Fin n, if s.holdsToken i then 1 else 0) + (∑ i : Fin n, s.wire i) = 1 :=
  (ringInv_reach hReach).token_sum
```
