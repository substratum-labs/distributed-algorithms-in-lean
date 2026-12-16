# Chapter 11 · Competition for resources

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Contention, symmetry and random choices influence who can acquire resources.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 29 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[11.1.1 · Resource needs and exclusion](#section-11-1) · [11.1.2 · Safety and progress](#section-11-2) · [Lemma 11.1 · Timing, lockout freedom and progress](#section-11-3) · [11.1.3–11.1.4 · Philosophers and fork access](#section-11-4) · [11.2 · Symmetry and the impossibility of dining](#section-11-5) · [11.3.1–11.3.2 · Right-left Dining Philosophers](#section-11-6) · [11.3.3 · Resource allocation by coloring](#section-11-7) · [11.4 · Randomized Dining Philosophers](#section-11-8) · [11.5 · Bibliographic notes](#section-11-9) · [11.6 · Exercise evidence](#section-11-10)

<a id="section-11-1"></a>

## 11.1.1 · Resource needs and exclusion

Each user has a fixed set of unshareable resources it needs while critical. The explicit specification forbids any pair of distinct users that require a common resource. An exclusion specification can also state a cardinality rule, such as allowing at most k critical users, by giving an upward-closed family of forbidden sets. With three users, 2-exclusion permits every pair and forbids the triple. Fixed resource overlap cannot express this policy. [ExclusionSpec](../DistributedAlgorithms/ResourceAllocation/Model.lean#L32) · [needsExclusion](../DistributedAlgorithms/ResourceAllocation/Model.lean#L43) · [needsExclusion_safe_iff](../DistributedAlgorithms/ResourceAllocation/Model.lean#L51) · [twoExclusion_not_from_needs](../DistributedAlgorithms/ResourceAllocation/Model.lean#L108)

<a id="section-11-2"></a>

## 11.1.2 · Safety and progress

Lynch, Distributed Algorithms (1996), pp. 337–339. The user and process retain the Chapter 10 cycle, with observable try, crit, exit and rem actions. The exclusion condition applies to the entire set of critical users. In a fair execution with a trying user and nobody critical, global entry progress requires some grant. Global exit progress requires some completion whenever anyone is exiting. Independent progress concerns a particular pending user with all its conflicting peers in remainder. A later try by a conflicting peer is the alternative to that user's service. [Solves](../DistributedAlgorithms/ResourceAllocation/Model.lean#L190) · [IndependentProgress](../DistributedAlgorithms/ResourceAllocation/Model.lean#L255)

<a id="section-11-3"></a>

## Lemma 11.1 · Timing, lockout freedom and progress

On a fixed fair execution the clock construction needs eventual process steps while active. The returning-user argument provides that service for a resource-allocation solution. The trying and exit time bounds then imply lockout freedom. Individual entry service assumes that holders eventually release. To prove global entry progress, start at a boundary with no holder. If no later grant occurs, there are no later holders, and every earlier holder released before the boundary. This makes the holder-return condition available without imposing it on the progress specification. Exit service has no holder-return condition. [lockoutFree_of_time_bounds](../DistributedAlgorithms/ResourceAllocation/Model.lean#L472) · [lemma_11_1_part2](../DistributedAlgorithms/ResourceAllocation/Model.lean#L632) · [Lemma 11.1 in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11/DistributedAlgorithms.ResourceAllocation.lemma_11_1_part2)

<a id="section-11-4"></a>

## 11.1.3–11.1.4 · Philosophers and fork access

Philosopher i uses forks i and i+1 modulo the ring size. Adjacent users conflict. Opposite users on a four-user ring can eat together. Each fork has one atomic read-modify-write cell, which only users needing that fork can access. [dp_overlap_iff_cyclicNeighbor](../DistributedAlgorithms/ResourceAllocation/Model.lean#L416) · [RestrictedAccess](../DistributedAlgorithms/ResourceAllocation/Model.lean#L301)

<a id="section-11-5"></a>

## 11.2 · Symmetry and the impossibility of dining

Lynch, Distributed Algorithms (1996), pp. 341–344. The ring has at least two users. Every process starts in the same state, every fork starts with the same value, and the common local program can address its forks only as left and right. A round starts from this uniform configuration. When every process takes the same kind of step and makes the same nondeterministic choice, it sees the same inputs: in a round that accesses a fork, the common relative side selects a distinct cell for every process. Uniformity returns at the end of the round. If a round grants entry, neighboring users become critical together. If matching rounds continue indefinitely without a grant, each process is scheduled infinitely often and entry progress fails. A stopped round with no enabled controlled action also gives a fair counterexample. [not_solves_symmetric_dining](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L1062) [Theorem 11.2 in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11/DistributedAlgorithms.ResourceAllocation.not_solves_symmetric_dining) WrongDP illustrates the liveness failure. After all users request entry, all take their right forks. Every left fork is then occupied. Each process can keep testing its left fork in round-robin order without a grant. The failed polls remain enabled. [wrongDP_progress_deadlock_not_stuck](../DistributedAlgorithms/ResourceAllocation/WrongDP.lean#L277) · [step_at](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L436) · [symmetric_dining_witness](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L987) · [wrongDPRun_fair](../DistributedAlgorithms/ResourceAllocation/WrongDP.lean#L240)

<a id="section-11-6"></a>

## 11.3.1–11.3.2 · Right-left Dining Philosophers

Lynch, Distributed Algorithms (1996), pp. 344–349. In a positive even ring, odd-numbered processes seek the right fork first and even-numbered processes seek the left fork first. Each fork has a FIFO queue with room for its two incident processes. A poll adds its process if absent and tests whether it is first in the same atomic step. When a neighbor releases a fork, the next process owns it immediately and can discover its new position at its next poll. A chain grows when a process holding its first fork waits for a second fork held by someone else. Each fork is first for both its incident processes or second for both. A first-fork holder may wait for one second-fork holder, which has already acquired both forks and may be releasing them. Thus a chain starting from a trying process has at most two waiting edges. With an active-step bound ℓ and a critical-region hold bound c, a first-fork holder enters within c + 8ℓ. Charging a possible earlier first-fork holder and the initial and release steps gives a trying bound of 3c + 18ℓ. Releasing both forks and reporting completion takes at most 3ℓ. The timed bounds yield lockout freedom under weak process fairness. Trying lockout freedom assumes holders eventually leave; exit service requires no holder-return condition. Independent progress gives an individual reply or a conflicting entry request when all conflicting users start in remainder. The odd-ring extension and tightness of the bound are deferred exercises. [same_category_at_fork](../DistributedAlgorithms/ResourceAllocation/RightLeftDP.lean#L360) [waiter_persists_or_promoted](../DistributedAlgorithms/ResourceAllocation/RightLeftDP.lean#L2218) [lemma_11_3](../DistributedAlgorithms/ResourceAllocation/RightLeftDPTiming.lean#L651) [theorem_11_4](../DistributedAlgorithms/ResourceAllocation/RightLeftDPTiming.lean#L894) [RightLeftDP in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11/DistributedAlgorithms.ResourceAllocation.RightLeftDP.theorem_11_4)

<a id="section-11-7"></a>

## 11.3.3 · Resource allocation by coloring

Lynch, Distributed Algorithms (1996), pp. 349–354. The resource graph joins two distinct resources when some process needs both. A proper coloring gives each process a strict order on its own resources. Processes enqueue in increasing color order, obtain a resource when they reach the head of its FIFO queue, and return all acquired resources after leaving the critical region. A later poll can discover a promotion that has already happened. Each step of a waiting chain moves to a strictly higher color, so there are at most k waiting edges for k colors. A total ordering of all resources also prevents a cycle, and its waiting chains can grow with the size of the system.

The timing argument charges an earlier FIFO head for its remaining entry, critical residence, and release. At the head, the requester either advances toward grant or joins a queue of higher color. With at most m users per resource, active steps bounded by ℓ, and critical residence bounded by c, the resulting entry bound for positive m and k is (c + (k + 2)ℓ) Σ from j = 1 to k of mʲ. For m ≥ 2 the geometric sum is at most 2mᵏ, yielding the printed O(mᵏc + kmᵏℓ) bound. With at most one user per resource there is no predecessor delay and entry takes at most (k + 1)ℓ. Exit consists of at most k resource returns and a completion reply. With no colors there are no resources, so each of entry and exit needs just its reply. Under weak process fairness, individual trying service assumes that holders return. Exit service needs only process fairness. If all users who conflict with a requester start in remainder, the requester gets a grant or a conflicting user issues an entry request. The tightness example and improved allocation strategies are deferred. [properColoring_iff_resourceEdge](../DistributedAlgorithms/ResourceAllocation/Coloring.lean#L2686) [waiting_chain_length_le_colors](../DistributedAlgorithms/ResourceAllocation/Coloring.lean#L2728) [lemma_11_5_sum](../DistributedAlgorithms/ResourceAllocation/ColoringTiming.lean#L1524) [theorem_11_6](../DistributedAlgorithms/ResourceAllocation/ColoringTiming.lean#L1774) [Coloring in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11/DistributedAlgorithms.ResourceAllocation.Coloring.theorem_11_6)

<a id="section-11-8"></a>

## 11.4 · Randomized Dining Philosophers

Lynch, pp. 354–367. LehmannRabin uses a fair coin to choose the first fork. It polls that fork until it acquires it, then tests the other fork once. If the second attempt fails, it puts down the first fork before trying again. Each fork is a Boolean cell. A process in the critical region holds both forks, and exit puts them down one at a time. Exclusion and well-formedness hold in every supported execution. Independent progress and exit service hold under weak process fairness. If all processes request entry, then take turns and always draw the same direction, every second attempt fails. This execution is fair on the support machine and no user enters.

For n ≥ 3, a scheduler chooses the next step and its timestamp from the finite history, including outcomes already sampled. The next draw remains fresh. Active process steps are due within ℓ, critical holds are bounded by c, and time diverges on infinite executions. From a reachable state with a trying user, Theorem 11.16 gives probability at least 1/16 of reaching a critical user within 14ℓ. Initially exiting users need at most three steps to clear. The proof then reaches a flip or a two-fork holder, uses favorable draws to reach neighboring processes with compatible directions, and obtains a grant. The two probabilistic stages each give a conditional lower bound of 1/4. Theorem 11.17 repeats these windows from observed histories and obtains global progress with probability one. [closedProb_flip_unique](../DistributedAlgorithms/ResourceAllocation/LehmannRabin.lean#L833) [hasIndependentProgress](../DistributedAlgorithms/ResourceAllocation/LehmannRabinExecution.lean#L185) [example_11_4_1](../DistributedAlgorithms/ResourceAllocation/LehmannRabinExecution.lean#L308) [ring_scan_wsd_eligible](../DistributedAlgorithms/ResourceAllocation/LehmannRabinTiming.lean#L1793) [theorem_11_16](../DistributedAlgorithms/ResourceAllocation/LehmannRabinProbability.lean#L1315) [theorem_11_17](../DistributedAlgorithms/ResourceAllocation/LehmannRabinProbability.lean#L1798) [LehmannRabin in the atlas](https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/11/DistributedAlgorithms.ResourceAllocation.LehmannRabin.theorem_11_17)

<a id="section-11-9"></a>

## 11.5 · Bibliographic notes

Lynch, p. 367.

| Reference | Reading guide |
| --- | --- |
| Dijkstra [91] | The original problem and a shared-semaphore solution. |
| RightLeftDP and Lynch [213] | The parity rule is attributed to folklore. Lynch generalizes it to resource graphs by coloring. |
| Lehmann–Rabin [192], Lynch–Saias–Segala [208], Pnueli–Zuck [244] | The randomized algorithm, the timed probability bound presented here, and the earlier style of probabilistic proof. Lehmann and Rabin also discuss a modification that gives lockout freedom with high probability. |
| Chandy–Misra [67], Choy–Singh [80], Awerbuch–Saks [37] | Network allocation, including distributed drinking philosophers and work on its time complexity. |

The numbers follow Lynch’s bibliography.

<a id="section-11-10"></a>

## 11.6 · Exercise evidence

Lynch, pp. 367–369. The table gives the scope of each exercise and links the parts used by the chapter proofs.

| Exercise | Scope | Evidence status | Chapter proof |
| --- | --- | --- | --- |
| 11.1 | Exclusion specifications without an equivalent fixed resource specification | Verified main-text dependency | [twoExclusion_not_from_needs](../DistributedAlgorithms/ResourceAllocation/Model.lean#L108) |
| 11.2 | Monotone alternative resources: k-exclusion, conversion to exclusion, and the converse | Deferred | — |
| 11.3 | Proof of Lemma 11.1 | Verified main-text dependency | [lockoutFree_of_time_bounds](../DistributedAlgorithms/ResourceAllocation/Model.lean#L472) · [lemma_11_1_part2](../DistributedAlgorithms/ResourceAllocation/Model.lean#L632) |
| 11.4 | Independent progress for general exclusion specifications (research) | Deferred | — |
| 11.5 | Extend the symmetry impossibility to a broader class of resource allocation problems | Deferred | — |
| 11.6 | Execution approaching the RightLeftDP time bound | Deferred | — |
| 11.7 | Odd-ring RightLeftDP with a time bound independent of ring size | Deferred | — |
| 11.8 | Execution approaching the Coloring time bound | Deferred | — |
| 11.9 | Faster or more general resource allocation with one restricted RMW cell per resource (research) | Deferred | — |
| 11.10 | Adversary giving a particular process positive lockout probability, and the highest such probability | Deferred | — |
| 11.11 | Ring adjacency case in Lemma 11.11 | Verified main-text dependency | [ring_scan_wsd_eligible](../DistributedAlgorithms/ResourceAllocation/LehmannRabinTiming.lean#L1793) |
| 11.12 | (a) Almost-sure entry of some user from a trying state; (b) sharpen the finite-time probability bound | (a) Verified · (b) Deferred | [theorem_11_17](../DistributedAlgorithms/ResourceAllocation/LehmannRabinProbability.lean#L1798) |
| 11.13 | A probabilistic time bound for the two-user ring | Deferred | — |
| 11.14 | Effect of testing the first fork once and restarting on failure | Deferred | — |
| 11.15 | Extend LehmannRabin to general resource allocation (research) | Deferred | — |

Evidence is recorded for the parts used by the main text.

## Supporting definitions and lemmas

#### lemma_11_5_sum

Induct on the remaining colors and then on FIFO position, charging residual critical residence and release to each predecessor.

[Lean source](../DistributedAlgorithms/ResourceAllocation/ColoringTiming.lean#L1524)

```lean
/-- **Lemma 11.5 (exact geometric sum form)**: for `1 ≤ m` and `1 ≤ k`, the
trying-region time bound is `(∑ j ∈ Finset.range k, m ^ (j + 1)) * (c + (k + 2) * ℓ)`. -/
theorem lemma_11_5_sum {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color)
    (m : Nat) (hm1 : 1 ≤ m) (hk1 : 1 ≤ k)
    (hm : ∀ r₀ : R, (usersOf needs r₀).card ≤ m)
    (U : Collection (sig ord)) (P : TaskPartition (closed (machine ord) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c
      (((∑ j ∈ Finset.range k, m ^ (j + 1) : Nat) : ℝ≥0) *
        (c.val + ((k + 2 : Nat) : ℝ≥0) * ℓ.val)) := by
  rw [← tryingBound_eq_sum hm1 hk1 ℓ c]
  exact lemma_11_5 ord m hm U P ℓ c
```

#### properColoring_iff_resourceEdge

Two resources are adjacent exactly when they are distinct and occur together in a need set.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Coloring.lean#L2686)

```lean
theorem properColoring_iff_resourceEdge {n k : Nat} {R : Type}
    {needs : Needs n R} {color : R → Fin k} :
    ProperColoring needs color ↔ ∀ r s, ResourceEdge needs r s → color r ≠ color s := by
  constructor
  · rintro h r s ⟨hne, i, hr, hs⟩
    exact h i r hr s hs hne
  · intro h i r hr s hs hne
    exact h r s ⟨hne, i, hr, hs⟩
```

#### theorem_11_6

The resource allocation algorithm satisfies exclusion, progress, lockout freedom, independent progress, and the entry and exit bounds.

[Lean source](../DistributedAlgorithms/ResourceAllocation/ColoringTiming.lean#L1774)

```lean
/-- **Theorem 11.6** (Lynch §11.3.3, p. 353): for any `NeedOrder` induced by a
proper `k`-coloring of `needs`, the Coloring algorithm solves the resource
allocation problem with lockout freedom, independent progress, exit time bound
`(k + 1) * ℓ`, exact geometric trying-time bound `tryingBound m k ℓ c`, printed
`O(m^k * (c + kℓ))` bound for `m ≥ 2`, and linear `(k + 1) * ℓ` (`O(c + kℓ)`)
bound for `m ≤ 1`. -/
theorem theorem_11_6 {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k}
    (ord : NeedOrder needs color) :
    Solves (needsExclusion needs) (machine ord) ∧
    (∀ U P, ProcessTasks (A := machine ord) (U := U) P → LockoutFree P) ∧
    HasIndependentProgress needs (machine ord) ∧
    (∀ U P ℓ, ExitTimeBound (A := machine ord) (U := U) P ℓ (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) ∧
    (∀ m, (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c (tryingBound m k ℓ c)) ∧
    (∀ m, 2 ≤ m → (∀ r₀ : R, (usersOf needs r₀).card ≤ m) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c
        (((6 * m ^ max 1 k : Nat) : ℝ≥0) * (c.val + ((max 1 k : Nat) : ℝ≥0) * ℓ.val))) ∧
    ((∀ r₀ : R, (usersOf needs r₀).card ≤ 1) →
      ∀ U P ℓ c, TryingTimeBound (A := machine ord) (U := U) P ℓ c
        (((k + 1 : Nat) : ℝ≥0) * ℓ.val)) :=
  ⟨solves ord,
   fun U P hP => lockoutFree ord U P hP,
   hasIndependentProgress ord,
   fun U P ℓ => exitTimeBound ord U P ℓ,
   fun m hm U P ℓ c => lemma_11_5 ord m hm U P ℓ c,
   fun m hm2 hm U P ℓ c => lemma_11_5_printed ord m hm2 hm U P ℓ c,
   fun hm1 U P ℓ c => tryingTimeBound_of_le_one ord hm1 U P ℓ c⟩
```

#### waiting_chain_length_le_colors

Each successive queue owner waits for a strictly higher-colored resource. The chain has at most as many edges as colors.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Coloring.lean#L2728)

```lean
/-- A waiting chain has at most one edge per color. Consecutive waits
correspond to one process retaining a lower-colored resource while seeking a
higher-colored one. -/
theorem waiting_chain_length_le_colors {n k : Nat} {R : Type} [Finite R]
    {needs : Needs n R} {color : R → Fin k} {ord : NeedOrder needs color}
    {U : Collection (sig ord)} {s : Config U} (inv : Invariant ord U s)
    (edges : List (WaitingEdge n R))
    (legal : ∀ edge ∈ edges, edge.Holds s)
    (chain : edges.IsChain (fun a b => a.owner = b.waiter)) :
    edges.length ≤ k := by
  have from_head (tail : List (WaitingEdge n R)) : ∀ first : WaitingEdge n R,
      (∀ e ∈ first :: tail, e.Holds s) →
      (first :: tail).IsChain (fun a b => a.owner = b.waiter) →
      (color first.resource).val + (first :: tail).length ≤ k := by
    induction tail with
    | nil =>
      intro first _ _
      exact (color first.resource).isLt
    | cons second tail ih =>
      intro first hlegal hchain
      obtain ⟨link, rest⟩ := List.isChain_cons_cons.mp hchain
      have increase := consecutive_waitingEdges_increase inv
        (hlegal first (by simp)) (hlegal second (by simp)) link
      have bound := ih second (fun e he => hlegal e (List.mem_cons_of_mem _ he)) rest
      change (color first.resource).val < (color second.resource).val at increase
      simp only [List.length_cons] at bound ⊢
      omega
  cases edges with
  | nil => simp
  | cons first tail =>
    have bound := from_head tail first legal chain
    omega
```

#### step_at

Each philosopher acts once per round. A common relative address uses a different fork for each actor.

[Lean source](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L436)

```lean
/-- Operational round-robin replay: executing the same choice `c` at position
`k < n` is a legal step of the closed product `closed (P.machine n) (dpUsers _)`.
For a relative fork access on `side`, injectivity of `forkOf · side` guarantees
that fork `forkOf ⟨k, hk⟩ side` still holds `v` before philosopher `k` steps and
is the only fork modified. -/
theorem step_at {n : Nat} {P : SymmetricProtocol} {p q : P.Proc} {v w : P.Val} {r' : Region}
    (c : ControlledStep P p v q w r') {k : Nat} (hk : k < n) :
    (closed (P.machine n) (dpUsers (P.signature n))).step
      (c.stateAt k) (c.action ⟨k, hk⟩) (c.stateAt (k + 1)) := by
  cases c with
  | output b q h =>
    refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine] using h
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction, dpUsers]
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
  | internal a q h =>
    refine ⟨⟨⟨?_, rfl⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine] using h
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction] <;> rfl
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
  | access side a q w hready hout =>
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_, ?_⟩
    · simpa [stateAt, action, SymmetricProtocol.machine, SymmetricProtocol.mkAccess] using hready
    · simpa [stateAt, heapAt, action, SymmetricProtocol.machine, SymmetricProtocol.mkAccess,
        ownerOf_forkOf] using hout
    · intro y hy
      have hown : ownerOf side y ≠ ⟨k, hk⟩ := by
        intro h
        apply hy
        rw [← forkOf_ownerOf side y, h]
      have hval : (ownerOf side y).val ≠ k := fun h => hown (Fin.ext h)
      simp only [stateAt, heapAt, lt_succ_iff_of_ne hval]
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
    · simp [stateAt, action, interaction] <;> rfl
    · intro j hne
      have hval : j.val ≠ k := fun h => hne (Fin.ext h)
      simp only [stateAt, lt_succ_iff_of_ne hval]
```

#### ExclusionSpec

Every superset of a forbidden set is forbidden.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L32)

```lean
/-- An abstract exclusion specification (Lynch §11.1, p. 337): an upward-closed
family of forbidden finite user sets that may not simultaneously occupy `C`. -/
structure ExclusionSpec (n : Nat) where
  excluded : Finset (Fin n) → Prop
  upwardClosed : ∀ {I J : Finset (Fin n)}, excluded I → I ⊆ J → excluded J
```

#### IndependentProgress

When all other users with overlapping needs are in remainder, a pending user receives service or one of those users starts trying.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L255)

```lean
def IndependentProgress {R : Type} (needs : Needs n R)
    {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop :=
  IndependentEntryProgress needs P ∧ IndependentExitProgress needs P
```

#### closedProb_flip_unique

The scheduler selects the process and action. The selected flip law assigns one half to each direction.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabin.lean#L833)

```lean
/-- Fresh-draw separation in the closed `ProbAutomaton`: scheduling `⟨i, .internal .flip⟩`
uniquely produces `flipConfigPMF s i` with probability `1/2` for each direction. -/
theorem closedProb_flip_unique {n : Nat} (U : Collection (sig n))
    (s : Config U) (i : Fin n) (μ : PMF (Config U)) :
    (closedProb n U).transition s ⟨i, .internal .flip⟩ μ ↔
      (s.1.proc i).pc = .flip ∧ μ = flipConfigPMF s i :=
  Iff.rfl
```

#### example_11_4_1

All users first request entry. The supported rounds of matched right draws, acquisition, failed second checks and drops keep every user trying.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabinExecution.lean#L308)

```lean
/-- The matched-draw execution is fair and all users try at time n.
No user reaches the critical region at any boundary. -/
theorem example_11_4_1 {n : Nat} (hn : 3 ≤ n) :
    ∃ r : Path (Config (dpUsers (sig n))) (Label (sig n)),
      r.IsFairExecution (tasks (machine n) (dpUsers (sig n))) ∧
      (∀ i, At r n i = .trying) ∧
      (∀ k i, At r k i ≠ .critical) := by
  have hn1 : 1 ≤ n := by omega
  refine ⟨matchedPath hn1, matchedPath_fair hn1,?_,?_⟩
  · intro i
    rw [At, matchedPath_stateAt]
    simp [matchedState, infCycleConfig, cycleConfig, requestPrefix, regionAt, dpUsers]
  · intro k i
    rw [At, matchedPath_stateAt]
    exact matched_never_critical k i
```

#### hasIndependentProgress

Under process fairness, a requester whose conflicting users start in remainder receives its reply or sees one of those users request entry.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabinExecution.lean#L185)

```lean
theorem hasIndependentProgress (hn : 3 ≤ n) :
    HasIndependentProgress (dpNeeds n) (machine n) :=
  fun _ _ classes => independentProgress hn classes
```

#### ring_scan_wsd_eligible

When the initial flipping user has no eligible neighbor, a scan around the ring finds the adjacent pair needed by the proof.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabinTiming.lean#L1793)

```lean
/-- **Lynch Exercise 11.11 (Cyclic Ring Scan)**:
In an `RT` configuration with no `C` and no `L`, if philosopher `i₀` is in `.flip`
and its left neighbor `ringSucc i₀` is not eligible away from their shared fork,
scanning around the ring locates a directed `W`/`S`/`D` philosopher `i` (with
`first = .right`) whose left neighbor `sideNeighbor i .left` is eligible away. -/
theorem ring_scan_wsd_eligible (hn : 3 ≤ n) {s : Config U}
    (hinv : FullInvariant U s) (hRT : AllRT U s) (hnoL : ¬ HasLeaveTry s)
    {i₀ : Fin n} (hfl : (s.1.proc i₀).pc = .flip)
    (hunfav : ¬ EligibleAway (s.1.proc (sideNeighbor i₀ .left)) .left) :
    ∃ i : Fin n, IsWSDDir s i .right ∧
      EligibleAway (s.1.proc (sideNeighbor i .left)) .left := by
  classical
  have hdichot : ∀ p : Fin n,
      EligibleAway (s.1.proc p) .left ∨ IsWSDDir s p .right := by
    intro p
    rcases hRT p with hrem | htry
    · exact .inl (.inl ((expectedRegion_eq_remainder_iff _).mp
        ((hinv.regionAgree p).symm.trans hrem)))
    · have ht := (expectedRegion_eq_trying_iff _).mp ((hinv.regionAgree p).symm.trans htry)
      rcases ht with h | h | h | h | h
      · exact .inl (.inr (.inl h))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inl h, hf⟩
        · exact .inl (.inr (.inr ⟨.inl h, hf⟩))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inr (.inl h), hf⟩
        · exact .inl (.inr (.inr ⟨.inr (.inl h), hf⟩))
      · cases hf : (s.1.proc p).first
        · exact .inr ⟨.inr (.inr h), hf⟩
        · exact .inl (.inr (.inr ⟨.inr (.inr h), hf⟩))
      · exact (hnoL ⟨p, h⟩).elim
  have hwsd1 : IsWSDDir s (ringSucc i₀) .right := by
    rcases hdichot (ringSucc i₀) with helig | hwsd
    · exact (hunfav helig).elim
    · exact hwsd
  have hnot_i0 : ¬ IsWSDDir s i₀ .right := by
    rintro ⟨h | h | h, _⟩ <;> rw [hfl] at h <;> cases h
  have hex : ∃ m, ¬ IsWSDDir s (ringSucc^[m + 1] i₀) .right := by
    refine ⟨n - 1, ?_⟩
    have hsub : n - 1 + 1 = n := by omega
    rw [hsub, ringSucc_iterate_n]
    exact hnot_i0
  let m := Nat.find hex
  have hspec : ¬ IsWSDDir s (ringSucc^[m + 1] i₀) .right := Nat.find_spec hex
  have hm_ne_zero : m ≠ 0 := by
    intro hm0
    have h1 : ¬ IsWSDDir s (ringSucc i₀) .right := by simpa [hm0] using hspec
    exact h1 hwsd1
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm_ne_zero
  have hwsd_m : IsWSDDir s (ringSucc^[m] i₀) .right := by
    by_contra hno
    have hmin := Nat.find_min hex (Nat.sub_lt hm_pos Nat.zero_lt_one)
    have hpred : m - 1 + 1 = m := Nat.sub_add_cancel hm_pos
    rw [hpred] at hmin
    exact hmin hno
  have hnot_succ : ¬ IsWSDDir s (ringSucc (ringSucc^[m] i₀)) .right := by
    simpa [Function.iterate_succ_apply'] using hspec
  refine ⟨ringSucc^[m] i₀, hwsd_m, ?_⟩
  rcases hdichot (ringSucc (ringSucc^[m] i₀)) with helig | hwsd
  · exact helig
  · exact (hnot_succ hwsd).elim
```

#### theorem_11_16

For every admissible online scheduler and every observed trying prefix, the probability of a critical region hit within 14ℓ is at least 1/16.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabinProbability.lean#L1315)

```lean
/-- **Theorem 11.16 (Lynch §11.4, conditional probability ratio form):**
Conditioned on any supported prefix `(k, h)` with a trying user, the probability
of hitting `InC U` within time `14ℓ` is at least `1/16`. -/
theorem theorem_11_16 {n : Nat} {U : Collection (sig n)}
    {P : TaskPartition (closed (machine n) U)} {ℓ : Duration}
    (hn : 3 ≤ n) (σ : TimedScheduler U)
    (htiming : ∀ ω : CoinTape n, ProcessTiming P (σ.path ω) (σ.time ω) ℓ)
    (k : Nat) (h : TimedHistory U) (hreach : h ∈ reachableHists σ k)
    (hT : InT U h.lastState) :
    (16 : ENNReal)⁻¹ ≤
      coinMeasure n (prefixFiber σ k h ∩
        {ω : CoinTape n | HitsWithin (σ.path ω) (σ.time ω) k (14 * ℓ.val) (InC U)}) /
      coinMeasure n (prefixFiber σ k h) := by
  rcases hreach with ⟨ω₀, rfl⟩
  have hpos := coinMeasure_prefixFiber_pos σ k ω₀
  rw [ENNReal.le_div_iff_mul_le (Or.inl hpos.ne') (Or.inl (measure_ne_top _ _))]
  exact theorem_11_16_mul hn σ htiming k (σ.hist ω₀ k) hT
```

#### theorem_11_17

Every observed trying state leads to a critical region hit with probability one. The proof repeatedly applies the conditional bound at observed prefixes.

[Lean source](../DistributedAlgorithms/ResourceAllocation/LehmannRabinProbability.lean#L1798)

```lean
/-- **Theorem 11.17 (Lynch §11.4, Dining Philosophers):**
For `n ≥ 3` and any user collection `U`, the Lehmann–Rabin algorithm satisfies:
1. Unconditional well-formedness (`WellFormed (machine n) U`),
2. Unconditional quiescence (`Quiescent (machine n) U`),
3. Unconditional exclusion for `dpNeeds n` (`Exclusion (needsExclusion (dpNeeds n)) (machine n) U`),
4. Unconditional independent progress (`HasIndependentProgress (dpNeeds n) (machine n)`),
5. Unconditional exit progress and individual exit service on every fair
   supported run for any process task partition `P`, and
6. Almost-sure global progress (`coinMeasure n (GlobalProgress σ.toTimedScheduler) = 1`)
   for every admissible history-dependent timed scheduler `σ`. -/
theorem theorem_11_17 {n : Nat} (hn : 3 ≤ n) (U : Collection (sig n)) :
    WellFormed (machine n) U ∧
    Quiescent (machine n) U ∧
    Exclusion (needsExclusion (dpNeeds n)) (machine n) U ∧
    HasIndependentProgress (dpNeeds n) (machine n) ∧
    (∀ (P : TaskPartition (closed (machine n) U)), ProcessTasks P →
      ExitProgress P ∧ ∀ r, r.IsFairExecution P → IndividualService r .done) ∧
    (∀ (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration)
      (σ : AdmissibleTimedScheduler P ℓ c),
      coinMeasure n (GlobalProgress σ.toTimedScheduler) = 1) := by
  refine ⟨wellFormed (n := n) (U := U), quiescent (n := n) (U := U),
    exclusion (U := U) hn, hasIndependentProgress hn, ?_, ?_⟩
  · intro P hclasses
    exact ⟨exitProgress (P := P) hclasses, fun r hfair => exit_service (P := P) (r := r) hclasses hfair⟩
  · intro P ℓ c σ
    exact almost_sure_global_progress hn σ.toTimedScheduler σ.timing
```

#### RestrictedAccess

Each resource has its own atomic shared cell, and access requires that resource to be in the process's needs.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L301)

```lean
/-- Operational restricted-access certificate for any Chapter 10 machine:
exactly one shared variable per resource (`M.Var ≃ R`) and every ready access
targets a resource in the calling user's need set. -/
structure RestrictedAccess {n : Nat} {R : Type} (needs : Needs n R)
    {M : Signature n} (A : Machine M) where
  finiteResources : Finite R
  varEquiv : M.Var ≃ R
  ready_mem : ∀ {i x} (a : M.Access i x) (p : M.Proc i),
    A.ready a p → varEquiv x ∈ needs i
```

#### lemma_11_3

Count the two waiting edges using shared first/second fork roles, FIFO handoff and bounded service.

[Lean source](../DistributedAlgorithms/ResourceAllocation/RightLeftDPTiming.lean#L651)

```lean
/-- Lemma 11.3 (Lynch §11.3.2): `RightLeftDP` on an even ring of size `n ≥ 2`
satisfies the trying-region time bound `3 * c + 18 * ℓ`. -/
theorem lemma_11_3 {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n)
    (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U))
    (ℓ c : Duration) :
    TryingTimeBound P ℓ c (3 * c.val + 18 * ℓ.val) := by
  intro r fair time hpt hret k i ⟨t, he⟩
  obtain ⟨_, htf, _⟩ := step_tryEntry_of_invariant (inv_at hn fair.1 k) (fair.1.2 k _ t he)
  have hpc1 : (r.stateAt (k + 1)).1.proc i = .tryFirst := by
    rw [Path.poststate he]
    exact htf
  have hact1 := active_of_pc hn fair.1
    (by rw [hpc1]; intro e; cases e) (by rw [hpc1]; intro e; cases e)
  obtain ⟨m₁, hm₁, a, t₁, he₁, hown₁, hstay₁, ht1⟩ := next_owned_step_timed hn fair.1 hpt hact1
  have hpc_m1 : (r.stateAt m₁).1.proc i = .tryFirst := (hstay₁ m₁ hm₁ le_rfl).1.trans hpc1
  rcases pollFirst_effect hn (inv_at hn fair.1 m₁) hpc_m1 hown₁ (fair.1.2 m₁ a t₁ he₁) with
    ⟨hts, _⟩ | ⟨_, h, _, htwo⟩
  · have hpc2 : (r.stateAt (m₁ + 1)).1.proc i = .trySecond := by
      rw [Path.poststate he₁]
      exact hts
    obtain ⟨m₂, hm₂, hgrant, _, ht2⟩ := trySecond_to_grant hn heven fair.1 hpt hret hpc2
    have htime : time (m₂ + 1) ≤ time (k + 1) + (3 * c.val + 18 * ℓ.val) := by
      rw [← linBound_3_18 c ℓ]
      exact linBound_weaken
        (linBound_trans (le_add_linBound_0_1 (c := c) ht1) ht2) (by omega) (by omega)
    exact firstFrom_of_exists_timed hpt.1.mono (by omega) hgrant htime
  · have htwo' : (r.stateAt (m₁ + 1)).1.heap (firstFork i) = .two h i := by
      rw [Path.poststate he₁]
      exact htwo
    have hhead_h : ((r.stateAt (m₁ + 1)).1.heap (firstFork i)).head = some h := by
      rw [htwo']
      rfl
    have hff : firstFork h = firstFork i :=
      (head_firstFork_phase heven (inv_at hn fair.1 (m₁ + 1)) hhead_h).1
    have hhead_h' : ((r.stateAt (m₁ + 1)).1.heap (firstFork h)).head = some h := by
      rw [hff]
      exact hhead_h
    obtain ⟨q, hq, hnotmem, ht2⟩ := first_fork_head_releases hn heven fair.1 hpt hret hhead_h'
    have hneq : (r.stateAt q).1.heap (firstFork i) ≠ .two h i := by
      intro heq
      apply hnotmem
      rw [hff, heq]
      exact Or.inl rfl
    obtain ⟨p, hp1, hpq, hp_two, hp_one, hp_proc⟩ :=
      waiter_promoted_of_neq hn fair.1 hq htwo' hneq
    have hp_sec : ((r.stateAt p).1.heap (firstFork i)).second = some i := by
      rw [hp_two]
      rfl
    have hpc_p1 : (r.stateAt (p + 1)).1.proc i = .tryFirst :=
      hp_proc.trans (waiter_firstFork_pc heven (inv_at hn fair.1 p) hp_sec).2
    have htry_p1 : At r (p + 1) i = .trying := by
      rw [At, (inv_at hn fair.1 (p + 1)).regionAgree i, hpc_p1]
      rfl
    have hhead_p1 : ((r.stateAt (p + 1)).1.heap (firstFork i)).head = some i := by
      rw [hp_one]
      rfl
    obtain ⟨m₂, hm₂, hgrant, _, ht3⟩ :=
      first_head_to_grant hn heven fair.1 hpt hret htry_p1 hhead_p1
    have ht2' : time (p + 1) ≤ time (m₁ + 1) + linBound 2 9 c ℓ :=
      (hpt.1.mono hpq).trans ht2
    have hfirst : time (m₁ + 1) ≤ time (k + 1) + linBound 0 1 c ℓ :=
      le_add_linBound_0_1 ht1
    have hwait : time (p + 1) ≤ time (k + 1) + linBound 2 10 c ℓ :=
      linBound_trans (a₁ := 0) (b₁ := 1) (a₂ := 2) (b₂ := 9) hfirst ht2'
    have htotal : time (m₂ + 1) ≤ time (k + 1) + linBound 3 18 c ℓ :=
      linBound_trans (a₁ := 2) (b₁ := 10) (a₂ := 1) (b₂ := 8) hwait ht3
    have htime := (linBound_3_18 c ℓ) ▸ htotal
    exact firstFrom_of_exists_timed hpt.1.mono (by omega) hgrant htime
```

#### same_category_at_fork

On an even ring, both incident processes classify each fork in the same acquisition stage.

[Lean source](../DistributedAlgorithms/ResourceAllocation/RightLeftDP.lean#L360)

```lean
/-- On every even ring `2 ∣ n` (including wraparound and `n = 2`), any two
philosophers sharing a fork `f` classify `f` in the exact same first/second
category. -/
theorem same_category_at_fork {n : Nat} (heven : 2 ∣ n) {i j f : Fin n}
    (hi : f ∈ dpNeeds n i) (hj : f ∈ dpNeeds n j) :
    (f = firstFork i ↔ f = firstFork j) ∧ (f = secondFork i ↔ f = secondFork j) :=
  ⟨(firstFork_eq_iff heven hi).trans (firstFork_eq_iff heven hj).symm,
   (secondFork_eq_iff heven hi).trans (secondFork_eq_iff heven hj).symm⟩
```

#### theorem_11_4

The FIFO machine guarantees exclusion, well-formedness, quiescence, progress and lockout freedom with the stated entry and exit bounds.

[Lean source](../DistributedAlgorithms/ResourceAllocation/RightLeftDPTiming.lean#L894)

```lean
/-- Theorem 11.4 (Lynch §11.3.2): for every even `n ≥ 2`, `RightLeftDP` solves
the dining-philosophers problem with independent progress, lockout-freedom,
trying-region time bound `3 * c + 18 * ℓ`, and exit-region time bound `3 * ℓ`. -/
theorem theorem_11_4 {n : Nat} (hn : 2 ≤ n) (heven : 2 ∣ n) :
    Solves (needsExclusion (dpNeeds n)) (machine n) ∧
    HasIndependentProgress (dpNeeds n) (machine n) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)),
      ProcessTasks P → LockoutFree P) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ c : Duration),
      TryingTimeBound P ℓ c (3 * c.val + 18 * ℓ.val)) ∧
    (∀ (U : Collection (sig n)) (P : TaskPartition (closed (machine n) U)) (ℓ : Duration),
      ExitTimeBound P ℓ (3 * ℓ.val)) :=
  ⟨solves hn heven,
   hasIndependentProgress hn,
   fun U P hP => lockoutFree hn heven U P hP,
   fun U P ℓ c => lemma_11_3 hn heven U P ℓ c,
   fun U P ℓ => exit_time_bound hn U P ℓ⟩
```

#### waiter_persists_or_promoted

The two queued processes retain their order until the head releases the fork and promotes the waiter.

[Lean source](../DistributedAlgorithms/ResourceAllocation/RightLeftDP.lean#L2218)

```lean
/-- Waiter persistence and FIFO handoff: an enqueued waiter `i` behind head `j`
(`s.1.heap f = .two j i`) remains waiting unchanged until head `j` resets `f`,
which promotes `i` to head (`t.1.heap f = .one i`). -/
theorem waiter_persists_or_promoted {n : Nat} {U : Collection (sig n)}
    {s t : Config U} {a : Label (sig n)} {f j i : Fin n}
    (hinv : Invariant U s)
    (hstep : (closed (machine n) U).step s a t)
    (hwait : s.1.heap f = .two j i) :
    t.1.heap f = .two j i ∨
      (a.1 = j ∧
        ((f = firstFork j ∧ s.1.proc j = .resetFirst ∧ t.1.proc j = .resetSecond ∧
            a = ⟨j, .access (firstFork j) (resetFirstOp j)⟩) ∨
         (f = secondFork j ∧ s.1.proc j = .resetSecond ∧ t.1.proc j = .leaveExit ∧
            a = ⟨j, .access (secondFork j) (resetSecondOp j)⟩)) ∧
        t.1.heap f = .one i) := by
  rcases a with ⟨k, op⟩
  cases op with
  | internal x => nomatch x
  | user x => nomatch x
  | port d b =>
    cases d with
    | input =>
      have hheap := (closed_step_port_input_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hwait)
    | output =>
      have hheap := (closed_step_port_output_iff.mp hstep).2.1
      exact .inl (by rw [hheap]; exact hwait)
  | access g x =>
    obtain ⟨hready, hout, hheap_ne, _, _, _⟩ := closed_step_access_iff.mp hstep
    by_cases hgf : g = f
    · subst g
      rcases x with ⟨hmem_f, aop⟩
      change readyStep k f aop (s.1.proc k) at hready
      change outcomeStep k f aop (s.1.proc k) (s.1.heap f) (t.1.proc k) (t.1.heap f) at hout
      cases aop with
      | poll =>
        cases hpc : s.1.proc k with
        | tryFirst =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          rw [hwait] at hw
          exact .inl hw
        | trySecond =>
          rw [hpc] at hout
          obtain ⟨_, hpoll⟩ := hout
          obtain ⟨hw, _⟩ := (pollStep_eq_iff ..).mp hpoll
          rw [hwait] at hw
          exact .inl hw
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
      | reset =>
        cases hpc : s.1.proc k with
        | resetFirst =>
          rw [hpc] at hready hout
          change f = firstFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .first (by rw [hpc]; trivial)
          rw [hwait] at hkhead hw
          have hkj : k = j := Option.some.inj hkhead.symm
          subst k
          refine .inr ⟨rfl, .inl ⟨hready, hpc, hq, ?_⟩, hw⟩
          subst hready
          rfl
        | resetSecond =>
          rw [hpc] at hready hout
          change f = secondFork k at hready
          obtain ⟨_, hq, hw⟩ := hout
          have hkhead : (s.1.heap f).head = some k := by
            rw [hready]
            exact hinv.holdsHead k .second (by rw [hpc]; trivial)
          rw [hwait] at hkhead hw
          have hkj : k = j := Option.some.inj hkhead.symm
          subst k
          refine .inr ⟨rfl, .inr ⟨hready, hpc, hq, ?_⟩, hw⟩
          subst hready
          rfl
        | _ =>
          rw [hpc] at hready
          exact False.elim hready
    · exact .inl (by rw [hheap_ne f (Ne.symm hgf)]; exact hwait)
```

#### Solves

For every user collection, reachable states respect the user cycle and exclusion. Each weakly fair process execution satisfies global entry and exit progress.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L190)

```lean
/-- A general resource allocation solution for exclusion specification `E`,
universally quantified over all user collections and weakly fair process task
partitions. -/
structure Solves (E : ExclusionSpec n) (A : Machine M) : Prop where
  wellFormed : ∀ U, WellFormed A U
  quiescent : ∀ U, Quiescent A U
  exclusion : ∀ U, Exclusion E A U
  entryProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → EntryProgress P
  exitProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ExitProgress P
```

#### lockoutFree_of_time_bounds

Assign a clock to the fair execution and use the timed service bounds for the particular user.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L472)

```lean
theorem Solves.lockoutFree_of_time_bounds {E : ExclusionSpec n} (sol : Solves E A)
    (classes : ProcessTasks P) {ℓ₁ ℓ₂ c : Duration} {T X : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T)
    (exiting : ExitTimeBound P ℓ₂ X) : LockoutFree P :=
  lemma_11_1_part1 (fun _ reach _ => sol.active_enabled reach) classes trying exiting
```

#### wrongDPRun_fair

Every process tests its occupied left fork infinitely often after the right forks are taken.

[Lean source](../DistributedAlgorithms/ResourceAllocation/WrongDP.lean#L240)

```lean
theorem wrongDPRun_fair {n : Nat} (hn : 2 ≤ n) :
    (wrongDPRun n hn).Fair (tasks (protocol.machine n) (dpUsers (protocol.signature n))) := by
  have hn0 : 0 < n := by omega
  rw [Path.fair_iff_of_infinite (wrongDPRun n hn) (tasks (protocol.machine n) (dpUsers (protocol.signature n))) (v := wrongDPEvents n hn) rfl]
  rintro ⟨i, b⟩
  cases b with
  | true =>
    left
    intro N
    let t := 2 * n + (n * N + i.val)
    have hle : N ≤ t := by
      have h1 : N ≤ n * N := by
        have := Nat.mul_le_mul_right N hn0
        simpa using this
      omega
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    have hsub : t - 2 * n = n * N + i.val := by omega
    obtain ⟨_, hmod⟩ := div_mod_unique i.isLt (q := N)
    have hfin : (⟨(t - 2 * n) % n, Nat.mod_lt _ hn0⟩ : Fin n) = i :=
      Fin.ext (show (t - 2 * n) % n = i.val by rw [hsub, hmod])
    refine ⟨t, hle, ?_⟩
    simp only [wrongDPEvents, dite_eq_right h1, dite_eq_right h2]
    have hown := leftPollStep.toControlled.action_owned ⟨(t - 2 * n) % n, Nat.mod_lt _ hn0⟩
    exact Prod.ext (hown.1.trans hfin) hown.2
  | false =>
    right
    intro N
    let t := max N (2 * n)
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    refine ⟨t, Nat.le_max_left N (2 * n), ?_⟩
    apply userTask_not_enabled_of_trying
    rw [wrongDPRun_stateAt hn t]
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_right h2]
    rfl
```

#### wrongDP_progress_deadlock_not_stuck

Every process can take its right fork before any process checks its left. The resulting left tests can continue fairly without changing state or granting entry.

[Lean source](../DistributedAlgorithms/ResourceAllocation/WrongDP.lean#L277)

```lean
/-- Discriminator theorem for `WrongDP` (`n ≥ 2`): exhibits the concrete fair
infinite execution reaching the all-try boundary at `n` and the all-right-taken
boundary at `2 * n`, remaining forever in `deadlockState n` with every
philosopher `Enabled` at every `t ≥ 2 * n` (no-op left-fork tests scheduled
fairly) while emitting no `grant` after trying — proving progress deadlock
despite omnipresent enabled controlled actions. -/
theorem wrongDP_progress_deadlock_not_stuck {n : Nat} (hn : 2 ≤ n) :
    let r := wrongDPRun n hn
    let A := protocol.machine n
    let U := dpUsers (protocol.signature n)
    let P := tasks A U
    r.IsFairExecution P ∧
    r.stateAt n = uniformConfig protocol PC.tryRight ForkVal.free .trying ∧
    r.stateAt (2 * n) = deadlockState n ∧
    (∀ t ≥ 2 * n, r.stateAt t = deadlockState n) ∧
    (∀ t ≥ 2 * n, ∀ i : Fin n, Enabled A U (r.stateAt t) i) ∧
    (∃ i, At r n i = .trying) ∧
    criticalAt r n = ∅ ∧
    (∀ l ≥ n, ¬ Emits r l .grant) ∧
    ¬ EntryProgress P := by
  have hn0 : 0 < n := by omega
  have hfair : (wrongDPRun n hn).IsFairExecution
      (tasks (protocol.machine n) (dpUsers (protocol.signature n))) :=
    ⟨⟨uniformConfig_initial rfl rfl, wrongDPRun_legal hn⟩, wrongDPRun_fair hn⟩
  have hstate_n : (wrongDPRun n hn).stateAt n = uniformConfig protocol PC.tryRight ForkVal.free .trying := by
    rw [wrongDPRun_stateAt hn n]
    have h1 : ¬ (n < n) := Nat.lt_irrefl n
    have h2 : n < 2 * n := by omega
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_left h2, Nat.sub_self]
    exact ControlledStep.stateAt_zero _
  have hstate_ge : ∀ t ≥ 2 * n, (wrongDPRun n hn).stateAt t = deadlockState n := by
    intro t ht
    rw [wrongDPRun_stateAt hn t]
    have h1 : ¬ (t < n) := by omega
    have h2 : ¬ (t < 2 * n) := by omega
    simp only [wrongDPExpectedState, ite_eq_right h1, ite_eq_right h2]
  have htry : ∃ i, At (wrongDPRun n hn) n i = .trying := by
    refine ⟨⟨0, hn0⟩, ?_⟩
    change ((wrongDPRun n hn).stateAt n).2 _ = .trying
    rw [hstate_n]
    rfl
  have hcrit : criticalAt (wrongDPRun n hn) n = ∅ := by
    rw [criticalAt_eq_empty_iff]
    intro i
    change ((wrongDPRun n hn).stateAt n).2 i ≠ .critical
    rw [hstate_n]
    exact Region.noConfusion
  have hno_grant : ∀ l ≥ n, ¬ Emits (wrongDPRun n hn) l .grant := by
    intro l hl ⟨j, s', hev⟩
    simp only [wrongDPRun, Word.ofStream, Option.some.injEq] at hev
    have hact : (wrongDPEvents n hn l).1 = ⟨j, .port .output .grant⟩ := congrArg Prod.fst hev
    have h1 : ¬ (l < n) := by omega
    by_cases h2 : l < 2 * n
    · simp only [wrongDPEvents, dite_eq_right h1, dite_eq_left h2] at hact
      exact rightTakeStep.not_grant ⟨l - n, by omega⟩ j hact
    · simp only [wrongDPEvents, dite_eq_right h1, dite_eq_right h2] at hact
      exact leftPollStep.not_grant ⟨(l - 2 * n) % n, Nat.mod_lt _ hn0⟩ j hact
  refine ⟨hfair, hstate_n, hstate_ge (2 * n) (Nat.le_refl _), hstate_ge, ?_,
    htry, hcrit, hno_grant, ?_⟩
  · intro t ht i
    rw [hstate_ge t ht]
    exact deadlockState_all_enabled i
  · intro hprog
    obtain ⟨l, hl, hem⟩ := hprog (wrongDPRun n hn) hfair n htry hcrit
    exact hno_grant l hl hem
```

#### dp_overlap_iff_cyclicNeighbor

A philosopher needs its two adjacent forks. Distinct philosophers overlap exactly when they are neighbors.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L416)

```lean
/-- For any ring with at least two philosophers, two users conflict iff they
are cyclic neighbors (both sides imply `i ≠ j`). -/
theorem dp_overlap_iff_cyclicNeighbor {n : Nat} (hn : 2 ≤ n) (i j : Fin n) :
    Overlap (dpNeeds n) i j ↔ CyclicNeighbor i j := by
  constructor
  · rintro ⟨hne, r, hri, hrj⟩
    simp only [dpNeeds, rightFork, leftFork, Finset.mem_insert, Finset.mem_singleton] at hri hrj
    rcases hri with rfl | rfl <;> rcases hrj with hr | hr
    · exact (hne hr).elim
    · exact .inr hr
    · exact .inl hr.symm
    · exact (hne (ringSucc_injective hr)).elim
  · intro hnbr
    refine ⟨hnbr.ne hn, ?_⟩
    rcases hnbr with rfl | rfl
    · exact ⟨ringSucc i, by simp [dpNeeds, rightFork, leftFork],
        by simp [dpNeeds, rightFork, leftFork]⟩
    · exact ⟨ringSucc j, by simp [dpNeeds, rightFork, leftFork],
        by simp [dpNeeds, rightFork, leftFork]⟩
```

#### lemma_11_1_part2

With no holder now and no future grant, each earlier holder has released. The holder-return condition then allows lockout freedom to force a grant.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L632)

```lean
/-- Lemma 11.1, Part 2 (Lynch §11.1.2, p. 339): well-formedness and
lockout-freedom imply both entry and exit progress on every fair run. -/
theorem lemma_11_1_part2
    (wf : WellFormed A U) (lf : LockoutFree P) :
    EntryProgress P ∧ ExitProgress P :=
  ⟨lemma_11_1_part2_entry wf lf, lemma_11_1_part2_exit lf⟩
```

#### needsExclusion

One shared resource between distinct users suffices to forbid the set.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L43)

```lean
/-- Exclusion specification induced by explicit resource needs: a user set is
excluded iff it contains two distinct users with overlapping needs. -/
def needsExclusion {n : Nat} {R : Type} (needs : Needs n R) : ExclusionSpec n where
  excluded I := ∃ i ∈ I, ∃ j ∈ I, Overlap needs i j
  upwardClosed := by
    rintro I J ⟨i, hi, j, hj, hov⟩ hIJ
    exact ⟨i, hIJ hi, j, hIJ hj, hov⟩
```

#### needsExclusion_safe_iff

The resource-induced exclusion condition tests for a conflicting pair within the set.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L51)

```lean
/-- A user set is safe under `needsExclusion` iff it contains no conflicting
distinct pair of users. -/
theorem needsExclusion_safe_iff {n : Nat} {R : Type} (needs : Needs n R)
    (I : Finset (Fin n)) :
    (needsExclusion needs).Safe I ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ Overlap needs i j := by
  simp [ExclusionSpec.Safe, needsExclusion]
```

#### not_solves_symmetric_dining

Common local rules and equal starts allow the scheduler to match each process step. A granting round violates exclusion. A fair execution without a grant violates entry progress.

[Lean source](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L1062)

```lean
/-- **Theorem 11.2** (Lynch, *Distributed Algorithms* (1996), §11.2, pp. 341–344):
For `n ≥ 2`, every symmetric deterministic or relational nonrandom protocol under
the §11.1.4 restricted shared-memory architecture fails `ResourceAllocation.Solves`
for `needsExclusion (dpNeeds n)`. -/
theorem not_solves_symmetric_dining {n : Nat} (hn : 2 ≤ n) (P : SymmetricProtocol) :
    ¬ Solves (needsExclusion (dpNeeds n)) (P.machine n) := by
  intro sol
  rcases symmetric_dining_witness hn P with
    hwf | hexcl | ⟨_, r, _, hfair, htry, hcrit, hno⟩ | ⟨_, r, _, hfair, _, htry, hcrit, hno⟩
  · exact hwf (sol.wellFormed _)
  · exact hexcl (sol.exclusion _)
  · obtain ⟨l, hl, hem⟩ :=
      sol.entryProgress _ _ (tasks_process _ _) r hfair n htry hcrit
    exact hno l hl hem
  · obtain ⟨l, hl, hem⟩ :=
      sol.entryProgress _ _ (tasks_process _ _) r hfair n htry hcrit
    exact hno l hl hem
```

#### symmetric_dining_witness

Classify the reachable output or the finite or infinite fair execution without a grant.

[Lean source](../DistributedAlgorithms/ResourceAllocation/SymmetricDining.lean#L987)

```lean
/-- Endpoint classification for symmetric dining philosophers on a ring of `n ≥ 2`
philosophers (Lynch, *Distributed Algorithms*, §11.2, Theorem 11.2, pp. 341–344).
Without assuming `Solves`, every symmetric protocol produces at least one
explicit failure witness on canonical cyclic users `dpUsers`:
1. an ill-formed `done` output at a reachable uniform trying state,
2. a reachable uniform critical state (adjacent critical philosophers `0` and `ringSucc 0`),
3. a finite fair terminal execution with all users trying and no `grant`, or
4. an infinite fair round-robin execution scheduling every philosopher infinitely
   often with all users trying and no `grant`. -/
theorem symmetric_dining_witness {n : Nat} (hn : 2 ≤ n) (P : SymmetricProtocol) :
    ¬ WellFormed (P.machine n) (dpUsers (P.signature n)) ∨
    ¬ Exclusion (needsExclusion (dpNeeds n)) (P.machine n) (dpUsers (P.signature n)) ∨
    (∃ (xs : List (Label (P.signature n) × Config (dpUsers (P.signature n))))
       (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
       r.events = Word.ofList xs ∧
       r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
       (∃ i, At r n i = .trying) ∧
       criticalAt r n = ∅ ∧
       ∀ l ≥ n, ¬ Emits r l .grant) ∨
    (∃ (v : Nat → Label (P.signature n) × Config (dpUsers (P.signature n)))
       (r : Path (Config (dpUsers (P.signature n))) (Label (P.signature n))),
       r.events = Word.ofStream v ∧
       r.IsFairExecution (tasks (P.machine n) (dpUsers (P.signature n))) ∧
       (∀ i, UnboundedlyOften (fun k => Owned i (v k).1)) ∧
       (∃ i, At r n i = .trying) ∧
       criticalAt r n = ∅ ∧
       ∀ l ≥ n, ¬ Emits r l .grant) := by
  obtain ⟨p₀, hp₀⟩ := P.procInit
  obtain ⟨v₀, hv₀⟩ := P.varInit
  obtain ⟨p₁, htry⟩ := P.procInput .tryEntry p₀
  by_cases hstop : ∃ m st, iterState P p₁ v₀ m = some st ∧ nextNoGrant P st = none
  · obtain ⟨m₀, st₀, hm₀, hnone⟩ := hstop
    have hreach : Reachable (P.machine n) (dpUsers (P.signature n))
        (uniformConfig P st₀.1 st₀.2 .trying) :=
      iterState_reachable hp₀ hv₀ htry m₀ st₀ hm₀
    by_cases hout : ∃ b q, P.port (d := .output) b st₀.1 q
    · obtain ⟨b, q, hq⟩ := hout
      cases b with
      | done =>
        left
        intro hwf
        let c : ControlledStep P st₀.1 st₀.2 q st₀.2 .remainder := .output .done q hq
        have hst := c.step_at (n := n) (k := 0) (by omega)
        rw [c.stateAt_zero] at hst
        have hreg := hwf _ hreach ⟨0, by omega⟩ .done _ hst
        simp [regionAt, dpUsers, uniformConfig, Reply.source] at hreg
      | grant =>
        right; left
        intro hexcl
        let c : ControlledStep P st₀.1 st₀.2 q st₀.2 .critical := .output .grant q hq
        have hcrit_reach := c.reachable_full_round hreach
        exact not_safe_of_all_critical hn (fun _ => rfl) (hexcl _ hcrit_reach)
    · have hng : ¬ ∃ q w, Nonempty (NoGrantStep P st₀.1 st₀.2 q w) := by
        intro hng
        simp only [nextNoGrant, dite_eq_right hout, dite_eq_left hng] at hnone
        cases hnone
      right; right; left
      exact build_finite_terminal_witness hn hp₀ hv₀ htry hm₀
        (not_enabled_of_no_step hout hng)
  · have hinf_some : ∀ m, ∃ st, iterState P p₁ v₀ m = some st := by
      intro m
      induction m with
      | zero => exact ⟨(p₁, v₀), rfl⟩
      | succ m ih =>
        obtain ⟨st, hst⟩ := ih
        cases hng : nextNoGrant P st with
        | none => exact False.elim (hstop ⟨m, st, hst, hng⟩)
        | some res => exact ⟨res.1, by simp [iterState, hst, hng]⟩
    have hinf : ∀ m, Nonempty (RoundData P p₁ v₀ m) := by
      intro m
      obtain ⟨st, hst⟩ := hinf_some (m + 1)
      exact iterState_roundData_of_lt hst (Nat.lt_succ_self m)
    right; right; right
    exact build_infinite_fair_witness hn hp₀ hv₀ htry hinf
```

#### twoExclusion_not_from_needs

Three users are allowed in every pair. If fixed resource overlap forbids the triple, it would also forbid one of its pairs.

[Lean source](../DistributedAlgorithms/ResourceAllocation/Model.lean#L108)

```lean
/-- Three users under 2-exclusion can coexist in pairs but are excluded as a
triple. Any exclusion induced by fixed resource sets would forbid a pair. -/
theorem twoExclusion_not_from_needs {R : Type} (needs : Needs 3 R) :
    ¬ ∀ users, (needsExclusion needs).excluded users ↔ (kExclusion 3 2).excluded users := by
  intro agrees
  have full : (kExclusion 3 2).excluded Finset.univ := by
    change 2 < (Finset.univ : Finset (Fin 3)).card
    decide
  obtain ⟨i, _, j, _, clash⟩ := (agrees Finset.univ).mpr full
  have pair := (agrees {i, j}).mp ((needsExclusion_pair_excluded_iff needs i j).mpr clash)
  change 2 < ({i, j} : Finset (Fin 3)).card at pair
  rw [Finset.card_pair clash.1] at pair
  exact Nat.lt_irrefl 2 pair
```
