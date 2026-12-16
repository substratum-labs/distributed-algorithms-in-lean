# Chapter 1 · What distributed algorithms specify

[Book outline](README.en.md) · [Coverage map](coverage.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Models determine what an execution can do and which observations count as a solution.

<a href="https://substratumlabs.ai/distributed-algorithms-in-lean/docs/index.en.html#stars/chapter/1"><img src="stars.svg" alt="Open the interactive proof atlas" width="180"></a>

This chapter contributes 6 declarations to the shared atlas. [Interactive reader](README.en.md#interactive)

[1.1 The Subject Matter](#section-1-1) · [1.2 Our Viewpoint](#section-1-2) · [1.3 Overview of Chapters 2–25](#section-1-3) · [1.4 Bibliographic Notes](#section-1-4) · [1.5 Notation](#section-1-5)

<a id="section-1-1"></a>

## 1.1 The Subject Matter

A distributed algorithm specifies how independently executing processes use local information to solve a common problem. Communication can use shared memory or messages. Timing determines which steps and deliveries can overlap, and the failure model determines which actions may be missing or incorrect. These choices matter in communication networks, shared-memory computation and real-time control. In the worked example, processes start together on a directed ring. Each round delivers the message on every link that sends, and each process updates from its own state and incoming message. Its identifier is input, and its announcement is observable. [Lean model](../DistributedAlgorithms/LCR.lean#L15). [First-edition preview](https://www.oreilly.com/library/view/distributed-algorithms/9781558603486/OEBPS/B9781558603486500018.htm).

<a id="section-1-2"></a>

## 1.2 Our Viewpoint

Start with the allowed executions and state the required observations independently of the algorithm. Safety says that any two announcements, even at different rounds, come from the same process. Bounded progress says that someone announces by round n. For a nonempty reliable ring with simultaneous start and distinct identifiers, [LCR correctness](chapter-03.en.md) gives both and identifies round n as the first announcement. The same algorithm with two equal identifiers can produce two announcements in round one. The one-process ring uses a self-loop. A deterministic anonymous ring with common initial state remains symmetric at every round, so two or more processes cannot produce exactly one announcement. The argument separates a proof for one algorithm from a limitation of a model. Round count measures elapsed synchronous rounds, while message count records transmissions. [Follow the Lean examples](chapter-01.en.md#intro-observation).

<a id="section-1-3"></a>

## 1.3 Overview of Chapters 2–25

In [Chapters 2–7](chapter-02.en.md), synchronous networks give each process a common round structure for studying election, graph algorithms and consensus. [Chapter 8](chapter-08.en.md) introduces I/O automata for interleaving executions. [Chapters 9–13](chapter-09.en.md) specialize the model to shared memory and cover resource allocation, consensus and atomic objects. [Chapters 14–22](chapter-14.en.md) use asynchronous communication for graph algorithms, transformations between models, observation, coordination and reliable links. [Chapters 23–25](chapter-23.en.md) bring explicit time and timing bounds into the models for mutual exclusion and consensus. The [shared proof atlas](stars.svg) shows dependencies between Lean declarations.

<a id="section-1-4"></a>

## 1.4 Bibliographic Notes

Nancy A. Lynch’s Distributed Algorithms (Morgan Kaufmann, 1996) organizes proofs by system assumptions and draws on research across distributed computing, concurrency and graph algorithms. For a companion account of the models and proof methods, see [Lamport and Lynch, Distributed Computing: Models and Methods](https://groups.csail.mit.edu/tds/papers/Lynch/handbook-chapter.pdf). The [author’s MIT 6.852J notes](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/lecture-notes/) cover synchronous ring election. See also the [author’s book overview](https://groups.csail.mit.edu/tds/distalgs.html) and the [publisher’s contents](https://www.educate.elsevier.com/book/details/9781558603486).

<a id="section-1-5"></a>

## 1.5 Notation

ℕ starts at zero and ℕ⁺ starts at one. The timing models distinguish nonnegative real values from strictly positive ones. The empty sequence has no events. Restricting a sequence to a set keeps its entries in that set, in their original order and with repetitions. In the ring example, Fin n indexes n processes, uid assigns natural-number identifiers, and t is the observation round. Round 0 observes the initial state. The quantifiers ∀ and ∃ express the difference between [any two announcements](../DistributedAlgorithms/Intro.lean#L6) and [some announcement by the bound](../DistributedAlgorithms/Intro.lean#L10).

<a id="intro-observation"></a>

## §1.2 · How do local announcements establish safety and bounded progress?

Read the observations, the existing theorem and its consequence, then compare duplicate IDs and the anonymous ring.

#### SingleAnnouncer

Announcements at any two times come from the same process.

[Lean source](../DistributedAlgorithms/Intro.lean#L6)

```lean
/-- At any two observation times, announcements identify the same process. -/
def SingleAnnouncer {n : Nat} (observed : Nat → Fin n → Prop) : Prop :=
  ∀ t u i j, observed t i → observed u j → i = j
```

#### AnnouncedBy

At least one announcement occurs by the given round.

[Lean source](../DistributedAlgorithms/Intro.lean#L10)

```lean
/-- At least one announcement has occurred by the supplied bound. -/
def AnnouncedBy {n : Nat} (observed : Nat → Fin n → Prop) (bound : Nat) : Prop :=
  ∃ t, t ≤ bound ∧ ∃ i, observed t i
```

#### elects_maximum

Choose a process holding a maximum. One direction of announces_iff makes it announce in round n. The other makes every announcer a maximum at that round. Distinct IDs identify the same process.

[Lean source](../DistributedAlgorithms/LCR.lean#L104)

```lean
theorem elects_maximum (uid : Fin n → Nat) (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j) :
    ∃ i, IsMaximum uid i ∧ announces uid n i ∧
      ∀ t j, announces uid t j → t = n ∧ j = i := by
  obtain ⟨i, maximal⟩ := maximum_exists uid
  refine ⟨i, maximal, (announces_iff uid distinct n i).mpr ⟨rfl, maximal⟩, ?_⟩
  intro t j h
  obtain ⟨ht, hj⟩ := (announces_iff uid distinct t j).mp h
  exact ⟨ht, distinct (Nat.le_antisymm (maximal j) (hj i))⟩
```

#### identified_safety_and_progress

Derive the observation specifications from the Chapter 3 LCR maximum theorem.

[Lean source](../DistributedAlgorithms/Intro.lean#L14)

```lean
/-- The LCR implementation satisfies both observations for every nonempty identified ring. -/
theorem identified_safety_and_progress {n : Nat} [NeZero n] (uid : Fin n → Nat)
    (distinct : ∀ ⦃i j⦄, uid i = uid j → i = j) :
    SingleAnnouncer (LCR.announces uid) ∧ AnnouncedBy (LCR.announces uid) n := by
  obtain ⟨winner, _, elected, only⟩ := LCR.elects_maximum uid distinct
  constructor
  · intro t u i j hi hj
    exact (only t i hi).2.trans (only u j hj).2.symm
  · exact ⟨n, Nat.le_refl n, winner, elected⟩
```

#### duplicate_ids_double_announce

Both processes with the same ID announce in round one.

[Lean source](../DistributedAlgorithms/Intro.lean#L32)

```lean
/-- Equal IDs return from each neighbor immediately, producing two announcements. -/
theorem duplicate_ids_double_announce :
    LCR.announces (n := 2) (fun _ => 7) 1 ⟨0, by decide⟩ ∧
    LCR.announces (n := 2) (fun _ => 7) 1 ⟨1, by decide⟩ := by
  simp [LCR.announces, LCR.outgoing]
```

#### no_unique_leader

If one process announces, uniformity makes every process announce. With at least two processes this contradicts uniqueness.

[Lean source](../DistributedAlgorithms/Anonymous.lean#L24)

```lean
theorem no_unique_leader {n : Nat} [NeZero n] (hn : 2 ≤ n) {S : Type}
    (update : S → S → S → S) (initial : Fin n → S)
    (same : ∀ i j, initial i = initial j) (leader : S → Prop) (t : Nat) :
    ¬ ∃ i, leader (run update initial t i) ∧
      ∀ j, leader (run update initial t j) → j = i := by
  rintro ⟨i, elected, unique⟩
  let a : Fin n := ⟨0, by omega⟩
  let b : Fin n := ⟨1, by omega⟩
  have every (j : Fin n) : leader (run update initial t j) :=
    uniform update initial same t i j ▸ elected
  have eq := (unique a (every a)).trans (unique b (every b)).symm
  have impossible : (0 : Nat) = 1 := congrArg Fin.val eq
  contradiction
```

#### anonymous_no_unique

Common initial state and deterministic updates preserve symmetry, using the Chapter 3 theorem.

[Lean source](../DistributedAlgorithms/Intro.lean#L24)

```lean
/-- Identical deterministic anonymous processes cannot produce exactly one announcement. -/
theorem anonymous_no_unique {n : Nat} [NeZero n] (hn : 2 ≤ n) {S : Type}
    (update : S → S → S → S) (initial : Fin n → S)
    (same : ∀ i j, initial i = initial j) (leader : S → Prop) (t : Nat) :
    ¬ ∃ i, leader (Anonymous.run update initial t i) ∧
      ∀ j, leader (Anonymous.run update initial t j) → j = i := by
  exact Anonymous.no_unique_leader hn update initial same leader t
```

## Supporting definitions and lemmas

#### self_loop_announces

The reliable self loop returns the ID in round one.

[Lean source](../DistributedAlgorithms/Intro.lean#L38)

```lean
/-- A reliable one-node ring returns its ID along the self loop in round one. -/
theorem self_loop_announces : LCR.announces (n := 1) (fun _ => 7) 1 ⟨0, by decide⟩ := by
  simp [LCR.announces, LCR.outgoing]
```
