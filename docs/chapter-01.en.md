# Chapter 1 · What distributed algorithms specify

[Book outline](README.en.md) · [Copyright and sources](RIGHTS.md) · [Lean code license (Apache-2.0)](../LICENSE)

Models determine what an execution can do and which observations count as a solution.

<a href="https://github.com/substratum-labs/distributed-algorithms-in-lean/archive/refs/heads/main.zip"><img src="stars.svg" alt="Download the interactive proof atlas" width="180"></a>

This chapter contributes 6 declarations to the shared atlas. [Open the downloaded reader](README.en.md#interactive)

[1.1 The Subject Matter](#section-1-1) · [1.2 Our Viewpoint](#section-1-2) · [1.3 Overview of Chapters 2–25](#section-1-3) · [1.4 Bibliographic Notes](#section-1-4) · [1.5 Notation](#section-1-5)

<a id="section-1-1"></a>

## 1.1 The Subject Matter

The first-edition preview situates distributed algorithms in message-passing systems and shared-memory multiprocessors. Our example uses only the former. Imagine two processes starting together and sending only to their neighbor on a ring: each outgoing edge leads to the other process. Topology says who can communicate; synchronous timing delivers each hop reliably in a round. The identity uid is input, local state records what a process knows, and an announcement is an observable event. [Messages and announcements](../DistributedAlgorithms/LCR.lean). [First-edition §1.1 preview](https://www.oreilly.com/library/view/distributed-algorithms/9781558603486/OEBPS/B9781558603486500018.htm).

<a id="section-1-2"></a>

## 1.2 Our Viewpoint

Specify finite-time observations: safety says any two announcements, even at different times, come from the same process; bounded progress says someone announces by round n. For a nonempty ring with simultaneous start, reliable rounds, and injective uid, the [existing LCR theorem](chapter-03.en.md) yields both. Two processes with ID 7 both announce in round one, showing why unique IDs matter; for n=1 the reliable self loop returns the ID in round one. With common initial state, a deterministic anonymous ring of at least two processes cannot have exactly one announcement at any round. This does not implement general fair infinite executions. [Follow the proof and counterexample](chapter-01.en.md#intro-observation); run checks/Intro.lean.

<a id="section-1-3"></a>

## 1.3 Overview of Chapters 2–25

The navigation covers [synchronous networks: Chapters 2–7](README.en.md), asynchronous systems in [shared memory: Chapters 9–13](chapter-09.en.md) and [networks: Chapters 14–22](chapter-14.en.md), with the asynchronous model in Chapter 8, and [partially synchronous systems: Chapters 23–25](chapter-23.en.md). Current compiled evidence specifically covers Chapter 2 synchronous propagation and receive omissions, [Chapter 3 ring election](chapter-03.en.md), and this chapter’s reuse of those results. The project dependency graph is not the textbook chapter dependency graph.

<a id="section-1-4"></a>

## 1.4 Bibliographic Notes

The [publisher’s contents](https://www.educate.elsevier.com/book/details/9781558603486) support the chapter order and five English headings; the [author’s MIT 6.852J lecture notes](https://ocw.mit.edu/courses/6-852j-distributed-algorithms-fall-2009/resources/lecture-notes/) provide a public algorithm account. The five publisher headings have been verified; this project’s companion and examples are original selections, not a sentence-by-sentence or exhaustive notation audit. The book’s full system examples, methodology, bibliography and notation remain unchecked. [Rights notice](RIGHTS.md).

<a id="section-1-5"></a>

## 1.5 Notation

n is the number of processes; Fin n indexes them from 0 to n−1. uid maps processes to natural-number identifiers; t is an observation round, 0 is the initial state and 1 is the end of the first round. ∀ means for all, ∃ means there exists. [Announcement](../DistributedAlgorithms/LCR.lean), [single announcer](../DistributedAlgorithms/Intro.lean), and [bounded announcement](../DistributedAlgorithms/Intro.lean) are Lean predicates. This list covers only notation used in these examples.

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
