import DistributedAlgorithms.MutualExclusion.Model
import DistributedAlgorithms.MutualExclusion.BoundedBypass
import DistributedAlgorithms.IOA.Invariants

/-! Lynch, *Distributed Algorithms* (1996), §10.9.2, pp. 311–312, Theorem 10.39
and Exercise 10.34: the FIFO queue read-modify-write mutual exclusion algorithm
(`QueueME`), using one atomic shared `List (Fin n)` cell initially `[]`, cyclic
users, and one weakly fair task per process.

Proves:
- `queueME_solves`: `Solves (machine n)` (mutex, well-formedness, quiescence,
  entry progress, exit progress).
- `queueME_individualExitService`: individual exit service (`IndividualService r .done`),
  unblocked by any retaining peer.
- `queueME_fifo`: explicit FIFO guarantee with respect to atomic `enter` enqueue order
  without any fairness assumption.
- `queueME_boundedBypass`: `BoundedBypass (machine n) U 1` without any fairness assumption.
- `theorem_10_39`: the joint correctness and bounded bypass claim.
- A concrete two-user finite witness (`witness_step0`..`witness_step4`) reversing
  `tryEntry` request order relative to `enter` enqueue order and allowing one bypass
  after the second process's `enter` trying step. -/
namespace DistributedAlgorithms.MutualExclusion.QueueME

open IOA SharedMemory.LocalReplay

/-! ### Program Counters, Shared Queue Cell, and RMW Signature -/

/-- Book process control states for `QueueME` (Lynch §10.9.2, pp. 311–312). -/
inductive PC where
  | rem
  | enter
  | test
  | leaveTry
  | crit
  | reset
  | leaveExit
  deriving DecidableEq

/-- Alignment between process control state and user region. -/
def PC.region : PC → Region
  | .rem       => .remainder
  | .enter     => .trying
  | .test      => .trying
  | .leaveTry  => .trying
  | .crit      => .critical
  | .reset     => .exit
  | .leaveExit => .exit

/-- Control states in which a process is present in the shared queue. -/
def PC.queued : PC → Bool
  | .test | .leaveTry | .crit | .reset => true
  | .rem | .enter | .leaveExit         => false

/-- Control states in which a process holds the head of the queue. -/
def PC.holds : PC → Bool
  | .leaveTry | .crit | .reset         => true
  | .rem | .enter | .test | .leaveExit => false

/-- The single atomic shared queue cell of `QueueME`. -/
inductive SharedVar where
  | queue
  deriving DecidableEq

/-- Atomic read-modify-write operations on the shared queue cell. -/
inductive RMWOp where
  | enter
  | test
  | reset
  deriving DecidableEq

/-- Chapter 9 shared-memory signature for `QueueME`. -/
def signature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := List (Fin n)
  Proc _ := PC
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions: `tryEntry` sets `enter` (receptive outside `rem`),
`release` sets `reset` (receptive outside `crit`), `grant` outputs from `leaveTry`
to `crit`, and `done` outputs from `leaveExit` to `rem`. -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → PC → PC → Prop
  | .input,  .tryEntry, p, q => q = (if p = .rem then .enter else p)
  | .input,  .release,  p, q => q = (if p = .crit then .reset else p)
  | .output, .grant,    p, q => p = .leaveTry ∧ q = .crit
  | .output, .done,     p, q => p = .leaveExit ∧ q = .rem

/-- Readiness of the three RMW accesses on the shared queue cell. -/
def accessReady : RMWOp → PC → Prop
  | .enter, p => p = .enter
  | .test,  p => p = .test
  | .reset, p => p = .reset

/-- Atomic queue cell outcomes:
- `enter` appends `i` and moves to `leaveTry` if `i` is now first, else `test`;
- `test` reads the queue without modifying it and moves to `leaveTry` if `i` is first, else `test`;
- `reset` removes the head of the queue and moves to `leaveExit`. -/
def accessOutcome {n : Nat} (i : Fin n) :
    RMWOp → PC → List (Fin n) → PC → List (Fin n) → Prop
  | .enter, p, old, q, new =>
      p = .enter ∧ new = old ++ [i] ∧
      q = (if (old ++ [i]).head? = some i then .leaveTry else .test)
  | .test,  p, old, q, new =>
      p = .test ∧ new = old ∧
      q = (if old.head? = some i then .leaveTry else .test)
  | .reset, p, old, q, new =>
      p = .reset ∧ new = old.tail ∧ q = .leaveExit

/-- The `QueueME` shared-memory mutual exclusion machine for `n` processes. -/
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = []
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨[], rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun i _ a p old q new => accessOutcome i a p old q new
  accessTotal := @fun i _ a p hready v => by
    change List (Fin n) at v
    cases a with
    | enter =>
      exact ⟨if (v ++ [i]).head? = some i then .leaveTry else .test,
        v ++ [i], hready, rfl, rfl⟩
    | test =>
      exact ⟨if v.head? = some i then .leaveTry else .test,
        v, hready, rfl, rfl⟩
    | reset =>
      exact ⟨.leaveExit, v.tail, hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change PC at p
    cases a with
    | tryEntry => exact ⟨if p = .rem then .enter else p, rfl⟩
    | release => exact ⟨if p = .crit then .reset else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

section Verification

variable {n : Nat}

abbrev ClosedRun (U : Collection (signature n)) :=
  Path (Config U) (Label (signature n))

def pcAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : PC :=
  s.1.proc i

def queueAt {U : Collection (signature n)} (s : Config U) : List (Fin n) :=
  s.1.heap .queue

/-- Process `i` executes its atomic `enter` enqueue step at position `k`. -/
def EnqueueAt {U : Collection (signature n)} (r : ClosedRun U) (k : Nat) (i : Fin n) : Prop :=
  ∃ t, r.events.get? k = some (⟨i, .access .queue .enter⟩, t)

/-! ### Control-State and List Helpers -/

private theorem pc_eq_rem_of_region {p : PC} (h : p.region = .remainder) : p = .rem := by
  cases p <;> simp_all [PC.region]

private theorem pc_eq_crit_of_region {p : PC} (h : p.region = .critical) : p = .crit := by
  cases p <;> simp_all [PC.region]

private theorem pc_exit_cases {p : PC} (h : p.region = .exit) :
    p = .reset ∨ p = .leaveExit := by
  cases p <;> simp_all [PC.region]

private theorem pc_trying_cases {p : PC} (h : p.region = .trying) :
    p = .enter ∨ p = .test ∨ p = .leaveTry := by
  cases p <;> simp_all [PC.region]

private theorem nodup_append_singleton {α : Type*} {l : List α} {x : α}
    (hnd : l.Nodup) (hx : x ∉ l) : (l ++ [x]).Nodup := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.cons_append, List.nodup_cons]
    have hcons := List.nodup_cons.mp hnd
    refine ⟨?_, ih hcons.2 (fun h => hx (by simp [h]))⟩
    intro hy
    cases List.mem_append.mp hy with
    | inl hys => exact hcons.1 hys
    | inr hxs =>
      rw [List.mem_singleton] at hxs
      subst hxs
      exact hx (by simp)

private theorem list_split_of_mem {α : Type*} {x : α} {l : List α} (h : x ∈ l) :
    ∃ a b, l = a ++ x :: b := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    cases List.mem_cons.mp h with
    | inl eq => exact ⟨[], ys, by simp [eq]⟩
    | inr hy =>
      obtain ⟨a, b, rfl⟩ := ih hy
      exact ⟨y :: a, b, rfl⟩

private theorem mem_tail_of_head_ne {q : List (Fin n)} {i : Fin n}
    (hi : i ∈ q) (hhead : q.head? ≠ some i) : i ∈ q.tail := by
  cases q with
  | nil => cases hi
  | cons x xs =>
    cases List.mem_cons.mp hi with
    | inl eq =>
      subst eq
      exact absurd rfl hhead
    | inr hxs => exact hxs

/-- `i` precedes `j` strictly in queue `q`. -/
def Before (q : List (Fin n)) (i j : Fin n) : Prop :=
  ∃ a b c, q = a ++ i :: (b ++ j :: c)

private theorem before_of_mem_append {q : List (Fin n)} {i j : Fin n} (hi : i ∈ q) :
    Before (q ++ [j]) i j := by
  obtain ⟨a, b, rfl⟩ := list_split_of_mem hi
  exact ⟨a, b, [], by simp [List.append_assoc]⟩

private theorem before_append_right {q : List (Fin n)} {i j k : Fin n}
    (h : Before q i j) : Before (q ++ [k]) i j := by
  rcases h with ⟨a, b, c, rfl⟩
  exact ⟨a, b, c ++ [k], by simp [List.append_assoc]⟩

private theorem before_tail {q : List (Fin n)} {i j : Fin n}
    (h : Before q i j) (hhead : q.head? ≠ some i) : Before q.tail i j := by
  rcases h with ⟨a, b, c, rfl⟩
  cases a with
  | nil => simp at hhead
  | cons x xs => exact ⟨xs, b, c, rfl⟩

private theorem head_ne_of_before {q : List (Fin n)} {i j : Fin n}
    (hnd : q.Nodup) (h : Before q i j) : q.head? ≠ some j := by
  rcases h with ⟨a, b, c, rfl⟩
  cases a with
  | nil =>
    intro hEq
    have hij : i = j := by simpa using hEq
    subst hij
    have hni : i ∉ b ++ i :: c := (List.nodup_cons.mp hnd).1
    exact hni (by simp)
  | cons x xs =>
    intro hEq
    have hxj : x = j := by simpa using hEq
    subst hxj
    have hnx : x ∉ xs ++ i :: (b ++ x :: c) := (List.nodup_cons.mp hnd).1
    exact hnx (by simp)

/-! ### Reusable Step Frame and Effect Classification -/

private theorem step_pc_ne {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hji : j ≠ i) :
    pcAt t j = pcAt s j :=
  st.1.2 j hji

private theorem step_region_ne {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) (hji : j ≠ i) :
    regionAt U t j = regionAt U s j :=
  congrArg U.region (st.2.2 j hji)

/-- Exact classification of a closed-system transition of process `i`, isolating
queue append (`enter`), read-only test (`test`), head removal (`reset`), and port steps. -/
inductive StepEffect {U : Collection (signature n)} (s t : Config U) (i : Fin n) :
    Op (ports (signature n)) i → Prop where
  | tryEntry :
      pcAt s i = .rem → pcAt t i = .enter →
      regionAt U s i = .remainder → regionAt U t i = .trying →
      queueAt t = queueAt s →
      StepEffect s t i (.port .input .tryEntry)
  | release :
      pcAt s i = .crit → pcAt t i = .reset →
      regionAt U s i = .critical → regionAt U t i = .exit →
      queueAt t = queueAt s →
      StepEffect s t i (.port .input .release)
  | grant :
      pcAt s i = .leaveTry → pcAt t i = .crit →
      regionAt U t i = .critical →
      queueAt t = queueAt s →
      StepEffect s t i (.port .output .grant)
  | done :
      pcAt s i = .leaveExit → pcAt t i = .rem →
      regionAt U t i = .remainder →
      queueAt t = queueAt s →
      StepEffect s t i (.port .output .done)
  | enter :
      pcAt s i = .enter →
      queueAt t = queueAt s ++ [i] →
      pcAt t i = (if (queueAt s ++ [i]).head? = some i then .leaveTry else .test) →
      regionAt U t i = regionAt U s i →
      StepEffect s t i (.access .queue .enter)
  | test :
      pcAt s i = .test →
      queueAt t = queueAt s →
      pcAt t i = (if (queueAt s).head? = some i then .leaveTry else .test) →
      regionAt U t i = regionAt U s i →
      StepEffect s t i (.access .queue .test)
  | reset :
      pcAt s i = .reset →
      queueAt t = (queueAt s).tail →
      pcAt t i = .leaveExit →
      regionAt U t i = regionAt U s i →
      StepEffect s t i (.access .queue .reset)

theorem step_effect {U : Collection (signature n)} {s t : Config U} {i : Fin n}
    {op : Op (ports (signature n)) i}
    (hreg : regionAt U s i = (pcAt s i).region)
    (st : (closed (machine n) U).step s ⟨i, op⟩ t) :
    StepEffect s t i op := by
  cases op with
  | port d b =>
    cases d with
    | input =>
      have hsend := U.sends st.2.1
      have hheap : queueAt t = queueAt s := congrArg (fun h => h .queue) st.1.1.2
      cases b with
      | tryEntry =>
        have hp : pcAt s i = .rem := pc_eq_rem_of_region (hreg.symm.trans hsend.1)
        have hq : pcAt t i = .enter := by
          have hstep : pcAt t i = (if pcAt s i = .rem then .enter else pcAt s i) := st.1.1.1
          simpa [hp] using hstep
        exact .tryEntry hp hq hsend.1 hsend.2 hheap
      | release =>
        have hp : pcAt s i = .crit := pc_eq_crit_of_region (hreg.symm.trans hsend.1)
        have hq : pcAt t i = .reset := by
          have hstep : pcAt t i = (if pcAt s i = .crit then .reset else pcAt s i) := st.1.1.1
          simpa [hp] using hstep
        exact .release hp hq hsend.1 hsend.2 hheap
    | output =>
      have hrecv := U.receives st.2.1
      have hheap : queueAt t = queueAt s := congrArg (fun h => h .queue) st.1.1.2
      cases b with
      | grant => exact .grant st.1.1.1.1 st.1.1.1.2 hrecv hheap
      | done => exact .done st.1.1.1.1 st.1.1.1.2 hrecv hheap
  | internal a => exact nomatch a
  | access x a =>
    cases x
    have huser : regionAt U t i = regionAt U s i := congrArg U.region st.2.1
    cases a with
    | enter =>
      rcases st.1.1.2.1 with ⟨hp, hq, hpc⟩
      exact .enter hp hq hpc huser
    | test =>
      rcases st.1.1.2.1 with ⟨hp, hq, hpc⟩
      exact .test hp hq hpc huser
    | reset =>
      rcases st.1.1.2.1 with ⟨hp, hq, hpc⟩
      exact .reset hp hq hpc huser
  | user a => exact nomatch a

/-! ### Core Inductive Invariant -/

/-- Core invariant of `QueueME`:
1. Every process PC matches its user's region.
2. The shared queue has no duplicate process identifiers.
3. Process `i` is in the queue iff its PC is in `{test, leaveTry, crit, reset}`.
4. Any process with PC in `{leaveTry, crit, reset}` is the head of the queue. -/
structure Inv {U : Collection (signature n)} (s : Config U) : Prop where
  regionSync : ∀ i, regionAt U s i = (pcAt s i).region
  nodup : (queueAt s).Nodup
  memIff : ∀ i, i ∈ queueAt s ↔ (pcAt s i).queued = true
  holdsHead : ∀ i, (pcAt s i).holds = true → (queueAt s).head? = some i

theorem inv_init {U : Collection (signature n)} {s : Config U}
    (h : (closed (machine n) U).initial s) : Inv s where
  regionSync i := by
    have hp : pcAt s i = .rem := h.1.1 i
    rw [hp]
    exact U.remainder (h.2 i)
  nodup := by
    have hq : queueAt s = [] := h.1.2 .queue
    simp [hq]
  memIff i := by
    have hp : pcAt s i = .rem := h.1.1 i
    have hq : queueAt s = [] := h.1.2 .queue
    simp [hp, hq, PC.queued]
  holdsHead i hi := by
    have hp : pcAt s i = .rem := h.1.1 i
    simp [hp, PC.holds] at hi

theorem inv_step {U : Collection (signature n)} {s t : Config U} {a : Label (signature n)}
    (h : Inv s) (st : (closed (machine n) U).step s a t) : Inv t := by
  rcases a with ⟨i, op⟩
  cases step_effect (h.regionSync i) st with
  | tryEntry hp hpc _ hregt hq =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp [hregt, hpc, PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · simpa [hq] using h.nodup
    · intro k
      by_cases hk : k = i
      · subst k; rw [hq, hpc, h.memIff i, hp]; rfl
      · rw [hq, step_pc_ne st hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k; simp [hpc, PC.holds] at hkH
      · rw [hq]; exact h.holdsHead k (by rwa [← step_pc_ne st hk])
  | release hp hpc _ hregt hq =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp [hregt, hpc, PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · simpa [hq] using h.nodup
    · intro k
      by_cases hk : k = i
      · subst k; rw [hq, hpc, h.memIff i, hp]; rfl
      · rw [hq, step_pc_ne st hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k; rw [hq]; exact h.holdsHead i (by simp [hp, PC.holds])
      · rw [hq]; exact h.holdsHead k (by rwa [← step_pc_ne st hk])
  | grant hp hpc hregt hq =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp [hregt, hpc, PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · simpa [hq] using h.nodup
    · intro k
      by_cases hk : k = i
      · subst k; rw [hq, hpc, h.memIff i, hp]; rfl
      · rw [hq, step_pc_ne st hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k; rw [hq]; exact h.holdsHead i (by simp [hp, PC.holds])
      · rw [hq]; exact h.holdsHead k (by rwa [← step_pc_ne st hk])
  | done hp hpc hregt hq =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k; simp [hregt, hpc, PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · simpa [hq] using h.nodup
    · intro k
      by_cases hk : k = i
      · subst k; rw [hq, hpc, h.memIff i, hp]; rfl
      · rw [hq, step_pc_ne st hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k; simp [hpc, PC.holds] at hkH
      · rw [hq]; exact h.holdsHead k (by rwa [← step_pc_ne st hk])
  | enter hp hq hpc huser =>
    have hnotmem : i ∉ queueAt s := by
      intro hmem
      have hqd := (h.memIff i).mp hmem
      simp [hp, PC.queued] at hqd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k
        rw [huser, h.regionSync i, hp, hpc]
        split <;> simp [PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · rw [hq]
      exact nodup_append_singleton h.nodup hnotmem
    · intro k
      by_cases hk : k = i
      · subst k
        rw [hq, hpc]
        split <;> simp [PC.queued]
      · rw [hq, step_pc_ne st hk, List.mem_append, List.mem_singleton]
        simp [hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k
        rw [hpc] at hkH
        by_cases hh : (queueAt s ++ [i]).head? = some i
        · rw [hq]; exact hh
        · rw [ite_eq_right hh] at hkH
          exact Bool.noConfusion hkH
      · have hhead : (queueAt s).head? = some k :=
          h.holdsHead k (by rwa [← step_pc_ne st hk])
        rw [hq]
        cases hqs : queueAt s with
        | nil => simp [hqs] at hhead
        | cons x xs =>
          have hx : x = k := by simpa [hqs] using hhead
          simp [hx]
  | test hp hq hpc huser =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      by_cases hk : k = i
      · subst k
        rw [huser, h.regionSync i, hp, hpc]
        split <;> simp [PC.region]
      · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
    · simpa [hq] using h.nodup
    · intro k
      by_cases hk : k = i
      · subst k
        rw [hq, hpc, h.memIff i, hp]
        split <;> simp [PC.queued]
      · rw [hq, step_pc_ne st hk, h.memIff k]
    · intro k hkH
      by_cases hk : k = i
      · subst k
        rw [hpc] at hkH
        by_cases hh : (queueAt s).head? = some i
        · rw [hq]; exact hh
        · rw [ite_eq_right hh] at hkH
          exact Bool.noConfusion hkH
      · rw [hq]; exact h.holdsHead k (by rwa [← step_pc_ne st hk])
  | reset hp hq hpc huser =>
    have hhead : (queueAt s).head? = some i := h.holdsHead i (by simp [hp, PC.holds])
    cases hqs : queueAt s with
    | nil => simp [hqs] at hhead
    | cons x rest =>
      have hx : x = i := by simpa [hqs] using hhead
      subst x
      have hcons := List.nodup_cons.mp (hqs ▸ h.nodup)
      have hqt : queueAt t = rest := by simp [hq, hqs]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k
        by_cases hk : k = i
        · subst k; rw [huser, h.regionSync i, hp, hpc]; rfl
        · rw [step_region_ne st hk, step_pc_ne st hk, h.regionSync k]
      · rw [hqt]; exact hcons.2
      · intro k
        by_cases hk : k = i
        · subst k; simp [hqt, hpc, hcons.1, PC.queued]
        · rw [hqt, step_pc_ne st hk, ← h.memIff k, hqs]
          simp [hk]
      · intro k hkH
        by_cases hk : k = i
        · subst k; simp [hpc, PC.holds] at hkH
        · have hkHead : (queueAt s).head? = some k :=
            h.holdsHead k (by rwa [← step_pc_ne st hk])
          rw [hqs] at hkHead
          have hki : i = k := by simpa using hkHead
          exact absurd hki.symm hk

theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach

theorem path_inv {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (k : Nat) : Inv (r.stateAt k) :=
  inv_of_reachable (run.reachable_at k)

/-! ### Enabledness, Safety, Well-Formedness, and Quiescence -/

theorem enabled_iff_active {U : Collection (signature n)} {s : Config U} {i : Fin n} :
    Enabled (machine n) U s i ↔ Active (pcAt s i).region := by
  rw [enabled_iff_local]
  constructor
  · rintro ⟨op, hready⟩
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        rcases hready with ⟨q, hq⟩
        cases b with
        | grant =>
          have hp : pcAt s i = .leaveTry := hq.1
          simp [hp, PC.region, Active]
        | done =>
          have hp : pcAt s i = .leaveExit := hq.1
          simp [hp, PC.region, Active]
    | internal a => exact nomatch a
    | access x a =>
      cases a with
      | enter =>
        have hp : pcAt s i = .enter := hready
        simp [hp, PC.region, Active]
      | test =>
        have hp : pcAt s i = .test := hready
        simp [hp, PC.region, Active]
      | reset =>
        have hp : pcAt s i = .reset := hready
        simp [hp, PC.region, Active]
    | user a => exact hready.elim
  · intro hact
    cases hp : pcAt s i with
    | rem => simp [hp, PC.region, Active] at hact
    | enter => exact ⟨.access .queue .enter, hp⟩
    | test => exact ⟨.access .queue .test, hp⟩
    | leaveTry => exact ⟨.port .output .grant, ⟨.crit, hp, rfl⟩⟩
    | crit => simp [hp, PC.region, Active] at hact
    | reset => exact ⟨.access .queue .reset, hp⟩
    | leaveExit => exact ⟨.port .output .done, ⟨.rem, hp, rfl⟩⟩

theorem queueME_mutex {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) (i j : Fin n)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  have hinv := inv_of_reachable reach
  have hpi : pcAt s i = .crit := pc_eq_crit_of_region ((hinv.regionSync i).symm.trans hi)
  have hpj : pcAt s j = .crit := pc_eq_crit_of_region ((hinv.regionSync j).symm.trans hj)
  have hhi : (queueAt s).head? = some i := hinv.holdsHead i (by simp [hpi, PC.holds])
  have hhj : (queueAt s).head? = some j := hinv.holdsHead j (by simp [hpj, PC.holds])
  exact Option.some.inj (hhi.symm.trans hhj)

theorem queueME_wellFormed {U : Collection (signature n)} {s t : Config U}
    (reach : Reachable (machine n) U s) (i : Fin n) (b : Reply)
    (st : (closed (machine n) U).step s ⟨i, .port .output b⟩ t) :
    regionAt U s i = b.source := by
  have hinv := inv_of_reachable reach
  cases step_effect (hinv.regionSync i) st with
  | grant hp _ _ _ => rw [hinv.regionSync i, hp]; rfl
  | done hp _ _ _ => rw [hinv.regionSync i, hp]; rfl

theorem queueME_quiescent {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) (i : Fin n)
    (hnot : ¬ Active (regionAt U s i)) : ¬ Enabled (machine n) U s i := by
  have hinv := inv_of_reachable reach
  rw [enabled_iff_active, ← hinv.regionSync i]
  exact hnot

/-! ### Process Fairness and Controlled-Step Helpers -/

def ProcessFair {U : Collection (signature n)} (r : ClosedRun U) : Prop :=
  ∀ i k, (∀ l ≥ k, Enabled (machine n) U (r.stateAt l) i) →
    ∃ l ≥ k, ∃ op t, processOp op = true ∧ r.events.get? l = some (⟨i, op⟩, t)

theorem processFair_of_partition {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.Fair P) : ProcessFair r := by
  intro i k on
  obtain ⟨task, member⟩ := classes.process i
  rcases fair task with acts | off
  · obtain ⟨l, le, ⟨j, op⟩, t, he, mem⟩ := acts k
    obtain ⟨rfl, own⟩ := (member _).mp mem
    exact ⟨l, le, op, t, own, he⟩
  · obtain ⟨l, le, disabled⟩ := off k
    obtain ⟨a, t, own, st⟩ := on l le
    exact (disabled ⟨a, t, (member a).mpr own, st⟩).elim

private theorem step_owned_from_leaveExit {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .leaveExit) :
    op = .port .output .done := by
  cases step_effect (hinv.regionSync i) st <;> simp_all [processOp]

private theorem step_owned_from_reset {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .reset) :
    pcAt t i = .leaveExit := by
  cases step_effect (hinv.regionSync i) st <;> simp_all [processOp]

private theorem step_owned_from_leaveTry {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .leaveTry) :
    op = .port .output .grant := by
  cases step_effect (hinv.regionSync i) st <;> simp_all [processOp]

private theorem step_owned_from_enter {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .enter) :
    queueAt t = queueAt s ++ [i] := by
  cases step_effect (hinv.regionSync i) st <;> simp_all [processOp]

private theorem step_owned_from_test {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (hown : processOp op = true) (hp : pcAt s i = .test) :
    pcAt t i = (if (queueAt s).head? = some i then .leaveTry else .test) := by
  cases step_effect (hinv.regionSync i) st <;> simp_all [processOp]

/-! ### Individual Exit Service and Exit Progress -/

private theorem leaveExit_emits_done {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .leaveExit) :
    ∃ l ≥ k, ReplyAt r l i .done := by
  by_contra hno
  have hnd : ∀ l ≥ k, ¬ ReplyAt r l i .done := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .leaveExit := by
    intro l le
    induction le with
    | refl => exact hs
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [pcAt, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        rw [hpost]
        by_cases hji : j = i
        · subst hji
          cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, op⟩ t he) with
          | done _ _ _ _ => exact absurd ⟨t, he⟩ (hnd l le)
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | grant hp _ _ _
          | enter hp _ _ _ | test hp _ _ _ | reset hp _ _ _ =>
            simp_all
        · rw [step_pc_ne (run.2 l ⟨j, op⟩ t he) (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active]))
  have hop := step_owned_from_leaveExit (path_inv run l) (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hnd l le ⟨t, hop ▸ he⟩

private theorem reset_reaches_leaveExit {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .reset) :
    ∃ l ≥ k, pcAt (r.stateAt l) i = .leaveExit := by
  by_contra hno
  have hnl : ∀ l ≥ k, pcAt (r.stateAt l) i ≠ .leaveExit := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .reset := by
    intro l le
    induction le with
    | refl => exact hs
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [pcAt, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        rw [hpost]
        by_cases hji : j = i
        · subst hji
          cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, op⟩ t he) with
          | reset _ _ hpc _ =>
            exact absurd (hpost ▸ hpc) (hnl (l + 1) (Nat.le_succ_of_le le))
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | grant hp _ _ _
          | done hp _ _ _ | enter hp _ _ _ | test hp _ _ _ =>
            simp_all
        · rw [step_pc_ne (run.2 l ⟨j, op⟩ t he) (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active]))
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have hle : pcAt (r.stateAt (l + 1)) i = .leaveExit := by
    rw [hpost]
    exact step_owned_from_reset (path_inv run l) (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hnl (l + 1) (Nat.le_succ_of_le le) hle

/-- Every exiting process individually receives `done` under process fairness,
without any assumption that other peers release the critical section. -/
theorem queueME_individualExitService_of_processFair {U : Collection (signature n)}
    {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (pfair : ProcessFair r) :
    IndividualService r .done := by
  intro k i hi
  have hpc : (pcAt (r.stateAt k) i).region = .exit :=
    ((path_inv run k).regionSync i).symm.trans hi
  rcases pc_exit_cases hpc with hres | hle
  · obtain ⟨m, hmk, hmle⟩ := reset_reaches_leaveExit run pfair hres
    obtain ⟨l, hlm, hdone⟩ := leaveExit_emits_done run pfair hmle
    exact ⟨l, Nat.le_trans hmk hlm, hdone⟩
  · exact leaveExit_emits_done run pfair hle

theorem queueME_individualExitService {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) :
    IndividualService r .done :=
  queueME_individualExitService_of_processFair fair.1 (processFair_of_partition classes fair.2)

theorem queueME_exitProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  obtain ⟨l, hlk, t, ht⟩ := queueME_individualExitService classes fair k i hi
  exact ⟨l, hlk, i, t, ht⟩

/-! ### Entry Progress -/

private theorem leaveTry_emits_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .leaveTry) :
    ∃ l ≥ k, ReplyAt r l i .grant := by
  by_contra hno
  have hng : ∀ l ≥ k, ¬ ReplyAt r l i .grant := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .leaveTry := by
    intro l le
    induction le with
    | refl => exact hs
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [pcAt, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        rw [hpost]
        by_cases hji : j = i
        · subst hji
          cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, op⟩ t he) with
          | grant _ _ _ _ => exact absurd ⟨t, he⟩ (hng l le)
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | done hp _ _ _
          | enter hp _ _ _ | test hp _ _ _ | reset hp _ _ _ =>
            simp_all
        · rw [step_pc_ne (run.2 l ⟨j, op⟩ t he) (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active]))
  have hop := step_owned_from_leaveTry (path_inv run l) (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hng l le ⟨t, hop ▸ he⟩

private theorem test_head_reaches_leaveTry {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .test)
    (hhead : ∀ l ≥ k, (queueAt (r.stateAt l)).head? = some i) :
    ∃ l ≥ k, pcAt (r.stateAt l) i = .leaveTry := by
  by_contra hno
  have hnl : ∀ l ≥ k, pcAt (r.stateAt l) i ≠ .leaveTry := fun l le h => hno ⟨l, le, h⟩
  have hstay : ∀ l ≥ k, pcAt (r.stateAt l) i = .test := by
    intro l le
    induction le with
    | refl => exact hs
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [pcAt, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        rw [hpost]
        by_cases hji : j = i
        · subst hji
          cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, op⟩ t he) with
          | test _ _ hpc _ =>
            have hlt : pcAt (r.stateAt (l + 1)) j = .leaveTry := by
              rw [hpost, hpc, hhead l le, ite_eq_left rfl]
            exact absurd hlt (hnl (l + 1) (Nat.le_succ_of_le le))
          | tryEntry hp _ _ _ _ | release hp _ _ _ _ | grant hp _ _ _
          | done hp _ _ _ | enter hp _ _ _ | reset hp _ _ _ =>
            simp_all
        · rw [step_pc_ne (run.2 l ⟨j, op⟩ t he) (Ne.symm hji)]
          exact ih
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_iff_active.mpr (by simp [hstay l le, PC.region, Active]))
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have hlt : pcAt (r.stateAt (l + 1)) i = .leaveTry := by
    rw [hpost]
    have htest := step_owned_from_test (path_inv run l) (run.2 l ⟨i, op⟩ t he) own (hstay l le)
    simpa [hhead l le] using htest
  exact hnl (l + 1) (Nat.le_succ_of_le le) hlt

private theorem no_crit_of_no_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat}
    (hnc : ∀ j, At r k j ≠ .critical)
    (hno : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .crit := by
  intro l le
  induction le with
  | refl =>
    intro j hcrit
    exact hnc j (((path_inv run k).regionSync j).trans (by simp [hcrit, PC.region]))
  | @step l le ih =>
    intro j
    cases he : r.events.get? l with
    | none => simpa [pcAt, Path.stateAt, he] using ih j
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      rw [hpost]
      by_cases hjp : j = p
      · subst hjp
        cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, op⟩ t he) with
        | grant _ _ _ _ => exact absurd ⟨j, t, he⟩ (hno l le)
        | tryEntry _ hpc _ _ _ | release _ hpc _ _ _ | done _ hpc _ _ | reset _ _ hpc _ =>
          simp [hpc]
        | enter _ _ hpc _ =>
          rw [hpc]; split <;> simp
        | test _ _ hpc _ =>
          rw [hpc]; by_cases hh : (queueAt (r.stateAt l)).head? = some j <;> simp [hh]
      · rw [step_pc_ne (run.2 l ⟨p, op⟩ t he) hjp]
        exact ih j

private theorem reset_backward_of_no_crit {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k a b : Nat}
    (hka : k ≤ a) (hab : a ≤ b)
    (hnc : ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .crit)
    {j : Fin n} (hres : pcAt (r.stateAt b) j = .reset) :
    pcAt (r.stateAt a) j = .reset := by
  induction hab with
  | refl => exact hres
  | @step m hle ih =>
    apply ih
    cases he : r.events.get? m with
    | none => simpa [pcAt, Path.stateAt, he] using hres
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      rw [hpost] at hres
      by_cases hjp : j = p
      · subst hjp
        cases step_effect ((path_inv run m).regionSync j) (run.2 m ⟨j, op⟩ t he) with
        | release hp _ _ _ _ =>
          exact absurd hp (hnc m (Nat.le_trans hka hle) j)
        | tryEntry _ hpc _ _ _ | grant _ hpc _ _ | done _ hpc _ _ | reset _ _ hpc _ =>
          simp [hpc] at hres
        | enter _ _ hpc _ =>
          rw [hpc] at hres
          split at hres <;> contradiction
        | test _ _ hpc _ =>
          rw [hpc] at hres
          by_cases hh : (queueAt (r.stateAt m)).head? = some j <;> simp [hh] at hres
      · rwa [step_pc_ne (run.2 m ⟨p, op⟩ t he) hjp] at hres

private theorem trying_persists_of_no_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {k : Nat} {i : Fin n}
    (htry : At r k i = .trying) (hno : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, At r l i = .trying := by
  intro l le
  induction le with
  | refl => exact htry
  | @step l le ih =>
    cases he : r.events.get? l with
    | none => simpa [At, regionAt, Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      change regionAt U (r.stateAt (l + 1)) i = .trying
      rw [hpost]
      by_cases hip : i = p
      · subst hip
        have hreg : (pcAt (r.stateAt l) i).region = .trying :=
          ((path_inv run l).regionSync i).symm.trans ih
        cases step_effect ((path_inv run l).regionSync i) (run.2 l ⟨i, op⟩ t he) with
        | grant _ _ _ _ => exact absurd ⟨i, t, he⟩ (hno l le)
        | enter _ _ _ huser | test _ _ _ huser | reset _ _ _ huser =>
          exact huser.trans ih
        | tryEntry hp _ _ _ _ | release hp _ _ _ _ | done hp _ _ _ =>
          simp [hp, PC.region] at hreg
      · rw [step_region_ne (run.2 l ⟨p, op⟩ t he) hip]
        exact ih

private theorem eventually_no_reset {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r) {k : Nat}
    (hnc : ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .crit) :
    ∃ m ≥ k, ∀ l ≥ m, ∀ j, pcAt (r.stateAt l) j ≠ .reset := by
  by_cases hex : ∃ h, pcAt (r.stateAt k) h = .reset
  · obtain ⟨h, hh⟩ := hex
    obtain ⟨m, hmk, hmle⟩ := reset_reaches_leaveExit run fair hh
    refine ⟨m, hmk, fun l hlm j hj => ?_⟩
    have hjk : pcAt (r.stateAt k) j = .reset :=
      reset_backward_of_no_crit run (Nat.le_refl k) (Nat.le_trans hmk hlm) hnc hj
    have hhead_h : (queueAt (r.stateAt k)).head? = some h :=
      (path_inv run k).holdsHead h (by simp [hh, PC.holds])
    have hhead_j : (queueAt (r.stateAt k)).head? = some j :=
      (path_inv run k).holdsHead j (by simp [hjk, PC.holds])
    have hjeq : j = h := Option.some.inj (hhead_j.symm.trans hhead_h)
    have hjm : pcAt (r.stateAt m) j = .reset :=
      reset_backward_of_no_crit run hmk hlm hnc hj
    rw [hjeq, hmle] at hjm
    cases hjm
  · refine ⟨k, Nat.le_refl k, fun l hlk j hj => ?_⟩
    exact hex ⟨j, reset_backward_of_no_crit run (Nat.le_refl k) hlk hnc hj⟩

private theorem eventually_nonempty_queue {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {m : Nat} {i : Fin n} (htry : ∀ l ≥ m, At r l i = .trying) :
    ∃ m' ≥ m, queueAt (r.stateAt m') ≠ [] := by
  by_contra hno
  have hempty : ∀ l ≥ m, queueAt (r.stateAt l) = [] := by
    intro l hl
    by_contra hne
    exact hno ⟨l, hl, hne⟩
  have henter : ∀ l ≥ m, pcAt (r.stateAt l) i = .enter := by
    intro l hl
    have hreg : (pcAt (r.stateAt l) i).region = .trying :=
      ((path_inv run l).regionSync i).symm.trans (htry l hl)
    rcases pc_trying_cases hreg with h1 | h2 | h3
    · exact h1
    · have hmem : i ∈ queueAt (r.stateAt l) :=
        ((path_inv run l).memIff i).mpr (by simp [h2, PC.queued])
      simp [hempty l hl] at hmem
    · have hmem : i ∈ queueAt (r.stateAt l) :=
        ((path_inv run l).memIff i).mpr (by simp [h3, PC.queued])
      simp [hempty l hl] at hmem
  obtain ⟨l, hl, op, t, own, he⟩ := fair i m (fun l hl =>
    enabled_iff_active.mpr (by simp [henter l hl, PC.region, Active]))
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have hq := step_owned_from_enter (path_inv run l) (run.2 l ⟨i, op⟩ t he) own (henter l hl)
  have hne : queueAt (r.stateAt (l + 1)) ≠ [] := by
    rw [hpost, hq]
    simp
  exact hne (hempty (l + 1) (Nat.le_succ_of_le hl))

private theorem head_persists_of_no_reset {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {m : Nat} {h : Fin n}
    (hhead : (queueAt (r.stateAt m)).head? = some h)
    (hnores : ∀ l ≥ m, ∀ j, pcAt (r.stateAt l) j ≠ .reset) :
    ∀ l ≥ m, (queueAt (r.stateAt l)).head? = some h := by
  intro l le
  induction le with
  | refl => exact hhead
  | @step l le ih =>
    cases he : r.events.get? l with
    | none => simpa [queueAt, Path.stateAt, he] using ih
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      rw [hpost]
      cases step_effect ((path_inv run l).regionSync p) (run.2 l ⟨p, op⟩ t he) with
      | tryEntry _ _ _ _ hq | release _ _ _ _ hq | grant _ _ _ hq
      | done _ _ _ hq | test _ hq _ _ =>
        rw [hq]; exact ih
      | enter _ hq _ _ =>
        rw [hq]
        cases hqs : queueAt (r.stateAt l) with
        | nil => simp [hqs] at ih
        | cons x xs =>
          have hx : x = h := by simpa [hqs] using ih
          simp [hx]
      | reset hp _ _ _ =>
        exact absurd hp (hnores l le p)

theorem queueME_entryProgress_of_processFair {U : Collection (signature n)}
    {r : ClosedRun U} (run : r.IsExecution (closed (machine n) U))
    (pfair : ProcessFair r) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra hno
  have hng : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => hno ⟨l, le, h⟩
  have hnc := no_crit_of_no_grant run noHolder hng
  obtain ⟨m₁, hm₁k, hnores⟩ := eventually_no_reset run pfair hnc
  obtain ⟨i, hi⟩ := trying
  have htryAll := trying_persists_of_no_grant run hi hng
  obtain ⟨m₂, hm₂₁, hqne⟩ := eventually_nonempty_queue run pfair
    (fun l hl => htryAll l (Nat.le_trans hm₁k hl))
  cases hq : queueAt (r.stateAt m₂) with
  | nil => exact hqne hq
  | cons h rest =>
    have hhead_m₂ : (queueAt (r.stateAt m₂)).head? = some h := by simp [hq]
    have hheadAll := head_persists_of_no_reset run hhead_m₂
      (fun l hl => hnores l (Nat.le_trans hm₂₁ hl))
    have hmem : h ∈ queueAt (r.stateAt m₂) := by simp [hq]
    have hqd : (pcAt (r.stateAt m₂) h).queued = true := ((path_inv run m₂).memIff h).mp hmem
    have hnc_m₂ : pcAt (r.stateAt m₂) h ≠ .crit := hnc m₂ (Nat.le_trans hm₁k hm₂₁) h
    have hnr_m₂ : pcAt (r.stateAt m₂) h ≠ .reset := hnores m₂ hm₂₁ h
    cases hp : pcAt (r.stateAt m₂) h with
    | rem | enter | leaveExit => simp [hp, PC.queued] at hqd
    | crit => exact hnc_m₂ hp
    | reset => exact hnr_m₂ hp
    | leaveTry =>
      obtain ⟨l, hlm₂, t, ht⟩ := leaveTry_emits_grant run pfair hp
      exact hng l (Nat.le_trans hm₁k (Nat.le_trans hm₂₁ hlm₂)) ⟨h, t, ht⟩
    | test =>
      obtain ⟨m₃, hm₃₂, hlt⟩ := test_head_reaches_leaveTry run pfair hp hheadAll
      obtain ⟨l, hlm₃, t, ht⟩ := leaveTry_emits_grant run pfair hlt
      exact hng l (Nat.le_trans hm₁k (Nat.le_trans hm₂₁ (Nat.le_trans hm₃₂ hlm₃))) ⟨h, t, ht⟩

theorem queueME_entryProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant :=
  queueME_entryProgress_of_processFair fair.1 (processFair_of_partition classes fair.2) k trying noHolder

/-! ### Main Correctness Theorem (Lynch, Theorem 10.39) -/

/-- Lynch, *Distributed Algorithms* (1996), §10.9.2, Theorem 10.39:
`QueueME` solves the mutual exclusion problem for every `n : Nat`. -/
theorem queueME_solves {n : Nat} : Solves (machine n) where
  mutex _ _ reach i j hi hj := queueME_mutex reach i j hi hj
  wellFormed _ _ reach i b _ st := queueME_wellFormed reach i b st
  quiescent _ _ reach i hnot := queueME_quiescent reach i hnot
  entryProgress _ _ classes _ fair k htry hnc :=
    queueME_entryProgress classes fair k htry hnc
  exitProgress _ _ classes _ fair k hex :=
    queueME_exitProgress classes fair k hex

/-! ### Indexed Interval Queue-Order Invariants, Explicit FIFO, and 1-Bounded Bypass -/

private theorem step_mem_queue_of_trying {U : Collection (signature n)} {s t : Config U}
    {p i : Fin n} {op : Op (ports (signature n)) p}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨p, op⟩ t)
    (htry : regionAt U s i = .trying) (hi : i ∈ queueAt s) :
    i ∈ queueAt t := by
  cases step_effect (hinv.regionSync p) st with
  | tryEntry _ _ _ _ hq | release _ _ _ _ hq | grant _ _ _ hq
  | done _ _ _ hq | test _ hq _ _ =>
    rw [hq]; exact hi
  | enter _ hq _ _ =>
    rw [hq]; exact List.mem_append_left [p] hi
  | reset hp hq _ _ =>
    have hhead : (queueAt s).head? = some p := hinv.holdsHead p (by simp [hp, PC.holds])
    have hpi : p ≠ i := by
      intro eq; subst eq
      have hreg := hinv.regionSync p
      rw [hp, htry] at hreg
      cases hreg
    rw [hq]
    exact mem_tail_of_head_ne hi (by rw [hhead]; exact fun eq => hpi (Option.some.inj eq))

private theorem step_before_of_trying {U : Collection (signature n)} {s t : Config U}
    {p i j : Fin n} {op : Op (ports (signature n)) p}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨p, op⟩ t)
    (htry : regionAt U s i = .trying) (hb : Before (queueAt s) i j) :
    Before (queueAt t) i j := by
  cases step_effect (hinv.regionSync p) st with
  | tryEntry _ _ _ _ hq | release _ _ _ _ hq | grant _ _ _ hq
  | done _ _ _ hq | test _ hq _ _ =>
    rw [hq]; exact hb
  | enter _ hq _ _ =>
    rw [hq]; exact before_append_right hb
  | reset hp hq _ _ =>
    have hhead : (queueAt s).head? = some p := hinv.holdsHead p (by simp [hp, PC.holds])
    have hpi : p ≠ i := by
      intro eq; subst eq
      have hreg := hinv.regionSync p
      rw [hp, htry] at hreg
      cases hreg
    rw [hq]
    exact before_tail hb (by rw [hhead]; exact fun eq => hpi (Option.some.inj eq))

theorem mem_queue_preserved {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {i : Fin n} {a b : Nat}
    (hab : a ≤ b) (htry : ∀ m, a ≤ m → m < b → At r m i = .trying)
    (ha : i ∈ queueAt (r.stateAt a)) :
    i ∈ queueAt (r.stateAt b) := by
  induction hab with
  | refl => exact ha
  | @step m hle ih =>
    have hm : i ∈ queueAt (r.stateAt m) :=
      ih (fun m' h1 h2 => htry m' h1 (Nat.lt_succ_of_lt h2))
    cases he : r.events.get? m with
    | none => simpa [queueAt, Path.stateAt, he] using hm
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      rw [hpost]
      exact step_mem_queue_of_trying (path_inv run m) (run.2 m ⟨p, op⟩ t he)
        (htry m hle (Nat.lt_succ_self m)) hm

theorem before_preserved {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {i j : Fin n} {a b : Nat}
    (hab : a ≤ b) (htry : ∀ m, a ≤ m → m < b → At r m i = .trying)
    (ha : Before (queueAt (r.stateAt a)) i j) :
    Before (queueAt (r.stateAt b)) i j := by
  induction hab with
  | refl => exact ha
  | @step m hle ih =>
    have hm : Before (queueAt (r.stateAt m)) i j :=
      ih (fun m' h1 h2 => htry m' h1 (Nat.lt_succ_of_lt h2))
    cases he : r.events.get? m with
    | none => simpa [queueAt, Path.stateAt, he] using hm
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      rw [hpost]
      exact step_before_of_trying (path_inv run m) (run.2 m ⟨p, op⟩ t he)
        (htry m hle (Nat.lt_succ_self m)) hm

/-- Explicit FIFO service order (safety property, no fairness required):
if `i` enqueues at `s₁` and `j` enqueues strictly later at `s₂`, then `j` cannot
be granted at any step `l ≥ s₂` while `i` remains in the same pending trying interval. -/
theorem queueME_fifo {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {s₁ s₂ l : Nat} {i j : Fin n}
    (he₁ : EnqueueAt r s₁ i) (he₂ : EnqueueAt r s₂ j)
    (h₁₂ : s₁ < s₂) (h₂l : s₂ ≤ l)
    (htry : ∀ m, s₁ < m → m ≤ l → At r m i = .trying) :
    ¬ ReplyAt r l j .grant := by
  rintro ⟨tl, htl⟩
  obtain ⟨t₁, ht₁⟩ := he₁
  obtain ⟨t₂, ht₂⟩ := he₂
  have hs₂_lt : s₂ < l := by
    by_cases heq : s₂ = l
    · subst heq
      rw [ht₂] at htl
      cases htl
    · omega
  have hi_s₁ : i ∈ queueAt (r.stateAt (s₁ + 1)) := by
    have hpost : r.stateAt (s₁ + 1) = t₁ := by simp [Path.stateAt, ht₁]
    rw [hpost]
    cases step_effect ((path_inv run s₁).regionSync i) (run.2 s₁ ⟨i, .access .queue .enter⟩ t₁ ht₁) with
    | enter _ hq _ _ => rw [hq]; simp
  have hi_s₂ : i ∈ queueAt (r.stateAt s₂) :=
    mem_queue_preserved run (by omega) (fun m h1 h2 => htry m (by omega) (by omega)) hi_s₁
  have hbef_s₂ : Before (queueAt (r.stateAt (s₂ + 1))) i j := by
    have hpost : r.stateAt (s₂ + 1) = t₂ := by simp [Path.stateAt, ht₂]
    rw [hpost]
    cases step_effect ((path_inv run s₂).regionSync j) (run.2 s₂ ⟨j, .access .queue .enter⟩ t₂ ht₂) with
    | enter _ hq _ _ => rw [hq]; exact before_of_mem_append hi_s₂
  have hbef_l : Before (queueAt (r.stateAt l)) i j :=
    before_preserved run (by omega) (fun m h1 h2 => htry m (by omega) (by omega)) hbef_s₂
  have hhead : (queueAt (r.stateAt l)).head? = some j := by
    cases step_effect ((path_inv run l).regionSync j) (run.2 l ⟨j, .port .output .grant⟩ tl htl) with
    | grant hp _ _ _ => exact (path_inv run l).holdsHead j (by simp [hp, PC.holds])
  exact head_ne_of_before (path_inv run l).nodup hbef_l hhead

/-- After `j` receives a grant while `i` is queued, either `j` has not re-entered
`{test, leaveTry}` yet, or `j` has re-enqueued strictly behind `i`. -/
private def PostGrant {U : Collection (signature n)} (s : Config U) (i j : Fin n) : Prop :=
  (pcAt s j ≠ .test ∧ pcAt s j ≠ .leaveTry) ∨ Before (queueAt s) i j

private theorem step_postGrant {U : Collection (signature n)} {s t : Config U}
    {p i j : Fin n} {op : Op (ports (signature n)) p}
    (hinv : Inv s) (st : (closed (machine n) U).step s ⟨p, op⟩ t)
    (htry : regionAt U s i = .trying) (hi : i ∈ queueAt s)
    (hpg : PostGrant s i j) :
    PostGrant t i j := by
  rcases hpg with ⟨hnt, hnl⟩ | hbef
  · by_cases hpj : p = j
    · subst hpj
      cases step_effect (hinv.regionSync p) st with
      | tryEntry _ hpc _ _ _ | release _ hpc _ _ _ | done _ hpc _ _ | reset _ _ hpc _ =>
        exact Or.inl (by simp [hpc])
      | grant hp _ _ _ => exact absurd hp hnl
      | test hp _ _ _ => exact absurd hp hnt
      | enter _ hq _ _ =>
        refine Or.inr ?_
        rw [hq]
        exact before_of_mem_append hi
    · exact Or.inl (by rw [step_pc_ne st (Ne.symm hpj)]; exact ⟨hnt, hnl⟩)
  · exact Or.inr (step_before_of_trying hinv st htry hbef)

private theorem postGrant_preserved {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {i j : Fin n} {a b : Nat}
    (hab : a ≤ b) (htry : ∀ m, a ≤ m → m < b → At r m i = .trying)
    (hmem : ∀ m, a ≤ m → m < b → i ∈ queueAt (r.stateAt m))
    (ha : PostGrant (r.stateAt a) i j) :
    PostGrant (r.stateAt b) i j := by
  induction hab with
  | refl => exact ha
  | @step m hle ih =>
    have hm : PostGrant (r.stateAt m) i j :=
      ih (fun m' h1 h2 => htry m' h1 (Nat.lt_succ_of_lt h2))
        (fun m' h1 h2 => hmem m' h1 (Nat.lt_succ_of_lt h2))
    cases he : r.events.get? m with
    | none => simpa [PostGrant, pcAt, queueAt, Path.stateAt, he] using hm
    | some x =>
      rcases x with ⟨⟨p, op⟩, t⟩
      have hpost : r.stateAt (m + 1) = t := by simp [Path.stateAt, he]
      rw [hpost]
      exact step_postGrant (path_inv run m) (run.2 m ⟨p, op⟩ t he)
        (htry m hle (Nat.lt_succ_self m)) (hmem m hle (Nat.lt_succ_self m)) hm

private theorem bypasses_not_lt {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) {s l₁ l₂ : Nat} {i j : Fin n}
    (htryStep : TryingStep r s i)
    (hl₁ : l₁ ∈ bypasses r s i j) (hl₂ : l₂ ∈ bypasses r s i j)
    (hlt : l₁ < l₂) : False := by
  rcases hl₁ with ⟨hs₁, htry₁, ⟨t₁, ht₁⟩⟩
  rcases hl₂ with ⟨hs₂, htry₂, ⟨t₂, ht₂⟩⟩
  rcases htryStep with ⟨hat, ⟨p, op⟩, ts, hts, ⟨hp_eq, hown⟩⟩
  dsimp only at hp_eq
  subst p
  have hi_s : i ∈ queueAt (r.stateAt (s + 1)) := by
    have hpost : r.stateAt (s + 1) = ts := by simp [Path.stateAt, hts]
    rw [hpost]
    cases step_effect ((path_inv run s).regionSync i) (run.2 s ⟨i, op⟩ ts hts) with
    | tryEntry _ _ _ _ _ | release _ _ _ _ _ => simp [processOp] at hown
    | done hp _ _ _ | reset hp _ _ _ =>
      have hreg := (path_inv run s).regionSync i
      change regionAt U (r.stateAt s) i = .trying at hat
      rw [hp, hat] at hreg
      cases hreg
    | grant _ _ hregt _ =>
      have hcrit : At r (s + 1) i = .critical := by
        change regionAt U (r.stateAt (s + 1)) i = .critical
        rw [hpost]; exact hregt
      have ht := htry₁ (s + 1) (Nat.lt_succ_self s) (by omega)
      rw [hcrit] at ht
      cases ht
    | enter _ hq _ _ => rw [hq]; simp
    | test hp hq _ _ =>
      rw [hq]
      exact ((path_inv run s).memIff i).mpr (by simp [hp, PC.queued])
  have hpg₁ : PostGrant (r.stateAt (l₁ + 1)) i j := by
    have hpost : r.stateAt (l₁ + 1) = t₁ := by simp [Path.stateAt, ht₁]
    rw [hpost]
    cases step_effect ((path_inv run l₁).regionSync j) (run.2 l₁ ⟨j, .port .output .grant⟩ t₁ ht₁) with
    | grant _ hpc _ _ => exact Or.inl (by simp [hpc])
  have hpg₂ : PostGrant (r.stateAt l₂) i j :=
    postGrant_preserved run (by omega)
      (fun m h1 h2 => htry₂ m (by omega) (by omega))
      (fun m h1 h2 => mem_queue_preserved run (by omega)
        (fun m' h1' h2' => htry₂ m' (by omega) (by omega)) hi_s)
      hpg₁
  have hpc₂ : pcAt (r.stateAt l₂) j = .leaveTry := by
    cases step_effect ((path_inv run l₂).regionSync j) (run.2 l₂ ⟨j, .port .output .grant⟩ t₂ ht₂) with
    | grant hp _ _ _ => exact hp
  rcases hpg₂ with ⟨_, hnl⟩ | hbef
  · exact hnl hpc₂
  · have hhead : (queueAt (r.stateAt l₂)).head? = some j :=
      (path_inv run l₂).holdsHead j (by simp [hpc₂, PC.holds])
    exact head_ne_of_before (path_inv run l₂).nodup hbef hhead

/-- Lynch, §10.9.2 / Exercise 10.34: `QueueME` satisfies 1-bounded bypass
(no fairness assumption required). -/
theorem queueME_boundedBypass {n : Nat} (U : Collection (signature n)) :
    BoundedBypass (machine n) U 1 := by
  intro r run s i htryStep j _hne
  have hsub : ∀ l₁ ∈ bypasses r s i j, ∀ l₂ ∈ bypasses r s i j, l₁ = l₂ := by
    intro l₁ hl₁ l₂ hl₂
    rcases Nat.lt_trichotomy l₁ l₂ with hlt | heq | hgt
    · exact (bypasses_not_lt run htryStep hl₁ hl₂ hlt).elim
    · exact heq
    · exact (bypasses_not_lt run htryStep hl₂ hl₁ hgt).elim
  by_cases hex : ∃ x, x ∈ bypasses r s i j
  · obtain ⟨x, hx⟩ := hex
    have hEq : bypasses r s i j = {x} :=
      Set.ext fun y => ⟨fun hy => hsub y hy x hx, fun hy => hy ▸ hx⟩
    rw [hEq]
    simp
  · have hEq : bypasses r s i j = ∅ :=
      Set.ext fun y => ⟨fun hy => (hex ⟨y, hy⟩).elim, False.elim⟩
    rw [hEq]
    simp

/-- Lynch §10.9.2, Theorem 10.39. QueueME solves basic mutual exclusion and
each peer can bypass a waiting process at most once after its first
controlled trying step. -/
theorem theorem_10_39 {n : Nat} :
    Solves (machine n) ∧ ∀ U, BoundedBypass (machine n) U 1 :=
  ⟨queueME_solves, queueME_boundedBypass⟩

end Verification

/-! ### Concrete Two-User Distinguishing Witness -/

/-- Standard cyclic user collection for `QueueME`. -/
def cyclicUsers (n : Nat) : Collection (signature n) where
  User _ := Region
  region r := r
  start r := r = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal a _ _ := nomatch a
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent a := nomatch a

private abbrev p0 : Fin 2 := ⟨0, by decide⟩
private abbrev p1 : Fin 2 := ⟨1, by decide⟩

private def mkConfig (pc0 pc1 : PC) (q : List (Fin 2)) (u0 u1 : Region) :
    Config (cyclicUsers 2) :=
  (⟨fun i => if i = p0 then pc0 else pc1, fun _ => q⟩,
   fun i => if i = p0 then u0 else u1)

/-- Concrete 5-step execution prefix for 2 cyclic users demonstrating:
1. `p0` requests `tryEntry` before `p1` (`s0 → s1 → s2`).
2. `p1` enqueues via `enter` before `p0` (`s2 → s3`), reversing request order.
3. `p0` executes its controlled trying step `enter`, landing behind `p1` (`s3 → s4`).
4. `p1` receives `grant` strictly after `p0`'s trying step while `p0` remains trying
   (`s4 → s5`), witnessing that 1 bypass can occur (so the bound `1` is tight). -/
def witness_s0 : Config (cyclicUsers 2) := mkConfig .rem .rem [] .remainder .remainder
def witness_s1 : Config (cyclicUsers 2) := mkConfig .enter .rem [] .trying .remainder
def witness_s2 : Config (cyclicUsers 2) := mkConfig .enter .enter [] .trying .trying
def witness_s3 : Config (cyclicUsers 2) := mkConfig .enter .leaveTry [p1] .trying .trying
def witness_s4 : Config (cyclicUsers 2) := mkConfig .test .leaveTry [p1, p0] .trying .trying
def witness_s5 : Config (cyclicUsers 2) := mkConfig .test .crit [p1, p0] .trying .critical

theorem witness_init : (closed (machine 2) (cyclicUsers 2)).initial witness_s0 :=
  ⟨⟨fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl,
    fun x => by cases x; rfl⟩,
   fun i => by match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl⟩

theorem witness_step0 :
    (closed (machine 2) (cyclicUsers 2)).step witness_s0 ⟨p0, .port .input .tryEntry⟩ witness_s1 :=
  ⟨⟨⟨rfl, rfl⟩,
    fun j hj => by match j with | ⟨0, _⟩ => exact (hj rfl).elim | ⟨1, _⟩ => rfl⟩,
   ⟨rfl, rfl⟩,
   fun j hj => by match j with | ⟨0, _⟩ => exact (hj rfl).elim | ⟨1, _⟩ => rfl⟩

theorem witness_step1 :
    (closed (machine 2) (cyclicUsers 2)).step witness_s1 ⟨p1, .port .input .tryEntry⟩ witness_s2 :=
  ⟨⟨⟨rfl, rfl⟩,
    fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩,
   ⟨rfl, rfl⟩,
   fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩

theorem witness_step2 :
    (closed (machine 2) (cyclicUsers 2)).step witness_s2 ⟨p1, .access .queue .enter⟩ witness_s3 :=
  ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, fun y hy => by cases y; exact absurd rfl hy⟩,
    fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩,
   rfl,
   fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩

theorem witness_step3 :
    (closed (machine 2) (cyclicUsers 2)).step witness_s3 ⟨p0, .access .queue .enter⟩ witness_s4 :=
  ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, fun y hy => by cases y; exact absurd rfl hy⟩,
    fun j hj => by match j with | ⟨0, _⟩ => exact (hj rfl).elim | ⟨1, _⟩ => rfl⟩,
   rfl,
   fun j hj => by match j with | ⟨0, _⟩ => exact (hj rfl).elim | ⟨1, _⟩ => rfl⟩

theorem witness_step4 :
    (closed (machine 2) (cyclicUsers 2)).step witness_s4 ⟨p1, .port .output .grant⟩ witness_s5 :=
  ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩,
    fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩,
   rfl,
   fun j hj => by match j with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => exact (hj rfl).elim⟩

/-- A legal initialized execution in which the first request enqueues second
and the already queued peer receives its grant. -/
theorem witness_execution :
    InitialExecution (closed (machine 2) (cyclicUsers 2)) witness_s0
      [⟨p0, .port .input .tryEntry⟩, ⟨p1, .port .input .tryEntry⟩,
       ⟨p1, .access .queue .enter⟩, ⟨p0, .access .queue .enter⟩,
       ⟨p1, .port .output .grant⟩] witness_s5 :=
  ⟨witness_init, .cons witness_step0 (.cons witness_step1 (.cons witness_step2
    (.cons witness_step3 (.cons witness_step4 (.nil _)))))⟩

theorem witness_summary :
    regionAt (cyclicUsers 2) witness_s1 p0 = .trying ∧
    regionAt (cyclicUsers 2) witness_s1 p1 = .remainder ∧
    queueAt witness_s3 = [p1] ∧
    queueAt witness_s4 = [p1, p0] ∧
    regionAt (cyclicUsers 2) witness_s4 p0 = .trying ∧
    regionAt (cyclicUsers 2) witness_s5 p0 = .trying ∧
    regionAt (cyclicUsers 2) witness_s5 p1 = .critical := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end DistributedAlgorithms.MutualExclusion.QueueME
