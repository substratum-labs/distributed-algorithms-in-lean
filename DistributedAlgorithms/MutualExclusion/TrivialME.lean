import DistributedAlgorithms.IOA.ExecutionBlocks
import DistributedAlgorithms.IOA.Invariants
import DistributedAlgorithms.MutualExclusion.BoundedBypass

/-! Lynch, *Distributed Algorithms* (1996), §10.9.1, pp. 309–311, Theorem 10.38:
The trivial test-and-set mutual exclusion algorithm (`TrivialME`), using one
shared `Bool` read-modify-write register initially `false`, cyclic users, and
one weakly fair task per process. -/
namespace DistributedAlgorithms.MutualExclusion.TrivialME

open IOA SharedMemory.LocalReplay

/-! ### Program Counters, Shared Variable, and RMW Signature -/

/-- Book process control states for `TrivialME` (Lynch §10.9.1, p. 309). -/
inductive PC where
  | rem
  | test
  | leaveTry
  | crit
  | reset
  | leaveExit
  deriving DecidableEq

/-- Alignment between process control state and user region. -/
def PC.region : PC → Region
  | .rem       => .remainder
  | .test      => .trying
  | .leaveTry  => .trying
  | .crit      => .critical
  | .reset     => .exit
  | .leaveExit => .exit

/-- Lock-holding control states (`leaveTry`, `crit`, `reset`). -/
def PC.holds : PC → Bool
  | .leaveTry | .crit | .reset => true
  | .rem | .test | .leaveExit  => false

/-- The single shared boolean register of `TrivialME`. -/
inductive SharedVar where
  | bit
  deriving DecidableEq

/-- Atomic read-modify-write operations on the shared boolean register. -/
inductive RMWOp where
  | test
  | reset
  deriving DecidableEq

/-- Chapter 9 shared-memory signature for `TrivialME` (no ghost owner state). -/
def signature (n : Nat) : Signature n where
  Var := SharedVar
  Value _ := Bool
  Proc _ := PC
  User _ := PUnit
  Port _ _ := PEmpty
  Local _ := PEmpty
  Access _ _ := RMWOp
  Private _ := PEmpty

/-- Port transitions: `tryEntry` enters `test`, `grant` enters `crit` from `leaveTry`,
`release` enters `reset`, and `done` enters `rem` from `leaveExit`. Input ports are
total for IOA input-enabledness; cyclic users only issue inputs in matching regions. -/
def portStep : {d : Direction} →
    (match d with | .input => Request | .output => Reply) → PC → PC → Prop
  | .input,  .tryEntry, p, q => q = (if p = .rem then .test else p)
  | .input,  .release,  p, q => q = (if p = .crit then .reset else p)
  | .output, .grant,    p, q => p = .leaveTry ∧ q = .crit
  | .output, .done,     p, q => p = .leaveExit ∧ q = .rem

/-- Readiness of the two RMW memory accesses. -/
def accessReady : RMWOp → PC → Prop
  | .test,  p => p = .test
  | .reset, p => p = .reset

/-- Atomic old-bit observation and update for `test` (test-and-set) and `reset`. -/
def accessOutcome : RMWOp → PC → Bool → PC → Bool → Prop
  | .test,  p, old, q, new =>
      p = .test ∧ new = true ∧ q = (if old = false then .leaveTry else .test)
  | .reset, p, _old, q, new =>
      p = .reset ∧ new = false ∧ q = .leaveExit

/-- The `TrivialME` shared-memory machine for `n` processes. -/
def machine (n : Nat) : Machine (signature n) where
  procStart _ p := p = .rem
  varStart _ v := v = false
  userStart _ _ := True
  procInit _ := ⟨.rem, rfl⟩
  varInit _ := ⟨false, rfl⟩
  userInit _ := ⟨PUnit.unit, trivial⟩
  port := @fun _ d a p q => portStep (d := d) a p q
  localStep := @fun _ a _ _ => nomatch a
  ready := @fun _ _ a p => accessReady a p
  outcome := @fun _ _ a p old q new => accessOutcome a p old q new
  accessTotal := @fun _ _ a p hready v => by
    change Bool at v
    cases a with
    | test => exact ⟨if v = false then .leaveTry else .test, true, hready, rfl, rfl⟩
    | reset => exact ⟨.leaveExit, false, hready, rfl, rfl⟩
  userPort := @fun _ _ _ _ _ => True
  privateStep := @fun _ a _ _ => nomatch a
  procInput := @fun _ a p => by
    change PC at p
    cases a with
    | tryEntry => exact ⟨if p = .rem then .test else p, rfl⟩
    | release => exact ⟨if p = .crit then .reset else p, rfl⟩
  userInput := @fun _ _ _ => ⟨PUnit.unit, trivial⟩

section Verification

variable {n : Nat}

abbrev ClosedRun (U : Collection (signature n)) :=
  Path (Config U) (Label (signature n))

def pcAt {U : Collection (signature n)} (s : Config U) (i : Fin n) : PC :=
  s.1.proc i

def bitAt {U : Collection (signature n)} (s : Config U) : Bool :=
  s.1.heap .bit

/-! ### Control-State Classification Helpers -/

private theorem pc_eq_rem_of_region {p : PC} (h : p.region = .remainder) : p = .rem := by
  cases p <;> simp_all [PC.region]

private theorem pc_eq_crit_of_region {p : PC} (h : p.region = .critical) : p = .crit := by
  cases p <;> simp_all [PC.region]

private theorem pc_trying_cases {p : PC} (h : p.region = .trying) :
    p = .test ∨ p = .leaveTry := by
  cases p <;> simp_all [PC.region]

private theorem pc_exit_cases {p : PC} (h : p.region = .exit) :
    p = .reset ∨ p = .leaveExit := by
  cases p <;> simp_all [PC.region]

private theorem holds_iff {p : PC} :
    p.holds = true ↔ p = .leaveTry ∨ p = .crit ∨ p = .reset := by
  cases p <;> simp [PC.holds]

/-! ### Inductive Invariant -/

/-- Core invariant of `TrivialME`:
1. Each process PC aligns with its user's region.
2. At most one process has PC in `{leaveTry, crit, reset}`.
3. The shared bit is `true` iff some process has PC in `{leaveTry, crit, reset}`. -/
structure Inv {U : Collection (signature n)} (s : Config U) : Prop where
  regionSync : ∀ i, regionAt U s i = (pcAt s i).region
  uniqueHolder : ∀ i j, (pcAt s i).holds = true → (pcAt s j).holds = true → i = j
  bitIff : bitAt s = true ↔ ∃ i, (pcAt s i).holds = true

theorem inv_init {U : Collection (signature n)} {s : Config U}
    (h : (closed (machine n) U).initial s) : Inv s where
  regionSync i := by
    have hp : pcAt s i = .rem := h.1.1 i
    rw [hp]
    exact U.remainder (h.2 i)
  uniqueHolder i _ hi _ := by
    have hp : pcAt s i = .rem := h.1.1 i
    simp [hp, PC.holds] at hi
  bitIff := by
    have hb : bitAt s = false := h.1.2 .bit
    constructor
    · intro htrue; simp [hb] at htrue
    · rintro ⟨i, hi⟩
      have hp : pcAt s i = .rem := h.1.1 i
      simp [hp, PC.holds] at hi

private theorem inv_of_same_holds {U : Collection (signature n)} {s t : Config U}
    (inv : Inv s)
    (hreg : ∀ j, regionAt U t j = (pcAt t j).region)
    (hbit : bitAt t = bitAt s)
    (hholds : ∀ j, (pcAt t j).holds = (pcAt s j).holds) : Inv t where
  regionSync := hreg
  uniqueHolder i j hi hj :=
    inv.uniqueHolder i j (by rwa [← hholds i]) (by rwa [← hholds j])
  bitIff := by
    rw [hbit, inv.bitIff]
    constructor
    · rintro ⟨i, hi⟩; exact ⟨i, by rwa [hholds i]⟩
    · rintro ⟨i, hi⟩; exact ⟨i, by rwa [← hholds i]⟩

theorem inv_step {U : Collection (signature n)} {s t : Config U}
    {a : Label (signature n)} (inv : Inv s)
    (st : (closed (machine n) U).step s a t) : Inv t := by
  rcases a with ⟨k, op⟩
  cases op with
  | port d b =>
    cases d with
    | input =>
      rcases st with ⟨⟨⟨hport, hheap⟩, hproc⟩, hsend, huser⟩
      have hbit : bitAt t = bitAt s := congrArg (fun h => h .bit) hheap
      obtain ⟨hsrc, hdst⟩ := U.sends hsend
      have hreg_other : ∀ j, j ≠ k → regionAt U t j = (pcAt t j).region := fun j hjk => by
        have hp : pcAt t j = pcAt s j := hproc j hjk
        have hr : regionAt U t j = regionAt U s j := congrArg U.region (huser j hjk)
        rw [hr, hp, inv.regionSync j]
      cases b with
      | tryEntry =>
        have hsk : pcAt s k = .rem := pc_eq_rem_of_region ((inv.regionSync k).symm.trans hsrc)
        have htk : pcAt t k = .test := by
          change s.1.proc k = _ at hsk
          simpa [machine, portStep, pcAt, hsk] using hport
        refine inv_of_same_holds inv ?_ hbit ?_
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa only [regionAt, htk, PC.region, Request.target] using hdst
          · exact hreg_other j hjk
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp [hsk, htk, PC.holds]
          · exact congrArg PC.holds (hproc j hjk)
      | release =>
        have hsk : pcAt s k = .crit := pc_eq_crit_of_region ((inv.regionSync k).symm.trans hsrc)
        have htk : pcAt t k = .reset := by
          change s.1.proc k = _ at hsk
          simpa [machine, portStep, pcAt, hsk] using hport
        refine inv_of_same_holds inv ?_ hbit ?_
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa only [regionAt, htk, PC.region, Request.target] using hdst
          · exact hreg_other j hjk
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp [hsk, htk, PC.holds]
          · exact congrArg PC.holds (hproc j hjk)
    | output =>
      rcases st with ⟨⟨⟨hport, hheap⟩, hproc⟩, hrecv, huser⟩
      have hbit : bitAt t = bitAt s := congrArg (fun h => h .bit) hheap
      have hdst := U.receives hrecv
      have hreg_other : ∀ j, j ≠ k → regionAt U t j = (pcAt t j).region := fun j hjk => by
        have hp : pcAt t j = pcAt s j := hproc j hjk
        have hr : regionAt U t j = regionAt U s j := congrArg U.region (huser j hjk)
        rw [hr, hp, inv.regionSync j]
      cases b with
      | grant =>
        rcases hport with ⟨hsk, htk⟩
        refine inv_of_same_holds inv ?_ hbit ?_
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa only [regionAt, pcAt, htk, PC.region, Reply.target] using hdst
          · exact hreg_other j hjk
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp [pcAt, hsk, htk, PC.holds]
          · exact congrArg PC.holds (hproc j hjk)
      | done =>
        rcases hport with ⟨hsk, htk⟩
        refine inv_of_same_holds inv ?_ hbit ?_
        · intro j
          by_cases hjk : j = k
          · subst hjk; simpa only [regionAt, pcAt, htk, PC.region, Reply.target] using hdst
          · exact hreg_other j hjk
        · intro j
          by_cases hjk : j = k
          · subst hjk; simp [pcAt, hsk, htk, PC.holds]
          · exact congrArg PC.holds (hproc j hjk)
  | internal a => exact nomatch a
  | user a => exact nomatch a
  | access x a =>
    cases x
    rcases st with ⟨⟨⟨_, hout, _⟩, hproc⟩, hu, huser⟩
    have hreg_other : ∀ j, j ≠ k → regionAt U t j = (pcAt t j).region := fun j hjk => by
      have hp : pcAt t j = pcAt s j := hproc j hjk
      have hr : regionAt U t j = regionAt U s j := congrArg U.region (huser j hjk)
      rw [hr, hp, inv.regionSync j]
    have hreg_k : regionAt U t k = regionAt U s k := congrArg U.region hu
    cases a with
    | test =>
      rcases hout with ⟨hsk, hbt, htk⟩
      cases hbs : bitAt s with
      | false =>
        have htk' : pcAt t k = .leaveTry := by
          change s.1.heap .bit = _ at hbs
          simpa [pcAt, hbs] using htk
        have hno : ∀ j, (pcAt s j).holds ≠ true := fun j hj => by
          have := inv.bitIff.mpr ⟨j, hj⟩
          simp [hbs] at this
        refine ⟨?_, ?_, ?_⟩
        · intro j
          by_cases hjk : j = k
          · subst hjk
            rw [hreg_k, inv.regionSync j, show pcAt s j = .test from hsk, htk']
            rfl
          · exact hreg_other j hjk
        · intro i j hi hj
          have hik : i = k := by
            by_contra hne
            exact hno i (by simpa only [pcAt, hproc i hne] using hi)
          have hjk : j = k := by
            by_contra hne
            exact hno j (by simpa only [pcAt, hproc j hne] using hj)
          exact hik.trans hjk.symm
        · constructor
          · intro _; exact ⟨k, by simp [htk', PC.holds]⟩
          · intro _; exact hbt
      | true =>
        have htk' : pcAt t k = .test := by
          change s.1.heap .bit = _ at hbs
          simpa [pcAt, hbs] using htk
        refine inv_of_same_holds inv ?_ (by rw [show bitAt t = true from hbt, hbs]) ?_
        · intro j
          by_cases hjk : j = k
          · subst hjk
            rw [hreg_k, inv.regionSync j, show pcAt s j = .test from hsk, htk']
          · exact hreg_other j hjk
        · intro j
          by_cases hjk : j = k
          · subst hjk; exact congrArg PC.holds (htk'.trans hsk.symm)
          · exact congrArg PC.holds (hproc j hjk)
    | reset =>
      rcases hout with ⟨hsk, hbt, htk⟩
      have hno : ∀ j, (pcAt t j).holds ≠ true := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk; simp [pcAt, htk, PC.holds] at hj
        · have hsj : (pcAt s j).holds = true := by simpa only [pcAt, hproc j hjk] using hj
          have hskh : (pcAt s k).holds = true := by simp [pcAt, hsk, PC.holds]
          exact hjk (inv.uniqueHolder j k hsj hskh)
      refine ⟨?_, ?_, ?_⟩
      · intro j
        by_cases hjk : j = k
        · subst hjk
          rw [hreg_k, inv.regionSync j, show pcAt s j = .reset from hsk,
            show pcAt t j = .leaveExit from htk]
          rfl
        · exact hreg_other j hjk
      · intro i _ hi _
        exact absurd hi (hno i)
      · constructor
        · intro h; simp [bitAt, hbt] at h
        · rintro ⟨i, hi⟩; exact absurd hi (hno i)

theorem inv_of_reachable {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) : Inv s :=
  Automaton.isInvariant_of_step (fun _ h => inv_init h) (fun _ hs st => inv_step hs st) s reach

theorem path_inv {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (k : Nat) : Inv (r.stateAt k) :=
  inv_of_reachable (run.reachable_at k)

/-! ### Safety Properties and Local Readiness -/

theorem enabled_of_active {U : Collection (signature n)} {s : Config U} {i : Fin n}
    (hact : Active (pcAt s i).region) : Enabled (machine n) U s i := by
  rw [enabled_iff_local]
  cases hp : pcAt s i with
  | rem => simp [hp, PC.region, Active] at hact
  | test => exact ⟨.access .bit .test, hp⟩
  | leaveTry => exact ⟨.port .output .grant, .crit, hp, rfl⟩
  | crit => simp [hp, PC.region, Active] at hact
  | reset => exact ⟨.access .bit .reset, hp⟩
  | leaveExit => exact ⟨.port .output .done, .rem, hp, rfl⟩

theorem trivialME_mutex {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) (i j : Fin n)
    (hi : regionAt U s i = .critical) (hj : regionAt U s j = .critical) : i = j := by
  have inv := inv_of_reachable reach
  have hpi : pcAt s i = .crit := pc_eq_crit_of_region ((inv.regionSync i).symm.trans hi)
  have hpj : pcAt s j = .crit := pc_eq_crit_of_region ((inv.regionSync j).symm.trans hj)
  exact inv.uniqueHolder i j (by simp [hpi, PC.holds]) (by simp [hpj, PC.holds])

theorem trivialME_wellFormed {U : Collection (signature n)} {s t : Config U}
    (reach : Reachable (machine n) U s) (i : Fin n) (b : Reply)
    (st : (closed (machine n) U).step s ⟨i, .port .output b⟩ t) :
    regionAt U s i = b.source := by
  rw [(inv_of_reachable reach).regionSync i]
  cases b with
  | grant =>
    have hp : pcAt s i = .leaveTry := st.1.1.1.1
    simp [hp, PC.region, Reply.source]
  | done =>
    have hp : pcAt s i = .leaveExit := st.1.1.1.1
    simp [hp, PC.region, Reply.source]

theorem trivialME_quiescent {U : Collection (signature n)} {s : Config U}
    (reach : Reachable (machine n) U s) (i : Fin n)
    (hnot : ¬ Active (regionAt U s i)) : ¬ Enabled (machine n) U s i := by
  intro hen
  rw [enabled_iff_local] at hen
  obtain ⟨op, hready⟩ := hen
  have hact : Active (pcAt s i).region := by
    cases op with
    | port d b =>
      cases d with
      | input => exact hready.elim
      | output =>
        obtain ⟨_, hq⟩ := hready
        cases b with
        | grant =>
          have hp : pcAt s i = .leaveTry := hq.1
          exact .inl (by simp [hp, PC.region])
        | done =>
          have hp : pcAt s i = .leaveExit := hq.1
          exact .inr (by simp [hp, PC.region])
    | internal a => exact nomatch a
    | access x a =>
      cases a with
      | test =>
        have hp : pcAt s i = .test := hready
        exact .inl (by simp [hp, PC.region])
      | reset =>
        have hp : pcAt s i = .reset := hready
        exact .inr (by simp [hp, PC.region])
    | user a => exact nomatch a
  rw [(inv_of_reachable reach).regionSync i] at hnot
  exact hnot hact

/-! ### Per-Process Weak Fairness and Single-Step Lemmas -/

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

private theorem step_from_leaveExit {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hs : pcAt s i = .leaveExit) :
    pcAt t i = .leaveExit ∨ (j = i ∧ op = .port .output .done ∧ pcAt t i = .rem) := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b <;> simp [hs, PC.region, Request.source] at hr
      | output =>
        cases b with
        | grant =>
          have h : pcAt s j = .leaveTry := st.1.1.1.1
          rw [hs] at h; cases h
        | done => exact .inr ⟨rfl, rfl, st.1.1.1.2⟩
    | internal a => exact nomatch a
    | access _ a =>
      cases a with
      | test =>
        have h : pcAt s j = .test := st.1.1.1
        rw [hs] at h; cases h
      | reset =>
        have h : pcAt s j = .reset := st.1.1.1
        rw [hs] at h; cases h
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).trans hs)

private theorem step_controlled_from_leaveExit {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (own : processOp op = true) (hs : pcAt s i = .leaveExit) :
    op = .port .output .done := by
  cases op with
  | port d b =>
    cases d with
    | input => cases own
    | output =>
      cases b with
      | grant =>
        have h : pcAt s i = .leaveTry := st.1.1.1.1
        rw [hs] at h; cases h
      | done => rfl
  | internal a => exact nomatch a
  | access _ a =>
    cases a with
    | test =>
      have h : pcAt s i = .test := st.1.1.1
      rw [hs] at h; cases h
    | reset =>
      have h : pcAt s i = .reset := st.1.1.1
      rw [hs] at h; cases h
  | user a => exact nomatch a

private theorem step_from_reset {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hs : pcAt s i = .reset) :
    pcAt t i = .reset ∨ pcAt t i = .leaveExit := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b <;> simp [hs, PC.region, Request.source] at hr
      | output =>
        cases b with
        | grant =>
          have h : pcAt s j = .leaveTry := st.1.1.1.1
          rw [hs] at h; cases h
        | done =>
          have h : pcAt s j = .leaveExit := st.1.1.1.1
          rw [hs] at h; cases h
    | internal a => exact nomatch a
    | access _ a =>
      cases a with
      | test =>
        have h : pcAt s j = .test := st.1.1.1
        rw [hs] at h; cases h
      | reset => exact .inr st.1.1.2.1.2.2
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).trans hs)

private theorem step_controlled_from_reset {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (own : processOp op = true) (hs : pcAt s i = .reset) :
    pcAt t i = .leaveExit := by
  cases op with
  | port d b =>
    cases d with
    | input => cases own
    | output =>
      cases b with
      | grant =>
        have h : pcAt s i = .leaveTry := st.1.1.1.1
        rw [hs] at h; cases h
      | done =>
        have h : pcAt s i = .leaveExit := st.1.1.1.1
        rw [hs] at h; cases h
  | internal a => exact nomatch a
  | access _ a =>
    cases a with
    | test =>
      have h : pcAt s i = .test := st.1.1.1
      rw [hs] at h; cases h
    | reset => exact st.1.1.2.1.2.2
  | user a => exact nomatch a

private theorem step_from_leaveTry {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hs : pcAt s i = .leaveTry) :
    pcAt t i = .leaveTry ∨ (j = i ∧ op = .port .output .grant) := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b <;> simp [hs, PC.region, Request.source] at hr
      | output =>
        cases b with
        | grant => exact .inr ⟨rfl, rfl⟩
        | done =>
          have h : pcAt s j = .leaveExit := st.1.1.1.1
          rw [hs] at h; cases h
    | internal a => exact nomatch a
    | access _ a =>
      cases a with
      | test =>
        have h : pcAt s j = .test := st.1.1.1
        rw [hs] at h; cases h
      | reset =>
        have h : pcAt s j = .reset := st.1.1.1
        rw [hs] at h; cases h
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).trans hs)

private theorem step_controlled_from_leaveTry {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (own : processOp op = true) (hs : pcAt s i = .leaveTry) :
    op = .port .output .grant := by
  cases op with
  | port d b =>
    cases d with
    | input => cases own
    | output =>
      cases b with
      | grant => rfl
      | done =>
        have h : pcAt s i = .leaveExit := st.1.1.1.1
        rw [hs] at h; cases h
  | internal a => exact nomatch a
  | access _ a =>
    cases a with
    | test =>
      have h : pcAt s i = .test := st.1.1.1
      rw [hs] at h; cases h
    | reset =>
      have h : pcAt s i = .reset := st.1.1.1
      rw [hs] at h; cases h
  | user a => exact nomatch a

private theorem step_to_crit {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (ht : pcAt t i = .crit) :
    pcAt s i = .crit ∨ (j = i ∧ op = .port .output .grant) := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b with
        | tryEntry =>
          have hrem : s.1.proc j = .rem := pc_eq_rem_of_region hr
          have hq : pcAt t j = .test := by simpa [machine, portStep, pcAt, hrem] using st.1.1.1
          rw [hq] at ht; cases ht
        | release =>
          exact .inl (pc_eq_crit_of_region hr)
      | output =>
        cases b with
        | grant => exact .inr ⟨rfl, rfl⟩
        | done =>
          have hq : pcAt t j = .rem := st.1.1.1.2
          rw [hq] at ht; cases ht
    | internal a => exact nomatch a
    | access x a =>
      cases x
      cases a with
      | test =>
        have hq : pcAt t j = (if bitAt s = false then .leaveTry else .test) := st.1.1.2.1.2.2
        cases hbit : bitAt s with
        | false => simp [hbit] at hq; rw [hq] at ht; cases ht
        | true => simp [hbit] at hq; rw [hq] at ht; cases ht
      | reset =>
        have hq : pcAt t j = .leaveExit := st.1.1.2.1.2.2
        rw [hq] at ht; cases ht
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).symm.trans ht)

private theorem step_to_reset {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (ht : pcAt t i = .reset) :
    pcAt s i = .reset ∨ pcAt s i = .crit := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b with
        | tryEntry =>
          have hrem : s.1.proc j = .rem := pc_eq_rem_of_region hr
          have hq : pcAt t j = .test := by simpa [machine, portStep, pcAt, hrem] using st.1.1.1
          rw [hq] at ht; cases ht
        | release =>
          exact .inr (pc_eq_crit_of_region hr)
      | output =>
        cases b with
        | grant =>
          have hq : pcAt t j = .crit := st.1.1.1.2
          rw [hq] at ht; cases ht
        | done =>
          have hq : pcAt t j = .rem := st.1.1.1.2
          rw [hq] at ht; cases ht
    | internal a => exact nomatch a
    | access x a =>
      cases x
      cases a with
      | test =>
        have hq : pcAt t j = (if bitAt s = false then .leaveTry else .test) := st.1.1.2.1.2.2
        cases hbit : bitAt s with
        | false => simp [hbit] at hq; rw [hq] at ht; cases ht
        | true => simp [hbit] at hq; rw [hq] at ht; cases ht
      | reset =>
        have hq : pcAt t j = .leaveExit := st.1.1.2.1.2.2
        rw [hq] at ht; cases ht
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).symm.trans ht)

private theorem step_from_test {U : Collection (signature n)} {s t : Config U}
    {i j : Fin n} {op : Op (ports (signature n)) j}
    (inv : Inv s) (st : (closed (machine n) U).step s ⟨j, op⟩ t)
    (hs : pcAt s i = .test) :
    pcAt t i = .test ∨ pcAt t i = .leaveTry := by
  by_cases hji : j = i
  · subst hji
    cases op with
    | port d b =>
      cases d with
      | input =>
        have hsrc := (U.sends st.2.1).1
        have hr : (pcAt s j).region = b.source := (inv.regionSync j).symm.trans hsrc
        cases b <;> simp [hs, PC.region, Request.source] at hr
      | output =>
        cases b with
        | grant =>
          have h : pcAt s j = .leaveTry := st.1.1.1.1
          rw [hs] at h; cases h
        | done =>
          have h : pcAt s j = .leaveExit := st.1.1.1.1
          rw [hs] at h; cases h
    | internal a => exact nomatch a
    | access x a =>
      cases x
      cases a with
      | test =>
        have hq : pcAt t j = (if bitAt s = false then .leaveTry else .test) := st.1.1.2.1.2.2
        cases hbit : bitAt s with
        | false => exact .inr (by simpa [hbit] using hq)
        | true => exact .inl (by simpa [hbit] using hq)
      | reset =>
        have h : pcAt s j = .reset := st.1.1.1
        rw [hs] at h; cases h
    | user a => exact nomatch a
  · exact .inl ((st.1.2 i (Ne.symm hji)).trans hs)

private theorem step_controlled_from_test_free {U : Collection (signature n)} {s t : Config U}
    {i : Fin n} {op : Op (ports (signature n)) i}
    (st : (closed (machine n) U).step s ⟨i, op⟩ t)
    (own : processOp op = true) (hs : pcAt s i = .test) (hfree : bitAt s = false) :
    pcAt t i = .leaveTry := by
  cases op with
  | port d b =>
    cases d with
    | input => cases own
    | output =>
      cases b with
      | grant =>
        have h : pcAt s i = .leaveTry := st.1.1.1.1
        rw [hs] at h; cases h
      | done =>
        have h : pcAt s i = .leaveExit := st.1.1.1.1
        rw [hs] at h; cases h
  | internal a => exact nomatch a
  | access x a =>
    cases x
    cases a with
    | test =>
      have hout : pcAt t i = (if bitAt s = false then .leaveTry else .test) := st.1.1.2.1.2.2
      simpa [hfree] using hout
    | reset =>
      have h : pcAt s i = .reset := st.1.1.1
      rw [hs] at h; cases h
  | user a => exact nomatch a

/-! ### Exit Progress -/

private theorem leaveExit_emits_done {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .leaveExit) :
    ∃ l ≥ k, Emits r l .done := by
  by_contra hno
  have hnd : ∀ l ≥ k, ¬ Emits r l .done := fun l le h => hno ⟨l, le, h⟩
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
        rcases step_from_leaveExit (path_inv run l) (run.2 l ⟨j, op⟩ t he) ih with
          h1 | ⟨rfl, rfl, _⟩
        · exact h1
        · exact absurd ⟨j, t, he⟩ (hnd l le)
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_of_active (by simp [hstay l le, PC.region, Active]))
  have hop := step_controlled_from_leaveExit (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hnd l le ⟨i, t, hop ▸ he⟩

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
        rcases step_from_reset (path_inv run l) (run.2 l ⟨j, op⟩ t he) ih with h1 | h2
        · exact h1
        · exact absurd (by rw [hpost]; exact h2) (hnl (l + 1) (Nat.le_succ_of_le le))
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_of_active (by simp [hstay l le, PC.region, Active]))
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have hle : pcAt (r.stateAt (l + 1)) i = .leaveExit := by
    rw [hpost]
    exact step_controlled_from_reset (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hnl (l + 1) (Nat.le_succ_of_le le) hle

theorem trivialME_exitProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (exiting : ∃ i, At r k i = .exit) : ∃ l ≥ k, Emits r l .done := by
  obtain ⟨i, hi⟩ := exiting
  have hpc : (pcAt (r.stateAt k) i).region = .exit :=
    ((path_inv fair.1 k).regionSync i).symm.trans hi
  have pfair := processFair_of_partition classes fair.2
  rcases pc_exit_cases hpc with hres | hle
  · obtain ⟨m, hmk, hmle⟩ := reset_reaches_leaveExit fair.1 pfair hres
    obtain ⟨l, hlm, hdone⟩ := leaveExit_emits_done fair.1 pfair hmle
    exact ⟨l, Nat.le_trans hmk hlm, hdone⟩
  · exact leaveExit_emits_done fair.1 pfair hle

/-! ### Entry Progress -/

private theorem leaveTry_emits_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (hs : pcAt (r.stateAt k) i = .leaveTry) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra hno
  have hng : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => hno ⟨l, le, h⟩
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
        rcases step_from_leaveTry (path_inv run l) (run.2 l ⟨j, op⟩ t he) ih with
          h1 | ⟨rfl, rfl⟩
        · exact h1
        · exact absurd ⟨j, t, he⟩ (hng l le)
  obtain ⟨l, le, op, t, own, he⟩ := fair i k (fun l le =>
    enabled_of_active (by simp [hstay l le, PC.region, Active]))
  have hop := step_controlled_from_leaveTry (run.2 l ⟨i, op⟩ t he) own (hstay l le)
  exact hng l le ⟨i, t, hop ▸ he⟩

private theorem no_crit_of_no_grant {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U))
    {k : Nat} (hnocrit : ∀ j, pcAt (r.stateAt k) j ≠ .crit)
    (hng : ∀ l ≥ k, ¬ Emits r l .grant) :
    ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .crit := by
  intro l le
  induction le with
  | refl => exact hnocrit
  | @step l le ih =>
    intro j hj
    cases he : r.events.get? l with
    | none =>
      have hsame : r.stateAt (l + 1) = r.stateAt l := by simp [Path.stateAt, he]
      rw [hsame] at hj
      exact ih j hj
    | some x =>
      rcases x with ⟨⟨m, op⟩, t⟩
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      rw [hpost] at hj
      rcases step_to_crit (path_inv run l) (run.2 l ⟨m, op⟩ t he) hj with h1 | ⟨rfl, rfl⟩
      · exact ih j h1
      · exact hng l le ⟨m, t, he⟩

private theorem entry_progress {U : Collection (signature n)} {r : ClosedRun U}
    (run : r.IsExecution (closed (machine n) U)) (fair : ProcessFair r)
    {k : Nat} {i : Fin n} (htry : (pcAt (r.stateAt k) i).region = .trying)
    (hnocrit : ∀ j, pcAt (r.stateAt k) j ≠ .crit) :
    ∃ l ≥ k, Emits r l .grant := by
  by_contra hno
  have hng : ∀ l ≥ k, ¬ Emits r l .grant := fun l le h => hno ⟨l, le, h⟩
  have hnc : ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .crit :=
    no_crit_of_no_grant run hnocrit hng
  have hnlt : ∀ l ≥ k, ∀ j, pcAt (r.stateAt l) j ≠ .leaveTry := by
    intro l le j hlt
    obtain ⟨m, hml, hgrant⟩ := leaveTry_emits_grant run fair hlt
    exact hng m (Nat.le_trans le hml) hgrant
  -- With `.crit` absent in the no-grants suffix, no process can newly enter `.reset`.
  have hreset_step : ∀ l ≥ k, ∀ j,
      pcAt (r.stateAt (l + 1)) j = .reset → pcAt (r.stateAt l) j = .reset := by
    intro l le j hr
    cases he : r.events.get? l with
    | none =>
      have hsame : r.stateAt (l + 1) = r.stateAt l := by simp [Path.stateAt, he]
      rwa [hsame] at hr
    | some x =>
      rcases x with ⟨⟨m, op⟩, t⟩
      have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
      rw [hpost] at hr
      rcases step_to_reset (path_inv run l) (run.2 l ⟨m, op⟩ t he) hr with h1 | h2
      · exact h1
      · exact absurd h2 (hnc l le j)
  have hreset_back : ∀ m ≥ k, ∀ l ≥ m, ∀ j,
      pcAt (r.stateAt l) j = .reset → pcAt (r.stateAt m) j = .reset := by
    intro m hm l hml
    induction hml with
    | refl => intro j hr; exact hr
    | @step l hml ih => intro j hr; exact ih j (hreset_step l (Nat.le_trans hm hml) j hr)
  -- Any initial `.reset` holder drains, leaving a suffix with no `.reset` holder.
  have hdrain : ∃ m ≥ k, ∀ j, pcAt (r.stateAt m) j ≠ .reset := by
    by_cases hex : ∃ h, pcAt (r.stateAt k) h = .reset
    · obtain ⟨h, hh⟩ := hex
      obtain ⟨m, hmk, hle⟩ := reset_reaches_leaveExit run fair hh
      refine ⟨m, hmk, fun j hj => ?_⟩
      have hjk : pcAt (r.stateAt k) j = .reset := hreset_back k (Nat.le_refl k) m hmk j hj
      have heq : j = h := (path_inv run k).uniqueHolder j h
        (by simp [hjk, PC.holds]) (by simp [hh, PC.holds])
      subst heq
      rw [hle] at hj
      cases hj
    · exact ⟨k, Nat.le_refl k, fun j hj => hex ⟨j, hj⟩⟩
  obtain ⟨m, hmk, hnoreset_m⟩ := hdrain
  -- From `m` onward, no process holds `{leaveTry, crit, reset}`, so the bit is `false`.
  have hbit_free : ∀ l ≥ m, bitAt (r.stateAt l) = false := by
    intro l hlm
    cases hb : bitAt (r.stateAt l) with
    | false => rfl
    | true =>
      obtain ⟨j, hj⟩ := (path_inv run l).bitIff.mp hb
      have hlk : k ≤ l := Nat.le_trans hmk hlm
      rcases holds_iff.mp hj with h1 | h2 | h3
      · exact absurd h1 (hnlt l hlk j)
      · exact absurd h2 (hnc l hlk j)
      · exact absurd (hreset_back m hmk l hlm j h3) (hnoreset_m j)
  -- Meanwhile, the trying actor `i` stays at `.test` throughout the no-grants suffix.
  have hitest_k : pcAt (r.stateAt k) i = .test := by
    rcases pc_trying_cases htry with h1 | h2
    · exact h1
    · exact absurd h2 (hnlt k (Nat.le_refl k) i)
  have hitest : ∀ l ≥ k, pcAt (r.stateAt l) i = .test := by
    intro l le
    induction le with
    | refl => exact hitest_k
    | @step l le ih =>
      cases he : r.events.get? l with
      | none => simpa [pcAt, Path.stateAt, he] using ih
      | some x =>
        rcases x with ⟨⟨j, op⟩, t⟩
        have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
        rw [hpost]
        rcases step_from_test (path_inv run l) (run.2 l ⟨j, op⟩ t he) ih with h1 | h2
        · exact h1
        · exact absurd (by rw [hpost]; exact h2) (hnlt (l + 1) (Nat.le_succ_of_le le) i)
  -- Process fairness forces `i` to execute `test` with free bit, reaching `.leaveTry`.
  obtain ⟨l, hlm, op, t, own, he⟩ := fair i m (fun l hlm =>
    enabled_of_active (by simp [hitest l (Nat.le_trans hmk hlm), PC.region, Active]))
  have hlk : k ≤ l := Nat.le_trans hmk hlm
  have hpost : r.stateAt (l + 1) = t := by simp [Path.stateAt, he]
  have hlt : pcAt (r.stateAt (l + 1)) i = .leaveTry := by
    rw [hpost]
    exact step_controlled_from_test_free (run.2 l ⟨i, op⟩ t he) own (hitest l hlk) (hbit_free l hlm)
  exact hnlt (l + 1) (Nat.le_succ_of_le hlk) i hlt

theorem trivialME_entryProgress {U : Collection (signature n)}
    {P : TaskPartition (closed (machine n) U)}
    (classes : ProcessTasks P) {r : ClosedRun U} (fair : r.IsFairExecution P) (k : Nat)
    (trying : ∃ i, At r k i = .trying) (noHolder : ∀ i, At r k i ≠ .critical) :
    ∃ l ≥ k, Emits r l .grant := by
  obtain ⟨i, hi⟩ := trying
  have htr : (pcAt (r.stateAt k) i).region = .trying :=
    ((path_inv fair.1 k).regionSync i).symm.trans hi
  have hnc : ∀ j, pcAt (r.stateAt k) j ≠ .crit := fun j hj =>
    noHolder j (by rw [At, (path_inv fair.1 k).regionSync j, hj]; rfl)
  exact entry_progress fair.1 (processFair_of_partition classes fair.2) htr hnc

end Verification

/-! ### Main Theorem (Lynch, Theorem 10.38) -/

/-- Lynch, *Distributed Algorithms* (1996), §10.9.1, Theorem 10.38:
`TrivialME` solves the mutual exclusion problem for every `n : Nat`. -/
theorem theorem_10_38 {n : Nat} : Solves (machine n) where
  mutex _ _ reach i j hi hj := trivialME_mutex reach i j hi hj
  wellFormed _ _ reach i b _ st := trivialME_wellFormed reach i b st
  quiescent _ _ reach i hnot := trivialME_quiescent reach i hnot
  entryProgress _ _ classes _ fair k htry hnc :=
    trivialME_entryProgress classes fair k htry hnc
  exitProgress _ _ classes _ fair k hex :=
    trivialME_exitProgress classes fair k hex

/-! ### Concrete Two-Process Reachable Prefix and Discriminating Fixtures -/

/-- Standard cyclic user collection for `TrivialME`. -/
def cyclicUsers (n : Nat) : Collection (signature n) where
  User _ := Region
  region u := u
  start u := u = .remainder
  init _ := ⟨.remainder, rfl⟩
  remainder h := h
  send b u v := u = b.source ∧ v = b.target
  receive b _ v := v = b.target
  internal a _ _ := nomatch a
  receptive b _ := ⟨b.target, rfl⟩
  sends h := h
  receives h := h
  silent a := nomatch a

/-- Explicit finite legal step prefix of `closed A U`. -/
inductive LegalPrefix {n : Nat} (A : Machine (signature n)) (U : Collection (signature n)) :
    Config U → List (Label (signature n)) → Config U → Prop where
  | nil (s : Config U) : LegalPrefix A U s [] s
  | cons {s a t as u} :
      (closed A U).step s a t → LegalPrefix A U t as u → LegalPrefix A U s (a :: as) u

theorem LegalPrefix.append {n : Nat} {A : Machine (signature n)} {U : Collection (signature n)}
    {s t u : Config U} {as bs : List (Label (signature n))}
    (h1 : LegalPrefix A U s as t) (h2 : LegalPrefix A U t bs u) :
    LegalPrefix A U s (as ++ bs) u := by
  induction h1 with
  | nil => exact h2
  | cons st _ ih => exact .cons st (ih h2)

theorem LegalPrefix.reachable {n : Nat} {U : Collection (signature n)}
    {s t : Config U} {as : List (Label (signature n))}
    (hinit : (closed (machine n) U).initial s)
    (hpre : LegalPrefix (machine n) U s as t) :
    Reachable (machine n) U t := by
  refine ⟨s, as, hinit, ?_⟩
  clear hinit
  induction hpre with
  | nil => exact .nil _
  | cons st _ ih => exact .cons st ih

private def p0 : Fin 2 := ⟨0, by decide⟩
private def p1 : Fin 2 := ⟨1, by decide⟩

/-- Concrete two-process configuration with PCs `(pc0, pc1)` and shared bit `b`. -/
def mkCfg (pc0 pc1 : PC) (b : Bool) : Config (cyclicUsers 2) :=
  (⟨fun i => if i.val = 0 then pc0 else pc1, fun _ => b⟩,
   fun i => if i.val = 0 then pc0.region else pc1.region)

private theorem mkCfg_init :
    (closed (machine 2) (cyclicUsers 2)).initial (mkCfg .rem .rem false) :=
  ⟨⟨fun i => by
      change (if i.val = 0 then PC.rem else PC.rem) = PC.rem
      by_cases h : i.val = 0 <;> simp [h], fun _ => rfl⟩,
   fun i => by simp [mkCfg, cyclicUsers, PC.region]⟩

private theorem fin2_eq_p1 {j : Fin 2} (h : j ≠ p0) : j = p1 := by
  apply Fin.ext
  have hlt := j.isLt
  have hne : j.val ≠ 0 := fun hv => h (Fin.ext hv)
  change j.val = 1
  omega

private theorem fin2_eq_p0 {j : Fin 2} (h : j ≠ p1) : j = p0 := by
  apply Fin.ext
  have hlt := j.isLt
  have hne : j.val ≠ 1 := fun hv => h (Fin.ext hv)
  change j.val = 0
  omega

private theorem step_p1_try :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .rem .rem false) ⟨p1, .port .input .tryEntry⟩ (mkCfg .rem .test false) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun j hj => ?_⟩, ⟨rfl, rfl⟩, fun j hj => ?_⟩
  · have h : j = p0 := fin2_eq_p0 hj
    subst j
    rfl
  · have h : j = p0 := fin2_eq_p0 hj
    subst j
    rfl

private theorem step_p0_try :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .rem .test false) ⟨p0, .port .input .tryEntry⟩ (mkCfg .test .test false) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun j hj => ?_⟩, ⟨rfl, rfl⟩, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

private theorem step_p0_acquire :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .test .test false) ⟨p0, .access .bit .test⟩ (mkCfg .leaveTry .test true) := by
  refine ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, fun y hy => by cases y; exact absurd rfl hy⟩,
    fun j hj => ?_⟩, rfl, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

private theorem step_p0_grant :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .leaveTry .test true) ⟨p0, .port .output .grant⟩ (mkCfg .crit .test true) := by
  refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, fun j hj => ?_⟩, rfl, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

private theorem step_p1_failed_test :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .crit .test true) ⟨p1, .access .bit .test⟩ (mkCfg .crit .test true) :=
  ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩

private theorem step_p0_release :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .crit .test true) ⟨p0, .port .input .release⟩ (mkCfg .reset .test true) := by
  refine ⟨⟨⟨rfl, rfl⟩, fun j hj => ?_⟩, ⟨rfl, rfl⟩, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

private theorem step_p0_reset :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .reset .test true) ⟨p0, .access .bit .reset⟩ (mkCfg .leaveExit .test false) := by
  refine ⟨⟨⟨rfl, ⟨rfl, rfl, rfl⟩, fun y hy => by cases y; exact absurd rfl hy⟩,
    fun j hj => ?_⟩, rfl, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

private theorem step_p0_done :
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .leaveExit .test false) ⟨p0, .port .output .done⟩ (mkCfg .rem .test false) := by
  refine ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, fun j hj => ?_⟩, rfl, fun j hj => ?_⟩
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl
  · have h : j = p1 := fin2_eq_p1 hj
    subst j
    rfl

/-- One full peer (`p0`) cycle including a controlled failed `test` by the waiter (`p1`). -/
def peerCycleActions : List (Label (signature 2)) :=
  [ ⟨p0, .port .input .tryEntry⟩,
    ⟨p0, .access .bit .test⟩,
    ⟨p0, .port .output .grant⟩,
    ⟨p1, .access .bit .test⟩,
    ⟨p0, .port .input .release⟩,
    ⟨p0, .access .bit .reset⟩,
    ⟨p0, .port .output .done⟩ ]

theorem peerCycle_legal :
    LegalPrefix (machine 2) (cyclicUsers 2)
      (mkCfg .rem .test false) peerCycleActions (mkCfg .rem .test false) :=
  .cons step_p0_try <|
  .cons step_p0_acquire <|
  .cons step_p0_grant <|
  .cons step_p1_failed_test <|
  .cons step_p0_release <|
  .cons step_p0_reset <|
  .cons step_p0_done <|
  .nil _

/-- `m` repetitions of the peer cycle. -/
def repeatActions : Nat → List (Label (signature 2))
  | 0 => []
  | m + 1 => peerCycleActions ++ repeatActions m

/-- Finite legal two-process prefix in which waiter `p1` enters trying and then peer `p0`
repeatedly acquires and receives `grant` `m` times while `p1` executes `m` controlled failed
`test` accesses and receives no `grant`. Note: this is a finite prefix witness (for arbitrary
`m : Nat`), not a claim of a fair infinite starvation execution. -/
def repeatedPeerGrantPrefix (m : Nat) : List (Label (signature 2)) :=
  ⟨p1, .port .input .tryEntry⟩ :: repeatActions m

theorem repeatActions_legal (m : Nat) :
    LegalPrefix (machine 2) (cyclicUsers 2)
      (mkCfg .rem .test false) (repeatActions m) (mkCfg .rem .test false) := by
  induction m with
  | zero => exact .nil _
  | succ m ih => exact peerCycle_legal.append ih

theorem repeatedPeerGrantPrefix_legal (m : Nat) :
    LegalPrefix (machine 2) (cyclicUsers 2)
      (mkCfg .rem .rem false) (repeatedPeerGrantPrefix m) (mkCfg .rem .test false) :=
  .cons step_p1_try (repeatActions_legal m)

theorem repeatedPeerGrantPrefix_reachable (m : Nat) :
    Reachable (machine 2) (cyclicUsers 2) (mkCfg .rem .test false) :=
  (repeatedPeerGrantPrefix_legal m).reachable mkCfg_init

def isPeerGrant : Label (signature 2) → Bool
  | ⟨i, .port .output .grant⟩ => match i.val with | 0 => true | _ => false
  | _ => false

def isWaiterTest : Label (signature 2) → Bool
  | ⟨i, .access .bit .test⟩ => match i.val with | 1 => true | _ => false
  | _ => false

def isWaiterGrant : Label (signature 2) → Bool
  | ⟨i, .port .output .grant⟩ => match i.val with | 1 => true | _ => false
  | _ => false

def countAct (p : Label (signature 2) → Bool) : List (Label (signature 2)) → Nat
  | [] => 0
  | a :: as => (if p a then 1 else 0) + countAct p as

private theorem countAct_append (p : Label (signature 2) → Bool)
    (xs ys : List (Label (signature 2))) :
    countAct p (xs ++ ys) = countAct p xs + countAct p ys := by
  induction xs with
  | nil => simp [countAct]
  | cons a xs ih => simp [countAct, ih, Nat.add_assoc]

/-- In `repeatedPeerGrantPrefix m`, peer `p0` receives `m` grants, waiter `p1` takes `m`
controlled failed `test` steps, and waiter `p1` receives `0` grants. -/
theorem repeatedPeerGrantPrefix_counts (m : Nat) :
    countAct isPeerGrant (repeatedPeerGrantPrefix m) = m ∧
    countAct isWaiterTest (repeatedPeerGrantPrefix m) = m ∧
    countAct isWaiterGrant (repeatedPeerGrantPrefix m) = 0 := by
  have hrep :
      countAct isPeerGrant (repeatActions m) = m ∧
      countAct isWaiterTest (repeatActions m) = m ∧
      countAct isWaiterGrant (repeatActions m) = 0 := by
    induction m with
    | zero => exact ⟨rfl, rfl, rfl⟩
    | succ m ih =>
      refine ⟨?_, ?_, ?_⟩
      · rw [repeatActions, countAct_append, show countAct isPeerGrant peerCycleActions = 1 from rfl,
          ih.1]
        omega
      · rw [repeatActions, countAct_append, show countAct isWaiterTest peerCycleActions = 1 from rfl,
          ih.2.1]
        omega
      · rw [repeatActions, countAct_append, show countAct isWaiterGrant peerCycleActions = 0 from rfl,
          ih.2.2]
  exact ⟨by simpa [repeatedPeerGrantPrefix, countAct, isPeerGrant] using hrep.1,
         by simpa [repeatedPeerGrantPrefix, countAct, isWaiterTest] using hrep.2.1,
         by simpa [repeatedPeerGrantPrefix, countAct, isWaiterGrant] using hrep.2.2⟩

/-- Discriminating fixture 1: acquiring the shared bit (`test` seeing `false`) leaves `p0`
in `leaveTry` (still in region `.trying`, not yet `.critical`), and `grant` is a separate
controlled step entering `.crit`. -/
theorem fixture_separate_grant_from_acquisition :
    Reachable (machine 2) (cyclicUsers 2) (mkCfg .leaveTry .test true) ∧
    bitAt (mkCfg .leaveTry .test true) = true ∧
    pcAt (mkCfg .leaveTry .test true) p0 = .leaveTry ∧
    regionAt (cyclicUsers 2) (mkCfg .leaveTry .test true) p0 = .trying ∧
    Owned p0 (⟨p0, .port .output .grant⟩ : Label (signature 2)) ∧
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .leaveTry .test true) ⟨p0, .port .output .grant⟩ (mkCfg .crit .test true) := by
  have hreach : Reachable (machine 2) (cyclicUsers 2) (mkCfg .leaveTry .test true) :=
    Automaton.Reachable.step
      (Automaton.Reachable.step
        (Automaton.Reachable.step (show Reachable (machine 2) (cyclicUsers 2) (mkCfg .rem .rem false) from
          ⟨_, [], mkCfg_init, .nil _⟩) step_p1_try)
        step_p0_try)
      step_p0_acquire
  exact ⟨hreach, rfl, rfl, rfl, ⟨rfl, rfl⟩, step_p0_grant⟩

/-- Discriminating fixture 2: while `p0` holds the lock in `.crit`, waiter `p1` can execute
a controlled failed `test` step that preserves `p0`'s ownership, keeps the shared bit `true`,
and leaves `p1` at `.test`. -/
theorem fixture_failed_test_preserves_ownership :
    Reachable (machine 2) (cyclicUsers 2) (mkCfg .crit .test true) ∧
    Owned p1 (⟨p1, .access .bit .test⟩ : Label (signature 2)) ∧
    (closed (machine 2) (cyclicUsers 2)).step
      (mkCfg .crit .test true) ⟨p1, .access .bit .test⟩ (mkCfg .crit .test true) ∧
    pcAt (mkCfg .crit .test true) p0 = .crit ∧
    pcAt (mkCfg .crit .test true) p1 = .test ∧
    bitAt (mkCfg .crit .test true) = true := by
  have hreach : Reachable (machine 2) (cyclicUsers 2) (mkCfg .crit .test true) :=
    Automaton.Reachable.step fixture_separate_grant_from_acquisition.1 step_p0_grant
  exact ⟨hreach, ⟨rfl, rfl⟩, step_p1_failed_test, rfl, rfl, rfl⟩

/-! ### Infinite Fair Starvation Execution and Failure of Lockout Freedom (§10.9.2) -/

/-- One full peer (`p0`) cycle of `(action, targetState)` events starting and ending at
`mkCfg .rem .test false`, including a controlled failing `test` by waiter `p1`. -/
private def peerCycleEvents : List (Label (signature 2) × Config (cyclicUsers 2)) :=
  [ (⟨p0, .port .input .tryEntry⟩, mkCfg .test .test false),
    (⟨p0, .access .bit .test⟩,     mkCfg .leaveTry .test true),
    (⟨p0, .port .output .grant⟩,   mkCfg .crit .test true),
    (⟨p1, .access .bit .test⟩,     mkCfg .crit .test true),
    (⟨p0, .port .input .release⟩,  mkCfg .reset .test true),
    (⟨p0, .access .bit .reset⟩,    mkCfg .leaveExit .test false),
    (⟨p0, .port .output .done⟩,    mkCfg .rem .test false) ]

private def starvationBlockStart : Nat → Config (cyclicUsers 2)
  | 0 => mkCfg .rem .rem false
  | _ + 1 => mkCfg .rem .test false

private def starvationBlockEvents :
    Nat → List (Label (signature 2) × Config (cyclicUsers 2))
  | 0 => [(⟨p1, .port .input .tryEntry⟩, mkCfg .rem .test false)]
  | _ + 1 => peerCycleEvents

private theorem starvationBlockEvents_nonempty (q : Nat) :
    starvationBlockEvents q ≠ [] := by
  cases q with
  | zero => intro h; cases h
  | succ _ => intro h; cases h

private theorem starvationBlock_legal (q : Nat) :
    (Path.ofList (starvationBlockStart q) (starvationBlockEvents q)).Legal
      (closed (machine 2) (cyclicUsers 2)) := by
  cases q with
  | zero =>
    intro m a t hget
    match m with
    | 0 =>
      cases hget
      exact step_p1_try
    | m + 1 =>
      cases hget
  | succ _ =>
    intro m a t hget
    match m with
    | 0 =>
      cases hget
      exact step_p0_try
    | 1 =>
      cases hget
      exact step_p0_acquire
    | 2 =>
      cases hget
      exact step_p0_grant
    | 3 =>
      cases hget
      exact step_p1_failed_test
    | 4 =>
      cases hget
      exact step_p0_release
    | 5 =>
      cases hget
      exact step_p0_reset
    | 6 =>
      cases hget
      exact step_p0_done
    | m + 7 =>
      cases hget

private theorem starvationBlock_end (q : Nat) :
    (Path.ofList (starvationBlockStart q) (starvationBlockEvents q)).stateAt
      (starvationBlockEvents q).length = starvationBlockStart (q + 1) := by
  cases q with
  | zero => rfl
  | succ _ => rfl

private theorem starvation_blocks_exists :
    ∃ (r : ClosedRun (cyclicUsers 2)) (offset : Nat → Nat),
      r.start = mkCfg .rem .rem false ∧
      r.Legal (closed (machine 2) (cyclicUsers 2)) ∧
      (∀ q, q ≤ offset q) ∧
      (∀ q idx, idx < (starvationBlockEvents q).length →
        r.events.get? (offset q + idx) = (starvationBlockEvents q)[idx]?) ∧
      (∀ q, r.stateAt (offset q) = starvationBlockStart q) ∧
      (∀ k, ∃ q idx, idx < (starvationBlockEvents q).length ∧ k = offset q + idx) := by
  obtain ⟨r, offset, hstart, hlegal, _, _, hoff_le, hevent, hstate_off, _, hcover⟩ :=
    Path.concatBlocks_exists
      starvationBlockStart
      starvationBlockEvents
      starvationBlockEvents_nonempty
      starvationBlock_legal
      starvationBlock_end
  exact ⟨r, offset, hstart, hlegal, hoff_le, hevent, hstate_off, fun k => by
    obtain ⟨q, idx, hidx, hk⟩ := hcover k
    exact ⟨q, idx, hidx, by omega⟩⟩

/-- Initialized infinite fair starvation run of two-process `TrivialME` with `cyclicUsers 2`:
waiter `⟨1, _⟩` enters trying at step 0, and thereafter peer `⟨0, _⟩` cycles infinitely while
the waiter repeatedly takes failing `test` steps and never receives `grant`. -/
noncomputable def starvationRun : ClosedRun (cyclicUsers 2) :=
  Classical.choose starvation_blocks_exists

private noncomputable def starvationOffset : Nat → Nat :=
  Classical.choose (Classical.choose_spec starvation_blocks_exists)

private theorem starvationRun_spec :
    starvationRun.start = mkCfg .rem .rem false ∧
    starvationRun.Legal (closed (machine 2) (cyclicUsers 2)) ∧
    (∀ q, q ≤ starvationOffset q) ∧
    (∀ q idx, idx < (starvationBlockEvents q).length →
      starvationRun.events.get? (starvationOffset q + idx) =
        (starvationBlockEvents q)[idx]?) ∧
    (∀ q, starvationRun.stateAt (starvationOffset q) = starvationBlockStart q) ∧
    (∀ k, ∃ q idx, idx < (starvationBlockEvents q).length ∧
      k = starvationOffset q + idx) :=
  Classical.choose_spec (Classical.choose_spec starvation_blocks_exists)

private theorem starvationRun_start :
    starvationRun.start = mkCfg .rem .rem false :=
  starvationRun_spec.1

private theorem starvationRun_legal :
    starvationRun.Legal (closed (machine 2) (cyclicUsers 2)) :=
  starvationRun_spec.2.1

private theorem starvationOffset_le (q : Nat) :
    q ≤ starvationOffset q :=
  starvationRun_spec.2.2.1 q

private theorem starvationRun_event (q idx : Nat) (hidx : idx < (starvationBlockEvents q).length) :
    starvationRun.events.get? (starvationOffset q + idx) = (starvationBlockEvents q)[idx]? :=
  starvationRun_spec.2.2.2.1 q idx hidx

private theorem starvationRun_stateAt_cycle (q : Nat) :
    starvationRun.stateAt (starvationOffset (q + 1)) = mkCfg .rem .test false :=
  starvationRun_spec.2.2.2.2.1 (q + 1)

private theorem starvationRun_cover (k : Nat) :
    ∃ q idx, idx < (starvationBlockEvents q).length ∧ k = starvationOffset q + idx :=
  starvationRun_spec.2.2.2.2.2 k

private theorem starvationRun_isExecution :
    starvationRun.IsExecution (closed (machine 2) (cyclicUsers 2)) :=
  ⟨by rw [starvationRun_start]; exact mkCfg_init, starvationRun_legal⟩

private theorem starvationRun_infinite (k : Nat) :
    ∃ a t, starvationRun.events.get? k = some (a, t) := by
  obtain ⟨q, idx, hidx, rfl⟩ := starvationRun_cover k
  rw [starvationRun_event q idx hidx, List.getElem?_eq_getElem hidx]
  exact ⟨_, _, rfl⟩

private theorem starvationRun_event_zero :
    starvationRun.events.get? 0 =
      some (⟨p1, .port .input .tryEntry⟩, mkCfg .rem .test false) := by
  obtain ⟨q, idx, hidx, h0⟩ := starvationRun_cover 0
  have hoff0 : starvationOffset q = 0 := by omega
  have hidx0 : idx = 0 := by omega
  have hq0 : q = 0 := by
    have hle := starvationOffset_le q
    omega
  subst hq0
  subst hidx0
  have hev := starvationRun_event 0 0 hidx
  rw [hoff0] at hev
  exact hev

private theorem starvationRun_event_p0_try (q : Nat) :
    starvationRun.events.get? (starvationOffset (q + 1) + 0) =
      some (⟨p0, .port .input .tryEntry⟩, mkCfg .test .test false) :=
  starvationRun_event (q + 1) 0 (by change 0 < 7; omega)

private theorem starvationRun_event_p0_acquire (q : Nat) :
    starvationRun.events.get? (starvationOffset (q + 1) + 1) =
      some (⟨p0, .access .bit .test⟩, mkCfg .leaveTry .test true) :=
  starvationRun_event (q + 1) 1 (by change 1 < 7; omega)

private theorem starvationRun_event_p1_test (q : Nat) :
    starvationRun.events.get? (starvationOffset (q + 1) + 3) =
      some (⟨p1, .access .bit .test⟩, mkCfg .crit .test true) :=
  starvationRun_event (q + 1) 3 (by change 3 < 7; omega)

private theorem starvationRun_event_p0_release (q : Nat) :
    starvationRun.events.get? (starvationOffset (q + 1) + 4) =
      some (⟨p0, .port .input .release⟩, mkCfg .reset .test true) :=
  starvationRun_event (q + 1) 4 (by change 4 < 7; omega)

private theorem starvationRun_p0_process_cofinal (k : Nat) :
    ∃ l ≥ k, ∃ op t, processOp op = true ∧
      starvationRun.events.get? l = some (⟨⟨0, by decide⟩, op⟩, t) := by
  refine ⟨starvationOffset (k + 1) + 1, ?_, .access .bit .test,
    mkCfg .leaveTry .test true, rfl, starvationRun_event_p0_acquire k⟩
  have hle := starvationOffset_le (k + 1)
  omega

private theorem starvationRun_p1_process_cofinal (k : Nat) :
    ∃ l ≥ k, ∃ op t, processOp op = true ∧
      starvationRun.events.get? l = some (⟨⟨1, by decide⟩, op⟩, t) := by
  refine ⟨starvationOffset (k + 1) + 3, ?_, .access .bit .test,
    mkCfg .crit .test true, rfl, starvationRun_event_p1_test k⟩
  have hle := starvationOffset_le (k + 1)
  omega

private theorem starvationRun_processFair : ProcessFair starvationRun := by
  intro i k _
  by_cases hi : i = p0
  · subst i
    exact starvationRun_p0_process_cofinal k
  · have hi1 : i = p1 := fin2_eq_p1 hi
    subst i
    exact starvationRun_p1_process_cofinal k

/-- At the cycle boundary `mkCfg .rem .test false`, the only enabled actions in the closed
two-process system are `⟨p0, .port .input .tryEntry⟩` and `⟨p1, .access .bit .test⟩`. -/
private theorem step_from_boundary_cases {a : Label (signature 2)} {t : Config (cyclicUsers 2)}
    (hstep : (closed (machine 2) (cyclicUsers 2)).step (mkCfg .rem .test false) a t) :
    a = ⟨p0, .port .input .tryEntry⟩ ∨ a = ⟨p1, .access .bit .test⟩ := by
  rcases a with ⟨j, op⟩
  by_cases hj : j = p0
  · subst j
    cases op with
    | port d b =>
      cases d with
      | input =>
        cases b with
        | tryEntry => exact Or.inl rfl
        | release => cases hstep.2.1.1
      | output =>
        cases b with
        | grant => cases hstep.1.1.1.1
        | done => cases hstep.1.1.1.1
    | internal a => exact nomatch a
    | access x a =>
      cases a with
      | test => cases hstep.1.1.1
      | reset => cases hstep.1.1.1
    | user a => exact nomatch a
  · have hj1 : j = p1 := fin2_eq_p1 hj
    subst j
    cases op with
    | port d b =>
      cases d with
      | input =>
        cases b with
        | tryEntry => cases hstep.2.1.1
        | release => cases hstep.2.1.1
      | output =>
        cases b with
        | grant => cases hstep.1.1.1.1
        | done => cases hstep.1.1.1.1
    | internal a => exact nomatch a
    | access x a =>
      cases x
      cases a with
      | test => exact Or.inr rfl
      | reset => cases hstep.1.1.1
    | user a => exact nomatch a

/-- Because both actions enabled at the cofinal cycle boundary `mkCfg .rem .test false` occur
in every cycle, `starvationRun` is fair for every task partition `P` of the closed system
(in particular, for every process task partition). -/
theorem starvationRun_fair (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    starvationRun.Fair P := by
  intro task
  by_cases hnot : UnboundedlyOften (starvationRun.TaskOccurs P task)
  · exact Or.inl hnot
  right
  intro k
  refine ⟨starvationOffset (k + 1),
    Nat.le_trans (Nat.le_succ k) (starvationOffset_le (k + 1)), ?_⟩
  change ¬ P.Enabled task (starvationRun.stateAt (starvationOffset (k + 1)))
  rw [starvationRun_stateAt_cycle k]
  rintro ⟨a, t, hmem, hstep⟩
  rcases step_from_boundary_cases hstep with rfl | rfl
  · exact hnot fun m =>
      ⟨starvationOffset (m + 1) + 0,
       Nat.le_trans (Nat.le_succ m)
         (Nat.le_trans (starvationOffset_le (m + 1)) (Nat.le_add_right _ _)),
       ⟨p0, .port .input .tryEntry⟩, mkCfg .test .test false,
       starvationRun_event_p0_try m, hmem⟩
  · exact hnot fun m =>
      ⟨starvationOffset (m + 1) + 3,
       Nat.le_trans (Nat.le_succ m)
         (Nat.le_trans (starvationOffset_le (m + 1)) (Nat.le_add_right _ _)),
       ⟨p1, .access .bit .test⟩, mkCfg .crit .test true,
       starvationRun_event_p1_test m, hmem⟩

private theorem starvationRun_isFairExecution
    (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    starvationRun.IsFairExecution P :=
  ⟨starvationRun_isExecution, starvationRun_fair P⟩

private theorem starvationRun_waiter_not_critical (s : Nat) :
    At starvationRun s ⟨1, by decide⟩ ≠ .critical := by
  cases s with
  | zero =>
    unfold At
    change regionAt (cyclicUsers 2) starvationRun.start p1 ≠ .critical
    rw [starvationRun_start]
    intro h
    cases h
  | succ m =>
    obtain ⟨q, idx, hidx, hm⟩ := starvationRun_cover m
    have hget : starvationRun.events.get? m = (starvationBlockEvents q)[idx]? := by
      rw [hm]
      exact starvationRun_event q idx hidx
    unfold At
    rw [Path.stateAt, hget]
    cases q with
    | zero =>
      match idx with
      | 0 => intro h; cases h
      | idx + 1 =>
        have : idx + 1 < 1 := hidx
        omega
    | succ _ =>
      match idx with
      | 0 => intro h; cases h
      | 1 => intro h; cases h
      | 2 => intro h; cases h
      | 3 => intro h; cases h
      | 4 => intro h; cases h
      | 5 => intro h; cases h
      | 6 => intro h; cases h
      | idx + 7 =>
        have : idx + 7 < 7 := hidx
        omega

theorem starvationRun_holdersReturn : HoldersReturn starvationRun := by
  intro s i hcrit
  by_cases hi : i = p0
  · subst i
    refine ⟨starvationOffset (s + 1) + 4, ?_, mkCfg .reset .test true,
      starvationRun_event_p0_release s⟩
    have hle := starvationOffset_le (s + 1)
    omega
  · have hi1 : i = p1 := fin2_eq_p1 hi
    subst i
    exact False.elim (starvationRun_waiter_not_critical s hcrit)

private theorem starvationRun_stateAt_one :
    starvationRun.stateAt 1 = mkCfg .rem .test false := by
  change starvationRun.stateAt (0 + 1) = mkCfg .rem .test false
  simp only [Path.stateAt, starvationRun_event_zero]

private theorem starvationRun_waiter_trying :
    At starvationRun 1 ⟨1, by decide⟩ = .trying := by
  unfold At
  rw [starvationRun_stateAt_one]
  rfl

private theorem starvationRun_waiter_never_granted :
    ∀ l ≥ 1, ¬ ReplyAt starvationRun l ⟨1, by decide⟩ .grant := by
  rintro l _ ⟨t, hget⟩
  obtain ⟨q, idx, hidx, rfl⟩ := starvationRun_cover l
  rw [starvationRun_event q idx hidx] at hget
  have member := List.mem_of_getElem? hget
  have noGrant (e) (mem : e ∈ starvationBlockEvents q) : isWaiterGrant e.1 = false := by
    cases q <;>
      simp only [starvationBlockEvents, peerCycleEvents, List.mem_cons,
        List.not_mem_nil, or_false] at mem
    all_goals rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  exact Bool.noConfusion (noGrant _ member)

/-- Lynch §10.9.2: two-process `TrivialME` with `cyclicUsers 2` has an initialized infinite
closed run that is fair for every task partition (and `ProcessFair`), satisfies `HoldersReturn`,
has waiter `⟨1, _⟩` in `.trying` at boundary `1`, and never grants it thereafter. -/
theorem exists_fair_starvation_execution :
    ∃ r : ClosedRun (cyclicUsers 2),
      r.IsExecution (closed (machine 2) (cyclicUsers 2)) ∧
      (∀ k, ∃ a t, r.events.get? k = some (a, t)) ∧
      (∀ P : TaskPartition (closed (machine 2) (cyclicUsers 2)), r.IsFairExecution P) ∧
      ProcessFair r ∧
      HoldersReturn r ∧
      At r 1 ⟨1, by decide⟩ = .trying ∧
      ∀ l ≥ 1, ¬ ReplyAt r l ⟨1, by decide⟩ .grant :=
  ⟨starvationRun,
   starvationRun_isExecution,
   starvationRun_infinite,
   starvationRun_isFairExecution,
   starvationRun_processFair,
   starvationRun_holdersReturn,
   starvationRun_waiter_trying,
   starvationRun_waiter_never_granted⟩

private theorem starvationRun_not_individualGrant :
    ¬ IndividualService starvationRun .grant := by
  intro hserv
  obtain ⟨l, hl, hrep⟩ := hserv 1 p1 starvationRun_waiter_trying
  exact starvationRun_waiter_never_granted l hl hrep

/-- Two-process `TrivialME` with `cyclicUsers 2` fails `LockoutFree P` for every task
partition `P` of the closed system. -/
theorem trivialME_not_lockoutFree
    (P : TaskPartition (closed (machine 2) (cyclicUsers 2))) :
    ¬ LockoutFree P := by
  intro hlf
  have hserv : IndividualService starvationRun .grant :=
    (hlf starvationRun (starvationRun_isFairExecution P)).1 starvationRun_holdersReturn
  exact starvationRun_not_individualGrant hserv

end DistributedAlgorithms.MutualExclusion.TrivialME
