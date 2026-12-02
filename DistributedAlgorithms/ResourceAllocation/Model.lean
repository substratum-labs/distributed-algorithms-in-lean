import DistributedAlgorithms.MutualExclusion.IndividualTimeBounds
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Defs

/-! Lynch, *Distributed Algorithms* (1996), §11.1, pp. 336–341:
the resource allocation problem, explicit resource needs, upward-closed
exclusion specifications, `k`-exclusion, restricted shared-memory access,
the Dining Philosophers ring, independent progress, and Lemma 11.1. -/
namespace DistributedAlgorithms.ResourceAllocation

open IOA SharedMemory.LocalReplay
open MutualExclusion hiding Solves
open scoped NNReal

/-! ### 1. Resource Needs, Overlap, and Exclusion Specifications -/

/-- Fixed resource requirements: each user `i : Fin n` requires a finite set of
resources `needs i`. -/
abbrev Needs (n : Nat) (R : Type) := Fin n → Finset R

/-- Two distinct users overlap (conflict) when their resource need sets share
at least one resource. -/
def Overlap {n : Nat} {R : Type} (needs : Needs n R) (i j : Fin n) : Prop :=
  i ≠ j ∧ ∃ r, r ∈ needs i ∧ r ∈ needs j

theorem Overlap.symm {n : Nat} {R : Type} {needs : Needs n R} {i j : Fin n}
    (h : Overlap needs i j) : Overlap needs j i :=
  by
  obtain ⟨hne, r, hi, hj⟩ := h
  exact ⟨hne.symm, r, hj, hi⟩

/-- An abstract exclusion specification (Lynch §11.1, p. 337): an upward-closed
family of forbidden finite user sets that may not simultaneously occupy `C`. -/
structure ExclusionSpec (n : Nat) where
  excluded : Finset (Fin n) → Prop
  upwardClosed : ∀ {I J : Finset (Fin n)}, excluded I → I ⊆ J → excluded J

/-- A set of users is safe (allowed to be simultaneously critical) when it is
not excluded. -/
def ExclusionSpec.Safe {n : Nat} (E : ExclusionSpec n) (I : Finset (Fin n)) : Prop :=
  ¬ E.excluded I

/-- Exclusion specification induced by explicit resource needs: a user set is
excluded iff it contains two distinct users with overlapping needs. -/
def needsExclusion {n : Nat} {R : Type} (needs : Needs n R) : ExclusionSpec n where
  excluded I := ∃ i ∈ I, ∃ j ∈ I, Overlap needs i j
  upwardClosed := by
    rintro I J ⟨i, hi, j, hj, hov⟩ hIJ
    exact ⟨i, hIJ hi, j, hIJ hj, hov⟩

/-- A user set is safe under `needsExclusion` iff it contains no conflicting
distinct pair of users. -/
theorem needsExclusion_safe_iff {n : Nat} {R : Type} (needs : Needs n R)
    (I : Finset (Fin n)) :
    (needsExclusion needs).Safe I ↔ ∀ i ∈ I, ∀ j ∈ I, ¬ Overlap needs i j := by
  simp [ExclusionSpec.Safe, needsExclusion]

theorem needsExclusion_pair_excluded_iff {n : Nat} {R : Type} (needs : Needs n R)
    (i j : Fin n) :
    (needsExclusion needs).excluded {i, j} ↔ Overlap needs i j := by
  constructor
  · rintro ⟨a, ha, b, hb, hov⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hov.1 rfl).elim
    · exact hov
    · exact hov.symm
    · exact (hov.1 rfl).elim
  · intro hov
    exact ⟨i, by simp, j, by simp, hov⟩

/-- The `k`-exclusion specification (Lynch §11.1, p. 337): any subset of more
than `k` users is excluded. -/
def kExclusion (n k : Nat) : ExclusionSpec n where
  excluded I := I.card > k
  upwardClosed := fun hI hIJ => lt_of_lt_of_le hI (Finset.card_le_card hIJ)

theorem kExclusion_safe_iff (n k : Nat) (I : Finset (Fin n)) :
    (kExclusion n k).Safe I ↔ I.card ≤ k := by
  change ¬ (k < I.card) ↔ I.card ≤ k
  exact Nat.not_lt

theorem oneExclusion_safe_iff (n : Nat) (I : Finset (Fin n)) :
    (kExclusion n 1).Safe I ↔ ∀ i ∈ I, ∀ j ∈ I, i = j := by
  rw [kExclusion_safe_iff]
  constructor
  · intro h i hi j hj
    by_contra hne
    have hsub : ({i, j} : Finset (Fin n)) ⊆ I := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hi
      · exact hj
    have hcard : 2 ≤ I.card := by
      calc 2 = ({i, j} : Finset (Fin n)).card := (Finset.card_pair hne).symm
        _ ≤ I.card := Finset.card_le_card hsub
    omega
  · intro h
    rcases I.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    · have hsub : I ⊆ {i} := by
        intro j hj
        simp [h j hj i hi]
      have hcard : I.card ≤ ({i} : Finset (Fin n)).card := Finset.card_le_card hsub
      simpa using hcard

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

/-! ### 2. Critical Sets, Correctness Conditions, and Independent Progress -/

section Correctness

variable {n : Nat} {M : Signature n}

/-- The finite set of users currently in the critical region `C`. -/
def criticalUsers (U : Collection M) (s : Config U) : Finset (Fin n) :=
  Finset.univ.filter (fun i => regionAt U s i = .critical)

/-- The finite set of critical users at boundary `k` along path `r`. -/
def criticalAt {U : Collection M} (r : Path (Config U) (Label M)) (k : Nat) :
    Finset (Fin n) :=
  criticalUsers U (r.stateAt k)

theorem mem_criticalUsers {U : Collection M} {s : Config U} {i : Fin n} :
    i ∈ criticalUsers U s ↔ regionAt U s i = .critical := by
  simp [criticalUsers]

theorem mem_criticalAt {U : Collection M} {r : Path (Config U) (Label M)}
    {k : Nat} {i : Fin n} :
    i ∈ criticalAt r k ↔ At r k i = .critical := by
  simp [criticalAt, At, criticalUsers]

theorem criticalAt_eq_empty_iff {U : Collection M} {r : Path (Config U) (Label M)}
    {k : Nat} :
    criticalAt r k = ∅ ↔ ∀ i, At r k i ≠ .critical := by
  constructor
  · intro h i hi
    have hm : i ∈ criticalAt r k := mem_criticalAt.mpr hi
    simp [h] at hm
  · intro h
    ext i
    simp [mem_criticalAt, h i]

/-- Reachable output well-formedness: on every reachable state, each process
output starts from the matching user region. User inputs are already guarded
by `Collection.sends`. -/
def WellFormed (A : Machine M) (U : Collection M) : Prop :=
  ∀ s, Reachable A U s → ∀ i b t,
    (closed A U).step s ⟨i, .port .output b⟩ t → regionAt U s i = b.source

/-- Quiescence: on every reachable state, a process whose user is in `R` or `C`
has no enabled controlled step. -/
def Quiescent (A : Machine M) (U : Collection M) : Prop :=
  ∀ s, Reachable A U s → ∀ i, ¬ Active (regionAt U s i) → ¬ Enabled A U s i

/-- Generalized exclusion: on every reachable state, the critical user set is
safe under `E`. -/
def Exclusion (E : ExclusionSpec n) (A : Machine M) (U : Collection M) : Prop :=
  ∀ s, Reachable A U s → E.Safe (criticalUsers U s)

/-- Progress for the trying region (Lynch §11.1, p. 338): on every fair
execution, if some user is trying and no user is critical at boundary `k`,
then some user receives `grant` at some actual event index `l ≥ k`. -/
def EntryProgress {A : Machine M} {U : Collection M}
    (P : TaskPartition (closed A U)) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ k,
    (∃ i, At r k i = .trying) → criticalAt r k = ∅ → ∃ l ≥ k, Emits r l .grant

/-- Progress for the exit region (Lynch §11.1, p. 338): on every fair
execution, if some user is exiting at boundary `k`, then some user receives
`done` at some actual event index `l ≥ k`. -/
def ExitProgress {A : Machine M} {U : Collection M}
    (P : TaskPartition (closed A U)) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ k,
    (∃ i, At r k i = .exit) → ∃ l ≥ k, Emits r l .done

/-- A general resource allocation solution for exclusion specification `E`,
universally quantified over all user collections and weakly fair process task
partitions. -/
structure Solves (E : ExclusionSpec n) (A : Machine M) : Prop where
  wellFormed : ∀ U, WellFormed A U
  quiescent : ∀ U, Quiescent A U
  exclusion : ∀ U, Exclusion E A U
  entryProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → EntryProgress P
  exitProgress : ∀ U P, ProcessTasks (A := A) (U := U) P → ExitProgress P

theorem exclusion_one_iff_mutex {A : Machine M} {U : Collection M} :
    Exclusion (kExclusion n 1) A U ↔
      ∀ s, Reachable A U s → ∀ i j,
        regionAt U s i = .critical → regionAt U s j = .critical → i = j := by
  constructor
  · intro hex s hs i j hi hj
    exact (oneExclusion_safe_iff n (criticalUsers U s)).mp (hex s hs)
      i (mem_criticalUsers.mpr hi) j (mem_criticalUsers.mpr hj)
  · intro hmut s hs
    rw [oneExclusion_safe_iff]
    intro i hi j hj
    exact hmut s hs i j (mem_criticalUsers.mp hi) (mem_criticalUsers.mp hj)

/-- `1`-exclusion coincides with Chapter 10's mutual exclusion specification. -/
theorem solves_oneExclusion_iff_mutex {A : Machine M} :
    Solves (kExclusion n 1) A ↔ MutualExclusion.Solves A := by
  constructor
  · intro h
    exact
      { mutex := fun U => exclusion_one_iff_mutex.mp (h.exclusion U)
        wellFormed := h.wellFormed
        quiescent := h.quiescent
        entryProgress := fun U P hP r fair k htry hnoCrit =>
          h.entryProgress U P hP r fair k htry (criticalAt_eq_empty_iff.mpr hnoCrit)
        exitProgress := h.exitProgress }
  · intro h
    exact
      { wellFormed := h.wellFormed
        quiescent := h.quiescent
        exclusion := fun U => exclusion_one_iff_mutex.mpr (h.mutex U)
        entryProgress := fun U P hP r fair k htry hempty =>
          h.entryProgress U P hP r fair k htry (criticalAt_eq_empty_iff.mp hempty)
        exitProgress := h.exitProgress }

/-- Independent progress for explicit resource needs in reply phase `b`
(`grant` for trying, `done` for exiting) (Lynch §11.1, p. 339): whenever `i` is
in `b.source` and every distinct overlapping user is in `remainder`, eventually
either `i` receives `b` or some overlapping user performs an actual `tryEntry`
input. -/
def IndependentProgressFor {R : Type} (needs : Needs n R)
    {A : Machine M} {U : Collection M}
    (P : TaskPartition (closed A U)) (b : Reply) : Prop :=
  ∀ r, r.IsFairExecution P → ∀ k i,
    At r k i = b.source →
    (∀ j, Overlap needs i j → At r k j = .remainder) →
    ∃ l ≥ k, ReplyAt r l i b ∨ ∃ j, Overlap needs i j ∧ RequestAt r l j .tryEntry

abbrev IndependentEntryProgress {R : Type} (needs : Needs n R)
    {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop :=
  IndependentProgressFor needs P .grant

abbrev IndependentExitProgress {R : Type} (needs : Needs n R)
    {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop :=
  IndependentProgressFor needs P .done

def IndependentProgress {R : Type} (needs : Needs n R)
    {A : Machine M} {U : Collection M} (P : TaskPartition (closed A U)) : Prop :=
  IndependentEntryProgress needs P ∧ IndependentExitProgress needs P

/-- Algorithm-level independent progress over all user collections and weakly
fair process task partitions. -/
def HasIndependentProgress {R : Type} (needs : Needs n R) (A : Machine M) : Prop :=
  ∀ U P, ProcessTasks (A := A) (U := U) P → IndependentProgress needs P

end Correctness

/-! ### 3. Restricted Shared-Memory Access and the Dining Philosophers Ring -/

/-- Typed access capability witnessing that resource `x` lies in `needs i`.
When `x ∉ needs i`, this type is empty, so no access operation can be formed. -/
structure NeedAccess {n : Nat} {R : Type} (needs : Needs n R)
    (Access : (i : Fin n) → (x : R) → x ∈ needs i → Type)
    (i : Fin n) (x : R) : Type where
  mem : x ∈ needs i
  op : Access i x mem

/-- Restricted shared-memory signature (Lynch §11.1.4, p. 341): one shared
variable per resource in `R`, with access operations statically restricted to
each process's fixed need set. -/
structure RestrictedSignature {n : Nat} {R : Type} (needs : Needs n R) where
  finiteResources : Finite R
  Value : R → Type
  Proc : Fin n → Type
  User : Fin n → Type
  Local : Fin n → Type
  Access : (i : Fin n) → (x : R) → x ∈ needs i → Type
  Private : Fin n → Type

/-- Embed a restricted signature into Chapter 9's `Signature`, preserving
atomic read-modify-write steps from `LocalReplay`. -/
def RestrictedSignature.toSignature {n : Nat} {R : Type} {needs : Needs n R}
    (S : RestrictedSignature needs) : Signature n where
  Var := R
  Value := S.Value
  Proc := S.Proc
  User := S.User
  Port := fun _ _ => PEmpty
  Local := S.Local
  Access := NeedAccess needs S.Access
  Private := S.Private

/-- Operational restricted-access certificate for any Chapter 10 machine:
exactly one shared variable per resource (`M.Var ≃ R`) and every ready access
targets a resource in the calling user's need set. -/
structure RestrictedAccess {n : Nat} {R : Type} (needs : Needs n R)
    {M : Signature n} (A : Machine M) where
  finiteResources : Finite R
  varEquiv : M.Var ≃ R
  ready_mem : ∀ {i x} (a : M.Access i x) (p : M.Proc i),
    A.ready a p → varEquiv x ∈ needs i

/-- Every machine built over `RestrictedSignature` automatically satisfies
`RestrictedAccess` with `Var = R`. -/
def RestrictedSignature.restrictedAccess {n : Nat} {R : Type} {needs : Needs n R}
    (S : RestrictedSignature needs) (A : Machine S.toSignature) :
    RestrictedAccess needs A where
  finiteResources := S.finiteResources
  varEquiv := Equiv.refl R
  ready_mem := fun a _ _ => a.mem

theorem RestrictedAccess.step_access_mem {n : Nat} {R : Type} {needs : Needs n R}
    {M : Signature n} {A : Machine M} (hR : RestrictedAccess needs A)
    {U : Collection M} {s t : Config U} {i : Fin n} {x : M.Var}
    {a : (ports M).Access i x}
    (step : (closed A U).step s ⟨i, .access x a⟩ t) :
    hR.varEquiv x ∈ needs i :=
  hR.ready_mem a (s.1.proc i) step.1.1.1

theorem RestrictedAccess.step_touched_mem {n : Nat} {R : Type} {needs : Needs n R}
    {M : Signature n} {A : Machine M} (hR : RestrictedAccess needs A)
    {U : Collection M} {s t : Config U} {i : Fin n} {op : Op (ports M) i} {x : M.Var}
    (step : (closed A U).step s ⟨i, op⟩ t) (ht : touched op = some x) :
    hR.varEquiv x ∈ needs i := by
  cases op with
  | access y a =>
    have eq : y = x := Option.some.inj ht
    subst x
    exact hR.step_access_mem step
  | _ => cases ht

theorem RestrictedAccess.heap_frame_outside_needs {n : Nat} {R : Type} {needs : Needs n R}
    {M : Signature n} {A : Machine M} (hR : RestrictedAccess needs A)
    {U : Collection M} {s t : Config U} {i : Fin n} {op : Op (ports M) i} {y : M.Var}
    (step : (closed A U).step s ⟨i, op⟩ t) (hout : hR.varEquiv y ∉ needs i) :
    t.1.heap y = s.1.heap y := by
  have eff := step.1.1
  cases op with
  | port d b => exact congrFun eff.2 y
  | internal a => exact congrFun eff.2 y
  | user a => exact congrFun eff.2 y
  | access x a =>
    have hmem : hR.varEquiv x ∈ needs i := hR.ready_mem a (s.1.proc i) eff.1
    have hne : y ≠ x := fun h => hout (h ▸ hmem)
    exact eff.2.2 y hne

/-- Cyclic successor on a ring of `n` users/forks (`i + 1 mod n`). -/
def ringSucc {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i.val) i.isLt)⟩

theorem ringSucc_injective {n : Nat} : Function.Injective (@ringSucc n) := by
  intro i j hij
  apply Fin.ext
  have hval : (i.val + 1) % n = (j.val + 1) % n := congrArg Fin.val hij
  have hi : i.val < n := i.isLt
  have hj : j.val < n := j.isLt
  by_cases hi' : i.val + 1 < n <;> by_cases hj' : j.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi', Nat.mod_eq_of_lt hj'] at hval
    omega
  · have hjeq : j.val + 1 = n := by omega
    rw [Nat.mod_eq_of_lt hi', hjeq, Nat.mod_self] at hval
    omega
  · have hieq : i.val + 1 = n := by omega
    rw [hieq, Nat.mod_self, Nat.mod_eq_of_lt hj'] at hval
    omega
  · omega

theorem ringSucc_ne_self {n : Nat} (hn : 2 ≤ n) (i : Fin n) : ringSucc i ≠ i := by
  intro h
  have hval : (i.val + 1) % n = i.val := congrArg Fin.val h
  have hi : i.val < n := i.isLt
  by_cases hi' : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hi'] at hval
    omega
  · have hieq : i.val + 1 = n := by omega
    rw [hieq, Nat.mod_self] at hval
    omega

/-- Right fork of philosopher `i` in the Dining Philosophers ring. -/
def rightFork {n : Nat} (i : Fin n) : Fin n := i

/-- Left fork of philosopher `i` in the Dining Philosophers ring. -/
def leftFork {n : Nat} (i : Fin n) : Fin n := ringSucc i

/-- Dining Philosophers resource needs: philosopher `i` needs right fork `i`
and left fork `ringSucc i`. -/
def dpNeeds (n : Nat) (i : Fin n) : Finset (Fin n) :=
  {rightFork i, leftFork i}

/-- Cyclic neighbor relation on a ring of `n` users. -/
def CyclicNeighbor {n : Nat} (i j : Fin n) : Prop :=
  j = ringSucc i ∨ i = ringSucc j

theorem CyclicNeighbor.symm {n : Nat} {i j : Fin n} (h : CyclicNeighbor i j) :
    CyclicNeighbor j i :=
  Or.symm h

theorem CyclicNeighbor.ne {n : Nat} (hn : 2 ≤ n) {i j : Fin n} (h : CyclicNeighbor i j) :
    i ≠ j := by
  rcases h with rfl | rfl
  · exact (ringSucc_ne_self hn i).symm
  · exact ringSucc_ne_self hn j

theorem dpNeeds_card {n : Nat} (hn : 2 ≤ n) (i : Fin n) :
    (dpNeeds n i).card = 2 :=
  Finset.card_pair (ringSucc_ne_self hn i).symm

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

/-- Drain the returning environment under the progress obligations of a
resource-allocation solution. Exclusion need not be mutual exclusion. -/
theorem Solves.active_enabled {n : Nat} {M : Signature n} {E : ExclusionSpec n}
    {A : Machine M} (sol : Solves E A) {U : Collection M} {s : Config U}
    (reach : Reachable A U s) {i : Fin n} (active : Active (regionAt U s i)) :
    Enabled A U s i := by
  apply enabled_of_active_of_drain (A := A) _ reach active
  intro r fair k quiet
  exact finite_drain_of_progress (sol.wellFormed _)
    (fun l waiting empty => sol.entryProgress _ _ (tasks_process ..) r fair l waiting
      (criticalAt_eq_empty_iff.mpr empty))
    (sol.exitProgress _ _ (tasks_process ..) r fair) fair quiet

/-! ### 4. Lemma 11.1 (Lynch §11.1.2, p. 339) -/

section Lemma11_1

variable {n : Nat} {M : Signature n} {A : Machine M} {U : Collection M}
  {P : TaskPartition (closed A U)}

/-- Lemma 11.1(1). Active-task service supplies a clock for each fair run.
The time bounds then imply lockout freedom. A resource-allocation solution
supplies active enabledness by the returning-user drain argument. -/
theorem lemma_11_1_part1
    (activeEnabled : ∀ s, Reachable A U s → ∀ i, Active (regionAt U s i) → Enabled A U s i)
    (classes : ProcessTasks P)
    {ℓ₁ ℓ₂ c : Duration} {T E : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T)
    (exiting : ExitTimeBound P ℓ₂ E) : LockoutFree P :=
  MutualExclusion.lockoutFree_of_time_bounds
    (fun r fair _ _ active =>
      eventually_active_step_of_enabled
        (fun m j => activeEnabled (r.stateAt m) (reachable_at fair.1 m) j)
        classes fair active)
    trying exiting

theorem Solves.lockoutFree_of_time_bounds {E : ExclusionSpec n} (sol : Solves E A)
    (classes : ProcessTasks P) {ℓ₁ ℓ₂ c : Duration} {T X : ℝ≥0}
    (trying : TryingTimeBound P ℓ₁ c T)
    (exiting : ExitTimeBound P ℓ₂ X) : LockoutFree P :=
  lemma_11_1_part1 (fun _ reach _ => sol.active_enabled reach) classes trying exiting

/-- On any execution of `closed A U`, a user can enter `.critical` at step `m`
only via a `grant` output to that user. -/
theorem critical_entry_requires_grant {r : Path (Config U) (Label M)}
    (run : r.IsExecution (closed A U)) {m : Nat} {i : Fin n}
    (notCrit : At r m i ≠ .critical) (crit : At r (m + 1) i = .critical) :
    ReplyAt r m i .grant := by
  cases he : r.events.get? m with
  | none =>
    have hsame : At r (m + 1) i = At r m i := by simp [At, Path.stateAt, he]
    exact (notCrit (hsame.symm.trans crit)).elim
  | some e =>
    obtain ⟨⟨j, op⟩, t⟩ := e
    have st := run.2 m _ t he
    have hpost : At r (m + 1) i = regionAt U t i := by simp [At, Path.stateAt, he]
    rw [hpost] at crit
    by_cases eq : i = j
    · subst j
      cases op with
      | port d b =>
        cases d with
        | input =>
          change Request at b
          have hdst : regionAt U t i = b.target := (U.sends st.2.1).2
          rw [hdst] at crit
          cases b <;> cases crit
        | output =>
          change Reply at b
          have hdst : regionAt U t i = b.target := U.receives st.2.1
          rw [hdst] at crit
          cases b with
          | grant => exact ⟨t, he⟩
          | done => cases crit
      | user a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i := U.silent st.2.1
        exact (notCrit (hsame.symm.trans crit)).elim
      | internal a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
          congrArg U.region st.2.1
        exact (notCrit (hsame.symm.trans crit)).elim
      | access x a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
          congrArg U.region st.2.1
        exact (notCrit (hsame.symm.trans crit)).elim
    · have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
        congrArg U.region (st.2.2 i eq)
      exact (notCrit (hsame.symm.trans crit)).elim

/-- On any execution of a well-formed machine, a user can leave `.critical` at
step `m` only via a `release` input from that user. -/
theorem critical_exit_requires_release {r : Path (Config U) (Label M)}
    (wf : WellFormed A U) (run : r.IsExecution (closed A U)) {m : Nat} {i : Fin n}
    (crit : At r m i = .critical) (notCrit : At r (m + 1) i ≠ .critical) :
    RequestAt r m i .release := by
  cases he : r.events.get? m with
  | none =>
    have hsame : At r (m + 1) i = At r m i := by simp [At, Path.stateAt, he]
    exact (notCrit (hsame.trans crit)).elim
  | some e =>
    obtain ⟨⟨j, op⟩, t⟩ := e
    have st := run.2 m _ t he
    have hpost : At r (m + 1) i = regionAt U t i := by simp [At, Path.stateAt, he]
    rw [hpost] at notCrit
    by_cases eq : i = j
    · subst j
      cases op with
      | port d b =>
        cases d with
        | input =>
          change Request at b
          have hsrc : regionAt U (r.stateAt m) i = b.source := (U.sends st.2.1).1
          have hEq : b.source = .critical := hsrc.symm.trans crit
          cases b with
          | tryEntry => cases hEq
          | release => exact ⟨t, he⟩
        | output =>
          change Reply at b
          have hsrc : regionAt U (r.stateAt m) i = b.source :=
            wf (r.stateAt m) (reachable_at run m) i b t st
          have hEq : b.source = .critical := hsrc.symm.trans crit
          cases b <;> cases hEq
      | user a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i := U.silent st.2.1
        exact (notCrit (hsame.trans crit)).elim
      | internal a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
          congrArg U.region st.2.1
        exact (notCrit (hsame.trans crit)).elim
      | access x a =>
        have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
          congrArg U.region st.2.1
        exact (notCrit (hsame.trans crit)).elim
    · have hsame : regionAt U t i = regionAt U (r.stateAt m) i :=
        congrArg U.region (st.2.2 i eq)
      exact (notCrit (hsame.trans crit)).elim

theorem not_critical_from_of_no_grant {r : Path (Config U) (Label M)}
    (run : r.IsExecution (closed A U)) {k : Nat} {i : Fin n}
    (notCrit : At r k i ≠ .critical)
    (noGrant : ∀ l ≥ k, ¬ ReplyAt r l i .grant) :
    ∀ m ≥ k, At r m i ≠ .critical := by
  intro m hm
  induction hm with
  | refl => exact notCrit
  | @step m lo ih =>
    intro hcrit
    exact noGrant m lo (critical_entry_requires_grant run ih hcrit)

theorem exists_release_before_not_critical {r : Path (Config U) (Label M)}
    (wf : WellFormed A U) (run : r.IsExecution (closed A U)) {s k : Nat} {i : Fin n}
    (hle : s ≤ k) (crit : At r s i = .critical) (notCrit : At r k i ≠ .critical) :
    ∃ l, s ≤ l ∧ l < k ∧ RequestAt r l i .release := by
  revert notCrit
  induction hle with
  | refl =>
    intro notCrit
    exact (notCrit crit).elim
  | @step m lo ih =>
    intro notCrit
    by_cases hm : At r m i = .critical
    · exact ⟨m, lo, Nat.lt_succ_self m, critical_exit_requires_release wf run hm notCrit⟩
    · obtain ⟨l, hsl, hlm, hrel⟩ := ih hm
      exact ⟨l, hsl, Nat.lt_trans hlm (Nat.lt_succ_self m), hrel⟩

/-- Lemma 11.1, Part 2 (entry progress): well-formedness and lockout-freedom
imply progress for the trying region without assuming `HoldersReturn`. -/
theorem lemma_11_1_part2_entry
    (wf : WellFormed A U) (lf : LockoutFree P) : EntryProgress P := by
  intro r fair k ⟨i₀, hi₀⟩ hempty
  have emptyAt : ∀ i, At r k i ≠ .critical := criticalAt_eq_empty_iff.mp hempty
  by_contra noGrant
  have noReply : ∀ l ≥ k, ∀ j, ¬ ReplyAt r l j .grant := by
    intro l hl j ⟨t, he⟩
    exact noGrant ⟨l, hl, j, t, he⟩
  have returns : HoldersReturn r := by
    intro s j hcrit
    rcases Nat.le_total s k with hsk | hks
    · obtain ⟨l, hsl, _, hrel⟩ :=
        exists_release_before_not_critical wf fair.1 hsk hcrit (emptyAt j)
      exact ⟨l, hsl, hrel⟩
    · exfalso
      exact not_critical_from_of_no_grant fair.1 (emptyAt j)
        (fun l hl => noReply l hl j) s hks hcrit
  have grantService : IndividualService r .grant := (lf r fair).1 returns
  obtain ⟨l, hkl, hreply⟩ := grantService k i₀ hi₀
  exact noReply l hkl i₀ hreply

/-- Lemma 11.1, Part 2 (exit progress): lockout-freedom implies progress for
the exit region directly from individual exit service. -/
theorem lemma_11_1_part2_exit
    (lf : LockoutFree P) : ExitProgress P := by
  intro r fair k ⟨i₀, hi₀⟩
  obtain ⟨l, hkl, t, he⟩ := (lf r fair).2 k i₀ hi₀
  exact ⟨l, hkl, i₀, t, he⟩

/-- Lemma 11.1, Part 2 (Lynch §11.1.2, p. 339): well-formedness and
lockout-freedom imply both entry and exit progress on every fair run. -/
theorem lemma_11_1_part2
    (wf : WellFormed A U) (lf : LockoutFree P) :
    EntryProgress P ∧ ExitProgress P :=
  ⟨lemma_11_1_part2_entry wf lf, lemma_11_1_part2_exit lf⟩

/-- Combining well-formedness, quiescence, generalized exclusion, and universal
lockout-freedom yields a full `Solves E A` solution via Lemma 11.1 Part 2. -/
theorem solves_of_lockoutFree {E : ExclusionSpec n}
    (wf : ∀ U, WellFormed A U)
    (quiescent : ∀ U, Quiescent A U)
    (exclusion : ∀ U, Exclusion E A U)
    (lf : ∀ U P, ProcessTasks (A := A) (U := U) P → LockoutFree P) :
    Solves E A where
  wellFormed := wf
  quiescent := quiescent
  exclusion := exclusion
  entryProgress := fun U P hP => lemma_11_1_part2_entry (wf U) (lf U P hP)
  exitProgress := fun U P hP => lemma_11_1_part2_exit (lf U P hP)

end Lemma11_1

end DistributedAlgorithms.ResourceAllocation
