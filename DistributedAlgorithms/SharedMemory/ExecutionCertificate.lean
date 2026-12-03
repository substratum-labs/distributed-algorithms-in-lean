import DistributedAlgorithms.SharedMemory.AtomicHistorySafety

namespace DistributedAlgorithms.SharedMemory.AtomicHistory

variable {Input Output State : Type}

/-- A finite execution certificate witnessing atomicity of a concurrent history `h`
against a sequential specification `step` starting from `initial`.

Each transition `i : Fin steps` advances the abstract state from `state i.castSucc`
to `state i.succ` at a monotone history cursor `clock i ≤ h.length`:
* unmarked transitions stutter the abstract state;
* marked transitions execute the sequential specification for a valid operation
  in `h` whose invocation has already occurred and whose response (if any) has not
  yet occurred;
* each operation is marked at most once, every completed operation is marked once,
  and incomplete operations that have taken effect may be marked. -/
structure ExecutionCertificate
    (step : State → Input → Output → State → Prop)
    (initial : State)
    (h : History Input Output) where
  steps : Nat
  state : Fin (steps + 1) → State
  clock : Fin steps → Nat
  mark : Fin steps → Option (Chosen h)
  wellFormed : WellFormed h
  init : state ⟨0, Nat.zero_lt_succ steps⟩ = initial
  clock_mono : ∀ i j : Fin steps, i ≤ j → clock i ≤ clock j
  clock_le_length : ∀ i : Fin steps, clock i ≤ h.length
  stutter : ∀ i : Fin steps, mark i = none → state i.castSucc = state i.succ
  marked_step : ∀ (i : Fin steps) (a : Chosen h),
    mark i = some a → step (state i.castSucc) a.input a.output (state i.succ)
  marked_valid : ∀ (i : Fin steps) (a : Chosen h),
    mark i = some a → a.Valid
  marked_after_invoke : ∀ (i : Fin steps) (a : Chosen h),
    mark i = some a → a.invocation.val < clock i
  marked_before_respond : ∀ (i : Fin steps) (a : Chosen h) (r : Fin h.length),
    mark i = some a → a.response = some r → clock i ≤ r.val
  unique_mark : ∀ (i j : Fin steps) (a b : Chosen h),
    mark i = some a → mark j = some b → a.invocation = b.invocation → i = j
  completed_marked : ∀ r : Fin h.length, (h.get r).isInvocation = false →
    ∃ (i : Fin steps) (a : Chosen h), mark i = some a ∧ a.response = some r

namespace ExecutionCertificate

variable {step : State → Input → Output → State → Prop}
variable {initial : State} {h : History Input Output}

/-- Any transition that changes the abstract state is marked by a valid operation
explained by the sequential specification. -/
theorem state_change_marked (cert : ExecutionCertificate step initial h)
    (i : Fin cert.steps) (hchg : cert.state i.castSucc ≠ cert.state i.succ) :
    ∃ a : Chosen h, cert.mark i = some a ∧ a.Valid ∧
      step (cert.state i.castSucc) a.input a.output (cert.state i.succ) := by
  cases hmark : cert.mark i with
  | none => exact False.elim (hchg (cert.stutter i hmark))
  | some a => exact ⟨a, rfl, cert.marked_valid i a hmark, cert.marked_step i a hmark⟩

/-- Every completed operation in `h` is assigned to a unique marked instant. -/
theorem completed_unique_mark (cert : ExecutionCertificate step initial h)
    {r : Fin h.length} (hr : (h.get r).isInvocation = false) :
    ∃ i : Fin cert.steps,
      (∃ a : Chosen h, cert.mark i = some a ∧ a.response = some r) ∧
      ∀ (j : Fin cert.steps) (b : Chosen h),
        cert.mark j = some b → b.response = some r → j = i := by
  rcases cert.completed_marked r hr with ⟨i, a, hmi, hra⟩
  refine ⟨i, ⟨a, hmi, hra⟩, ?_⟩
  intro j b hmj hrb
  rcases cert.marked_valid i a hmi with ⟨hinvA, hrepA⟩
  rcases cert.marked_valid j b hmj with ⟨hinvB, hrepB⟩
  rw [hra] at hrepA
  rw [hrb] at hrepB
  have hkeyEq : a.key = b.key := by
    have h1 : (h.get r).key = a.key := by rw [hrepA.2]; rfl
    have h2 : (h.get r).key = b.key := by rw [hrepB.2]; rfl
    exact h1.symm.trans h2
  have hinvEq : b.invocation = a.invocation := by
    apply cert.wellFormed.1 b.invocation a.invocation
    · rw [hinvB, hinvA]
      exact hkeyEq.symm
    · rw [hinvB, hinvA]
      rfl
  exact cert.unique_mark j i b a hmj hmi hinvEq

/-- Collect the marked operations together with their clock instants over the
suffix of the last `rem` transitions. -/
def markedPointsAux (cert : ExecutionCertificate step initial h) :
    (rem : Nat) → rem ≤ cert.steps → List (Placed h)
  | 0, _ => []
  | rem + 1, hle =>
    let idx : Fin cert.steps := ⟨cert.steps - (rem + 1), by omega⟩
    let tail := cert.markedPointsAux rem (by omega)
    match cert.mark idx with
    | some a => (a, cert.clock idx) :: tail
    | none => tail

/-- All marked operations and their clock instants in execution order. -/
def markedPoints (cert : ExecutionCertificate step initial h) : List (Placed h) :=
  cert.markedPointsAux cert.steps (Nat.le_refl _)

/-- The selected sequence of marked operations in execution order. -/
def markedOps (cert : ExecutionCertificate step initial h) : List (Chosen h) :=
  cert.markedPoints.map Prod.fst

private theorem mem_markedPointsAux_iff (cert : ExecutionCertificate step initial h)
    (rem : Nat) (hle : rem ≤ cert.steps) (p : Placed h) :
    p ∈ cert.markedPointsAux rem hle ↔
      ∃ i : Fin cert.steps, cert.steps - rem ≤ i.val ∧
        cert.mark i = some p.1 ∧ p.2 = cert.clock i := by
  induction rem with
  | zero =>
    constructor
    · intro hp
      cases hp
    · rintro ⟨i, hi, _⟩
      have := i.isLt
      omega
  | succ rem ih =>
    let idx : Fin cert.steps := ⟨cert.steps - (rem + 1), by omega⟩
    have hrem : rem ≤ cert.steps := by omega
    have hstep : cert.markedPointsAux (rem + 1) hle =
        match cert.mark idx with
        | some a => (a, cert.clock idx) :: cert.markedPointsAux rem hrem
        | none => cert.markedPointsAux rem hrem := rfl
    rw [hstep]
    cases hmark : cert.mark idx with
    | none =>
      rw [ih hrem]
      constructor
      · rintro ⟨i, hi, hmi, hclk⟩
        exact ⟨i, by omega, hmi, hclk⟩
      · rintro ⟨i, hi, hmi, hclk⟩
        refine ⟨i, ?_, hmi, hclk⟩
        by_cases heq : i.val = cert.steps - (rem + 1)
        · have hidx : i = idx := Fin.ext heq
          rw [hidx, hmark] at hmi
          cases hmi
        · omega
    | some a =>
      rw [List.mem_cons, ih hrem]
      constructor
      · rintro (rfl | ⟨i, hi, hmi, hclk⟩)
        · exact ⟨idx, Nat.le_refl _, hmark, rfl⟩
        · exact ⟨i, by omega, hmi, hclk⟩
      · rintro ⟨i, hi, hmi, hclk⟩
        by_cases heq : i.val = cert.steps - (rem + 1)
        · left
          have hidx : i = idx := Fin.ext heq
          rw [hidx, hmark] at hmi
          injection hmi with ha
          exact Prod.ext ha.symm (hclk.trans (congrArg cert.clock hidx))
        · right
          exact ⟨i, by omega, hmi, hclk⟩

private theorem markedPointsAux_inWindow (cert : ExecutionCertificate step initial h)
    (rem : Nat) (hle : rem ≤ cert.steps) :
    ∀ p ∈ cert.markedPointsAux rem hle, InWindow p := by
  intro p hp
  rcases (mem_markedPointsAux_iff cert rem hle p).mp hp with ⟨i, _, hmark, hclk⟩
  constructor
  · have hlt := cert.marked_after_invoke i p.1 hmark
    show p.1.invocation.val + 1 ≤ p.2
    omega
  · rw [hclk]
    unfold Chosen.upper
    cases hr : p.1.response with
    | some r => exact cert.marked_before_respond i p.1 r hmark hr
    | none => exact cert.clock_le_length i

private theorem markedPointsAux_pairwise (cert : ExecutionCertificate step initial h)
    (rem : Nat) (hle : rem ≤ cert.steps) :
    (cert.markedPointsAux rem hle).Pairwise (fun a b => a.2 ≤ b.2) := by
  induction rem with
  | zero => exact List.Pairwise.nil
  | succ rem ih =>
    let idx : Fin cert.steps := ⟨cert.steps - (rem + 1), by omega⟩
    have hrem : rem ≤ cert.steps := by omega
    have hstep : cert.markedPointsAux (rem + 1) hle =
        match cert.mark idx with
        | some a => (a, cert.clock idx) :: cert.markedPointsAux rem hrem
        | none => cert.markedPointsAux rem hrem := rfl
    rw [hstep]
    cases hmark : cert.mark idx with
    | none => exact ih hrem
    | some a =>
      rw [List.pairwise_cons]
      refine ⟨?_, ih hrem⟩
      intro p hp
      rcases (mem_markedPointsAux_iff cert rem hrem p).mp hp with ⟨i, hi, _, hclk⟩
      have hle_idx : idx ≤ i := by
        show cert.steps - (rem + 1) ≤ i.val
        omega
      have hle_clk := cert.clock_mono idx i hle_idx
      omega

private theorem markedPointsAux_nodup (cert : ExecutionCertificate step initial h)
    (rem : Nat) (hle : rem ≤ cert.steps) :
    (((cert.markedPointsAux rem hle).map Prod.fst).map Chosen.invocation).Nodup := by
  induction rem with
  | zero => exact List.nodup_nil
  | succ rem ih =>
    let idx : Fin cert.steps := ⟨cert.steps - (rem + 1), by omega⟩
    have hrem : rem ≤ cert.steps := by omega
    have hstep : cert.markedPointsAux (rem + 1) hle =
        match cert.mark idx with
        | some a => (a, cert.clock idx) :: cert.markedPointsAux rem hrem
        | none => cert.markedPointsAux rem hrem := rfl
    rw [hstep]
    cases hmark : cert.mark idx with
    | none => exact ih hrem
    | some a =>
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih hrem⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨b, hb, hinv⟩
      rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
      rcases (mem_markedPointsAux_iff cert rem hrem p).mp hp with ⟨i, hi, hmi, _⟩
      have heq : idx = i := cert.unique_mark idx i a p.1 hmark hmi hinv.symm
      have hval : cert.steps - (rem + 1) = i.val := congrArg Fin.val heq
      omega

private theorem markedPointsAux_replay (cert : ExecutionCertificate step initial h)
    (rem : Nat) (hle : rem ≤ cert.steps) :
    Replay step (cert.state ⟨cert.steps - rem, by omega⟩)
      ((cert.markedPointsAux rem hle).map Prod.fst) := by
  induction rem with
  | zero => trivial
  | succ rem ih =>
    let idx : Fin cert.steps := ⟨cert.steps - (rem + 1), by omega⟩
    have hrem : rem ≤ cert.steps := by omega
    have hstep : cert.markedPointsAux (rem + 1) hle =
        match cert.mark idx with
        | some a => (a, cert.clock idx) :: cert.markedPointsAux rem hrem
        | none => cert.markedPointsAux rem hrem := rfl
    have hsucc : idx.succ = ⟨cert.steps - rem, by omega⟩ := by
      apply Fin.ext
      show cert.steps - (rem + 1) + 1 = cert.steps - rem
      omega
    rw [hstep]
    cases hmark : cert.mark idx with
    | none =>
      have hst : cert.state idx.castSucc = cert.state idx.succ := cert.stutter idx hmark
      have hst' : cert.state ⟨cert.steps - (rem + 1), by omega⟩ =
          cert.state ⟨cert.steps - rem, by omega⟩ := by
        rw [← hsucc]
        exact hst
      rw [hst']
      exact ih hrem
    | some a =>
      simp only [List.map_cons, Replay]
      refine ⟨cert.state idx.succ, cert.marked_step idx a hmark, ?_⟩
      rw [hsucc]
      exact ih hrem

theorem selection (cert : ExecutionCertificate step initial h) :
    Selection h cert.markedOps := by
  refine ⟨cert.wellFormed, ?_, markedPointsAux_nodup cert cert.steps (Nat.le_refl _), ?_⟩
  · intro a ha
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    rcases (mem_markedPointsAux_iff cert cert.steps (Nat.le_refl _) p).mp hp with ⟨i, _, hmark, _⟩
    exact cert.marked_valid i p.1 hmark
  · intro r hr
    rcases cert.completed_marked r hr with ⟨i, a, hmark, hresp⟩
    have hp : (a, cert.clock i) ∈ cert.markedPoints :=
      (mem_markedPointsAux_iff cert cert.steps (Nat.le_refl _) (a, cert.clock i)).mpr
        ⟨i, by omega, hmark, rfl⟩
    have ha : a ∈ cert.markedOps := List.mem_map.mpr ⟨(a, cert.clock i), hp, rfl⟩
    exact List.mem_map.mpr ⟨a, ha, hresp⟩

theorem replay (cert : ExecutionCertificate step initial h) :
    Replay step initial cert.markedOps := by
  have hrep := markedPointsAux_replay cert cert.steps (Nat.le_refl _)
  have h0 : (⟨cert.steps - cert.steps, by omega⟩ : Fin (cert.steps + 1)) =
      ⟨0, Nat.zero_lt_succ cert.steps⟩ := by
    apply Fin.ext
    show cert.steps - cert.steps = 0
    omega
  rw [h0, cert.init] at hrep
  exact hrep

theorem placement (cert : ExecutionCertificate step initial h) :
    Placement cert.markedPoints :=
  ⟨markedPointsAux_inWindow cert cert.steps (Nat.le_refl _),
   markedPointsAux_pairwise cert cert.steps (Nat.le_refl _)⟩

theorem intervalWitness (cert : ExecutionCertificate step initial h) :
    IntervalWitness step initial h cert.markedPoints :=
  ⟨cert.selection, cert.replay, cert.placement⟩

theorem linearization (cert : ExecutionCertificate step initial h) :
    Linearization step initial h cert.markedOps :=
  interval_sound cert.intervalWitness

end ExecutionCertificate

/-- Execution-level sufficient condition for atomicity: any finite execution
certificate induces both an interval witness and a linearization of `h`. -/
theorem atomic_of_executionCertificate
    {step : State → Input → Output → State → Prop}
    {initial : State} {h : History Input Output}
    (cert : ExecutionCertificate step initial h) :
    IntervalWitness step initial h cert.markedPoints ∧
      Linearization step initial h cert.markedOps :=
  ⟨cert.intervalWitness, cert.linearization⟩

/-- Finite execution certificates for all prefixes yield one coherent witness
for an infinite history of a deterministic object. The finite certificates may
choose different marks for pending calls in different prefixes. -/
theorem infiniteAtomic_of_executionCertificates
    {step : State → Input → Output × State} {initial : State}
    {stream : Nat → Event Input Output}
    (certify : ∀ n, Nonempty
      (ExecutionCertificate (DeterministicStep step) initial (streamPrefix stream n))) :
    Nonempty (InfiniteIntervalWitness step initial stream) := by
  apply infiniteIntervalWitness_of_prefixes
  intro n
  obtain ⟨cert⟩ := certify n
  exact ⟨cert.markedPoints, cert.intervalWitness⟩

end DistributedAlgorithms.SharedMemory.AtomicHistory
