import DistributedAlgorithms.FloodMin
import DistributedAlgorithms.GraphStopping

/-! # Full-information crash rounds and the zero-round lower bound

Lynch, *Distributed Algorithms*, §7.1.3. The carrier laws follow Herlihy,
Rajsbaum and Tuttle, *A New Synchronous Lower Bound for Set Agreement*,
§5.1, Lemma 1(1–3). We record the entire survivor assignment at each round.
-/
namespace DistributedAlgorithms.SetAgreementRounds

open StoppingConsensus (Schedule PartialSends live emitted)
variable {n : Nat} {V : Type*}

/-- A colored simplex. A present slot carries the label of its process. -/
abbrev Simplex (n : Nat) (V : Type*) := Fin n → Option V

/-- Each survivor records its own prior state and a view indexed by sender. -/
abbrev Output (n : Nat) (V : Type*) := Simplex n (V × Simplex n V)

/-- Inclusion of labeled vertices. The same identity must carry the same label. -/
def Face (A B : Simplex n V) : Prop := ∀ p a, A p = some a → B p = some a

theorem Face.trans {A B C : Simplex n V} (h : Face A B) (g : Face B C) : Face A C :=
  fun p a ha => g p a (h p a ha)

def ids (S : Simplex n V) : Finset (Fin n) := Finset.univ.filter fun p => (S p).isSome

theorem Face.ids_subset {A B : Simplex n V} (h : Face A B) : ids A ⊆ ids B := by
  intro p hp
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hp).2
  simp [ids, h p a ha]

theorem Face.card_le {A B : Simplex n V} (h : Face A B) : (ids A).card ≤ (ids B).card :=
  Finset.card_le_card h.ids_subset

/-- Forget the inbox, keeping the old label of every survivor. -/
def survivors (Q : Output n V) : Simplex n V := fun p => (Q p).map Prod.fst

/-- At a survivor the self slot comes from memory. All other slots use the
book's directed emission rule, evaluated on the old boundary. -/
def received (S : Simplex n V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (p : Fin n) : Simplex n V := fun u =>
  if u = p ∨ emitted s g t u p = true then S u else none

def step (S : Simplex n V) (s : Schedule n) (g : PartialSends n) (t : Nat) : Output n V :=
  fun p => if live s (t+1) p then (S p).map fun a => (a, received S s g t p) else none

/-- All survivors must occur in Q. Only newly crashing identities consume
this round's budget. Stops before t only determine the domain of S. -/
def Reachable (ℓ : Nat) (S : Simplex n V) (Q : Output n V) : Prop :=
  ∃ (t : Nat) (s : Schedule n) (g : PartialSends n),
    (∀ p, (S p).isSome = live s t p) ∧ (FloodMin.crashes s t).card ≤ ℓ ∧ step S s g t = Q

/-- F is read off Q itself. Each survivor must see F, and may see any
additional labeled vertices of S. -/
structure Image (ℓ : Nat) (S : Simplex n V) (Q : Output n V) : Prop where
  face : Face (survivors Q) S
  budget : (ids S).card - (ids (survivors Q)).card ≤ ℓ
  views : ∀ p a W, Q p = some (a, W) → Face (survivors Q) W ∧ Face W S

private theorem survivor_step (S : Simplex n V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (p : Fin n) :
    survivors (step S s g t) p = if live s (t+1) p then S p else none := by
  cases h : live s (t+1) p <;> cases hs : S p <;> simp [survivors, step, h, hs]

private theorem crashes_eq_difference (S : Simplex n V) (s : Schedule n) (g : PartialSends n)
    (t : Nat) (old : ∀ p, (S p).isSome = live s t p) :
    FloodMin.crashes s t = ids S \ ids (survivors (step S s g t)) := by
  ext p
  simp only [FloodMin.crashes, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, ids, survivor_step]
  cases hs : s p with
  | none => cases S p <;> simp [live, hs]
  | some r =>
    have hp := old p
    simp only [live, hs] at hp ⊢
    by_cases later : t + 1 ≤ r <;> simp [later, hp] <;> omega

/-- A single wire execution supplies all the view inclusions simultaneously. -/
theorem image_of_reachable {ℓ : Nat} {S : Simplex n V} {Q : Output n V}
    (run : Reachable ℓ S Q) : Image ℓ S Q := by
  obtain ⟨t, s, g, old, budget, rfl⟩ := run
  have member {u : Fin n} {a : V} (h : survivors (step S s g t) u = some a) :
      live s (t+1) u = true ∧ S u = some a := by
    rw [survivor_step] at h
    split at h
    · exact ⟨by assumption, h⟩
    · contradiction
  have sub : Face (survivors (step S s g t)) S := fun _ _ h => (member h).2
  refine ⟨sub, ?_, ?_⟩
  · rwa [crashes_eq_difference S s g t old, Finset.card_sdiff_of_subset sub.ids_subset] at budget
  · intro p a W hp
    unfold step at hp
    split at hp <;> simp_all only [Option.map_eq_some_iff, Prod.mk.injEq, reduceCtorEq]
    obtain ⟨_, _, _, rfl⟩ := hp
    constructor
    · intro u b hu
      obtain ⟨alive, label⟩ := member hu
      by_cases self : u = p
      · subst u
        simp [received, label]
      · simp [received, SparseStopping.emitted_of_survives s g t u p alive self, label]
    · intro u b hu
      unfold received at hu
      split at hu
      · exact hu
      · contradiction

/-- Realize an arbitrary predecessor at boundary one. An absent process
stopped at zero, a new crash stops at one, and a survivor never stops. -/
def roundSchedule (S : Simplex n V) (after : Fin n → Bool) : Schedule n := fun p =>
  if (S p).isSome then (if after p then none else some 1) else some 0

theorem roundSchedule_before (S : Simplex n V) (after : Fin n → Bool) (p : Fin n) :
    live (roundSchedule S after) 1 p = (S p).isSome := by
  cases hp : S p <;> cases ha : after p <;> simp [roundSchedule, live, hp, ha]

theorem roundSchedule_after (S : Simplex n V) (after : Fin n → Bool) (p : Fin n) :
    live (roundSchedule S after) 2 p = ((S p).isSome && after p) := by
  cases hp : S p <;> cases ha : after p <;> simp [roundSchedule, live, hp, ha]

theorem roundSchedule_emitted (S : Simplex n V) (after : Fin n → Bool) (g : PartialSends n)
    (u p : Fin n) : emitted (roundSchedule S after) g 1 u p =
      (u != p && (S u).isSome && (after u || g 1 u p)) := by
  cases hp : S u <;> cases ha : after u <;> simp [roundSchedule, emitted, hp, ha]

/-- One fragment for all receivers. A newly crashing sender u selects port p
exactly when the requested view at p contains u. -/
def viewFragment (Q : Output n V) : PartialSends n := fun _ u p =>
  ((Q p).bind fun row => row.2 u).isSome

theorem reachable_of_image {ℓ : Nat} {S : Simplex n V} {Q : Output n V}
    (h : Image ℓ S Q) : Reachable ℓ S Q := by
  let after := fun p => (Q p).isSome
  let s := roundSchedule S after
  let g := viewFragment Q
  have old (p) := (roundSchedule_before S after p).symm
  have exactStep : step S s g 1 = Q := by
    funext p
    cases hp : Q p with
    | none => simp [step, s, roundSchedule_after, after, hp]
    | some row =>
      obtain ⟨a, W⟩ := row
      have own : survivors Q p = some a := by simp [survivors, hp]
      have label := h.face p a own
      obtain ⟨lower, upper⟩ := h.views p a W hp
      suffices view : received S s g 1 p = W by
        have alive : live s 2 p = true := by simp [s, roundSchedule_after, after, hp, label]
        simp [step, alive, label, view]
      funext u
      by_cases self : u = p
      · subst u
        simp [received, label, lower p a own]
      · cases hu : Q u with
        | some row =>
          have member : survivors Q u = some row.1 := by simp [survivors, hu]
          simp [received, s, roundSchedule_emitted, after, self, hu, h.face u _ member,
            lower u _ member]
        | none =>
          cases hw : W u with
          | none => simp [received, s, roundSchedule_emitted, self, after, g, viewFragment, hu, hp, hw]
          | some b => simp [received, s, roundSchedule_emitted, self, after, g, viewFragment,
                            hu, hp, hw, upper u b hw]
  refine ⟨1, s, g, old, ?_, exactStep⟩
  rw [crashes_eq_difference S s g 1 old, exactStep, Finset.card_sdiff_of_subset h.face.ids_subset]
  exact h.budget

theorem reachable_iff_image {ℓ : Nat} {S : Simplex n V} {Q : Output n V} :
    Reachable ℓ S Q ↔ Image ℓ S Q := ⟨image_of_reachable, reachable_of_image⟩

/-- HRT Lemma 1(1). The same schedule still fits a larger budget. -/
theorem budget_mono {ℓ m : Nat} {S : Simplex n V} {Q : Output n V}
    (le : ℓ ≤ m) (h : Reachable ℓ S Q) : Reachable m S Q := by
  obtain ⟨t, s, g, old, budget, out⟩ := h
  exact ⟨t, s, g, old, budget.trans le, out⟩

/-- HRT Lemma 1(2). Crash all the added vertices before they send. -/
theorem extend_predecessor {ℓ : Nat} {S T : Simplex n V} {Q : Output n V}
    (sub : Face S T) (run : Reachable ℓ S Q) :
    Reachable (ℓ + ((ids T).card - (ids S).card)) T Q := by
  have h := image_of_reachable run
  apply reachable_of_image
  refine ⟨h.face.trans sub, ?_, ?_⟩
  · have faceSize := h.face.card_le
    have parentSize := sub.card_le
    have spent := h.budget
    omega
  · intro p a W hp
    obtain ⟨lo, hi⟩ := h.views p a W hp
    exact ⟨lo, hi.trans sub⟩

section Family
variable {ι : Type*} [Fintype ι] [DecidableEq V]

/-- An index i₀ witnesses nonemptiness. Keep a slot of S i₀ exactly when
every family member has the same entry there. -/
def intersection (S : ι → Simplex n V) (i₀ : ι) : Simplex n V := fun p =>
  if ∀ i, S i p = S i₀ p then S i₀ p else none

theorem intersection_some_iff (S : ι → Simplex n V) (i₀ : ι) (p : Fin n) (a : V) :
    intersection S i₀ p = some a ↔ ∀ i, S i p = some a := by
  unfold intersection
  split
  · next same => exact ⟨fun h i => (same i).trans h, fun h => h i₀⟩
  · next different =>
      exact ⟨fun h => by contradiction, fun h => (different fun i => (h i).trans (h i₀).symm).elim⟩

theorem face_intersection_iff (S : ι → Simplex n V) (i₀ : ι) (A : Simplex n V) :
    Face A (intersection S i₀) ↔ ∀ i, Face A (S i) := by
  exact ⟨fun h i p a ha => (intersection_some_iff S i₀ p a).mp (h p a ha) i,
    fun h p a ha => (intersection_some_iff S i₀ p a).mpr fun i => h i p a ha⟩

/-- Largest number of vertices lost by passing to the common labeled face. -/
def codimension (S : ι → Simplex n V) (i₀ : ι) : Nat :=
  Finset.univ.sup fun i => (ids (S i)).card - (ids (intersection S i₀)).card

/-- HRT Lemma 1(3), for any inhabited finite index family. Q denotes the
whole successor. Its survivor face F and all its views must fit every parent.
The loss from S i to F splits at the common face. -/
theorem common_successor_iff (S : ι → Simplex n V) (i₀ : ι) (ℓ : Nat) (Q : Output n V)
    (enough : codimension S i₀ ≤ ℓ) :
    (∀ i, Reachable ℓ (S i) Q) ↔ Reachable (ℓ - codimension S i₀) (intersection S i₀) Q := by
  let I := intersection S i₀
  let F := survivors Q
  have parent (i) : Face I (S i) := fun p a ha => (intersection_some_iff S i₀ p a).mp ha i
  constructor
  · intro runs
    have h (i) := image_of_reachable (runs i)
    have sub : Face F I := (face_intersection_iff S i₀ F).mpr fun i => (h i).face
    apply reachable_of_image
    refine ⟨sub, ?_, ?_⟩
    · -- Take a parent attaining the largest loss. The deletions down to F
      -- consist of its losses down to I followed by the losses inside I.
      obtain ⟨j, _, largest⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
        (fun i => (ids (S i)).card - (ids I).card)
      change codimension S i₀ = (ids (S j)).card - (ids I).card at largest
      have parentSize := (parent j).card_le
      have faceSize := sub.card_le
      have spent : (ids (S j)).card - (ids F).card ≤ ℓ := (h j).budget
      change (ids I).card - (ids F).card ≤ _
      omega
    · intro p a W hp
      exact ⟨((h i₀).views p a W hp).1, (face_intersection_iff S i₀ W).mpr
        fun i => ((h i).views p a W hp).2⟩
  · intro run i
    have cost : (ids (S i)).card - (ids I).card ≤ codimension S i₀ :=
      Finset.le_sup (f := fun j => (ids (S j)).card - (ids I).card) (Finset.mem_univ i)
    exact budget_mono (by omega) (extend_predecessor (parent i) run)

end Family

section Decisions
open GraphStopping (Protocol Execution event)
variable {X M : Type*} {f k : Nat} (P : Protocol n V X M)

/-- All directed nonself ports are present. -/
def completeNetwork (u v : Fin n) : Bool := u != v

/-- A run in which every process is a permanent survivor. -/
def faultFree (x : Fin n → V) : Execution n V := ⟨x, fun _ => none, fun _ _ _ => false⟩

private theorem faultFree_budget (x : Fin n → V) : (StoppingRounds.stopped (faultFree x).stop).length ≤ f := by
  simp [StoppingRounds.stopped, faultFree]

/-- The safety requirements used below. Every decision in an admissible run
has an input origin. Any finite set of values witnessed by decision events
in that run, at any identities and times, has size at most k. -/
structure SetAgreementSafety (f k : Nat) : Prop where
  validity : ∀ (e : Execution n V), (StoppingRounds.stopped e.stop).length ≤ f →
    ∀ t p b, event completeNetwork P e t p = some b → ∃ q, e.input q = b
  agreement : ∀ (e : Execution n V), (StoppingRounds.stopped e.stop).length ≤ f →
    ∀ B : Finset V, (∀ b ∈ B, ∃ t p, event completeNetwork P e t p = some b) → B.card ≤ k

/-- At boundary zero a given identity can distinguish only its own input. -/
theorem zero_locality (e e' : Execution n V) (p : Fin n) (same : e.input p = e'.input p) :
    event completeNetwork P e 0 p = event completeNetwork P e' 0 p := by
  simp [GraphStopping.event, StoppingRounds.live_zero, GraphStopping.stoppingState_zero, same]

/-- Compare the decision with one in the unanimous, failure-free run on the
observer's input. Validity there forces the reported label. -/
theorem immediate_eq_input (safe : SetAgreementSafety P f k) (e : Execution n V)
    (p : Fin n) (b : V) (decision : event completeNetwork P e 0 p = some b) : b = e.input p := by
  let unanimous := faultFree fun _ : Fin n => e.input p
  rw [zero_locality P e unanimous p rfl] at decision
  obtain ⟨q, origin⟩ := safe.validity unanimous (faultFree_budget _) 0 p b decision
  exact origin.symm

/-- Assign k+1 distinct labels to k+1 named processes. If everyone decided
at zero, those processes would witness k+1 different decision values. -/
theorem zero_round_lower_bound (safe : SetAgreementSafety P f k) (room : k+1 ≤ n)
    (labels : Fin (k+1) ↪ V) :
    ∃ (x : Fin n → V) (p : Fin n), event completeNetwork P (faultFree x) 0 p = none := by
  classical
  let x (p : Fin n) := if h : p.val < k+1 then labels ⟨p.val, h⟩ else labels 0
  by_contra! allDecide
  let B := Finset.univ.map labels
  have witnessed (b) (hb : b ∈ B) : ∃ t p, event completeNetwork P (faultFree x) t p = some b := by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hb
    let p := Fin.castLE room i
    have input : x p = labels i := dite_eq_left i.isLt
    cases d : event completeNetwork P (faultFree x) 0 p with
    | none => exact (allDecide x p d).elim
    | some a =>
      have own := immediate_eq_input P safe (faultFree x) p a d
      exact ⟨0, p, d.trans (congrArg some (own.trans input))⟩
  have bound := safe.agreement (faultFree x) (faultFree_budget x) B witnessed
  simp [B] at bound

/-- Under the chapter population and input hypotheses, f < k makes the
target boundary zero. The witness never stops and has no decision through
that boundary. FloodMin's deadline on these parameters is exactly one. -/
theorem lower_bound_of_lt (safe : SetAgreementSafety P f k) (small : f < k)
    (room : f+k+1 ≤ n) (labels : Fin (k+1) ↪ V) :
    FloodMin.rounds f k = 1 ∧ ∃ (e : Execution n V) (p : Fin n),
      (∀ q, e.stop q = none) ∧ (StoppingRounds.stopped e.stop).length ≤ f ∧
      ∀ t ≤ f/k, event completeNetwork P e t p = none := by
  obtain ⟨x, p, undecided⟩ := zero_round_lower_bound P safe (by omega) labels
  have div := Nat.div_eq_of_lt small
  refine ⟨by simp [FloodMin.rounds, div], faultFree x, p, fun _ => rfl, faultFree_budget x, ?_⟩
  intro t ht
  have : t = 0 := by omega
  simpa [this] using undecided

end Decisions

end DistributedAlgorithms.SetAgreementRounds
